"""violet_read.py - reads the Violet web panel for the DASH dashboard and presses the Launch buttons it is asked to press.

What it does:  opens Firefox (its own saved browser profile in ./firefox-profile), waits until YOU have logged in,
then reads what the pages show: the computer list (online / offline) and the profile cards (name, masked e-mail, proxy
address, badges, ban text). It writes violet_dump.json and prints a summary. With --server it sends that summary to the
dashboard; with --launch it also presses Launch on the profile cards the dashboard names (without it: dry run).
What it does NOT do:  it never touches passwords or logins. Its clicks: the "Open" links of the computer cards, with --launch
the Launch button of a named profile card, and with --proxy the Edit button of a named profile card, where it only picks a
proxy Violet already has (the only thing it may type is that proxy's address or name, into the proxy list's search box) and saves.
It uses only what the site shows to the logged-in owner.

Needs:  pip install playwright   and   python -m playwright install firefox
Run:    python violet_read.py            (add --url, --all for offline computers too; token: env DASH_TOKEN)
"""
import argparse
import json
import re
import sys
import time

EMAIL = re.compile(r"[A-Za-z0-9._-]+\*{2,}@[A-Za-z0-9.-]+\.[A-Za-z]{2,}")
TAB_COUNT = re.compile(r"(?:Profiles|프로필)\s*(\d+)")
PROXY = re.compile(r"(?<![\d.])\d{1,3}(?:\.\d{1,3}){3}:\d{2,5}(?!\d)")
# The site is English by default and can be switched to Korean: every word we look for is listed in both.
SLOTS_EN = re.compile(r"(\d+)\s+of\s+(\d+)\s+session slots", re.I)
SLOTS_KO = re.compile(r"세션 슬롯\s*(\d+)개\s*중\s*(\d+)개")
OPEN = ["Open", "열기"]
LAUNCH = ["Launch", "실행"]
ONLINE, OFFLINE = ["Online", "온라인"], ["Offline", "오프라인"]
LAST_SEEN = ("Last seen", "마지막 접속")
BAN_START = ("Reported suspension", "보고된 정지")
BAN_END = ("Reported:", "보고 시각")
HOME_MARKS = ["Your computers", "Running now", "Your games", "My computers", "My Computers", "내 컴퓨터"]
ACTION_WORDS = {"Launch", "실행", "Edit", "수정", "Delete", "삭제"}

# Find the "card" of every button/link whose text is one of `labels`: climb to the biggest ancestor that still contains
# exactly one such button. Text-based on purpose: layouts may differ per computer, the words do not.
# Also returns the card's link to a computer page (…/?computer=ID) when it has one.
JS_CARDS = """(labels) => {
  const sel = 'button, a, [role=button]';
  // a link wrapping a button counts once: only the innermost element carrying the label is a "button"
  const isBtn = (x) => labels.includes((x.innerText || '').trim()) && ![...x.querySelectorAll(sel)].some((y) => labels.includes((y.innerText || '').trim()));
  return [...document.querySelectorAll(sel)].filter(isBtn).map((b) => {
    let el = b;
    while (el.parentElement && [...el.parentElement.querySelectorAll(sel)].filter(isBtn).length === 1) el = el.parentElement;
    const a = b.closest('a[href*="computer="]') || el.querySelector('a[href*="computer="]');
    return { text: el.innerText, href: a ? a.href : '' };
  });
}"""
# Profile cards: the Launch-button cards are found first, then every sibling in the same grid that shows a masked e-mail is a card
# too. Cards without a Launch button (a profile that is running right now, or a game with no path set) are caught this way.
JS_PROFILE_CARDS = """(labels) => {
  const sel = 'button, a, [role=button]';
  const isBtn = (x) => labels.includes((x.innerText || '').trim()) && ![...x.querySelectorAll(sel)].some((y) => labels.includes((y.innerText || '').trim()));
  const cards = [...document.querySelectorAll(sel)].filter(isBtn).map((b) => {
    let el = b;
    while (el.parentElement && [...el.parentElement.querySelectorAll(sel)].filter(isBtn).length === 1) el = el.parentElement;
    return el;
  });
  const all = new Set(cards);
  const masked = /\\*{2,}@/;
  for (const parent of new Set(cards.map((c) => c.parentElement))) {
    for (const ch of parent ? parent.children : []) if (masked.test(ch.innerText || '')) all.add(ch);
  }
  // Last resort: a card in another section (e.g. "running now") that is no sibling of the Launch cards. Climb from every masked
  // e-mail to the biggest ancestor that still holds exactly one; keep it only if it is new (same name + e-mail = same card).
  const key = (t) => { const l = (t || '').split('\\n').map((x) => x.trim()).filter(Boolean); const m = l.find((x) => masked.test(x)) || ''; return (l[0] || '') + '|' + m; };
  const seen = new Set([...all].map((el) => key(el.innerText)));
  const count = (el) => ((el.innerText || '').match(/[^\\s]*\\*{2,}@[^\\s]*/g) || []).length;
  const extra = [];
  for (const leaf of document.querySelectorAll('body *')) {
    if (leaf.children.length || !masked.test(leaf.innerText || '')) continue;
    let el = leaf;
    while (el.parentElement && el.parentElement !== document.body && count(el.parentElement) === 1) el = el.parentElement;
    if ([...all].some((c) => c.contains(el) || el.contains(c))) continue;
    const k = key(el.innerText);
    if (!seen.has(k)) { seen.add(k); extra.push(el); }
  }
  // the card's name is the line right before its e-mail: drop section headings above it
  const trim = (t) => { const l = (t || '').split('\\n'); const i = l.findIndex((x) => masked.test(x)); return l.slice(Math.max(0, i - 1)).join('\\n'); };
  return [...all].map((el) => ({ text: el.innerText, href: '' })).concat(extra.map((el) => ({ text: trim(el.innerText), href: '' })));
}"""
JS_HAS_COMPUTER_LINK = "() => document.querySelectorAll('a[href*=\"computer=\"]').length"


def goto(page, url, tries=4):
    """page.goto that survives 'NS_BINDING_ABORTED': the site redirects/loads by itself right after login and aborts our navigation."""
    for i in range(tries):
        try:
            page.goto(url, wait_until="domcontentloaded", timeout=45000)
            return
        except Exception as exc:
            if i == tries - 1 or not any(w in str(exc) for w in ("ABORTED", "detached", "interrupted", "Timeout")):
                raise
            time.sleep(2 + 2 * i)


def read_all_retry(page, base, include_offline, tries=4):
    """The site may still be navigating itself ('Execution context was destroyed'): wait for it to settle and read again."""
    for i in range(tries):
        try:
            return read_all(page, base, include_offline)
        except Exception as exc:
            if i == tries - 1 or not any(w in str(exc) for w in ("context was destroyed", "navigation", "ABORTED", "detached")):
                raise
            time.sleep(3 + 2 * i)


def lines(text):
    return [l.strip() for l in (text or "").splitlines() if l.strip()]


def parse_computer(text):
    ls = lines(text)
    name = ls[0] if ls else ""
    online = any(l in ONLINE for l in ls) and not any(l in OFFLINE for l in ls)
    last = next((l for l in ls if l.startswith(LAST_SEEN)), "")
    return {"name": name, "online": online, "lastSeen": last}


def parse_profile(text):
    ls = lines(text)
    name = ls[0] if ls else ""
    em = EMAIL.search(" ".join(ls[1:]))
    email = em.group(0) if em else ""
    if email:                                              # the e-mail may be glued to the chips next to it
        ls = [ls[0]] + [l.replace(email, " ") for l in ls[1:]]
    ban, in_ban = [], False
    for l in ls[1:]:                                       # never the name line: a profile may be CALLED "blocked ..."
        if l.startswith(BAN_START) or ("blocked" in l.lower() and not ban):
            in_ban = True
        if in_ban:
            ban.append(l)
            if l.startswith(BAN_END):
                in_ban = False
    skip = {name} | ACTION_WORDS | set(ban)
    rest = " ".join(l for l in ls if l not in skip)
    for w in sorted(ACTION_WORDS, key=len, reverse=True):      # action buttons glued onto one line ("EditDeleteLaunch")
        rest = rest.replace(w, " ")
    rest = " ".join(rest.split())
    m = PROXY.search(rest)
    return {"name": name, "email": email, "banned": bool(ban), "ban": " ".join(ban),
            "auto": "Auto" in rest, "pcBadge": (re.search(r"\bon \d+\b|\d+에서", rest) or [""])[0],
            "proxy": m.group(0) if m else "", "rest": rest}


def read_computers(page):
    out = []
    for c in page.evaluate(JS_CARDS, OPEN):
        item = parse_computer(c["text"]); item["href"] = c["href"]
        out.append(item)
    return out


def read_profiles(page):
    body = page.inner_text("body")
    m, k = SLOTS_EN.search(body), SLOTS_KO.search(body)
    slots = {"total": int(m.group(2)), "used": int(m.group(1))} if m else {"total": int(k.group(1)), "used": int(k.group(2))} if k else None
    notes = [l for l in lines(body) if "game path" in l.lower() or "설정되지 않았" in l]
    profiles = [parse_profile(c["text"]) for c in page.evaluate(JS_PROFILE_CARDS, LAUNCH)]
    t = TAB_COUNT.search(body)
    return {"slots": slots, "notes": notes, "expected": int(t.group(1)) if t else None, "profiles": profiles}


def logged_in(page):
    try:
        if page.evaluate(JS_HAS_COMPUTER_LINK) > 0:
            return True
        body = page.inner_text("body")
        return any(mark in body for mark in HOME_MARKS)
    except Exception:
        return False


ALWAYS_VISIBLE = """(() => {
  try {
    Object.defineProperty(document, 'hidden', { get: () => false });
    Object.defineProperty(document, 'visibilityState', { get: () => 'visible' });
    document.addEventListener('visibilitychange', (e) => e.stopImmediatePropagation(), true);
  } catch (e) {}
})()"""


def wait_login(page, minutes=10):
    print("Firefox가 열렸습니다. Violet에 로그인해 주세요 (비밀번호는 이 프로그램이 다루지 않습니다)...")
    end = time.time() + minutes * 60
    while time.time() < end:
        if logged_in(page):
            return True
        time.sleep(1.5)
        if int(time.time()) % 15 == 0:
            print("  로그인/컴퓨터 목록을 기다리는 중... (주소:", page.url, ")")
    return False


def open_computer(page, base, comp, index):
    if comp.get("href"):
        goto(page, comp["href"])
    else:
        goto(page, base); time.sleep(2)
        # a DOM click, not Playwright's mouse click: a minimized window draws nothing, so the mouse click waits forever for the page to "settle"
        page.locator(", ".join(f"button:text-is('{w}'), a:text-is('{w}')" for w in OPEN)).nth(index).evaluate("e => e.click()")
    page.wait_for_selector(", ".join(f"button:text-is('{w}'), a:text-is('{w}')" for w in LAUNCH), timeout=25000)
    settle(page)
    time.sleep(1)


def build_payload(dump, complete=True):
    """What goes to the dashboard: computer names + online flag, and per profile the display name, its masked e-mail (ab***@x.com, as
    the site shows it), the proxy address on the card (IP:PORT only; the dashboard uses it to tell two profiles with the same
    masked e-mail apart), the "on N" badge, whether a ban notice is shown, and its text. No full e-mails, no proxy logins, no passwords."""
    best = None
    for c in dump.get("computers", []):          # the profile list is account-wide: take the computer whose read matches the tab's count, else the longest
        ps = c.get("profiles") or []
        if not ps:
            continue
        full = c.get("expected") is None or c["expected"] == len(ps)
        if best is None or (full and not best[0]) or (full == best[0] and len(ps) > len(best[1].get("profiles", []))):
            best = (full, c)
    profiles = []
    if best:
        complete = bool(complete and best[0])
        profiles = [{"name": pr["name"], "email": pr.get("email", ""), "banned": pr["banned"], "ban": pr["ban"], "pcBadge": pr.get("pcBadge", ""), "proxy": pr.get("proxy", "")} for pr in best[1]["profiles"]]
    return {"computers": [{"name": c["name"], "online": c["online"]} for c in dump.get("computers", [])],
            "profiles": profiles, "complete": bool(complete and profiles)}


JS_CLICK_LAUNCH = """([labels, name]) => {
  const sel = 'button, a, [role=button]';
  const isBtn = (x) => labels.includes((x.innerText || '').trim()) && ![...x.querySelectorAll(sel)].some((y) => labels.includes((y.innerText || '').trim()));
  for (const b of [...document.querySelectorAll(sel)].filter(isBtn)) {
    let el = b;
    while (el.parentElement && [...el.parentElement.querySelectorAll(sel)].filter(isBtn).length === 1) el = el.parentElement;
    const first = (el.innerText || '').split('\\n').map((x) => x.trim()).filter(Boolean)[0] || '';
    if (first === name) { b.click(); return true; }
  }
  return false;
}"""


EDIT = ["Edit", "수정", "편집"]
SAVE = ["Save", "저장", "Save changes", "변경 사항 저장", "Update", "업데이트"]
CANCEL = ["Cancel", "취소", "Close", "닫기"]
PROXY_WORDS = ["Proxy", "프록시"]

JS_CLICK_IN_CARD = """([labels, name, words]) => {
  // the card of profile `name` (its first line), then the button in it whose text (or aria-label / title) is one of `words`
  const sel = 'button, a, [role=button]';
  const says = (x) => [(x.innerText || '').trim(), (x.getAttribute('aria-label') || '').trim(), (x.getAttribute('title') || '').trim()];
  const isBtn = (x) => says(x).some((t) => labels.includes(t)) && ![...x.querySelectorAll(sel)].some((y) => says(y).some((t) => labels.includes(t)));
  const cards = [];
  for (const b of [...document.querySelectorAll(sel)].filter(isBtn)) {
    let el = b;
    while (el.parentElement && [...el.parentElement.querySelectorAll(sel)].filter(isBtn).length === 1) el = el.parentElement;
    const first = (el.innerText || '').split('\\n').map((x) => x.trim()).filter(Boolean)[0] || '';
    if (first === name) cards.push(el);
  }
  if (cards.length !== 1) return cards.length ? 'many' : 'nocard';
  const btn = [...cards[0].querySelectorAll(sel)].find((x) => words.includes((x.innerText || '').trim()) || words.includes((x.getAttribute('aria-label') || '').trim()) || words.includes((x.getAttribute('title') || '').trim()));
  if (!btn) return 'nobutton';
  btn.click();
  return 'ok';
}"""
# The edit form: a dialog (role=dialog / a <form>) that names the proxy. Native <select>: pick the option whose text shows the address
# or the proxy's name. Anything else (a custom list): its trigger is the clickable thing next to the "Proxy" label.
JS_FORM = """() => {
  const vis = (e) => !!(e && (e.offsetWidth || e.offsetHeight || e.getClientRects().length));
  const forms = [...document.querySelectorAll('[role=dialog], dialog, form')].filter(vis);
  return forms.length ? forms[forms.length - 1].innerText.slice(0, 1500) : '';
}"""
JS_PICK_NATIVE = """([words, want]) => {
  const vis = (e) => !!(e && (e.offsetWidth || e.offsetHeight || e.getClientRects().length));
  const box = [...document.querySelectorAll('[role=dialog], dialog, form')].filter(vis).pop();
  if (!box) return 'noform';
  for (const s of box.querySelectorAll('select')) {
    const opt = [...s.options].find((o) => want.some((w) => w && (o.text.trim() === w || o.text.includes(w))));
    if (opt) { s.value = opt.value; s.dispatchEvent(new Event('input', {bubbles: true})); s.dispatchEvent(new Event('change', {bubbles: true})); return 'ok'; }
  }
  return box.querySelector('select') ? 'nooption' : 'nonative';
}"""
JS_OPEN_CUSTOM = """([words]) => {
  const vis = (e) => !!(e && (e.offsetWidth || e.offsetHeight || e.getClientRects().length));
  const box = [...document.querySelectorAll('[role=dialog], dialog, form')].filter(vis).pop();
  if (!box) return 'noform';
  const label = [...box.querySelectorAll('label, span, div, p')].find((e) => !e.children.length && words.includes((e.innerText || '').trim()));
  if (!label) return 'nolabel';
  let el = label;
  for (let i = 0; i < 4 && el; i++, el = el.parentElement) {
    const t = el.querySelector('[role=combobox], [aria-haspopup=listbox], [aria-haspopup=true], button[aria-haspopup]');   // never a plain button (Save is one)
    if (t && t !== label) { t.click(); return 'ok'; }
  }
  return 'notrigger';
}"""
JS_PICK_OPTION = """([want]) => {
  const vis = (e) => !!(e && (e.offsetWidth || e.offsetHeight || e.getClientRects().length));
  const opts = [...document.querySelectorAll('[role=option], [role=menuitem], [role=menuitemradio], li')].filter(vis);
  const o = opts.find((x) => want.some((w) => w && (x.innerText || '').trim() === w)) || opts.find((x) => want.some((w) => w && (x.innerText || '').includes(w)));
  if (!o) return opts.length ? 'nooption' : 'nolist';
  o.click(); return 'ok';
}"""
JS_CLICK_IN_FORM = """([words]) => {
  const vis = (e) => !!(e && (e.offsetWidth || e.offsetHeight || e.getClientRects().length));
  const box = [...document.querySelectorAll('[role=dialog], dialog, form')].filter(vis).pop();
  if (!box) return 'noform';
  const b = [...box.querySelectorAll('button, [role=button], input[type=submit]')].find((x) => words.includes((x.innerText || x.value || '').trim()));
  if (!b) return 'nobutton';
  b.click(); return 'ok';
}"""


def card_proxy(page, name):
    for c in page.evaluate(JS_PROFILE_CARDS, LAUNCH):
        pr = parse_profile(c["text"])
        if pr["name"] == name:
            return pr.get("proxy", "")
    return None


def _form_dump(page, why, item):
    """A failed edit leaves the form's visible text (labels and buttons; input values are not in it) in edit_dump.txt, so the form
    can be matched without guessing. Masked e-mails only, as the site shows them."""
    try:
        text = page.evaluate(JS_FORM)
    except Exception:
        text = ""
    try:
        with open("edit_dump.txt", "a", encoding="utf-8") as f:
            f.write(f"--- {time.strftime('%Y-%m-%d %H:%M:%S')} {item.get('profile')} -> {item.get('proxy')}: {why}\n{text}\n")
    except Exception:
        pass


def _close_form(page):
    try:
        if page.evaluate(JS_CLICK_IN_FORM, [CANCEL]) != "ok":
            page.keyboard.press("Escape")
    except Exception:
        pass
    time.sleep(1)


def edit_proxy(page, item):
    """Edit on the card -> pick the proxy -> Save -> the card must then show the address. Returns (ok, error)."""
    name, want = item["profile"], [item["proxy"], item.get("proxyName") or ""]
    if card_proxy(page, name) == item["proxy"]:
        return True, ""                                   # already there
    r = page.evaluate(JS_CLICK_IN_CARD, [EDIT, name, EDIT])
    if r != "ok":
        return False, "card:" + r
    try:
        page.wait_for_function("(w) => { const t = document.body.innerText; return w.some((x) => t.includes(x)); }", arg=PROXY_WORDS, timeout=10000)
    except Exception:
        pass
    time.sleep(1)
    r = page.evaluate(JS_PICK_NATIVE, [PROXY_WORDS, want])
    if r == "nonative":
        r = page.evaluate(JS_OPEN_CUSTOM, [PROXY_WORDS])
        if r == "ok":
            time.sleep(1)
            r = page.evaluate(JS_PICK_OPTION, [want])
            if r == "nooption":                            # a long list with a search box: type the address there (never a login)
                try:
                    box = page.locator("[role=dialog] input[type=search], [role=listbox] input, [cmdk-input], [role=combobox] input").first
                    box.fill(item["proxy"]); time.sleep(1)
                    r = page.evaluate(JS_PICK_OPTION, [want])
                except Exception:
                    pass
    if r != "ok":
        _form_dump(page, "proxy:" + r, item); _close_form(page)
        return False, "proxy:" + r
    time.sleep(0.5)
    r = page.evaluate(JS_CLICK_IN_FORM, [SAVE])
    if r != "ok":
        _form_dump(page, "save:" + r, item); _close_form(page)
        return False, "save:" + r
    time.sleep(2); settle(page)
    shown = card_proxy(page, name)
    if shown != item["proxy"]:
        _form_dump(page, f"after save the card shows {shown!r}", item)
        _close_form(page)
        return False, "notshown"
    return True, ""


def do_proxies(page, base, items, real):
    """items: [{"login", "profile", "proxy", "proxyName"}] from the dashboard. Returns the results for the dashboard (empty on a dry run)."""
    if not items:
        return []
    if not real:
        for it in items:
            print("  [드라이런] 프록시 바꿀 예정:", it["profile"], "->", it["proxy"])
        return []
    out = []
    try:
        goto(page, base); settle(page); time.sleep(1)
        comps = read_computers(page)
        idx = next((i for i, c in enumerate(comps) if c["online"]), None)
        if idx is None:
            idx = 0 if comps else None
        if idx is None:
            print("  프록시 바꾸기 건너뜀 (컴퓨터 페이지가 없음)"); return []
        open_computer(page, base, comps[idx], idx); settle(page)
    except Exception as exc:
        print("  프록시 바꾸기 실패 (페이지 열기):", str(exc).splitlines()[0][:150]); return []
    for it in items:
        try:
            ok, err = edit_proxy(page, it)
        except Exception as exc:
            ok, err = False, "error:" + str(exc).splitlines()[0][:80]
            _close_form(page)
        print("  프록시 바꿈:" if ok else "  프록시 바꾸기 실패:", it["profile"], "->", it["proxy"], "" if ok else f"({err})")
        out.append({"login": it["login"], "proxy": it["proxy"], "ok": ok, "error": err})
        if not ok and err.startswith(("proxy:", "save:", "card:nobutton")):
            print("  (양식 내용을 edit_dump.txt에 남겼어요. 이 파일을 보내 주면 양식에 맞출 수 있어요.)")
            break                                         # the form is not what we expect: stop instead of failing every card
    return out


def do_launches(page, base, items, real):
    """items: [{"pc": 1, "profile": "name"}] from the dashboard. Dry run (real=False) only says what would be pressed. Returns how many were pressed."""
    pressed = 0
    for it in items:
        label = f"컴퓨터 {it['pc']} · 프로필 '{it['profile']}'"
        if not real:
            print("  [드라이런] Launch 누를 예정:", label); continue
        try:
            goto(page, base); settle(page); time.sleep(1)
            comps = read_computers(page)
            idx = next((i for i, c in enumerate(comps) if c["name"] == str(it["pc"]) and c["online"]), None)
            if idx is None:
                print("  Launch 건너뜀 (컴퓨터가 온라인이 아님):", label); continue
            open_computer(page, base, comps[idx], idx); settle(page)
            ok = page.evaluate(JS_CLICK_LAUNCH, [LAUNCH, it["profile"]])
            print("  Launch 눌렀음:" if ok else "  Launch 버튼 없음 (카드를 못 찾았거나 이미 실행 중):", label)
            pressed += bool(ok)
            time.sleep(3)
        except Exception as exc:
            print("  Launch 실패:", label, str(exc).splitlines()[0][:150])
    return pressed


def push(server, token, payload):
    import urllib.request
    req = urllib.request.Request(server.rstrip("/") + "/api/fleet/web", data=json.dumps(payload).encode("utf-8"),
                                 headers={"Content-Type": "application/json", "Authorization": "Bearer " + token})
    with urllib.request.urlopen(req, timeout=20) as r:
        return json.loads(r.read().decode("utf-8"))


def settle(page):
    try:
        page.wait_for_load_state("networkidle", timeout=15000)
    except Exception:
        pass
    time.sleep(1)


def read_all(page, base, include_offline=False):
    """Online state comes from the home page. The profile list is the same account-wide on every computer, so ONE computer page is
    enough: stop as soon as a page shows all profiles the tab says exist (a computer on which a profile is running may show one less)."""
    goto(page, base)
    settle(page)
    time.sleep(2)
    comps = read_computers(page)
    dump = {"readAt": int(time.time()), "computers": []}
    have_full = False
    for i, c in enumerate(comps):
        item = {k: v for k, v in c.items() if k != "href"}
        if (c["online"] or include_offline) and not have_full:
            try:
                open_computer(page, base, c, i)
                item.update(read_profiles(page))
                exp = item.get("expected")
                if item.get("profiles") and (exp is None or exp == len(item["profiles"])):
                    have_full = True
            except Exception as exc:
                item["error"] = str(exc)[:200]
        dump["computers"].append(item)
    return dump


def summarize(dump):
    for c in dump["computers"]:
        ps = c.get("profiles", [])
        if "profiles" not in c and not c.get("error"):
            print(f"컴퓨터 {c['name']}: {'온라인' if c['online'] else '오프라인'}  (프로필은 다른 컴퓨터에서 읽음 - 목록은 계정 공통)")
            continue
        if c.get("error"):
            print(f"컴퓨터 {c['name']}: 읽기 실패 - {c['error']}")
            continue
        exp = c.get("expected")
        warn = f"  ⚠ 화면에는 {exp}개인데 {len(ps)}개만 읽음" if exp is not None and exp != len(ps) else ""
        print(f"컴퓨터 {c['name']}: {'온라인' if c['online'] else '오프라인'}  프로필 {len(ps)}개" + (f"/{exp}" if exp is not None else "") + f"  밴 {sum(1 for x in ps if x['banned'])}개{warn}")


def nap(a, token, page):
    """Wait a.loop seconds, but look at the dashboard every 5 s: a "refresh now" press ends the wait early, and a forced
    "launch now" press is carried out at once."""
    end = time.time() + a.loop
    while time.time() < end:
        time.sleep(5)
        try:
            res = push(a.server, token, {"ask": True})
        except Exception:
            continue
        if res.get("launch"):                         # sessions first, always
            print(time.strftime("%H:%M:%S"), "대시보드에서 바로 켜기 요청")
            if do_launches(page, a.url, res["launch"], a.launch) > 0:
                time.sleep(8)
                return True
        elif res.get("proxy"):
            print(time.strftime("%H:%M:%S"), f"대시보드에서 프록시 적용 {len(res['proxy'])}개 (타워가 못 하는 것)")
            done = do_proxies(page, a.url, res["proxy"], a.proxy)
            if done:
                try:
                    push(a.server, token, {"ask": True, "pxDone": done})
                except Exception as exc:
                    print("  결과 전송 실패:", exc)
        if res.get("readNow"):
            print(time.strftime("%H:%M:%S"), "대시보드에서 새로 읽기 요청")
            return False
    return False


def main():
    import os
    ap = argparse.ArgumentParser()
    ap.add_argument("--url", default="https://game.violet.cx")
    ap.add_argument("--all", action="store_true", help="also open offline computers")
    ap.add_argument("--out", default="violet_dump.json")
    ap.add_argument("--server", default="", help="dashboard address, e.g. https://hcw.up.railway.app (token: --token or env DASH_TOKEN)")
    ap.add_argument("--token", default="")
    ap.add_argument("--headless", action="store_true", help="no visible window (never throttled, nothing to minimize); log in once without it first")
    ap.add_argument("--auto-headless", action="store_true", help="after the visible login succeeded, restart without a window")
    ap.add_argument("--launch", action="store_true", help="really press Launch for what the dashboard asks (without it: dry run, only prints)")
    ap.add_argument("--proxy", action="store_true", help="really change the proxies the dashboard asks for (프록시 적용) on the profile cards (without it: dry run)")
    ap.add_argument("--loop", type=int, default=0, help="repeat every N seconds (needs --server); Ctrl+C to stop")
    a = ap.parse_args()
    token = a.token or os.environ.get("DASH_TOKEN", "")
    if a.server and not token:
        print("--server에는 토큰이 필요합니다 (--token 값 또는 환경변수 DASH_TOKEN)."); return 2
    from playwright.sync_api import sync_playwright
    with sync_playwright() as p:
        def open_ctx(headless):
            # background throttling off (best effort); a minimized window is "hidden" to the site, so the page also always reports itself visible
            prefs = {"dom.min_background_timeout_value": 0, "dom.timeout.enable_budget_timer_throttling": False,
                     "dom.timeout.background_throttling_max_budget": -1, "widget.windows.window_occlusion_tracking.enabled": False}
            c = p.firefox.launch_persistent_context("firefox-profile", headless=headless, viewport={"width": 1500, "height": 950},
                                                    firefox_user_prefs=prefs)
            c.add_init_script(ALWAYS_VISIBLE)
            pg = c.pages[0] if c.pages else c.new_page()
            goto(pg, a.url)
            return c, pg
        ctx, page = open_ctx(a.headless)
        hidden = a.headless
        print("현재 주소:", page.url)
        if a.headless and not logged_in(page):
            print("헤드리스는 로그인 창이 없어요. --headless 없이 한 번 켜서 로그인한 뒤 다시 시도하세요."); ctx.close(); return 1
        if not a.headless:
            if not wait_login(page):
                print("로그인이 확인되지 않아 종료합니다."); ctx.close(); return 1
            if a.auto_headless:                         # logged in: the login is saved in the profile folder, so continue without a window
                print("로그인 확인 - 창을 닫고 백그라운드(창 없음)로 이어서 실행합니다...")
                ctx.close()
                ctx, page = open_ctx(True)
                hidden = True
                if not logged_in(page):
                    print("창 없이는 로그인이 유지되지 않았어요. 창을 다시 열어 계속합니다.")
                    ctx.close()
                    ctx, page = open_ctx(False)
                    hidden = False
                    if not wait_login(page):
                        print("로그인이 확인되지 않아 종료합니다."); ctx.close(); return 1
        fast = False
        try:
            while True:
                try:
                    dump = read_all_retry(page, a.url, a.all)
                except Exception as exc:                     # one bad cycle must not end a --loop run
                    print(time.strftime("%H:%M:%S"), "읽기 실패:", str(exc).splitlines()[0][:200])
                    if not (a.server and a.loop):
                        raise
                    time.sleep(a.loop)
                    continue
                if not dump["computers"] and not logged_in(page) and hidden and not a.headless:
                    # the site lost the login without a window (seen 2026-12-08): back to a visible window, it stays there from now on
                    print(time.strftime("%H:%M:%S"), "창 없이 로그인이 풀렸어요. 창을 다시 열어 그대로 계속합니다 (숨기지 않음).")
                    ctx.close()
                    ctx, page = open_ctx(False)
                    hidden = False
                    if not logged_in(page) and not wait_login(page):
                        print("로그인이 확인되지 않아 종료합니다."); ctx.close(); return 1
                    continue
                if not dump["computers"] and not logged_in(page):
                    print(time.strftime("%H:%M:%S"), "Violet 로그인이 풀린 것 같아요. 창을 숨기지 않고 다시 켜서 로그인해 주세요. (아무것도 보내지 않음)")
                    if not (a.server and a.loop):
                        break
                    time.sleep(max(a.loop, 30))
                    continue
                with open(a.out, "w", encoding="utf-8") as f:
                    json.dump(dump, f, ensure_ascii=False, indent=1)
                print(time.strftime("%H:%M:%S"), "읽기 완료"); summarize(dump)
                if a.server:
                    try:
                        res = push(a.server, token, build_payload(dump))
                        print("  서버 반영:", {k: v for k, v in res.items() if k != "launch"})
                        if res.get("launch"):
                            fast = do_launches(page, a.url, res["launch"], a.launch) > 0
                        if res.get("proxy") and not res.get("launch"):
                            done = do_proxies(page, a.url, res["proxy"], a.proxy)
                            if done:
                                push(a.server, token, {"ask": True, "pxDone": done})
                    except Exception as exc:
                        print("  서버 전송 실패:", exc)
                if not (a.server and a.loop):
                    break
                if fast:                                     # just pressed Launch: look again soon so the dashboard sees "Active on" quickly
                    fast = False
                    time.sleep(8)
                else:
                    fast = nap(a, token, page)
        except KeyboardInterrupt:
            print("중지합니다.")
        ctx.close()
    return 0


if __name__ == "__main__":
    code = 1
    try:
        code = main()
    except BaseException:                       # a crash must stay on screen: print it and wait, never just close the window
        import traceback
        traceback.print_exc()
    if sys.stdin and sys.stdin.isatty():
        try:
            input("\n끝났습니다. 위 내용을 확인하고 Enter를 누르면 창이 닫힙니다...")
        except (EOFError, KeyboardInterrupt):
            pass
    sys.exit(code)

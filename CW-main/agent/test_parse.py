"""Parser test against mock pages that copy the real pages' wording, in English (site default) and Korean.
Run: python3 agent/test_parse.py"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import violet_read as v
from playwright.sync_api import sync_playwright

L = {
    "en": dict(online="Online", offline="Offline", last="Last seen Dec 5, 11:02 PM", open="Open", launch="Launch", stable="Stable",
               slots="0 of 207 session slots in use · launches 10 at a time, 0 s apart · Launcher connected and ready",
               pc="on 2", warn="KMS game path is not set. Set it in the computer settings before launching.",
               ban=("Reported suspension ended 2026-12-04 09:28:00 UTC (not rechecked) · Game account blocked (reason 2) (2)",
                    "This account has been blocked for being involved in botting activities.", "Reported: 2026-12-03 21:27:52 UTC")),
    "ko": dict(online="온라인", offline="오프라인", last="마지막 접속 12월 5일 오후 11:02", open="열기", launch="실행", stable="안정",
               slots="세션 슬롯 207개 중 0개 사용 중 · 한 번에 10개씩, 0초 간격으로 실행 · 런처 연결됨",
               pc="2에서", warn="KMS 게임 경로가 설정되지 않았습니다. 실행 전에 컴퓨터 설정에서 설정하세요.",
               ban=("보고된 정지 종료: 2026-12-04 09:28:00 UTC (재확인 안 됨) · Game account blocked (reason 2) (2)",
                    "This account has been blocked for being involved in botting activities.", "보고 시각: 2026-12-03 21:27:52 UTC")),
}


def home(t):
    return (f'<body><h1>Computers</h1><div><button>Plan</button></div><div class=grid>'
            f'<div class=card><div>2</div><span>{t["online"]}</span><div>CPU 1%</div><a href="/?computer=147"><button>{t["open"]}</button></a></div>'
            f'<div class=card><div>1</div><span>{t["offline"]}</span><div>{t["last"]}</div><a href="/?computer=146"><button>{t["open"]}</button></a></div></div></body>')


def card(t, name, email, extra=""):
    return (f'<div class=card><div>{name}</div><small>{email}</small><div style="display:flex;gap:6px">{extra}</div>'
            f'<div><button>Edit</button><button>Delete</button><button>{t["launch"]}</button></div></div>')


def profiles_page(t):
    ban = "".join(f"<p>{x}</p>" for x in t["ban"])
    return ("<body><h2>2</h2><span>" + t["online"] + "</span><p>" + t["slots"] + "</p><div>Profiles 32</div><div>" + t["warn"] + "</div><div class=grid>"
            + card(t, "타워", "kin***@yahoo.com", f'<span>{t["stable"]}</span><span>200.203.5.165:5432</span>')
            + card(t, "2", "koc***@outlook.kr", f'<span>{t["stable"]}</span><span>Auto</span><span>{t["pc"]}</span><span>200.203.7.194:5432</span>')
            + card(t, "2-1", "eun***@naver.com", ban + f'<span>{t["stable"]}</span>')
            + f'<div class=card><div>실행중</div><small>run***@x.com</small><div><button>Edit</button><button>Delete</button><button>Stop</button></div></div>'
            + "</div></body>")


with sync_playwright() as p:
    b = p.chromium.launch(); pg = b.new_page()
    for lang, t in L.items():
        pg.set_content(home(t))
        assert pg.evaluate(v.JS_HAS_COMPUTER_LINK) == 2 and v.logged_in(pg), lang
        comps = v.read_computers(pg)
        assert [(c["name"], c["online"], c["href"].endswith(h)) for c, h in zip(comps, ("147", "146"))] == [("2", True, True), ("1", False, True)], (lang, comps)
        assert comps[1]["lastSeen"] == t["last"], (lang, comps)
        pg.set_content(profiles_page(t))
        r = v.read_profiles(pg)
        assert r["slots"] == {"total": 207, "used": 0}, (lang, r["slots"])
        ps = r["profiles"]
        assert [x["name"] for x in ps] == ["타워", "2", "2-1", "실행중"], (lang, ps)       # the card with no Launch button is read too
        assert r["expected"] == 32, (lang, r["expected"])
        assert ps[0]["email"] == "kin***@yahoo.com" and ps[0]["proxy"] == "200.203.5.165:5432" and not ps[0]["banned"], (lang, ps[0])
        assert ps[1]["auto"] and ps[1]["pcBadge"] == t["pc"] and not ps[1]["banned"], (lang, ps[1])
        assert ps[2]["banned"] and "blocked" in ps[2]["ban"] and "2026-12-03 21:27:52" in ps[2]["ban"], (lang, ps[2])
        assert r["notes"], (lang, r["notes"])
    pg.set_content("<body><h1>Computers</h1><h3>Your computers</h3><div>Running now</div></body>")      # English home page: logged in even before any link is drawn
    assert v.logged_in(pg)
    pg.set_content("<body><h1>Sign in</h1><button>Log in</button></body>")
    assert not v.logged_in(pg)
    b.close()
dump = {"computers": [{"name": "1", "online": True, "profiles": [
    {"name": "a1", "email": "x***@y.com", "banned": False, "ban": "", "proxy": "1.2.3.4:5"},
    {"name": "a2", "email": "z***@y.com", "banned": True, "ban": "blocked", "proxy": ""}]},
    {"name": "2", "online": False}]}
pl = v.build_payload(dump)
assert pl == {"computers": [{"name": "1", "online": True}, {"name": "2", "online": False}],
              "profiles": [{"name": "a1", "email": "x***@y.com", "banned": False, "ban": "", "pcBadge": "", "proxy": "1.2.3.4:5"},
                           {"name": "a2", "email": "z***@y.com", "banned": True, "ban": "blocked", "pcBadge": "", "proxy": ""}], "complete": True}, pl
# the proxy ADDRESS on the card is sent (never a proxy login); the masked e-mail is sent as the site shows it (ab***@x.com)
named = v.parse_profile("blocked-test\nabc***@x.com\nStable")
assert named["name"] == "blocked-test" and not named["banned"], named       # a profile that is only CALLED "blocked" is not banned
dump["computers"][0]["expected"] = 3                    # the page says 3 profiles, we read 2
assert v.build_payload(dump)["complete"] is False
dump["computers"].append({"name": "3", "online": True, "expected": 3, "profiles": dump["computers"][0]["profiles"] + [{"name": "a3", "email": "", "banned": False, "ban": ""}]})
bp = v.build_payload(dump)
assert bp["complete"] is True and [p["name"] for p in bp["profiles"]] == ["a1", "a2", "a3"], bp      # the computer with the full count wins
print("OK: English and Korean pages -> computers (with links), slots, profiles, proxy, Auto, on-PC badge, ban text, login check")

# --proxy: Edit on the named card -> pick the proxy -> Save; the card then shows the address (native <select> and a custom list)
EDIT_PAGE = """<body><div class=grid>
<div class=card><div>1-1-A</div><small>a***@x.com</small><span class=px></span><div><button>Edit</button><button>Delete</button><button>Launch</button></div></div>
<div class=card><div>1-1-B</div><small>b***@x.com</small><span class=px>9.9.9.9:10</span><div><button>Edit</button><button>Delete</button><button>Launch</button></div></div>
</div><div id=host></div><script>
let target = null;
document.querySelectorAll('.card button').forEach((b) => { if (b.innerText === 'Edit') b.onclick = () => { target = b.closest('.card'); open_(); }; });
function close_() { document.getElementById('host').innerHTML = ''; }
function save(v) { target.querySelector('.px').innerText = v; close_(); }
function open_() {
  const h = document.getElementById('host');
  if (window.CUSTOM) {
    h.innerHTML = '<div role=dialog><label>Name</label><input value=x><div><span>Proxy</span><button id=trig aria-haspopup=listbox>None</button></div><div id=lst></div><button id=sv>Save</button><button>Cancel</button></div>';
    let pick = '';
    document.getElementById('trig').onclick = () => { document.getElementById('lst').innerHTML = '<div role=listbox><div role=option>None</div><div role=option>home (1.2.3.4:80)</div><div role=option>5.6.7.8:81</div></div>';
      document.querySelectorAll('[role=option]').forEach((o) => o.onclick = () => { pick = (o.innerText.match(/[\\d.]+:\\d+/) || [''])[0]; document.getElementById('lst').innerHTML = ''; }); };
    document.getElementById('sv').onclick = () => save(pick);
  } else {
    h.innerHTML = '<div role=dialog><label>Proxy</label><select id=s><option value=0>None</option><option value=7>1.2.3.4:80</option></select><button id=sv>Save</button></div>';
    document.getElementById('sv').onclick = () => { const s = document.getElementById('s'); save(s.value === '7' ? '1.2.3.4:80' : ''); };
  }
}
</script></body>"""
with sync_playwright() as p:
    b = p.chromium.launch(); pg = b.new_page()
    v.time.sleep = lambda s: None
    v.settle = lambda page: None
    for custom in (False, True):
        pg = b.new_page()                               # a fresh page: the mock's script declares its variables once
        pg.set_content(EDIT_PAGE.replace("<script>", f"<script>window.CUSTOM = {str(custom).lower()};"))
        ok, err = v.edit_proxy(pg, {"profile": "1-1-A", "proxy": "1.2.3.4:80", "proxyName": "home"})
        assert ok and v.card_proxy(pg, "1-1-A") == "1.2.3.4:80" and v.card_proxy(pg, "1-1-B") == "9.9.9.9:10", (custom, err)
        ok, err = v.edit_proxy(pg, {"profile": "nobody", "proxy": "1.2.3.4:80"})
        assert not ok and err == "card:nocard", err
        ok, err = v.edit_proxy(pg, {"profile": "1-1-B", "proxy": "4.4.4.4:4"})      # not in the list: nothing is saved, the form is closed
        assert not ok and err.startswith("proxy:") and v.card_proxy(pg, "1-1-B") == "9.9.9.9:10", err
    b.close()
print("OK: proxy edit on a named card (native select and custom list), unknown card and unknown proxy refused")

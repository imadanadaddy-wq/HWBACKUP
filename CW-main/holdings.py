"""보유 현황: what the reporting games hold (meso + the watched items), item names remembered by id, prices from market.py.

A worker / tower controller (CTL 7) reports its meso with every heartbeat and the counted part of its bag, added up by item id
(slots do not matter), when those counts changed: the items named "Scroll" and the other ids on the watch list (the server names
them in its reply). Nothing else of the bag is sent. The server keeps
  - names: item id -> the English name the game shows (every id reported; the owner's own Korean name may be put next to it),
  - watch: the item ids the dashboard counts (the owner's list; items whose name says "Scroll" join it by themselves while auto is on),
  - last:  per game the last meso and the counts of the watched items (kept after the game closes: the meso is still on the account).
Prices come from the public price file (market.py), matched by the item's English name: that file has names, no ids.

Items wanted BY NAME (wantNames): the list starts with what a 21-run always brings - the 14 weapon scrolls of the Lv 20 quest
"Jane and the Mushroom" (one at random), the four Earring stat scrolls (Intermediate), Pan Lid and Work Gloves. Their item ids are not
guessed: a name is shown with its price from the start (count 0) and gets its id the first time a game reports an item with that
name. Names that do not say "Scroll" are told to the controllers (CTL 8), which count those items too.

Equips: a controller also sends what the documented item fields say about each counted equip (its option lines `potentials` and the
number of scrolls that worked on it), so two Work Gloves that differ there are shown apart. The SDK's bag item has NO stat fields
(STR, critical damage ...): a bonus that is not in those fields cannot be told from the bag.

Korean names: the game is English. For scrolls a Korean label is MADE from the English name with a fixed word list, in the form
NiaDB uses for the ones it has translated ("Hat Accuracy Scroll: Greater" = "투구 명중 주문서 10%"). It is a display aid, marked as
automatic in the dashboard, and the owner's own name always wins.
"""
from __future__ import annotations

import re
import time

ALIVE_MS = 30_000
KEEP_MS = 30 * 24 * 3600_000          # a game not seen for this long is dropped from the list
MAX_NAMES = 4000
MAX_WATCH = 400
MAX_INV = 400                         # item ids taken from one report
SEED = {                              # the owner's first list (id -> the name the game shows), as pasted from the game's inventory view
    2040602: "Bottomwear DEF Scroll: Greater", 2043102: "One-Handed Axe Attack Scroll: Greater", 2048000: "Pet Equip Speed Scroll: Lesser",
    2041008: "Cape STR Scroll: Lesser", 2041002: "Cape Weapon Def. Scroll: Greater", 2048002: "Pet Equip Speed Scroll: Greater",
    2043101: "One-Handed Axe Attack Scroll: Intermediate", 2040001: "Hat Accuracy Scroll: Intermediate", 2044301: "Spear Attack Scroll: Intermediate",
    2044201: "Two-handed Blunt Weapon Attack Scroll: Intermediate", 2044001: "Two-handed Sword Attack Scroll: Intermediate",
    2044501: "Bow Attack Scroll: Intermediate", 2044402: "Polearm Attack Scroll: Greater",
    2044202: "Two-handed Blunt Weapon Attack Scroll: Greater", 2041004: "Cape Magic Def. Scroll: Lesser",
    2044101: "Two-handed Axe Attack Scroll: Intermediate", 2043001: "One-Handed Sword Attack Scroll: Intermediate",
    2044701: "Claw Attack Scroll: Intermediate", 2040000: "Hat Accuracy Scroll: Lesser",
    2043701: "Wand Magic Attack Scroll: Intermediate", 2044401: "Polearm Attack Scroll: Intermediate",
    2040002: "Hat Accuracy Scroll: Greater", 2040810: "Gloves Accuracy Scroll: Greater",
}                                     # ("Overall Armor DEF Scroll: Intermediate" was in the list without its id: it joins by itself when a game reports it)

JANE_WEAPONS = ("One-Handed Sword", "One-Handed Axe", "One-Handed Blunt Weapon", "Dagger", "Two-handed Sword", "Two-handed Axe",
                "Two-handed Blunt Weapon", "Spear", "Polearm", "Bow", "Crossbow", "Claw")
DEFAULT_NAMES = (                     # shown from the start, by the name the game and the price file use (ids are learnt from the reports)
    [f"{w} Attack Scroll: Intermediate" for w in JANE_WEAPONS]                                   # Lv 20 "Jane and the Mushroom": one of 14 at random
    + ["Wand Magic Attack Scroll: Intermediate", "Staff Magic Attack Scroll: Intermediate"]
    + [f"Earring {st} Scroll: Intermediate" for st in ("INT", "STR", "DEX", "LUK")]
    + ["Pan Lid", "Work Gloves"])
NAMES_V = 1                           # raised when DEFAULT_NAMES grows: the new names are added once (never one the owner took off)
MAX_WANT = 200
MAX_OPTS = 12                         # different option texts kept per item and game
HIST_DAYS = 60                        # 그룹 수익: one entry per day (Korean day), kept this long
DAY_OFFSET_MS = 9 * 3600_000          # the day turns at 00:00 KST
KO_FIXED = {"pan lid": "냄비 뚜껑", "work gloves": "노가다 목장갑"}       # display names for the non-scroll defaults (marked automatic, like the scroll labels)

# ---- Korean label for a scroll name ("<equipment> <stat> Scroll: <tier>")
TIER_KO = {"lesser": "100%", "intermediate": "60%", "greater": "10%", "chaos": "혼돈 10%"}
STAT_KO = [("magic attack", "마력"), ("magic def.", "마법방어력"), ("magic def", "마법방어력"), ("weapon def.", "물리방어력"), ("weapon def", "물리방어력"),
           ("attack", "공격력"), ("accuracy", "명중"), ("avoidability", "회피"), ("speed", "이동속도"), ("jump", "점프력"),
           ("def.", "방어력"), ("def", "방어력"), ("hp", "HP"), ("mp", "MP"), ("str", "힘"), ("dex", "민첩"), ("int", "지력"), ("luk", "행운")]
EQUIP_KO = {"hat": "투구", "cape": "망토", "gloves": "장갑", "shoes": "신발", "topwear": "상의", "bottomwear": "하의", "overall armor": "전신 갑옷",
            "overall": "전신 갑옷", "shield": "방패", "earring": "귀고리", "earrings": "귀고리", "face accessory": "얼굴 장식", "eye accessory": "눈 장식",
            "belt": "벨트", "ring": "반지", "pendant": "펜던트", "pet equip": "펫 장비",
            "one-handed sword": "한손검", "one-handed axe": "한손도끼", "one-handed blunt weapon": "한손둔기", "one-handed bw": "한손둔기",
            "two-handed sword": "두손검", "two-handed axe": "두손도끼", "two-handed blunt weapon": "두손둔기", "two-handed bw": "두손둔기",
            "spear": "창", "polearm": "폴암", "bow": "활", "crossbow": "석궁", "claw": "아대", "dagger": "단검", "wand": "완드", "staff": "스태프",
            "knuckle": "너클", "gun": "건"}


def scroll_ko(en: str):
    """'Hat Accuracy Scroll: Greater' -> '투구 명중 주문서 10%'; None when the name is not of that form or a word is not in the list."""
    m = re.fullmatch(r"\s*(.+?)\s+scroll\s*:\s*(\w+)\s*", (en or "").lower())
    if not m or m.group(2) not in TIER_KO:
        return None
    body = m.group(1)
    for stat, ko in STAT_KO:
        if body.endswith(" " + stat):
            equip = EQUIP_KO.get(body[: -len(stat) - 1].strip())
            return f"{equip} {ko} 주문서 {TIER_KO[m.group(2)]}" if equip else None
    return None


def _whole(v, lo: int, hi: int):
    if isinstance(v, bool):
        return None
    if isinstance(v, float) and v == int(v):
        v = int(v)
    if isinstance(v, str) and re.fullmatch(r"\d{1,14}", v.strip()):
        v = int(v.strip())
    return v if isinstance(v, int) and lo <= v <= hi else None


def _text(v, cap: int) -> str:
    return re.sub(r"[\x00-\x1f\x7f]", " ", v).strip()[:cap] if isinstance(v, str) else ""


class Holdings:
    def __init__(self, fl) -> None:
        self.fl = fl
        it = fl.f.get("items")
        if not isinstance(it, dict):
            it = fl.f["items"] = {"names": {str(i): {"en": n} for i, n in SEED.items()}, "watch": list(SEED), "auto": True, "last": {}}
        it.setdefault("names", {}); it.setdefault("watch", []); it.setdefault("auto", True); it.setdefault("last", {})
        it.setdefault("skip", [])         # ids the owner took off the list: auto never puts them back
        it.setdefault("hist", [])         # 그룹 수익: [{d, meso, items, g: {group id: value}}], the last value seen each day
        it.setdefault("wantNames", [])    # items wanted by name (see the top of the file)
        it.setdefault("skipNames", [])    # names the owner took off (lowercase): a later default list does not bring them back
        if (it.get("namesV") or 0) < NAMES_V:
            have = {n.lower() for n in it["wantNames"]}
            for n in DEFAULT_NAMES:
                if n.lower() not in have and n.lower() not in it["skipNames"] and len(it["wantNames"]) < MAX_WANT:
                    it["wantNames"].append(n)
            it["namesV"] = NAMES_V
        self.it = it
        self._asked = {}                  # game id -> when it was last asked to send its bag again (memory only)
        self._ask_all = 0                 # the watch list changed at this time: every game sends its bag once more
        self._px = (None, {})             # (price file version, english name lowercased -> price row)

    # -------- from the controllers
    def note(self, aid: str, body: dict, role: str, login: str, now: int) -> None:
        meso, inv = _whole(body.get("meso"), 0, 10 ** 13), body.get("inv")
        if meso is None and not isinstance(inv, list):
            return
        rec = self.it["last"].get(aid)
        if rec is None:
            if len(self.it["last"]) >= 2000:
                return
            rec = self.it["last"][aid] = {"role": role, "login": login, "char": "", "meso": None, "t": now, "items": {}, "invT": None}
        rec.update(role=role, login=_text(login, 120) or rec.get("login") or "", t=now)
        char = _text(body.get("charName"), 64)
        if char:
            rec["char"] = char
        if meso is not None:
            rec["meso"] = meso
        if isinstance(inv, list):
            names, watch, counts, opts = self.it["names"], self.it["watch"], {}, {}
            wanted = {n.lower() for n in self.it["wantNames"]}
            for row in inv[:MAX_INV]:
                if not isinstance(row, dict):
                    continue
                iid, n = _whole(row.get("id"), 1, 99_999_999), _whole(row.get("n"), 0, 10 ** 9)
                if iid is None or n is None:
                    continue
                counts[iid] = counts.get(iid, 0) + n
                opt = _text(row.get("o"), 200)           # an equip's option lines / scroll count (several rows of one id may differ here)
                if opt and n and (opt in opts.get(iid, {}) or len(opts.get(iid, {})) < MAX_OPTS):
                    opts.setdefault(iid, {})[opt] = opts.get(iid, {}).get(opt, 0) + n
                en = _text(row.get("nm"), 80)
                if en:
                    ent = names.get(str(iid))
                    if ent is None:
                        if len(names) < MAX_NAMES:
                            names[str(iid)] = {"en": en}
                    elif ent.get("en") != en:
                        ent["en"] = en                   # the game's name wins over an older one
                    if iid not in watch and iid not in self.it["skip"] and len(watch) < MAX_WATCH and (
                            en.lower() in wanted or (self.it["auto"] and "scroll" in en.lower())):
                        watch.append(iid)                # a name on the wanted list gets its id here; 주문서 joins the list by itself
            rec["items"] = {str(i): counts[i] for i in watch if counts.get(i)}
            rec["opts"] = {str(i): opts[i] for i in watch if counts.get(i) and opts.get(i)}
            rec["invT"] = now
            self._asked[aid] = now

    def wants_inv(self, aid: str, now: int) -> bool:
        """The controller is asked for its bag when the server has none of it (a restart, a new game) or the watch list changed."""
        rec = self.it["last"].get(aid)
        if rec is not None and rec.get("invT") and rec["invT"] > self._ask_all:
            return False
        if now - self._asked.get(aid, -10 ** 15) < 60_000:      # asked a moment ago: the answer is on its way
            return False
        self._asked[aid] = now
        return True

    def extra_ids(self) -> list:
        """Watched ids a controller would not send by itself (their name does not say "Scroll", or is not known yet)."""
        names = self.it["names"]
        return [i for i in self.it["watch"] if "scroll" not in ((names.get(str(i)) or {}).get("en") or "").lower()][:200]

    def _bound(self) -> set:
        """English names (lowercase) of the watched ids: a wanted name in here already has its id."""
        names = self.it["names"]
        return {((names.get(str(i)) or {}).get("en") or "").lower() for i in self.it["watch"]} - {""}

    def extra_names(self) -> list:
        """Wanted names a controller would not send by itself and that have no id yet (lowercase, as the controller compares them)."""
        bound = self._bound()
        return [n.lower() for n in self.it["wantNames"] if "scroll" not in n.lower() and n.lower() not in bound][:100]

    # -------- dashboard actions
    def action(self, body: dict) -> dict:
        it, act, now = self.it, body.get("action"), self.fl._now()
        if act == "watch":
            ids = body.get("ids") if isinstance(body.get("ids"), list) else []
            raw = body.get("names") if isinstance(body.get("names"), list) else []
            good = [i for i in (_whole(v, 1, 99_999_999) for v in ids[:60]) if i is not None]
            named = [n for n in (_text(v, 80) for v in raw[:30]) if n and not n.isdigit()]
            if len(good) != len(ids) or len(named) != len(raw) or not (good or named):
                return {"error": "bad ids"}
            added = 0
            for i in good:
                if i in it["skip"]:
                    it["skip"].remove(i)
                if i not in it["watch"] and len(it["watch"]) < MAX_WATCH:
                    it["watch"].append(i); added += 1
            have = {n.lower() for n in it["wantNames"]}
            by_name = {(e.get("en") or "").lower(): int(k) for k, e in it["names"].items()}
            for n in named:                                       # by name: counted as soon as a game reports an item called so
                low = n.lower()
                if low in it["skipNames"]:
                    it["skipNames"].remove(low)
                if low not in have and len(it["wantNames"]) < MAX_WANT:
                    it["wantNames"].append(n); have.add(low); added += 1
                i = by_name.get(low)                              # its id is already known from an earlier report
                if i is not None and i not in it["watch"] and len(it["watch"]) < MAX_WATCH:
                    if i in it["skip"]:
                        it["skip"].remove(i)
                    it["watch"].append(i)
            self._ask_all = now                                   # counts of the new ids come with the next bag report
            self.fl._audit(f"보유 현황: 아이템 {added}개 추가")
        elif act == "unwatch":
            i = _whole(body.get("id"), 1, 99_999_999)
            if i not in it["watch"]:
                return {"error": "not watched"}
            it["watch"].remove(i)
            if i not in it["skip"] and len(it["skip"]) < 2000:
                it["skip"].append(i)                              # taken off by the owner: auto leaves it off
            for rec in it["last"].values():
                rec["items"].pop(str(i), None)
                (rec.get("opts") or {}).pop(str(i), None)
            self._drop_name(((it["names"].get(str(i)) or {}).get("en") or ""))     # (or the name would come back as an empty row)
            self.fl._audit(f"보유 현황: 아이템 {i} 제외")
        elif act == "unname":
            name = _text(body.get("name"), 80)
            if not self._drop_name(name):
                return {"error": "not watched"}
            self.fl._audit(f"보유 현황: 아이템 '{name}' 제외")
        elif act == "ko":
            i = _whole(body.get("id"), 1, 99_999_999)
            if i is None:
                return {"error": "bad id"}
            ko = _text(body.get("ko"), 60)
            ent = it["names"].setdefault(str(i), {"en": ""})
            if ko:
                ent["ko"] = ko
            else:
                ent.pop("ko", None)
        elif act == "auto":
            it["auto"] = body.get("on") is True
        elif act == "forget":
            if it["last"].pop(str(body.get("aid")), None) is None:
                return {"error": "no such game"}
        else:
            return {"error": "unknown action"}
        self.fl._save()
        return {"ok": True}

    def _drop_name(self, name: str) -> bool:
        it, low = self.it, (name or "").lower()
        hit = [n for n in it["wantNames"] if n.lower() == low]
        for n in hit:
            it["wantNames"].remove(n)
        if hit and low not in it["skipNames"] and len(it["skipNames"]) < 2000:
            it["skipNames"].append(low)
        return bool(hit)

    # -------- 그룹 수익: what each group (its accounts' meso + watched items at the market price) is worth, and how that moves per day
    def _value(self, aid: str, price_of: dict):
        r = self.it["last"].get(aid)
        if not r:
            return None
        items = 0
        for key, n in r["items"].items():
            p = price_of.get(int(key))
            items += n * p["p"] if p else 0
        return (r["meso"] or 0), int(items)

    def _groups(self, groups: list, now: int, price_of: dict):
        hist = self.it["hist"]
        day = time.strftime("%Y-%m-%d", time.gmtime((now + DAY_OFFSET_MS) / 1000))
        rows, tot_m, tot_i = [], 0, 0
        for gid, name, aids in groups:
            vals = [v for v in (self._value(a, price_of) for a in aids) if v]
            m, i = sum(v[0] for v in vals), sum(v[1] for v in vals)
            tot_m += m; tot_i += i
            rows.append({"id": gid, "name": name, "n": len(aids), "seen": len(vals), "meso": m, "items": i, "total": m + i})
        if rows:
            ent = hist[-1] if hist and hist[-1]["d"] == day else None
            if ent is None:
                ent = {"d": day}
                hist.append(ent)
                del hist[:-HIST_DAYS]
                self.fl._save()
            ent.update(meso=tot_m, items=tot_i, g={str(r["id"]): r["total"] for r in rows})
        past = {h["d"]: h for h in hist}

        def ago(days):
            return past.get(time.strftime("%Y-%m-%d", time.gmtime((now + DAY_OFFSET_MS) / 1000 - days * 86400)))
        y, w = ago(1), ago(7)
        for r in rows:
            r["d1"] = r["total"] - y["g"][str(r["id"])] if y and str(r["id"]) in y.get("g", {}) else None
            r["d7"] = r["total"] - w["g"][str(r["id"])] if w and str(r["id"]) in w.get("g", {}) else None
        rows.sort(key=lambda r: -r["total"])
        return rows, [{"d": h["d"], "meso": h.get("meso", 0), "items": h.get("items", 0)} for h in hist[-30:]]

    # -------- for the dashboard
    def _prices(self) -> dict:
        mk = getattr(self.fl, "market", None)
        if mk is None:
            return {}
        if self._px[0] != mk.s["fetchedAt"]:
            self._px = (mk.s["fetchedAt"], {row["n"].lower(): row for row in mk.s["items"]})
        return self._px[1]

    def view(self, now: int, groups=None) -> dict:
        """groups: [(group id, name, [game ids of its accounts])] from the fleet, for 그룹 수익."""
        it, px = self.it, self._prices()
        for aid in [a for a, r in it["last"].items() if now - r["t"] > KEEP_MS]:
            del it["last"][aid]
        chars, meso = [], {"tower": 0, "workers": 0}
        per = {i: {"tower": 0, "workers": 0, "holders": 0, "opts": {}} for i in it["watch"]}
        price_of = {}
        for i in it["watch"]:
            en = (it["names"].get(str(i)) or {}).get("en") or ""
            price_of[i] = px.get(en.lower()) if en else None
        for aid, r in it["last"].items():
            side = "tower" if r["role"] == "tower" else "workers"
            meso[side] += r["meso"] or 0
            value = 0
            for key, n in r["items"].items():
                i = int(key)
                if i in per:
                    per[i][side] += n
                    per[i]["holders"] += 1
                    p = price_of.get(i)
                    value += n * p["p"] if p else 0
                    for opt, k in ((r.get("opts") or {}).get(key) or {}).items():
                        per[i]["opts"][opt] = per[i]["opts"].get(opt, 0) + k
            chars.append({"aid": aid, "role": r["role"], "login": r["login"], "char": r["char"], "meso": r["meso"], "age": now - r["t"],
                          "live": now - r["t"] < ALIVE_MS, "items": {k: v for k, v in r["items"].items() if int(k) in per},
                          "value": value, "inv": bool(r.get("invT"))})
        chars.sort(key=lambda c: (c["role"] != "tower", -(c["meso"] or 0), c["login"]))
        items, items_value = [], 0
        for i in it["watch"]:
            ent = it["names"].get(str(i)) or {}
            en, ko, p = ent.get("en") or "", ent.get("ko") or "", price_of[i]
            auto_ko = "" if ko else (scroll_ko(en) or KO_FIXED.get(en.lower()) or "")
            total = per[i]["tower"] + per[i]["workers"]
            value = total * p["p"] if p else None
            items_value += value or 0
            items.append({"id": i, "en": en, "ko": ko or auto_ko, "koAuto": bool(auto_ko), "total": total, "tower": per[i]["tower"], "workers": per[i]["workers"],
                          "holders": per[i]["holders"], "value": value,
                          "opts": [{"o": o, "n": k} for o, k in sorted(per[i]["opts"].items(), key=lambda kv: (-kv[1], kv[0]))[:8]],
                          "price": {k: p[k] for k in ("p", "p25", "p75", "ask", "sold") if k in p} if p else None})
        bound = self._bound()
        for n in it["wantNames"]:                                 # wanted by name, no game has reported one yet: shown with its price, count 0
            if n.lower() in bound:
                continue
            p = px.get(n.lower())
            ko = scroll_ko(n) or KO_FIXED.get(n.lower()) or ""
            items.append({"id": None, "en": n, "ko": ko, "koAuto": bool(ko), "total": 0, "tower": 0, "workers": 0,
                          "holders": 0, "value": 0 if p else None, "opts": [], "pending": True,
                          "price": {k: p[k] for k in ("p", "p25", "p75", "ask", "sold") if k in p} if p else None})
        items.sort(key=lambda r: (-(r["value"] or 0), -r["total"], r["en"]))
        out_groups, hist = self._groups(groups or [], now, price_of)
        mk = getattr(self.fl, "market", None)
        return {"groups": out_groups, "hist": hist, "meso": {"tower": meso["tower"], "workers": meso["workers"], "total": meso["tower"] + meso["workers"]},
                "itemsValue": items_value, "grand": meso["tower"] + meso["workers"] + items_value, "items": items, "chars": chars[:600],
                "live": sum(1 for c in chars if c["live"]), "n": len(chars), "auto": bool(it["auto"]), "names": len(it["names"]),
                "priceAt": mk.s["fetchedAt"] if mk is not None else None, "priceSource": "maplestory-classic.com" if mk is not None else None}

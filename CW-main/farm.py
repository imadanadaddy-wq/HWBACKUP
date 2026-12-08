"""Account-cycle brain for the Violet farm controller (lua/farm_controller.lua). Standard library only.

The Lua controller inside each game client only reports its state and executes the command it is
given back. All decisions (which account runs next, which class, when WAIT turns into ON, how long a
rest-run lasts) are made here, so a client restart or an account switch loses nothing.

Account marks   : NEW | ON | WAIT | BANNED | ERROR
Account activity: idle | leveling | resting
"""
from __future__ import annotations

import json
import re
import os
import random
import threading
import time
from typing import Callable

# Classic World: the jobs this farm runs (the owner's list; no magician). A new character is a Beginner - there is no class to pick at
# creation - so a job here only decides WHICH SETTINGS PROFILE plays the character (settings.profileMap: job -> Violet settings
# profile name; without an entry the profile is expected to carry the job's own name). The list Violet's Auto Char panel reports
# (core.autochar.get_classes: GMS class labels) is not used.
CLASSES = ["전사", "씨프", "어쌔신", "궁수"]

DEFAULT_SETTINGS = {
    "targetLevel": 15,
    # Terms (owner): State NEW / WAIT / READY (= "ON" inside) / COMPLETE. Run: New run (NEW -> first character to targetLevel = WAIT),
    # Ready waiting (WAIT: 1-4 h a day on the first character until READY), 21 run (READY: slot 2, slot 3, then the first character
    # again, each to runTarget AND the runQuests completed), COMPLETE (not played; the owner moves the goods and deletes characters by
    # hand, then sets the account READY again by hand - a new cycle of three runs on new characters).
    "runTarget": 22,              # 21 run: this level ...
    "runQuests": [],              # ... and these quest ids completed (core.quester.get_quest_state == 2); empty = the level alone
    "runsPerAccount": 3,          # 21 runs per cycle: slot 2, slot 3, then the first character (slot 1). After the last: COMPLETE
    "waitHours": 72,
    "restMinMinutes": 60,         # single-client mode only (PC_ID = 0): one rest-run of this length
    "restMaxMinutes": 180,
    # fleet mode, per account and per UTC day (the day turns at 00:00 UTC):
    "tailMinMinutes": 60,         # after reaching targetLevel the account plays this much longer (random between the two), then stops
    "tailMaxMinutes": 120,
    "newDayMaxHours": 16,         # a NEW account (New run) may take what its group's WAIT accounts leave of the day, up to this
    "fillIdle": True,             # 빈 시간 채우기: a seat nobody of its group may play right now runs a NEW account of a waiting group
                                  # (one game per proxy, always)
    "waitDayMinMinutes": 60,      # a WAIT account plays about this much per day (random between the two, fixed per account and day)
    "waitDayMaxMinutes": 240,
    "readyDayHours": 8,           # a READY account (21-run) plays at most this much per day; also the ceiling for a NEW account
    "classMode": "random",        # random | fixed
    "fixedClass": "",
    "excluded": [],
    "profileMap": {},             # job -> LEVELING settings profile name (default: same as the job's name)
    "createMap": {},              # job -> CREATION settings profile name (default: "생성-" + job): its Auto Char stat target makes the Beginner
    "finishAction": "terminate",  # terminate | logout | stay
    "maxFails": 3,
}

HARD_ERRORS = set()
SLOT_ERRORS = {"no_slot"}             # no empty character slot left: the account is done (COMPLETE), not an error
NAME_RE = re.compile(r"^[A-Za-z0-9]{4,12}$")   # a character name the game takes: 4-12 letters / digits
NAMES_MAX = 50_000                             # names kept in the list
NAMES_GONE_MAX = 100_000                       # made / taken names remembered (so an added list never brings them back)
WAIT_ERRORS = {"profile_missing", "login_refused"}   # the game waits for it (no fail counted, the game is not closed): a settings
                                                    # profile to be made in Violet / the game refused it at character select (counted per proxy)
MAX_EVENTS = 300
MAX_STATS = 6000              # 통계: one record per finished New run / 21 run
SAVE_DELAY_S = 2.0            # changes are written at most this long after they happen (and at shutdown)


def _new_account(account_id: str, name: str) -> dict:
    return {
        "id": account_id, "name": name, "enabled": True,
        "state": "NEW", "activity": "idle",
        "class": None, "charName": None, "level": None, "needCreate": True,
        "waitSince": None, "waitUntil": None,
        "restUntil": None, "restMinutes": None, "restDone": False,
        "proxyId": None, "fails": 0, "note": "", "lastSeen": None, "stage": None, "cycles": 0,
        "mainChar": None, "mainClass": None, "mainDone": False, "quests": {},
        "run": None, "runs": 0, "runDone": False,   # 15-level main stays untouched; run = the current 21-run
    }


class FarmStore:
    def __init__(self, path: str | None, minute_ms: int = 60_000, clock: Callable[[], int] | None = None) -> None:
        self._path = path
        self._min = minute_ms
        self._hour = minute_ms * 60
        self._clock = clock or (lambda: int(time.time() * 1000))
        self._lock = threading.RLock()
        self._rng = random.SystemRandom()
        self._timer: threading.Timer | None = None
        self._io_lock = threading.Lock()      # file writes happen outside the state lock
        self._seq = 0
        self._written = 0
        self.persist = {"loaded": False, "writeError": None, "writtenAt": None, "loadError": None}
        self.s = self._load()
        self.probe()

    def probe(self) -> None:
        # Try one real write at start-up so an unwritable volume shows in the log and in /api/health at once.
        if self._path:
            self._write_text(json.dumps(self.s, ensure_ascii=False))

    def _write_text(self, text: str) -> bool:
        try:
            os.makedirs(os.path.dirname(self._path) or ".", exist_ok=True)
            tmp = self._path + ".tmp"
            with open(tmp, "w", encoding="utf-8") as handle:
                handle.write(text)
            os.replace(tmp, self._path)      # atomic: a crash mid-write never corrupts the file
            self.persist["writeError"], self.persist["writtenAt"] = None, self._clock()
            return True
        except OSError as exc:
            msg = f"{type(exc).__name__}: {exc}"
            if msg != self.persist["writeError"]:
                print(f"farm state NOT saved: {msg}", flush=True)
            self.persist["writeError"] = msg
            return False

    # ------------------------------------------------------------------ persistence
    def _load(self) -> dict:
        data: dict = {}
        if self._path:
            try:
                with open(self._path, encoding="utf-8") as handle:
                    data = json.load(handle)
                self.persist["loaded"] = True
            except FileNotFoundError:
                data = {}
            except (OSError, ValueError) as exc:
                # An unreadable or damaged file must not be replaced by an empty one at the next save: keep it under another name.
                data = {}
                keep = f"{self._path}.bad-{int(time.time())}"
                try:
                    os.replace(self._path, keep)
                    print(f"farm state could not be read ({type(exc).__name__}); kept as {os.path.basename(keep)}, starting empty", flush=True)
                except OSError:
                    print(f"farm state could not be read ({type(exc).__name__}) and could not be set aside", flush=True)
                self.persist["loadError"] = type(exc).__name__
        if not isinstance(data, dict):
            data = {}
        old = data.get("settings") or {}
        if old and not old.get("termsV"):                # the owner's terms of 2026-12-07: 22 + quests, three runs (2, 3, 1), 1-4 h WAIT
            old.update(termsV=1)
            if old.get("runTarget") == 21:
                old["runTarget"] = 22
            if old.get("runsPerAccount") == 2:
                old["runsPerAccount"] = 3
            if old.get("waitDayMinMinutes") == 120:
                old["waitDayMinMinutes"] = 60
        data["settings"] = {**DEFAULT_SETTINGS, "termsV": 1, **old}
        data["classes"] = list(CLASSES)
        data.pop("classesInit", None)
        st = data["settings"]                     # (a state saved while the list still came from Violet's panel holds GMS labels)
        st["excluded"] = [c for c in st["excluded"] if c in CLASSES] if isinstance(st.get("excluded"), list) else []
        st["fixedClass"] = st["fixedClass"] if st.get("fixedClass") in CLASSES else ""
        st["profileMap"] = {k: str(v) for k, v in st["profileMap"].items() if k in CLASSES and v} if isinstance(st.get("profileMap"), dict) else {}
        st["createMap"] = {k: str(v) for k, v in st["createMap"].items() if k in CLASSES and v} if isinstance(st.get("createMap"), dict) else {}
        nm = data.get("names") if isinstance(data.get("names"), dict) else {}
        data["names"] = {"pool": [x for x in nm.get("pool") or [] if isinstance(x, str) and NAME_RE.match(x)],   # names for new characters,
                         "gone": [x for x in nm.get("gone") or [] if isinstance(x, str)][-NAMES_GONE_MAX:],     # in order; gone = made
                         "used": int(nm.get("used") or 0), "taken": int(nm.get("taken") or 0)}                   # or taken (lower case)
        data.setdefault("proxies", [])
        data.setdefault("profiles", [])
        data.setdefault("accounts", {})
        data.setdefault("events", [])
        data.setdefault("stats", [])
        data.setdefault("currentId", None)
        data.setdefault("finishedAt", None)
        if not isinstance(data["accounts"], dict):
            data["accounts"] = {}
        for aid, a in list(data["accounts"].items()):
            if not isinstance(a, dict):
                del data["accounts"][aid]
                continue
            # a file written by an older version lacks the newer keys: fill them in once, here, so no later code can trip over one
            for key, value in _new_account(str(aid), str(a.get("name") or aid)).items():
                a.setdefault(key, value)
            if a.get("runDone") and a["state"] == "ON":
                a.update(state="COMPLETE", runDone=False)     # "slots full, holding" is the COMPLETE state now
            if a["state"] == "ON" and a["activity"] == "leveling" and not a.get("run"):
                a["activity"] = "idle"       # old cycle (ON = level a new character to 15 again): READY now starts a pinned 21-run instead
        return data

    def _save_soon(self) -> None:
        if not self._path or self._timer is not None:
            return
        self._timer = threading.Timer(SAVE_DELAY_S, self._flush)
        self._timer.daemon = True
        self._timer.start()

    def _flush(self) -> None:
        # Only the (fast, C-level) serialisation holds the state lock; the disk write does not, so a slow
        # volume never blocks controller reports or dashboard requests.
        with self._lock:
            self._timer = None
            if not self._path:
                return
            self._seq += 1
            seq, text = self._seq, json.dumps(self.s, ensure_ascii=False)
        with self._io_lock:
            if seq < self._written:
                return                       # a newer snapshot is already on disk
            if self._write_text(text):
                self._written = seq

    def flush_now(self) -> None:
        with self._lock:
            if self._timer is not None:
                self._timer.cancel()
            self._flush()

    # ------------------------------------------------------------------ helpers (lock held)
    def _now(self) -> int:
        return self._clock()

    def _log(self, level: str, msg: str, account_id: str | None = None) -> None:
        acct = self.s["accounts"].get(account_id) if account_id else None
        self.s["events"].append({"t": self._now(), "level": level, "msg": msg, "account": acct["name"] if acct else None})
        if len(self.s["events"]) > MAX_EVENTS:
            del self.s["events"][: len(self.s["events"]) - MAX_EVENTS]

    def _accounts(self) -> list:
        def key(a: dict):
            text = a["id"]
            return (0, int(text), text) if text.isdigit() else (1, 0, text)
        return sorted(self.s["accounts"].values(), key=key)

    @staticmethod
    def _eligible(a: dict) -> bool:
        return a["enabled"] and a["state"] in ("NEW", "ON") and not a.get("runDone")

    @staticmethod
    def _rest_candidate(a: dict) -> bool:
        return a["enabled"] and a["state"] == "WAIT" and not a["restDone"] and bool(a["charName"])

    def _phase(self) -> str:
        accts = self._accounts()
        if any(a["activity"] == "leveling" or self._eligible(a) for a in accts):
            return "leveling"
        if any(a["activity"] == "resting" or self._rest_candidate(a) for a in accts):
            return "resting"
        return "finished" if accts else "empty"

    def _sweep_timers(self) -> bool:
        now, changed = self._now(), False
        for a in self.s["accounts"].values():
            # a rest-run still in progress keeps the account in WAIT; one whose end time has passed is over (the client that ran it
            # may have closed without ever reporting again), otherwise the account would stay WAIT for ever
            if a["state"] == "WAIT" and a["waitUntil"] and a["waitUntil"] <= now and (a["activity"] != "resting" or (a["restUntil"] or 0) <= now):
                a.update(state="ON", activity="idle", waitSince=None, waitUntil=None, restDone=False, restUntil=None)
                if a["charName"] and not a.get("mainChar"):
                    a.update(mainChar=a["charName"], mainClass=a["class"], mainDone=False)   # played again in the last 21 run
                self._log("info", "WAIT -> READY", a["id"])
                changed = True
        return changed

    def _pick_next(self, current_id: str) -> dict | None:
        accts = self._accounts()
        cur = self.s["accounts"].get(current_id)
        if cur and self._eligible(cur):
            return cur
        for a in accts:
            if self._eligible(a):
                return a
        if cur and self._rest_candidate(cur):
            return cur
        for a in accts:
            if self._rest_candidate(a):
                return a
        return None

    def _profiles_known(self) -> set:
        return {str(x).strip().lower() for x in self.s.get("profiles") or []}

    def _ready_level(self, cls: str) -> int:
        """2 = its creation and leveling settings profiles both exist in Violet, 1 = only the creation one, 0 = no creation profile.
        Without a profile list yet (no tower report) every job counts as 2."""
        names = self._profiles_known()
        if not names:
            return 2
        if (self._create_profile_for(cls) or "").lower() not in names:
            return 0
        return 2 if (self._profile_for(cls) or "").lower() in names else 1

    def _choose_class(self) -> str | None:
        st = self.s["settings"]
        if st["classMode"] == "fixed" and st["fixedClass"]:
            return st["fixedClass"]
        pool = [c for c in self.s["classes"] if c not in st["excluded"]]
        best = max((self._ready_level(c) for c in pool), default=0)
        pick = [c for c in pool if self._ready_level(c) == best] or pool     # only jobs whose profiles exist in Violet (when some do)
        return self._rng.choice(pick) if pick else None

    def _fix_class(self, a: dict) -> None:
        """A character not made yet whose job has no creation profile in Violet gets a job that has one (random mode only): the
        worker would wait for a profile that does not exist. A made character keeps its job."""
        cls = (a.get("run") or {}).get("class") or a.get("class")
        if not cls or not a.get("needCreate") or a.get("charName") or self._ready_level(cls) > 0:
            return
        st = self.s["settings"]
        if st["classMode"] == "fixed" and st["fixedClass"]:
            new = st["fixedClass"] if st["fixedClass"] != cls else None
        else:
            new = self._choose_class()
        if not new or new == cls or self._ready_level(new) == 0:
            return
        a["class"] = new
        if a.get("run"):
            a["run"]["class"] = new
        self._log("info", f"job {cls} -> {new}: Violet has no '{self._create_profile_for(cls)}' profile (no character made yet)", a["id"])

    def _profile_for(self, cls: str | None) -> str | None:
        if not cls:
            return None
        return self.s["settings"]["profileMap"].get(cls) or cls

    def _create_profile_for(self, cls: str | None) -> str | None:
        if not cls:
            return None
        return self.s["settings"].get("createMap", {}).get(cls) or f"생성-{cls}"

    # -------- 캐릭터 이름 목록: new characters take their names from the owner's list, in order. A name is held for one account while it
    # creates (nameRes); made (char_created) or refused by the game as taken (name_taken) it is gone for good; one the account did
    # not need goes back to the front. Without names the worker makes up its own.
    def names_set(self, body: dict) -> dict:
        with self._lock:
            mode = body.get("mode") if body.get("mode") in ("add", "replace") else "add"
            nm = self.s["names"]
            gone = set(nm["gone"])
            held = {(a.get("nameRes") or "").lower() for a in self.s["accounts"].values() if a.get("nameRes")}
            pool = [] if mode == "replace" else list(nm["pool"])
            have = {x.lower() for x in pool}
            bad = dup = 0
            for line in str(body.get("text") or "").splitlines()[:NAMES_MAX]:
                name = line.split(",")[0].strip().strip('"')
                if not name or name.lower() == "name":
                    continue
                if not NAME_RE.match(name):
                    bad += 1
                    continue
                low = name.lower()
                if low in have or low in gone or low in held:
                    dup += 1
                    continue
                have.add(low)
                pool.append(name)
            added = len(pool) - (0 if mode == "replace" else len(nm["pool"]))
            nm["pool"] = pool[:NAMES_MAX]
            self._log("info", f"캐릭터 이름 목록 {'바꿈' if mode == 'replace' else '추가'}: {added}개 (형식이 안 맞아 뺀 것 {bad}, 겹치거나 이미 쓴 것 {dup}) · 남은 이름 {len(nm['pool'])}개")
            self._save_soon()
            return {"ok": True, "added": added, "bad": bad, "dup": dup, "left": len(nm["pool"])}

    def _name_for(self, a: dict):
        if a.get("nameRes"):
            return a["nameRes"]
        pool = self.s["names"]["pool"]
        if not pool:
            return None
        a["nameRes"] = pool.pop(0)
        return a["nameRes"]

    def _name_release(self, a: dict) -> None:
        name = a.pop("nameRes", None)
        if name and name.lower() not in set(self.s["names"]["gone"]):
            self.s["names"]["pool"].insert(0, name)

    def _name_gone(self, name: str, kind: str) -> None:
        low = (name or "").strip().lower()
        if not low:
            return
        nm = self.s["names"]
        nm["pool"] = [x for x in nm["pool"] if x.lower() != low]
        for b in self.s["accounts"].values():
            if (b.get("nameRes") or "").lower() == low:
                b.pop("nameRes", None)
        if low not in set(nm["gone"]):
            nm["gone"] = (nm["gone"] + [low])[-NAMES_GONE_MAX:]
            nm[kind] = nm.get(kind, 0) + 1

    def names_view(self) -> dict:
        nm = self.s["names"]
        return {"left": len(nm["pool"]), "held": sum(1 for a in self.s["accounts"].values() if a.get("nameRes")),
                "used": nm["used"], "taken": nm["taken"], "next": nm["pool"][:5]}

    def _level_cmd(self, a: dict) -> dict:
        self._fix_class(a)
        run = a.get("run")
        cls = run["class"] if run else a["class"]          # during a run the class comes from the run only: nothing else can change it
        if a["needCreate"]:
            new_name = self._name_for(a)
        else:
            if a.get("nameRes"):
                self._name_release(a)
            new_name = None
        return {"action": "level", "needCreate": bool(a["needCreate"]), "class": cls, "newName": new_name,
                "profile": self._profile_for(cls), "createProfile": self._create_profile_for(cls), "charName": a["charName"],
                "target": run["target"] if run else self.s["settings"]["targetLevel"],
                "quests": list(run.get("quests") or []) if run else []}

    def _quests_done(self, a: dict) -> bool:
        need = (a.get("run") or {}).get("quests") or []
        got = a.get("quests") or {}
        return all(got.get(str(q)) == 2 for q in need)

    def _rest_cmd(self, a: dict) -> dict:
        return {"action": "rest", "runUntil": a["restUntil"], "class": a["class"],
                "profile": self._profile_for(a["class"]), "charName": a["charName"]}

    def _set_error(self, a: dict, msg: str, hard: bool) -> None:
        a["fails"] += 1
        a["note"] = msg
        a["activity"] = "idle"
        if hard or a["fails"] >= self.s["settings"]["maxFails"]:
            a["state"] = "ERROR"
            self._log("error", f"{msg} -> ERROR (excluded until RESET)", a["id"])
        else:
            self._log("warn", f"{msg} (fail {a['fails']}/{self.s['settings']['maxFails']})", a["id"])

    # -------- 통계: what a run took (play time counted from the controller's reports, meso of the character from start to end)
    def _stat_begin(self, a: dict, kind: str) -> None:
        a.update(statKind=kind, statT0=self._now(), statPlay=0, statMeso0=None)

    def _stat_end(self, a: dict, kind: str, extra: dict) -> None:
        if a.get("statKind") != kind:
            return
        m0, m1 = a.get("statMeso0"), a.get("meso")
        rec = {"kind": kind, "cls": a.get("class"), "acct": a["id"], "t0": a.get("statT0"), "t1": self._now(), "play": int(a.get("statPlay") or 0),
               "meso0": m0, "meso1": m1, "level": a.get("level"), **extra}
        self.s["stats"].append(rec)
        del self.s["stats"][:-MAX_STATS]
        a.update(statKind=None, statT0=None, statPlay=0, statMeso0=None)

    def note_meso(self, a: dict, meso: int) -> None:
        """The character's meso from a report (fleet). The first value after a run started is its starting meso."""
        a["meso"] = meso
        if a.get("statKind") and a.get("statMeso0") is None:
            a["statMeso0"] = meso

    def _start_task(self, a: dict) -> dict | None:
        if self._eligible(a):
            if a["state"] == "ON":                    # READY: a 21-run on a NEW character; the server picks the job once and it stays
                if not a.get("run"):
                    st = self.s["settings"]
                    if a["charName"] and not a.get("mainChar") and not a.get("runs"):
                        a.update(mainChar=a["charName"], mainClass=a["class"], mainDone=False)
                    n = a.get("runs", 0) + 1
                    base = {"n": n, "target": st["runTarget"], "quests": [int(q) for q in st.get("runQuests") or []], "startedAt": self._now()}
                    if n >= st["runsPerAccount"] and a.get("mainChar") and not a.get("mainDone"):
                        cls = a.get("mainClass") or a["class"]          # the last run: the first character, its own job, no new character
                        a["run"] = dict(base, main=True, **{"class": cls})
                        a.update({"class": cls, "charName": a["mainChar"], "needCreate": False, "level": None, "quests": {}})
                        self._stat_begin(a, "r21")
                        self._log("info", f"21 run #{n}: the first character {a['mainChar']} ({cls})", a["id"])
                    else:
                        cls = self._choose_class()
                        if not cls:
                            self._set_error(a, "no class available (check the excluded list / class report)", True)
                            return None
                        a["run"] = dict(base, **{"class": cls})
                        a.update({"class": cls, "charName": None, "needCreate": True, "level": None, "quests": {}})
                        self._stat_begin(a, "r21")
                        self._log("info", f"21 run #{n}: new character, job {cls} (fixed until the run ends)", a["id"])
            elif a["needCreate"] or not a["class"]:
                cls = self._choose_class()
                if not cls:
                    self._set_error(a, "no class available (check the excluded list / class report)", True)
                    return None
                a.update({"class": cls, "charName": None, "needCreate": True, "level": None})
            if a["state"] == "NEW" and a.get("statKind") != "new":
                self._stat_begin(a, "new")
            a["activity"] = "leveling"
            self._log("info", f"start leveling (class {a['class']})", a["id"])
            return self._level_cmd(a)
        if self._rest_candidate(a):
            st = self.s["settings"]
            a["restMinutes"] = self._rng.randint(st["restMinMinutes"], max(st["restMinMinutes"], st["restMaxMinutes"]))
            a["restUntil"] = self._now() + a["restMinutes"] * self._min
            a["activity"] = "resting"
            self._log("info", f"start rest-run {a['restMinutes']} min", a["id"])
            return self._rest_cmd(a)
        return None

    def _finish_leveling(self, a: dict) -> None:
        now = self._now()
        a.update(state="WAIT", activity="idle", waitSince=now,
                 waitUntil=now + self.s["settings"]["waitHours"] * self._hour,
                 restDone=False, needCreate=True, fails=0, note="")
        a["cycles"] += 1
        self._stat_end(a, "new", {})
        self._log("info", f"level {a['level']} reached -> WAIT for {self.s['settings']['waitHours']}h", a["id"])

    def _finish_run(self, a: dict) -> None:
        """Level and quests reached. The next run starts by itself (slot 2 -> slot 3 -> the first character); after the last one the
        account is COMPLETE: not played until the owner sets it READY again by hand."""
        run = a["run"]
        run["doneAt"] = self._now()
        n, most = a.get("runs", 0) + 1, self.s["settings"]["runsPerAccount"]
        a["cycles"] += 1
        if run.get("main"):
            a["mainDone"] = True
        self._stat_end(a, "r21", {"n": run["n"], "main": bool(run.get("main"))})
        if n < most:
            a.update(activity="idle", runDone=False, runs=n, lastRun=run, run=None, fails=0, note="", needCreate=True, charName=None, level=None)
            self._log("info", f"21 run #{run['n']} ({run['class']}) done (Lv {a['level']}) -> next run ({n}/{most})", a["id"])
            return
        a.update(state="COMPLETE", activity="idle", runDone=False, runs=n, lastRun=run, run=None, fails=0, note="")
        self._log("info", f"21 run #{run['n']} ({run['class']}) done (Lv {a['level']}) -> COMPLETE ({n}/{most})", a["id"])

    @staticmethod
    def _fresh(a: dict) -> None:
        """Back to NEW: nothing of an earlier cycle may stay behind (a pinned run would otherwise send a NEW account to 21)."""
        a.update(state="NEW", activity="idle", fails=0, note="", needCreate=True, waitSince=None, waitUntil=None,
                 restDone=False, restUntil=None, run=None, runDone=False, mainChar=None, mainClass=None, mainDone=False, runs=0, quests={})

    def _finish_rest(self, a: dict) -> None:
        a.update(activity="idle", restDone=True, restUntil=None)
        self._log("info", "rest-run finished", a["id"])

    def _decide(self, account_id: str) -> dict:
        self._sweep_timers()
        a = self.s["accounts"].get(account_id)
        if not a:
            return {"action": "wait", "sec": 5, "reason": "unknown_account"}
        if a["activity"] == "leveling" and self._eligible(a):
            return self._level_cmd(a)
        if a["activity"] == "resting" and a["state"] == "WAIT" and a["enabled"]:
            if self._now() >= (a["restUntil"] or 0):
                self._finish_rest(a)
            else:
                return self._rest_cmd(a)
        a["activity"] = "idle"
        for _ in range(5):
            nxt = self._pick_next(account_id)
            if nxt is None:
                if not self.s["finishedAt"]:
                    self.s["finishedAt"] = self._now()
                    self._log("info", "all accounts processed -> finished")
                return {"action": "finish", "mode": self.s["settings"]["finishAction"]}
            self.s["finishedAt"] = None
            if nxt["id"] == a["id"]:
                cmd = self._start_task(a)
                if cmd:
                    return cmd
                continue  # _start_task marked it ERROR; pick again
            return {"action": "switch", "to": {"id": nxt["id"], "name": nxt["name"]}, "proxyId": nxt["proxyId"]}
        return {"action": "wait", "sec": 10, "reason": "no_decision"}

    # ------------------------------------------------------------------ API used by the controller
    def decide(self, account_id) -> dict:
        with self._lock:
            cmd = self._decide(str(account_id))
            self._save_soon()
            return cmd

    def hello(self, body: dict, decide: Callable[[str], dict] | None = None) -> dict:
        with self._lock:
            for x in body.get("accounts") or []:
                if not isinstance(x, dict) or x.get("id") is None:
                    continue
                aid = str(x["id"])
                if aid not in self.s["accounts"]:
                    self.s["accounts"][aid] = _new_account(aid, str(x.get("name") or aid))
                    self._log("info", "account registered", aid)
                elif x.get("name"):
                    self.s["accounts"][aid]["name"] = str(x["name"])
            if isinstance(body.get("proxies"), list):
                self.s["proxies"] = [{"id": p.get("id"), "name": str(p.get("name") or p.get("id"))}
                                     for p in body["proxies"] if isinstance(p, dict)]
            if isinstance(body.get("profiles"), list):
                self.s["profiles"] = [str(p) for p in body["profiles"]]
            current = body.get("current")
            aid = str(current) if current is not None else None
            if not aid or aid not in self.s["accounts"]:
                return {"cmd": {"action": "wait", "sec": 5, "reason": "account_not_identified"}}
            a = self.s["accounts"][aid]
            self.s["currentId"] = aid
            a["lastSeen"] = self._now()
            a["stage"] = body.get("stage")
            if isinstance(body.get("level"), (int, float)):
                a["level"] = body["level"]
            cmd = (decide or self._decide)(aid)
            self._save_soon()
            return {"cmd": cmd}

    def report(self, body: dict, decide: Callable[[str], dict] | None = None) -> dict:
        with self._lock:
            aid = str(body["account"]) if body.get("account") is not None else None
            a = self.s["accounts"].get(aid) if aid else None
            if not a:
                return {"cmd": {"action": "wait", "sec": 5, "reason": "unknown_account"}}
            a["lastSeen"] = self._now()
            if body.get("stage"):
                a["stage"] = body["stage"]
            self.s["currentId"] = aid
            event = body.get("event")
            level = body.get("level")
            if event == "heartbeat":
                char = body.get("charName")
                char_ok = not a["charName"] or not char or a["charName"] == char
                if isinstance(level, (int, float)) and char_ok and not (a["needCreate"] and not char):
                    a["level"] = level
                run = a.get("run")
                goal = run["target"] if run else self.s["settings"]["targetLevel"]
                q = body.get("quests")
                if run and isinstance(q, dict) and char_ok:
                    a["quests"] = {str(k)[:12]: v for k, v in list(q.items())[:20] if isinstance(v, int)}
                if (a["activity"] == "leveling" and self._eligible(a) and not a["needCreate"] and char_ok
                        and isinstance(level, (int, float)) and level >= goal and (not run or self._quests_done(a))):
                    self._finish_run(a) if run else self._finish_leveling(a)
                if a["fails"] and a["activity"] != "idle" and body.get("stage") == "FIELD":
                    a["fails"] = 0
            elif event == "char_created":
                a.update(charName=str(body.get("charName") or "")[:64], needCreate=False, level=1)
                self._name_gone(a["charName"], "used")
                a.pop("nameRes", None)
                if body.get("class") and not a.get("run"):     # a run's class is fixed by the server
                    a["class"] = str(body["class"])[:64]
                self._log("info", f"character created: {a['charName']} ({a['class']})", aid)
            elif event == "name_taken":                # the game refused the name (0x0013: taken / not allowed): never offered again
                name = str(body.get("name") or "")[:20]
                self._name_gone(name, "taken")
                self._log("info", f"이름 {name} 은(는) 쓸 수 없어요 (게임 답 {str(body.get('code') or '?')[:8]}) · 남은 이름 {len(self.s['names']['pool'])}개", aid)
            elif event == "char_missing":              # the character the server knows is not on the account (deleted by hand)
                name = str(body.get("charName") or "")[:64]
                if name and (a.get("charName") or "").lower() == name.lower():
                    if (a.get("mainChar") or "").lower() == name.lower():
                        a["mainChar"] = None
                    if a.get("run") and a["run"].get("main"):
                        a["run"]["main"] = False
                    a.update(charName=None, needCreate=True, level=None)
                    self._log("warn", f"캐릭터 {name}이(가) 계정에 없어요 (삭제됨) -> 새로 만들어요", aid)
            elif event == "unload":                    # the controller script stopped (see on_unload): say why, the game goes on without it
                why = {"disabled": "스크립트가 꺼졌어요", "panic": "패닉 모드", "deleted": "스크립트가 삭제됐어요"}.get(str(body.get("reason")), str(body.get("reason"))[:20])
                prof = str(body.get("profile") or "")[:60]
                self._log("warn", f"루아 중단: {why}" + (f" · 지금 설정 프로필 '{prof}' (이 프로필에 스크립트가 켜져 있는지 확인)" if prof and body.get("reason") == "disabled" else ""), aid)
            elif event == "profile_set":
                a["note"] = f"profile: {str(body.get('profile'))[:100]}"
                self._log("info", f"settings profile applied: {str(body.get('profile'))[:100]}", aid)
            elif event == "error":
                if body.get("code") == "bad_class":       # only a controller older than v0.6.0 passes the job to Violet's Auto Char as a class
                    a["note"] = "old controller script (needs v0.6.0)"
                    self._log("warn", "controller script is older than v0.6.0: it cannot create a Classic character. Replace farm_worker.lua", aid)
                elif body.get("code") in SLOT_ERRORS:
                    if a["state"] != "COMPLETE":
                        a.update(state="COMPLETE", activity="idle", runDone=False, run=None, fails=0, note="빈 캐릭터 슬롯이 없어요")
                        self._log("info", "빈 캐릭터 슬롯이 없어요 -> COMPLETE", aid)
                elif body.get("code") in WAIT_ERRORS:
                    msg = str(body.get("msg") or body.get("code"))[:300]
                    if a.get("note") != msg:
                        self._log("warn", msg + " · Violet에 그 이름의 설정 프로필을 만들면 이어서 해요 (Farm Worker 켜기)", aid)
                    a["note"] = msg
                else:
                    self._set_error(a, str(body.get("msg") or body.get("code") or "error")[:300], body.get("code") in HARD_ERRORS)
            elif event == "switch_failed":
                target = self.s["accounts"].get(str(body.get("to")))
                if target:
                    self._set_error(target, f"switch failed: {str(body.get('reason') or '?')[:200]}", False)
                else:
                    self._log("warn", f"switch failed: {str(body.get('reason') or '?')[:200]}", aid)
            cmd = (decide or self._decide)(aid)
            self._save_soon()
            return {"cmd": cmd}

    # ------------------------------------------------------------------ API used by the dashboard
    def public_state(self) -> dict:
        with self._lock:
            if self._sweep_timers():
                self._save_soon()
            names = self.s.pop("names")
            try:
                state = json.loads(json.dumps(self.s))  # deep copy (the name list itself stays here: only its counts go out)
            finally:
                self.s["names"] = names
            state["names"] = self.names_view()
            state["now"] = self._now()
            state["phase"] = self._phase()
            return state

    def account_action(self, body: dict) -> dict:
        with self._lock:
            a = self.s["accounts"].get(str(body.get("id")))
            if not a:
                return {"error": "unknown account"}
            action, now = body.get("action"), self._now()
            if action == "mark_wait":
                a.update(state="WAIT", waitSince=now, waitUntil=now + self.s["settings"]["waitHours"] * self._hour,
                         activity="idle", restDone=False)
            elif action == "mark_on":
                if a["charName"] and not a.get("mainChar"):
                    a["mainChar"] = a["charName"]
                a.update(state="ON", waitSince=None, waitUntil=None, activity="idle", needCreate=True)
            elif action in ("ready_again", "next_run"):
                if a["state"] != "COMPLETE":                 # COMPLETE -> READY by hand, after the goods were moved and characters deleted
                    return {"error": "only a COMPLETE account goes back to READY"}
                a.update(state="ON", runDone=False, run=None, runs=0, activity="idle", note="", needCreate=True, charName=None, level=None,
                         mainChar=None, mainClass=None, mainDone=False, quests={})
            elif action == "test_target":              # 시험: the character reached its goal now (15 -> WAIT, a 21 run -> next run / COMPLETE)
                if a["state"] not in ("NEW", "ON") or not a.get("charName") or a.get("needCreate"):
                    return {"error": "no character playing towards a goal (NEW / READY with a character)"}
                if a.get("run"):
                    a["quests"] = {str(q): 2 for q in a["run"].get("quests") or []}
                    self._finish_run(a)
                else:
                    self._finish_leveling(a)
                    a["tailOf"] = a["waitSince"]             # no 1-2 h of extra play after it
            elif action == "test_ready":               # 시험: WAIT is over now
                if a["state"] != "WAIT":
                    return {"error": "only a WAIT account"}
                a.update(waitUntil=now, tailUntil=None, dayDone=None, activity="idle", restUntil=None)
                self._sweep_timers()
            elif action in ("test_new", "test_new_keep"):   # 시험: back to NEW, the first leveling of a new account (15 -> WAIT -> 21 runs)
                keep = (a.get("mainChar") or a.get("charName")) if action == "test_new_keep" else None
                if action == "test_new_keep" and not keep:
                    return {"error": "no first character known"}
                cls = (a.get("mainClass") or a.get("class")) if keep else a.get("class")
                self._fresh(a)                             # the characters in the game are deleted by hand first (all, or all but the first)
                a.update(lastRun=None, level=None, charName=keep, needCreate=not keep, tailUntil=None, dayDone=None, restUntil=None)
                if keep:
                    a["class"] = cls
            elif action == "test_complete":            # 시험: every 21 run done
                a.update(state="COMPLETE", activity="idle", runDone=False, run=None, fails=0, note="시험: COMPLETE")
            elif action == "mark_banned":
                a.update(state="BANNED", activity="idle")
            elif action == "reset":
                self._fresh(a)
            elif action == "enable":
                a["enabled"] = True
            elif action == "disable":
                a.update(enabled=False, activity="idle")
            elif action == "set_proxy":
                raw = body.get("proxyId")
                try:
                    a["proxyId"] = None if raw in (None, "") else int(raw)
                except (TypeError, ValueError):
                    return {"error": "bad proxyId"}
            elif action == "delete":
                del self.s["accounts"][a["id"]]
            else:
                return {"error": "unknown action"}
            self._log("info", f"dashboard: {action}", a["id"])
            self._save_soon()
            return {"ok": True}

    def update_settings(self, body: dict) -> dict:
        with self._lock:
            st = self.s["settings"]

            def num(value, lo, hi, default):
                try:
                    return min(hi, max(lo, round(float(value))))
                except (TypeError, ValueError):
                    return default

            if isinstance(body.get("runQuests"), list):
                st["runQuests"] = [int(q) for q in body["runQuests"][:10] if isinstance(q, (int, str)) and str(q).strip().isdigit() and 0 < int(q) < 10 ** 9]
            for key, lo, hi in (("targetLevel", 2, 300), ("runTarget", 2, 300), ("runsPerAccount", 1, 10), ("newDayMaxHours", 8, 24), ("waitHours", 0, 1000), ("restMinMinutes", 1, 1440),
                                ("restMaxMinutes", 1, 1440), ("maxFails", 1, 20), ("tailMinMinutes", 0, 1440), ("tailMaxMinutes", 0, 1440),
                                ("waitDayMinMinutes", 0, 1440), ("waitDayMaxMinutes", 0, 1440), ("readyDayHours", 1, 24)):
                if key in body:
                    st[key] = num(body[key], lo, hi, st[key])
            if body.get("classMode") in ("random", "fixed"):
                st["classMode"] = body["classMode"]
            if "fixedClass" in body:
                st["fixedClass"] = body["fixedClass"] if body["fixedClass"] in CLASSES else ""
            if isinstance(body.get("excluded"), list):
                st["excluded"] = [c for c in CLASSES if c in body["excluded"]]
            for mk in ("profileMap", "createMap"):
                if isinstance(body.get(mk), dict):
                    st[mk] = {k: str(v).strip()[:100] for k, v in body[mk].items() if k in CLASSES and isinstance(v, str) and v.strip()}
            if isinstance(body.get("fillIdle"), bool):
                st["fillIdle"] = body["fillIdle"]
            if body.get("finishAction") in ("terminate", "logout", "stay"):
                st["finishAction"] = body["finishAction"]
            for lo_key, hi_key in (("restMinMinutes", "restMaxMinutes"), ("tailMinMinutes", "tailMaxMinutes"), ("waitDayMinMinutes", "waitDayMaxMinutes")):
                if st[hi_key] < st[lo_key]:
                    st[hi_key] = st[lo_key]
            self._log("info", "settings updated")
            self._save_soon()
            return {"ok": True}

"""Fleet layer for the Violet farm dashboard: PCs x sessions x 3-account shifts. Standard library only.

Model
  PC        one computer running Violet (lua/farm_controller.lua with PC_ID = n). Has `sessions` slots.
  slot      "pc-n" (1-1 .. 1-10). Runs at most ONE game client at a time and owns a team of 3 accounts.
  shift     the slot's 24 h are tiled by its 3 accounts, one block each. Block lengths change every day
            (about 8 h on average, 5.5 h .. 10.5 h), but every account's weekly total is exactly 56 h and
            its start time stays near the same hour of the day. Gaps of 0..15 min at both ends of a block keep the
            closing client and the next one apart (load spreading: Violet takes 5 requests at once, then 1 per second).
            How long an account may actually play per UTC day is a separate rule (see "daily hours" below).
  roster    imported accounts. only the login id and the proxy host:port are kept here; passwords live only in secrets_store.py (encrypted,
            write-only) and are never part of this state, exports, undo snapshots or logs.

The per-account life cycle (NEW -> leveling -> WAIT -> ON ...) stays in farm.FarmStore; this layer decides
WHEN an account runs and tells a client on the right PC to launch it (core.game_profiles.launch).
"""
from __future__ import annotations

import gzip
import hashlib
import hmac
import json
import random
import re
import secrets
import time
from functools import lru_cache

from profmgr import ProfileManager
from holdings import Holdings

HOUR = 3_600_000
DAY = 24 * HOUR
WEEK = 7 * DAY
PER_SLOT = 3
SIGMA_MS = HOUR                  # typical day-to-day change of a block length
PEAK_MS = int(2.5 * HOUR)        # no block deviates more than this from 8 h
GAP_MAX_MS = 15 * 60_000
WEB_ALIVE_MS = 180_000           # the browser agent reports about once a minute
ALIVE_MS = 30_000                # a client counts as alive if it reported within this time
LAUNCH_RETRY_MS = 120_000
SPREAD_MIN_MS = 3_000            # load spreading (Violet rate limits: 5 requests at once, then 1 per second): every seat's
SPREAD_MAX_MS = 60_000           # launch / close is moved by a fixed per-account, per-day delay between these two
PROV_GAP_MIN_MS = 15_000         # same for profile / proxy requests handed to a tower: never two in the same moment
PROV_GAP_MAX_MS = 75_000
PXSET_GAP_MIN_MS = 3_000         # 프록시 적용: putting a proxy Violet already has on a profile (an update, no create): one per 3-8 s
PXSET_GAP_MAX_MS = 8_000
PLAY_GAP_MS = 90_000             # two reports of a client further apart than this are not counted as play time in between
CTL_GRACE_MS = 300_000           # a profile the site shows as active should have a reporting controller after this long
WEB_TRY_ALERT = 3                # this many Launch presses without the site showing the profile active -> alert, slower retries
WEB_RETRY_SLOW_MS = 600_000
ISSUED_KEEP_MS = 3_600_000
LAUNCH_VIA_WEB = True            # first launches are pressed by the Firefox agent (the tower's core.game_profiles.launch answers ok but starts nothing)
WEB_PX_MAX = 3                   # proxy changes handed to the browser agent per look: a few only, its main job is launching the sessions
WEB_PX_TRIES = 3                 # a card the agent failed on this many times is left to the tower / to the owner
WEB_LAUNCH_MAX = 12              # Launch clicks handed to the browser agent per report (all PCs together)
WEB_LAUNCH_PER_PC = 10           # ... and per PC (Violet's launcher queues clicks and starts them one after another). The clicks are
                                 # dealt round the PCs (PC a, PC b, PC c, PC a, ...), so no PC waits for another one to be emptied
HALT_BANS = 5                    # this many NEW bans within HALT_WINDOW_MS stops everything
HALT_WINDOW_MS = 3_600_000
PROV_PER_HOUR = 25               # Violet: >30 profile creates (or >30 proxy creates) per account per hour -> rate_limited
PROV_MAX_TRY = 5                 # a profile that was asked for this often without success is left alone until provisioning is started again
PROV_MAX_PROFILES = 5000         # no fixed cap here: Violet answers "limit" itself (accounts hold more than 500, and list() shows only 512)
MAX_OPS = 5                      # Violet allows 5 requests at once, then 1 per second
MAX_PROFILES = 2000
MAX_ROSTER = 5000
MAX_GROUPS = 2000
MAX_AUDIT = 200
BUNDLE_SIZES = (10, 3, 1)      # a bundle of k = k sessions; every session is its own group of 3 accounts + 1 proxy
UNDO_MS = 30 * 60_000
REFUSE_WINDOW_MS = 30 * 60_000   # "Having trouble logging in?" at character select, counted per proxy over this long ...
REFUSE_HOLD = 3                  # ... this many times (any of its accounts): the group stops, the proxy is suspected (not banned)
QUARANTINE_MS = 7 * DAY        # a proxy on which an account was banned is not used for this long (the admin may lift it earlier)
DEL_MAX_TRY = 3                # a profile deletion that failed this often waits for the admin
PX_HIST = 5                    # how many earlier proxies a group remembers ("groups that used that proxy")
BAN_KO = {"perma": "영구", "temp": "기간", "unknown": "종류 불명"}
STATE_TTL_S = 1.5              # a dashboard view is rebuilt at most this often (and right after a dashboard action)
GATHER_CH_MAX = 200            # 집결: a channel number above this is a typing mistake (whether the channel exists is the game's answer)
GATHER_MAP_MAX = 999_999_999   # map ids are 9 digits at most
GATHER_SPREAD_MS = 60_000      # load spreading: each worker gets the gather command a fixed per-account 0..60 s after the button
GATHER_CTL = 3                 # controllers from this version on know the `gather` action and report channel / map
BOOT_GRACE_MS = 5 * 60_000     # after a server start, games without a seat are left alone this long (time to switch 수동 시험 back on)
HOLD_CTL = 7                   # controllers from this version on report their meso and their bag (보유 현황)
NAMES_CTL = 8                  # ... and from this one they also count the items the server lists by NAME, and send an equip's option lines
HOLD_MAX_MIN = 360            # 수동 시험: the longest the server may be told not to close games (it ends by itself)
FAST_MIN_MIN, FAST_MAX_MIN = 5, 60   # 시험 교대: one seat's blocks of this many minutes, A -> B -> C -> A ... (instead of ~8 h each)
FAST_MAX_MS = 6 * HOUR          # ... for at most this long, then the seat's own plan again
EXTRA_CTL = 11                 # controllers from this version on also list the profiles past Violet's 512 cut (tower, v0.7.2)
SHOP_CTL = 10                  # controllers from this version on know `shopxfer` (메소 이전: the worker buys from the tower's FM shop)
XFER_CTL = 5                   # controllers from this version on know the `dropxfer` action; they also report x / y, and a tower loots when told to
XFER_MAX_MS = 10 * 60_000      # a drop transfer ends by itself after this long
XFER_MAX_ITEMS = 60            # item ids per transfer (일괄 이전 takes the watched items of 보유 현황)
WHERE_KEEP_MS = 600_000
PID_MAP_TTL_MS = 10_000        # a worker without a PC number is placed by its profile id; the id -> account map is rebuilt at most this often
PROXY_RE = re.compile(r"^[A-Za-z0-9.\-]{1,100}:\d{1,5}$")


# ---------------------------------------------------------------------------- schedule maths (pure)
@lru_cache(maxsize=8192)       # 2 weeks x every session must fit, or a big fleet recomputes plans on every request
def week_plan(seed: str):
    """(durations, gaps) for one week. durations[d][i] in ms, each day sums to DAY, each column to 7*DAY/3."""
    rng = random.Random(seed)
    x = [[rng.gauss(0, 1) for _ in range(PER_SLOT)] for _ in range(7)]
    row = [sum(r) / PER_SLOT for r in x]
    col = [sum(x[d][i] for d in range(7)) / 7 for i in range(PER_SLOT)]
    grand = sum(row) / 7
    n = [[x[d][i] - row[d] - col[i] + grand for i in range(PER_SLOT)] for d in range(7)]  # rows AND columns sum to 0
    rms = (sum(v * v for r in n for v in r) / (7 * PER_SLOT)) ** 0.5 or 1.0
    scale = SIGMA_MS / rms
    peak = max(abs(v) for r in n for v in r) * scale
    if peak > PEAK_MS:
        scale *= PEAK_MS / peak
    base = DAY // PER_SLOT
    dur, gaps = [], []
    for d in range(7):
        d0 = base + round(n[d][0] * scale)
        d1 = base + round(n[d][1] * scale)
        dur.append((d0, d1, DAY - d0 - d1))
        gaps.append([(rng.randint(0, GAP_MAX_MS), rng.randint(0, GAP_MAX_MS)) for _ in range(PER_SLOT)])
    return tuple(dur), tuple(tuple(g) for g in gaps)


def windows(seed: str, offset: int, lo: int, hi: int) -> list:
    """Every run window (member index, start, end) in epoch ms that overlaps [lo, hi)."""
    out = []
    for w in range((lo - offset) // WEEK, (hi - offset) // WEEK + 1):
        dur, gaps = week_plan(f"{seed}:{w}")
        for d in range(7):
            cum = 0
            for i in range(PER_SLOT):
                start = offset + w * WEEK + d * DAY + cum + gaps[d][i][0]
                end = offset + w * WEEK + d * DAY + cum + dur[d][i] - gaps[d][i][1]
                if end > lo and start < hi and end > start:
                    out.append((i, start, end))
                cum += dur[d][i]
    return out


def locate(seed: str, offset: int, now: int) -> dict:
    """Which member of the slot is scheduled at `now` (idx None = nobody, in a gap) and the next start."""
    return locate_in(windows(seed, offset, now - DAY, now + 2 * DAY), now)


def fast_windows(fs: dict, lo: int, hi: int) -> list:
    """시험 교대: blocks of fs["ms"] from fs["t0"] (member 0, 1, 2, 0 ...) up to fs["until"], those overlapping [lo, hi)."""
    out, ms = [], fs["ms"]
    k = max(0, (lo - fs["t0"]) // ms)
    while True:
        start = fs["t0"] + k * ms
        if start >= hi or start >= fs["until"]:
            break
        end = min(start + ms, fs["until"])
        if end > lo:
            out.append((k % PER_SLOT, start, end))
        k += 1
    return out


def locate_in(wins: list, now: int) -> dict:
    cur = None
    nxt = None
    for i, start, end in wins:
        if start <= now < end:
            cur = {"idx": i, "start": start, "end": end}
        elif start > now and (nxt is None or start < nxt["start"]):
            nxt = {"idx": i, "start": start, "end": end}
    return {"cur": cur, "next": nxt}


@lru_cache(maxsize=8192)
def spread_ms(seed: str, login: str, day: int, lo: int = SPREAD_MIN_MS, hi: int = SPREAD_MAX_MS) -> int:
    """A fixed delay for one account on one day (same after a restart). Not uniform: most are short, a few are long, so many
    seats that become due in the same moment (shift boundary, server restart, halt resume) send their requests one after another."""
    u = random.Random(f"{seed}:spread:{login}:{day}").random()
    return lo + int((hi - lo) * u * u)


@lru_cache(maxsize=8192)
def day_fraction(seed: str, login: str, day: int) -> float:
    """0..1, fixed for one account on one UTC day (same after a restart): where between the daily minimum and maximum its play time lies."""
    return random.Random(f"{seed}:cap:{login}:{day}").random()


BAN_KEYS = ("bad", "badSrc", "banText", "banKind", "banCard")     # what a ban mark is made of on a roster entry


def clean_proxy(value) -> str:
    text = str(value or "").strip()
    return text if PROXY_RE.match(text) else ""


GROUP_PREFIX_RE = re.compile(r"^\d+-\d+_(.+)$")      # profile names made by the provisioner: "<bundle>-<n>_<login>"


def bare_login(profile_name: str) -> str:
    m = GROUP_PREFIX_RE.match(profile_name)
    return m.group(1) if m else profile_name


MASK_RE = re.compile(r"^([^*@\s]*)\*{2,}@([^*@\s]+)$")      # head, two or more stars, full domain


def mask_match(profile_name: str, login: str) -> bool:
    """Violet masks unnamed profiles as 'ab***@example.com'. Anything shaped differently (stars in the domain, text after the
    stars) is not understood and never matches."""
    m = MASK_RE.match(str(profile_name or "").strip())
    if not m or "@" not in login:
        return False
    user, domain = login.split("@", 1)
    return bool(m.group(1)) and user.lower().startswith(m.group(1).lower()) and len(user) > len(m.group(1)) and domain.lower() == m.group(2).lower()


# ---------------------------------------------------------------------------- store layer
def ban_kind(text):
    """The site's ban notice says "Temp ban" (a timed ban) or "Perma ban" (permanent): "temp" | "perma" | "unknown".
    Perma wins if both words show up. The notices read from the site so far say neither word; they read "Reported suspension
    ended <time> ... Game account blocked", which names an end and is therefore taken as timed. Anything else is "unknown".
    Only "perma" can ever lead to a profile being deleted."""
    t = str(text or "").lower()
    if "perma" in t:
        return "perma"
    if "temp" in t or "suspension end" in t or "정지 종료" in t:      # a notice that names an end time is a timed ban
        return "temp"
    return "unknown"


class Fleet:
    def __init__(self, farm, store=None) -> None:
        self.farm = farm
        self.sec = store              # SecretStore | None: passwords live there only, never in self.f
        f = farm.s.setdefault("fleet", {})
        f.setdefault("seed", secrets.token_hex(8))
        f.setdefault("defaultSessions", 10)
        f.setdefault("pcs", {})          # "1" -> {"sessions": 10, "lastSeen": ms}
        f.setdefault("proxyPool", [])    # "ip:port" labels the dashboard may hand to profiles (never logins or passwords)
        f.setdefault("groups", [])       # {"id","bundle","n","accounts":[<=3 logins],"proxy":"ip:port"}, shown as "<bundle>-<n>"
        f.setdefault("proxyBad", {})     # "ip:port" -> {"t": ms}: marked banned/errored by hand
        f.setdefault("audit", [])        # {"t","msg"}: what was changed from the dashboard
        f.setdefault("undo", None)       # one snapshot taken before the last destructive action
        f.setdefault("groupMode", False)
        f.setdefault("groupsUsed", bool(f["groups"]) or any(str(e.get("msg") or "").startswith(("그룹", "묶음")) for e in f.get("audit") or []))
        f.setdefault("roster", {})       # login -> {"login", "proxy", "profileId", "match"}
        f.setdefault("order", [])
        f.setdefault("slots", {})        # "1-1" -> {"pc": 1, "n": 1, "offset": ms, "members": [login|None] * 3}
        fl0 = f.get("fill")               # 빈 시간 채우기: seat key -> {"login", "t", "off"?}
        f["fill"] = {k: v for k, v in fl0.items() if isinstance(v, dict) and isinstance(v.get("login"), str)} if isinstance(fl0, dict) else {}
        fs = f.get("fast")                # 시험 교대 of one seat: {"seat","ms","t0","until","only"} or None
        if not (isinstance(fs, dict) and isinstance(fs.get("seat"), str) and all(isinstance(fs.get(k), int) for k in ("ms", "t0", "until"))
                and fs["ms"] > 0):
            f["fast"] = None
        f.setdefault("profiles", [])     # last list reported by Violet: {"id","name","running","proxyId"}
        f.setdefault("proxies", [])      # {"id","name","ip","port"}
        f.setdefault("issued", {})       # profile id -> {"t": ms}
        f.setdefault("halt", {"on": False, "t": None, "reason": ""})
        f.setdefault("forceLaunch", [])  # manual "launch now" requests waiting for the browser agent
        f.setdefault("readNow", False)   # the dashboard asked the agent to read again right now
        f.setdefault("banSeen", None)    # "name|masked e-mail" -> first seen banned (0 = already banned when we started watching)
        f["prov"] = {"on": False, "pc": 1, "type": "socks5", "left": 0, "done": 0, "times": [], "err": "",
                     **(f.get("prov") if isinstance(f.get("prov"), dict) else {})}       # (keys added later are filled in for an old file)
        if not isinstance(f.get("halt"), dict) or "on" not in f["halt"]:
            f["halt"] = {"on": False, "t": None, "reason": ""}
        f.setdefault("autoRefill", False)  # a group that lost an account / its proxy to a ban is refilled from the spares by itself
        f.setdefault("webNames", [])     # profile names the browser agent saw on the site (lower case): never reused for a new profile
        f.setdefault("webSeen", None)    # last time the browser agent talked to us (reports and 5-second asks)
        f.setdefault("resumedAt", None)  # when a halt was lifted: launches are spread out again from this moment
        first_chain = "proxyQ" not in f
        f.setdefault("towerPids", [])    # Violet profile ids of games that report role = "tower": never an account, never told to close
        f.setdefault("proxyQ", {})       # "ip:port" -> {"t","until","by","group"}: an account was banned on it; unused until `until`
        f.setdefault("chain", {"autoDelete": False})   # autoDelete: perma-banned profiles are deleted in Violet without asking
        f.setdefault("delQ", {})         # login -> {"t","name","tries","go","err"}: perma-banned Violet profiles waiting to be deleted
        g0 = f.get("gather")             # 집결: every worker game goes to one channel + map until it is released (one target at a time)
        if not isinstance(g0, dict) or not isinstance(g0.get("on"), bool):
            g0 = {}
        f["gather"] = {"on": False, "channel": 38, "map": None, "label": "", "t": None, "follow": False, **g0}
        self.f = f
        self._where = {}                 # account id -> {"t","pc","ch","map","mapName","char","stage"}: last reported position (memory only)
        self._gst = {}                   # account id -> {"t","st","why"}: where each worker is on its way to the gather target (memory only)
        self._leave_logged = {}          # (account id, reason) -> when the event log last said why its game was told to close (memory only)
        self._pid_login = None           # (time, {profile id: login}): where a worker without a PC number is placed (memory only)
        self._tower = None               # {"t","pc","ch","map","mapName","char"}: where the tower game (ROLE = "tower") stands (memory only)
        self._hold_until = int(f.get("holdUntil") or 0)     # 수동 시험: until when no game is told to close (saved: a redeploy keeps it; ends by itself)
        self._xq = None                  # 일괄 이전: the workers on the tower's map, one after the other (memory only)
        self._xfer = None                # 드롭 이전: one worker drops the named items at the tower's spot, the tower picks them up (memory only)
        self.hook = None                 # notify.Notifier | None (Discord webhook); set by the server
        self.agent_token = False         # the server has a separate FARM_AGENT_TOKEN: ops that carry passwords go only to its holder
        self._boot = farm._now()         # launches after a restart are spread out from this moment (never saved)
        count = {}
        for g in f["groups"]:            # groups saved before they had a number inside their bundle
            count[g["bundle"]] = count.get(g["bundle"], 0) + 1
            g.setdefault("n", count[g["bundle"]])
        # derived data, never saved
        self._rev = 0                    # bumped by every dashboard action
        self._cache = {}                 # (view, pc, group) -> (rev, built at, etag, body, gzip body)
        self._order = None               # slots sorted by (pc, n)
        self._by_pc = {}                 # pc -> its slots in order
        self._seat = None                # login -> (slot, idx)
        self._loc = {}                   # slot key -> (computed at, valid until, locate() result)
        if f["groupsUsed"] and not f["groupMode"]:      # state saved while "last group deleted" still meant "fill the seats from the queue"
            f["groupMode"] = True
            self.assign()
        self.market = None               # market.Market | None: the price file copied once a day; set by the server
        self.hold = Holdings(self)       # 보유 현황: meso + watched items of every reporting game, item names by id (saved in f["items"])
        self.pm = ProfileManager(self)   # 기존 프로필 관리: rename / proxy / settings profile of existing profiles (memory only)
        if first_chain:                  # state written before the ban chain existed: apply the rule to the bans already known
            old = [x for g in f["groups"] for x in g["accounts"] if (f["roster"].get(x) or {}).get("badSrc") == "web"]
            if old:
                self._ban_chain(old, self._now(), quiet=True)

    # -------- helpers (lock held by callers)
    def _now(self) -> int:
        return self.farm._now()

    def _save(self) -> None:
        self.farm._save_soon()

    def _slot_seed(self, key: str) -> str:
        return f"{self.f['seed']}:{key}"

    def _ordered_slots(self) -> list:
        if self._order is None or len(self._order) != len(self.f["slots"]):
            self._order = sorted(self.f["slots"].values(), key=lambda s: (s["pc"], s["n"]))
            self._by_pc = {}
            for s in self._order:
                self._by_pc.setdefault(s["pc"], []).append(s)
        return self._order

    def _pc_slots(self, pc) -> list:
        self._ordered_slots()
        return self._by_pc.get(pc, [])

    def _fast(self, key: str, now: int):
        """The 시험 교대 of this seat while it runs, else None."""
        fs = self.f.get("fast")
        return fs if fs and fs.get("seat") == key and fs["t0"] <= now < fs["until"] else None

    def _seat_windows(self, slot: dict, lo: int, hi: int) -> list:
        """windows() of a seat; while its 시험 교대 runs, its short blocks instead (the seat's own plan before and after it)."""
        key = f"{slot['pc']}-{slot['n']}"
        fs = self.f.get("fast")
        if fs and fs.get("seat") == key and lo < fs["until"] and hi > fs["t0"]:
            own = []
            for i, start, end in windows(self._slot_seed(key), slot["offset"], lo, hi):     # the own plan, cut around the short blocks
                if start < fs["t0"]:
                    own.append((i, start, min(end, fs["t0"])))
                if end > fs["until"]:
                    own.append((i, max(start, fs["until"]), end))
            return sorted(own + fast_windows(fs, lo, hi), key=lambda w: w[1])
        return windows(self._slot_seed(key), slot["offset"], lo, hi)

    def _locate(self, slot: dict, now: int) -> dict:
        """locate() for a slot, remembered until the current block ends (or the next one starts)."""
        key = f"{slot['pc']}-{slot['n']}"
        fs = self.f.get("fast")
        sig = (slot["offset"], fs["t0"] if fs and fs.get("seat") == key else None)
        hit = self._loc.get(key)
        if hit and hit[0] <= now < hit[1] and hit[3] == sig:
            return hit[2]
        loc = locate_in(self._seat_windows(slot, now - DAY, now + 2 * DAY), now)
        until = loc["cur"]["end"] if loc["cur"] else (loc["next"]["start"] if loc["next"] else now)
        if fs and fs.get("seat") == key and now < fs["until"]:
            until = min(until, fs["until"])
        self._loc[key] = (now, until, loc, sig)
        return loc

    @staticmethod
    def _gname(g: dict) -> str:
        return f"{g['bundle']}-{g['n']}"

    def _gname_by_id(self, gid):
        if gid is None:
            return None
        g = next((g for g in self.f["groups"] if g["id"] == gid), None)
        return self._gname(g) if g else None

    def _acct(self, login: str):
        ent = self.f["roster"].get(login)
        if not ent or ent.get("profileId") is None:
            return None
        return self.farm.s["accounts"].get(str(ent["profileId"]))

    def _find_member(self, login: str):
        if self._seat is None:
            self._seat = {m: (slot, i) for slot in self.f["slots"].values() for i, m in enumerate(slot["members"]) if m}
        hit = self._seat.get(login)
        if hit and hit[0]["members"][hit[1]] == login:
            return hit
        return None, None

    def _runnable(self, a) -> bool:
        return bool(a) and a["enabled"] and a["state"] not in ("BANNED", "ERROR", "COMPLETE") and not a.get("runDone")

    # -------- daily hours (owner rule 4). The shift plan only says WHOSE block it is; how long an account may play per UTC day is
    # decided here: WAIT about 2-3 h, READY (21-run) at most 8 h, and 1-2 h more right after reaching the target level. Play time is
    # what the account's controller reported (reports at most PLAY_GAP_MS apart). An account that is done for the day gives the rest
    # of its block to the next account of its group that may still play.
    @staticmethod
    def _day(now: int) -> int:
        return now // DAY                                    # epoch days: the day turns at 00:00 UTC

    def _tail_on(self, a: dict, now: int) -> bool:
        return bool(a.get("tailUntil")) and now < a["tailUntil"]

    def _day_cap(self, a: dict, login: str, now: int):
        """ms this account may play today, None = no daily limit right now (the hour or two after it reached the target)."""
        st = self.farm.s["settings"]
        if self._tail_on(a, now):
            return None
        if a["state"] == "WAIT":
            return self._wait_cap(login, now)
        if a["state"] == "NEW":                              # New run: what the group's Ready-waiting accounts leave of the day, 8 h at least
            slot, _ = self._find_member(login)
            others = [m for m in (slot["members"] if slot else []) if m and m != login]
            used = 0
            for m in others:
                b = self._acct(m)
                if b is None or not self._runnable(b) or (self.f["roster"].get(m) or {}).get("bad"):
                    continue
                used += self._wait_cap(m, now) if b["state"] == "WAIT" else int(st["readyDayHours"] * HOUR)
            free = 24 * HOUR - used if others else int(st["readyDayHours"] * HOUR)
            return int(max(st["readyDayHours"] * HOUR, min(free, st.get("newDayMaxHours", 16) * HOUR)))
        return int(st["readyDayHours"] * HOUR)

    def _wait_cap(self, login: str, now: int) -> int:
        st = self.farm.s["settings"]
        lo, hi = st["waitDayMinMinutes"], max(st["waitDayMinMinutes"], st["waitDayMaxMinutes"])
        return int((lo + (hi - lo) * day_fraction(self.f["seed"], login, self._day(now))) * 60_000)

    def _played(self, a: dict, now: int) -> int:
        return int(a.get("dayMs") or 0) if a.get("dayN") == self._day(now) else 0

    def _tick_play(self, a: dict, now: int) -> None:
        """A report came in from this account's client: count the time since its last report as play time of today (UTC)."""
        day = self._day(now)
        if a.get("dayN") != day:
            a["dayN"], a["dayMs"] = day, 0
        last = a.get("dayAt")
        if last and 0 < now - last <= PLAY_GAP_MS and a["activity"] in ("leveling", "resting"):
            a["dayMs"] = int(a.get("dayMs") or 0) + (now - last)
            if a["activity"] == "leveling" and a.get("statKind"):
                a["statPlay"] = int(a.get("statPlay") or 0) + (now - last)      # 통계: play time of the run
        a["dayAt"] = now
        self._day_rules(a, now)

    def _day_rules(self, a: dict, now: int) -> None:
        day = self._day(now)
        if a["state"] == "WAIT" and a.get("waitSince") and a.get("tailOf") != a["waitSince"]:
            a["tailOf"] = a["waitSince"]                      # once per WAIT: the target was reached just now -> 1-2 more hours
            if now - a["waitSince"] < PLAY_GAP_MS and a.get("charName"):
                st = self.farm.s["settings"]
                a["tailUntil"] = now + self.farm._rng.randint(st["tailMinMinutes"], max(st["tailMinMinutes"], st["tailMaxMinutes"])) * 60_000
        if a.get("tailUntil") and now >= a["tailUntil"]:
            a["dayDone"] = self._day(a["tailUntil"])         # "... then stop": nothing more on the day that hour ended
            a["tailUntil"] = None
        if a.get("dayDone") != day and not self._tail_on(a, now):
            cap = self._day_cap(a, a["name"], now)
            if cap is not None and self._played(a, now) >= cap:
                a["dayDone"] = day                           # sticky for the day: no flapping around the limit

    def _can_play(self, login, now: int) -> bool:
        ent = self.f["roster"].get(login) if login else None
        if not ent or ent.get("bad"):
            return False
        a = self._acct(login)
        if a is None:
            return True                                      # no farm record yet = never started = NEW
        if not self._runnable(a):
            return False
        if self._tail_on(a, now):
            return True
        if a.get("dayDone") == self._day(now):
            return False
        cap = self._day_cap(a, login, now)
        return cap is None or self._played(a, now) < cap

    def _turn(self, slot: dict, now: int, cur=None):
        """_turn_own, and when nobody of the seat may play: a NEW account of a waiting group (빈 시간 채우기, see _filler)."""
        cur = cur if cur is not None else self._locate(slot, now)["cur"]
        own = self._turn_own(slot, now, cur) if cur else None
        key = f"{slot['pc']}-{slot['n']}"
        fe = self.f["fill"].get(key)
        if own is not None:
            if fe and not fe.get("off"):
                fe["off"] = now                                  # the seat's own account again: the filler closes (see _seat_others)
            return own
        if fe and fe.get("off"):
            if self._ctl_alive(fe["login"], now):
                return None                                      # the last filler is still closing
            self.f["fill"].pop(key, None)
            fe = None
        if not cur:                                              # between two blocks: a filler goes on, nobody new starts
            return fe["login"] if fe and self._fill_ok(fe["login"], now, key, keep=True) else None
        return self._filler(slot, key, now)

    def _ctl_alive(self, login: str, now: int) -> bool:
        a = self._acct(login)
        return bool(a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS) or self._web_running(login, now)

    # -------- 빈 시간 채우기: a seat whose own accounts may not play now (all done for the day, waiting, finished, an empty place)
    # runs a NEW account of a group that has no seat meanwhile. Never two games on one proxy: the filler's proxy must not be in use
    # by any game (a reporting controller, a card the site shows active, the account whose turn it is in a seat, another filler).
    def _filler(self, slot: dict, key: str, now: int):
        if not self.farm.s["settings"].get("fillIdle", True) or self.f["halt"]["on"]:
            self.f["fill"].pop(key, None)
            return None
        fe = self.f["fill"].get(key)
        if fe and self._fill_ok(fe["login"], now, key, keep=True):
            return fe["login"]
        miss = getattr(self, "_fill_miss", None)
        if miss is None:
            miss = self._fill_miss = {}
        if fe is None and 0 <= now - miss.get(key, -10 ** 15) < 10_000:
            return None                                          # nobody fitted a moment ago: not every call looks again
        for login in self._fill_pool(now):
            if self._fill_ok(login, now, key):
                miss.pop(key, None)
                self.f["fill"][key] = {"login": login, "t": now}
                a = self._acct(login)
                self.farm._log("info", f"빈 시간 채우기: 세션 {key} 에서 {login} 이(가) 플레이해요 (자리의 계정이 지금 플레이할 수 없어요)", a["id"] if a else None)
                return login
        self.f["fill"].pop(key, None)
        miss[key] = now
        return None

    def _fill_pool(self, now: int) -> list:
        """NEW accounts without a seat that could fill one (the checks that do not change by the second), the waiting groups in
        order in group mode, started ones first (they finish sooner). Also remembers each account's group. Recomputed every 5 s."""
        memo = getattr(self, "_fpool", None)
        if memo and 0 <= now - memo[0] < 5000:
            return memo[1]
        seated = {m for s in self.f["slots"].values() for m in s["members"] if m}
        gof = {}
        if self.f["groupMode"]:
            on = {s.get("group") for s in self.f["slots"].values()}
            pool = []
            for g in sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"])):
                for x in g["accounts"]:
                    gof[x] = g
                if g["id"] not in on and self._group_state(g) == "ok":
                    pool += g["accounts"]
        else:
            pool = list(self.f["order"])
        out = []
        for x in pool:
            ent = self.f["roster"].get(x)
            if x in seated or not ent or ent.get("bad") or ent.get("profileId") is None or not ent.get("proxy") or ent.get("proxyFix"):
                continue
            a = self._acct(x)
            if a is not None and (a["state"] != "NEW" or not self._runnable(a)):
                continue
            out.append(x)
        out.sort(key=lambda x: 0 if (self._acct(x) or {}).get("charName") else 1)
        self._fpool, self._fgof = (now, out), gof
        return out

    def _fill_ok(self, login: str, now: int, key: str, keep: bool = False) -> bool:
        ent = self.f["roster"].get(login)
        if not ent or ent.get("bad") or ent.get("profileId") is None or not ent.get("proxy") or ent.get("proxyFix"):
            return False                                         # no profile, no proxy, or its profile still carries an old proxy
        if self._find_member(login)[0] is not None:
            return False                                         # it has a seat: it plays there
        a = self._acct(login)
        if a is not None:
            if not self._runnable(a):
                return False
            if a["state"] != "NEW" and not (keep and a["state"] == "WAIT" and self._tail_on(a, now)):
                return False                                     # only a New run (and its 1-2 h after the target, once on)
        if not self._can_play(login, now):
            return False
        if self.f["groupMode"]:
            self._fill_pool(now)
            g = self._fgof.get(login)
            if g is None or self._group_state(g) != "ok":
                return False
        px = ent["proxy"]
        user = self._px_busy(now).get(px)
        if user is not None and user != login:
            return False
        for k, fe in self.f["fill"].items():
            if k != key and not fe.get("off"):
                if fe["login"] == login or (self.f["roster"].get(fe["login"]) or {}).get("proxy") == px:
                    return False                                 # it, or its proxy, already fills another seat
        return True

    def _px_busy(self, now: int) -> dict:
        """proxy label -> the login using it right now: a reporting controller, a card the site shows active, or the account whose
        own turn it is in a seat (about to be launched). Recomputed at most every 2 s."""
        memo = getattr(self, "_pxb", None)
        if memo and 0 <= now - memo[0] < 2000:
            return memo[1]
        busy, roster = {}, self.f["roster"]
        for login, ent in roster.items():
            if ent.get("proxy") and self._ctl_alive(login, now):
                busy.setdefault(ent["proxy"], login)
        for slot in self.f["slots"].values():
            cur = self._locate(slot, now)["cur"]
            own = self._turn_own(slot, now, cur) if cur else None
            px = (roster.get(own) or {}).get("proxy") if own else None
            if px:
                busy.setdefault(px, own)
        self._pxb = (now, busy)
        return busy

    def _fill_slot(self, login: str, leaving: bool = False):
        """The seat this account fills right now (leaving = also one it is leaving: told to close there), or None."""
        hit = None
        for key, fe in self.f["fill"].items():
            if fe["login"] == login and (leaving or not fe.get("off")):
                if not fe.get("off"):
                    return self.f["slots"].get(key)
                hit = self.f["slots"].get(key)
        return hit

    def _seat_others(self, slot: dict, login: str) -> list:
        """The other accounts that may hold this seat's one game: its members and its filler (also one that is leaving)."""
        fe = self.f["fill"].get(f"{slot['pc']}-{slot['n']}")
        extra = [fe["login"]] if fe and fe["login"] != login else []
        return [m for m in slot["members"] if m and m != login] + extra

    def _turn_own(self, slot: dict, now: int, cur=None):
        """The login that should be running in this seat right now, or None. Normally the account whose block it is. If that one
        may not play (done for today, run finished and waiting for "next run"), the next account of the group that may. An account
        in its post-target hour(s) whose client is still online keeps the seat until that time is over."""
        cur = cur if cur is not None else self._locate(slot, now)["cur"]
        if not cur:
            return None
        members = slot["members"]
        for m in members:
            a = self._acct(m) if m else None
            if a and self._tail_on(a, now) and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS and self._can_play(m, now):
                return m
        owner = members[cur["idx"]]
        if self._can_play(owner, now):
            return owner
        a = self._acct(owner) if owner else None
        ent = self.f["roster"].get(owner) if owner else None
        if not a or not ent or ent.get("bad") or not a["enabled"] or a["state"] in ("BANNED", "ERROR"):
            return None                                      # an empty, banned or switched-off place is not played by somebody else
        for k in range(1, PER_SLOT):                         # the owner is done for today (or waits for "next run")
            m = members[(cur["idx"] + k) % PER_SLOT]
            if m and self._can_play(m, now):
                return m
        return None

    # -------- structure
    def ensure_pc(self, pc: int, sessions: int | None = None) -> None:
        key = str(pc)
        if key not in self.f["pcs"]:
            self.f["pcs"][key] = {"sessions": sessions if sessions is not None else self.f["defaultSessions"], "lastSeen": None}
            self.farm._log("info", f"PC{pc} registered ({self.f['pcs'][key]['sessions']} sessions)")
        elif sessions is not None:
            self.f["pcs"][key]["sessions"] = sessions
        self._rebuild_slots()

    def _rebuild_slots(self) -> None:
        want = {}
        for key, pc in self.f["pcs"].items():
            for n in range(1, int(pc["sessions"]) + 1):
                want[f"{key}-{n}"] = (int(key), n)
        self._order = None
        for name in list(self.f["slots"]):
            if name not in want:
                del self.f["slots"][name]
                self._loc.pop(name, None)
        for name, (pc, n) in want.items():
            if name not in self.f["slots"]:
                offset = random.Random(self._slot_seed("off:" + name)).randrange(0, DAY, 15 * 60_000)
                self.f["slots"][name] = {"pc": pc, "n": n, "offset": offset, "members": [None] * PER_SLOT}
        self.assign()

    def assign(self) -> None:
        """Keep existing seats, free seats of removed/banned accounts, fill empty seats from the queue."""
        self._seat = None
        self._order = None
        if self.f["groupMode"]:
            return self._assign_groups()
        roster = self.f["roster"]
        for slot in self.f["slots"].values():
            slot["group"] = None
            for i, login in enumerate(slot["members"]):
                if login is None:
                    continue
                a = self._acct(login)
                if login not in roster or roster[login].get("bad") or (a and a["state"] == "BANNED"):
                    slot["members"][i] = None
        seated = {m for s in self.f["slots"].values() for m in s["members"] if m}
        queue = []
        for login in self.f["order"]:
            if login in seated or login not in roster:
                continue
            a = self._acct(login)
            if roster[login].get("bad") or (a and a["state"] == "BANNED"):
                continue
            queue.append(login)
        for slot in self._ordered_slots():
            for i in range(PER_SLOT):
                if slot["members"][i] is None and queue:
                    slot["members"][i] = queue.pop(0)

    # -------- groups: one group = one session = up to 3 accounts + 1 proxy, named "<bundle>-<n>"
    def _acct_bad(self, login: str) -> bool:
        ent = self.f["roster"].get(login)
        if not ent or ent.get("bad"):
            return True
        a = self._acct(login)
        return bool(a) and a["state"] in ("BANNED", "ERROR")

    def _group_state(self, g: dict) -> str:
        """ok | hold (ban chain, waits for the admin) | ban (an account is banned/errored) | proxy (its proxy is banned or in its
        7-day quarantine) | short (< 3 accounts) | noproxy.
        Anything but ok takes the whole group (3 accounts + proxy) out; the other groups of the bundle go on."""
        if g.get("hold"):
            return "hold"                 # ban chain: the admin looks at it first (attention tab)
        if any(self._acct_bad(login) for login in g["accounts"]):
            return "ban"
        if g["proxy"] and self._px_blocked(g["proxy"]):
            return "proxy"
        if len(g["accounts"]) < PER_SLOT:
            return "short"
        if not g["proxy"] or g["proxy"] not in self.f["proxyPool"]:
            return "noproxy"
        return "ok"

    def _group_dead(self, g: dict) -> bool:
        return self._group_state(g) != "ok"

    def _auto_refill(self) -> None:
        """autoRefill on: a group that lost something to a ban repairs itself from the spares. Banned / errored accounts leave the
        group (they stay registered, marked, unplaced), a banned or missing proxy is swapped for an unused one, empty places are
        filled with unplaced accounts. Never during a halt. Refilled groups are queued for profile creation (see _create_ops)."""
        if not self.f.get("autoRefill") or self.f["halt"]["on"]:
            return
        roster, free_a, free_p = self.f["roster"], None, None
        for g in sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"])):
            if g.get("hold"):
                continue                  # ban chain: this group is the admin's to decide, nothing is swapped in by itself
            bad = [x for x in g["accounts"] if self._acct_bad(x)]
            px_bad = not g["proxy"] or self._px_blocked(g["proxy"]) or g["proxy"] not in self.f["proxyPool"]
            if not bad and not px_bad and len(g["accounts"]) >= PER_SLOT:
                continue
            notes = []
            for x in bad:
                g["accounts"].remove(x)
                if x in roster:
                    roster[x]["proxy"] = ""
                    roster[x].pop("proxyFix", None)
            if bad:
                notes.append(f"밴/오류 계정 {len(bad)}개 뺌")
            if px_bad:
                if free_p is None:
                    free_p = self._free_proxies()
                if free_p:
                    old = g["proxy"]
                    self._set_group_proxy(g, free_p.pop(0))
                    notes.append(f"프록시 {old or '-'} → {g['proxy']}")
            if len(g["accounts"]) < PER_SLOT:
                if free_a is None:
                    free_a = self._free_accounts()
                n = self._fill(g, free_a)
                if n:
                    notes.append(f"계정 {n}개 채움")
                    queue = self.f["prov"].setdefault("refill", [])
                    if g["id"] not in queue:
                        queue.append(g["id"])
            if notes:
                self._audit(f"자동 보충 · 그룹 {self._gname(g)}: " + ", ".join(notes))
                self.touch()

    def _assign_groups(self) -> None:
        self._auto_refill()
        groups = {g["id"]: g for g in self.f["groups"]}
        alive = {gid for gid, g in groups.items() if self._group_state(g) == "ok"}
        used = set()
        for slot in self._ordered_slots():
            gid = slot.get("group")
            if gid in alive and gid not in used:
                slot["members"] = list(groups[gid]["accounts"]); used.add(gid)
            else:
                slot["group"], slot["members"] = None, [None] * PER_SLOT
        free = [g for g in self.f["groups"] if g["id"] in alive and g["id"] not in used]
        if free:
            free.reverse()
            for slot in self._ordered_slots():      # a seat freed by a removed session or a dead group goes to the next waiting group
                if slot.get("group") is None:
                    g = free.pop()
                    slot["group"], slot["members"] = g["id"], list(g["accounts"])
                    if not free:
                        break

    def _grouped(self) -> set:
        return {a for g in self.f["groups"] for a in g["accounts"]}

    def _free_accounts(self) -> list:
        grouped = self._grouped()
        free = [x for x in self.f["order"] if x in self.f["roster"] and x not in grouped and not self._acct_bad(x)]
        ids = {p["id"] for p in self.f["profiles"]}
        if self.sec and self.sec.ready:      # accounts whose Violet profile already exists first (made on the site), then ones that can be created
            free.sort(key=lambda x: 0 if self.f["roster"][x].get("profileId") in ids
                      else 1 if self.sec.account_credentials(x) and self.f["roster"][x].get("profileId") is None
                      else 2 if self.sec.account_credentials(x) else 3)
        else:
            free.sort(key=lambda x: 0 if self.f["roster"][x].get("profileId") in ids else 1)
        return free

    def _free_proxies(self) -> list:
        taken = {g["proxy"] for g in self.f["groups"]}
        free = [p for p in self.f["proxyPool"] if p not in taken and not self._px_blocked(p)]
        have = {f"{x['ip']}:{x['port']}" for x in self.f["proxies"]}
        free.sort(key=lambda p: (0 if p in have else 1, 0 if self.sec and self.sec.ready and self.sec.proxy_credentials(p) else 1))   # Violet already has it, then login stored
        return free

    def _set_group_proxy(self, g: dict, label: str) -> None:
        changed = bool(g["proxy"]) and g["proxy"] != label
        if changed:                      # remembered so a later ban on the old proxy still reaches this group (see _chain_groups)
            g["pxOld"] = ([h for h in g.get("pxOld") or [] if h.get("p") != g["proxy"]] + [{"p": g["proxy"], "t": self._now()}])[-PX_HIST:]
        g["proxy"] = label
        for login in g["accounts"]:
            ent = self.f["roster"].get(login)
            if ent is not None:
                ent["proxy"] = label
                if changed and label and (ent.get("profileId") is not None or ent.get("profName")):
                    ent["proxyFix"] = label      # its Violet profile still carries the old proxy: a tower has to change it (see _proxy_ops)
                elif not label:
                    ent.pop("proxyFix", None)

    def _release(self, g: dict) -> None:
        for login in g["accounts"]:
            if login in self.f["roster"]:
                self.f["roster"][login]["proxy"] = ""
        self.f["groups"].remove(g)

    def _mode(self) -> None:
        """Group mode stays on once groups were ever made: with the last group deleted the seats are EMPTY (before, the seats were
        silently filled again from the account queue, so deleted groups seemed to stay). A store that never had groups keeps the queue."""
        if not self.f["roster"] and not self.f["groups"]:
            self.f["groupsUsed"] = False                # every account deleted: a fresh start
        if self.f["groups"] or self.f.get("groupsUsed"):
            self.f["groupMode"] = True
        else:
            self.f["groupMode"] = False

    def _after_groups(self) -> None:
        self._mode()
        self.assign()
        self._save()

    def create_groups(self, body: dict) -> dict:
        """Make exactly the requested bundles: {"b10": n, "b3": n, "b1": n}. A bundle of k = k sessions, every
        session its own group of 3 accounts + 1 proxy. Nothing is created when accounts or proxies are short."""
        want, picked = [], None
        if isinstance(body.get("ids"), list):            # 기존 프로필 탭: groups from these profiles, three by three in the order given
            by_pid = {e["profileId"]: login for login, e in self.f["roster"].items() if e.get("profileId") is not None}
            profs = {p["id"]: p for p in self.f["profiles"] if p["id"] not in set(self.f["towerPids"])}
            grouped = self._grouped()
            picked, seen, added = [], set(), 0
            for raw in body["ids"][:MAX_ROSTER]:
                if not isinstance(raw, int) or isinstance(raw, bool):
                    continue
                login = by_pid.get(raw)
                if login is None and raw in profs and len(self.f["roster"]) < MAX_ROSTER:
                    # a profile made on the Violet site (Bulk From Bank): Violet keeps its login, so it joins as a profile-only entry
                    login = f"{profs[raw]['name']} #{raw}"[:120]
                    if login not in self.f["roster"]:
                        self.f["roster"][login] = {"login": login, "proxy": "", "profileId": raw, "profName": profs[raw]["name"],
                                                   "match": "ok", "pidOnly": True, "maskName": profs[raw]["name"]}
                        self.f["order"].append(login)
                        added += 1
                    by_pid[raw] = login
                if login and login not in grouped and login not in seen and not self._acct_bad(login):
                    picked.append(login); seen.add(login)
            sessions = len(picked) // PER_SLOT
            if not sessions:
                return {"error": "no linked profiles", "usable": len(picked)}
            if added:
                self._audit(f"기존 프로필 {added}개를 계정 목록에 넣음 (Violet 계정 은행)")
            size = body.get("bundle") if body.get("bundle") in BUNDLE_SIZES else max(BUNDLE_SIZES)
            want = [size] * (sessions // size) + ([sessions % size] if sessions % size else [])
        for size in BUNDLE_SIZES if picked is None else ():
            try:
                n = int(body.get(f"b{size}") or 0)
            except (TypeError, ValueError):
                return {"error": "bad count"}
            if not 0 <= n <= 200:
                return {"error": "count must be 0..200"}
            want += [size] * n
        sessions = sum(want)
        if not sessions:
            return {"error": "nothing to create"}
        if len(self.f["groups"]) + sessions > MAX_GROUPS:
            return {"error": f"at most {MAX_GROUPS} groups"}
        accts, proxies = (picked if picked is not None else self._free_accounts()), self._free_proxies()
        need = {"sessions": sessions, "accounts": sessions * PER_SLOT, "proxies": sessions}
        short = {"accounts": max(0, need["accounts"] - len(accts)), "proxies": max(0, need["proxies"] - len(proxies))}
        if short["accounts"] or short["proxies"]:
            return {"ok": False, "error": "short", "need": need, "have": {"accounts": len(accts), "proxies": len(proxies)}, "short": short}
        self._snapshot(f"그룹 만들기 (세션 {sessions}개)")
        gid = max([g["id"] for g in self.f["groups"]] + [0]) + 1
        bundle = max([g["bundle"] for g in self.f["groups"]] + [0]) + 1
        k, made = 0, []
        for size in want:
            for n in range(1, size + 1):
                g = {"id": gid, "bundle": bundle, "n": n, "accounts": accts[k * PER_SLOT:(k + 1) * PER_SLOT], "proxy": ""}
                self.f["groups"].append(g)
                self._set_group_proxy(g, proxies[k])
                made.append(g)
                gid += 1; k += 1
            bundle += 1
        self.f["groupMode"] = self.f["groupsUsed"] = True
        self._audit(f"그룹 만들기: 묶음 {len(want)}개 · 세션 {sessions}개" + (" (기존 프로필)" if picked is not None else ""))
        self._after_groups()
        out = {"ok": True, "created": sessions, "bundles": len(want)}
        if picked is not None:
            out["left"] = len(picked) - sessions * PER_SLOT
            if body.get("rename"):                       # the profiles take their group's name: "<bundle>-<n>-A|B|C"
                each = {}
                for g in made:
                    for i, login in enumerate(g["accounts"]):
                        each[str(self.f["roster"][login]["profileId"])] = f"{self._gname(g)}-{'ABC'[i]}"
                r = self.pm.apply({"ids": [int(x) for x in each], "name": {"each": each}}, self._now())
                out["rename"] = {"queued": r.get("queued", 0)} if r.get("ok") else {"error": r.get("error"), "errors": r.get("errors", [])[:5]}
            if body.get("proxy") and isinstance(body.get("pc"), int):
                out["proxy"] = self.pxapply_set({"action": "start", "pc": body["pc"], "type": body.get("type")})
        return out

    def _group_by_id(self, raw):
        try:
            gid = int(raw)
        except (TypeError, ValueError):
            return None
        return next((g for g in self.f["groups"] if g["id"] == gid), None)

    def _fill(self, g: dict, free: list) -> int:
        n = 0
        while len(g["accounts"]) < PER_SLOT and free:
            login = free.pop(0)
            g["accounts"].append(login)
            self.f["roster"][login]["proxy"] = g["proxy"]
            n += 1
        return n

    def group_action(self, body: dict) -> dict:
        gs, action = self.f["groups"], body.get("action")
        if action == "create":
            return self.create_groups(body)
        if action == "clear":
            self._snapshot("그룹 전체 해제")
            for g in list(gs):
                self._release(g)
            self._audit("그룹 전체 해제")
        elif action == "remove_bundle":
            try:
                b = int(body.get("bundle"))
            except (TypeError, ValueError):
                return {"error": "bad bundle"}
            hit = [g for g in gs if g["bundle"] == b]
            if not hit:
                return {"error": "unknown bundle"}
            self._snapshot(f"묶음 {b} 해제")
            for g in hit:
                self._release(g)
            self._audit(f"묶음 {b} 해제 (세션 {len(hit)}개)")
        elif action == "renumber":
            self._snapshot("묶음 번호 정리")
            order = sorted({g["bundle"] for g in gs})
            new = {b: i + 1 for i, b in enumerate(order)}
            count = {}
            for g in sorted(gs, key=lambda g: (g["bundle"], g["n"])):
                g["bundle"] = new[g["bundle"]]
                count[g["bundle"]] = g["n"] = count.get(g["bundle"], 0) + 1
            self._audit("묶음 번호 정리")
        elif action == "auto":
            self.f["autoRefill"] = bool(body.get("on"))
            self._audit("자동 보충 " + ("켬" if self.f["autoRefill"] else "끔"))
            self._after_groups()
            return {"ok": True, "autoRefill": self.f["autoRefill"]}
        elif action == "fill_all":
            free = self._free_accounts()
            n = sum(self._fill(g, free) for g in gs if len(g["accounts"]) < PER_SLOT)
            if n:
                self._audit(f"빈자리 채우기: 계정 {n}개")
            self._after_groups()
            return {"ok": True, "filled": n}
        elif action in ("release", "delete_bad", "fill", "replace_proxy"):
            g = self._group_by_id(body.get("id"))
            if not g:
                return {"error": "unknown group"}
            name = self._gname(g)
            if action == "release":
                self._snapshot(f"그룹 {name} 해제")
                self._release(g)
                self._audit(f"그룹 {name} 해제")
            elif action == "delete_bad":
                bad = [x for x in g["accounts"] if self._acct_bad(x)]
                if not bad:
                    return {"error": "no banned account in this group"}
                self._snapshot(f"그룹 {name} 밴 계정 삭제")
                self._drop_accounts(bad)
                self._audit(f"그룹 {name}: 밴 계정 {len(bad)}개 삭제")
                self._after_groups()
                return {"ok": True, "removed": len(bad)}
            elif action == "fill":
                n = self._fill(g, self._free_accounts())
                if not n:
                    return {"error": "no unplaced account"}
                self._audit(f"그룹 {name}: 계정 {n}개 채움")
                self._after_groups()
                return {"ok": True, "filled": n}
            else:
                free = self._free_proxies()
                label = clean_proxy(body.get("proxy")) if body.get("proxy") else (free[0] if free else "")
                if not label:
                    return {"error": "no unused proxy"}
                if label not in free:
                    return {"error": "proxy is not unused"}
                old = g["proxy"]
                self._snapshot(f"그룹 {name} 프록시 교체")
                self._set_group_proxy(g, label)
                self._audit(f"그룹 {name}: 프록시 교체 {old or '-'} → {label}")
                self._after_groups()
                return {"ok": True, "proxy": label, "old": old}
        else:
            return {"error": "unknown action"}
        self._after_groups()
        return {"ok": True, "groups": len(gs)}

    # -------- removing things (shared by the cleanup buttons and the single actions)
    def _drop_accounts(self, logins) -> int:
        """Remove accounts from the roster and from their groups. Returns how many groups lost a member."""
        gone = set(logins)
        hit = 0
        for g in list(self.f["groups"]):
            keep = [x for x in g["accounts"] if x not in gone]
            if len(keep) != len(g["accounts"]):
                hit += 1
                g["accounts"] = keep
                if not keep:
                    self.f["groups"].remove(g)
        for login in gone:
            self.f["roster"].pop(login, None)
            self.f["delQ"].pop(login, None)
        if self.sec:
            self.sec.forget(logins=gone)
        self.f["order"] = [x for x in self.f["order"] if x not in gone]
        return hit

    def _drop_proxies(self, labels) -> int:
        gone = set(labels)
        hit = 0
        for g in self.f["groups"]:
            if g["proxy"] in gone:
                hit += 1
                g["proxy"] = ""
        for ent in self.f["roster"].values():
            if ent.get("proxy") in gone:
                ent["proxy"] = ""
        self.f["proxyPool"][:] = [p for p in self.f["proxyPool"] if p not in gone]
        for label in gone:
            self.f["proxyBad"].pop(label, None)
        return hit

    def _violet_proxy_labels(self) -> set:
        return {f"{p['ip']}:{p['port']}" for p in self.f["proxies"]}

    def cleanup(self, body: dict) -> dict:
        """{"target": "accounts"|"proxies", "what": "bad"|"unplaced"|"unlinked"|"not_in"|"all", "keep": [...], "dry": bool}
        dry only counts. The real run keeps one undo snapshot."""
        target, what = body.get("target"), body.get("what")
        if target not in ("accounts", "proxies") or what not in ("bad", "unplaced", "unlinked", "not_in", "all", "items", "match"):
            return {"error": "bad cleanup request"}
        keep = set()
        if what == "not_in":
            raw = body.get("keep")
            if not isinstance(raw, list) or not raw:
                return {"error": "keep list is empty"}
            keep = {str(x).strip() for x in raw[:MAX_ROSTER]} if target == "accounts" else {clean_proxy(x) for x in raw[:MAX_ROSTER]}
            keep.discard("")
            if not keep:
                return {"error": "keep list is empty"}
        picked = set()
        if what == "items":
            raw = body.get("items")
            if not isinstance(raw, list) or not raw:
                return {"error": "items list is empty"}
            picked = {str(x).strip() for x in raw[:MAX_ROSTER]} if target == "accounts" else {clean_proxy(x) for x in raw[:MAX_ROSTER]}
            picked.discard("")
        needle = str(body.get("q") or "").strip().lower()
        if what == "match" and not needle:
            return {"error": "empty search"}
        if target == "accounts":
            roster, grouped = self.f["roster"], self._grouped()
            if what == "unlinked" and not self.f["profiles"]:
                return {"error": "no_violet"}
            test = {"bad": self._acct_bad, "unplaced": lambda x: x not in grouped, "unlinked": lambda x: roster[x].get("match") != "ok",
                    "not_in": lambda x: x not in keep, "all": lambda x: True,
                    "items": lambda x: x in picked, "match": lambda x: needle in x.lower()}[what]
            hit = [x for x in list(roster) if test(x)]
            in_groups = len({g["id"] for g in self.f["groups"] if any(x in g["accounts"] for x in set(hit))}) if hit else 0
        else:
            taken = {g["proxy"] for g in self.f["groups"]}
            violet = self._violet_proxy_labels()
            if what == "unlinked" and not violet:
                return {"error": "no_violet"}
            test = {"bad": lambda p: p in self.f["proxyBad"], "unplaced": lambda p: p not in taken, "unlinked": lambda p: p not in violet,
                    "not_in": lambda p: p not in keep, "all": lambda p: True,
                    "items": lambda p: p in picked, "match": lambda p: needle in p.lower()}[what]
            hit = [p for p in self.f["proxyPool"] if test(p)]
            in_groups = sum(1 for g in self.f["groups"] if g["proxy"] in set(hit)) if hit else 0
        if body.get("dry"):
            return {"ok": True, "count": len(hit), "groups": in_groups}
        if not hit:
            return {"ok": True, "removed": 0, "groups": 0}
        word = {"bad": "밴/오류", "unplaced": "미배치" if target == "accounts" else "미사용", "unlinked": "Violet에 없는", "not_in": "목록에 없는", "all": "전체", "items": "선택한", "match": "검색된"}[what]
        label = f"{word} {'계정' if target == 'accounts' else '프록시'} 삭제 {len(hit)}개"
        self._snapshot(label)
        if target == "accounts":
            self._drop_accounts(hit)
        else:
            self._drop_proxies(hit)
        self._audit(label)
        self._after_groups()
        return {"ok": True, "removed": len(hit), "groups": in_groups}

    def find(self, target: str, q: str) -> dict:
        """Search registered accounts (= Violet profiles by login id) or proxies by substring. Up to 30 rows."""
        needle = str(q or "").strip().lower()
        if target not in ("accounts", "proxies") or not needle:
            return {"error": "bad search"}
        with self.farm._lock:
            where = {}
            for g in self.f["groups"]:
                label = f"{g['bundle']}-{g['n']}"
                for a in g["accounts"]:
                    where[a] = label
                where[g["proxy"]] = label
            if target == "accounts":
                names = [x for x in self.f["order"] if x in self.f["roster"] and needle in x.lower()]
                rows = [{"name": x, "group": where.get(x), "bad": self._acct_bad(x), "linked": self.f["roster"][x].get("match") == "ok"} for x in names[:30]]
            else:
                violet = self._violet_proxy_labels()
                names = [p for p in self.f["proxyPool"] if needle in p.lower()]
                rows = [{"name": p, "group": where.get(p), "bad": p in self.f["proxyBad"], "linked": p in violet} for p in names[:30]]
            return {"ok": True, "total": len(names), "rows": rows}

    def lookup(self, q: str) -> dict:
        """계정 검색: one line per matching account with everything the dashboard knows about it (up to 12)."""
        needle = str(q or "").strip().lower()
        if len(needle) < 2:
            return {"error": "bad search"}
        with self.farm._lock:
            now = self._now()
            gname = {a: self._gname(g) for g in self.f["groups"] for a in g["accounts"]}
            hit = [x for x in self.f["order"] if x in self.f["roster"] and needle in x.lower()]
            px = self.hold._prices()
            rows = []
            for login in hit[:12]:
                ent = self.f["roster"][login]
                aid = str(ent["profileId"]) if ent.get("profileId") is not None else None
                a = self.farm.s["accounts"].get(aid) if aid else None
                rec = self.hold.it["last"].get(aid) if aid else None
                items = 0
                for key, n in ((rec or {}).get("items") or {}).items():
                    en = ((self.hold.it["names"].get(key) or {}).get("en") or "").lower()
                    items += n * px[en]["p"] if en in px else 0
                slot, _ = self._find_member(login)
                rows.append({"login": login, "group": gname.get(login), "seat": f"{slot['pc']}-{slot['n']}" if slot else None,
                             "bad": self._acct_bad(login), "linked": ent.get("match") == "ok",
                             "state": a["state"] if a else None, "activity": a["activity"] if a else None, "job": a["class"] if a else None,
                             "char": (a or {}).get("charName") or (rec or {}).get("char") or None, "level": (a or {}).get("level"), "runs": (a or {}).get("runs"),
                             "waitUntil": (a or {}).get("waitUntil"), "note": (a or {}).get("note") or "",
                             "age": now - a["lastSeen"] if a and a.get("lastSeen") else None,
                             "meso": rec["meso"] if rec else None, "items": int(items) if rec else None})
            return {"ok": True, "total": len(hit), "rows": rows}

    def mark(self, body: dict) -> dict:
        """{"target": "accounts"|"proxies", "items": [...], "bad": bool}: mark as banned/errored by hand (or take the mark off).
        Proxy bans are never detected automatically, so this is how one gets known. An account marked here goes through the same
        ban chain as one the site shows banned; taking the mark off again undoes what the chain did because of that account."""
        target, items, bad = body.get("target"), body.get("items"), bool(body.get("bad"))
        if target not in ("accounts", "proxies") or not isinstance(items, list):
            return {"error": "bad mark request"}
        changed = unknown = 0
        fresh = []
        for raw in items[:MAX_ROSTER]:
            if target == "accounts":
                login = str(raw or "").strip()
                ent = self.f["roster"].get(login)
                if not ent:
                    unknown += 1
                    continue
                a = self._acct(login)
                if bad and not ent.get("bad"):
                    ent["bad"] = True; changed += 1
                    fresh.append(login)
                elif not bad and (ent.get("bad") or (a and a["state"] in ("BANNED", "ERROR"))):
                    changed += 1
                    for k in ("bad", "badSrc", "banText", "banKind", "banCard"):
                        ent.pop(k, None)
                    self.f["delQ"].pop(login, None)
                    # "not banned after all", said by hand: what the chain did because of this one account is taken back
                    for g in self.f["groups"]:
                        if (g.get("hold") or {}).get("by") == login and not any(self._acct_bad(x) for x in g["accounts"] if x != login):
                            g.pop("hold")
                    for label in [k for k, q in self.f["proxyQ"].items() if q.get("by") == login]:
                        del self.f["proxyQ"][label]
                    if a and a["state"] in ("BANNED", "ERROR"):
                        if a.get("run") or a.get("runs") or a.get("mainChar"):
                            a.update(state="ON", activity="idle", fails=0, note="")      # it was READY: its run (and the run's class) stay
                        else:
                            self.farm._fresh(a)
            else:
                label = clean_proxy(raw)
                if label not in self.f["proxyPool"]:
                    unknown += 1
                    continue
                if bad and label not in self.f["proxyBad"]:
                    self.f["proxyBad"][label] = {"t": self._now()}; changed += 1
                elif not bad and label in self.f["proxyBad"]:
                    del self.f["proxyBad"][label]; changed += 1
        if changed:
            self._audit(f"{'계정' if target == 'accounts' else '프록시'} {changed}개 {'밴 표시' if bad else '밴 해제'}")
        if fresh:
            self._ban_chain(fresh, self._now(), src="manual")
        self.assign()
        self._save()
        return {"ok": True, "changed": changed, "unknown": unknown}

    # -------- ban chain (owner rule 3): quarantine the proxy, look at the other accounts of its groups, hold those groups
    def _quarantined(self, label: str, now=None) -> bool:
        q = self.f["proxyQ"].get(label)
        return bool(q) and (now if now is not None else self._now()) < q["until"]

    def _px_blocked(self, label: str) -> bool:
        return label in self.f["proxyBad"] or self._quarantined(label)

    def _say(self, lines) -> None:
        """Discord webhook (if one is configured). Profile names, masked logins, proxy IP:PORT and the site's ban text only."""
        if self.hook is not None and lines:
            self.hook.send("\n".join(lines))

    def _shown(self, login: str) -> str:
        """How an account is named outside the dashboard: its profile name and a masked login, never the full login."""
        ent = self.f["roster"].get(login) or {}
        head, _, dom = login.partition("@")
        masked = head[:2] + "***" + ("@" + dom if dom else "")
        name = ent.get("profName") or ent.get("webName")
        return f"{name} ({masked})" if name else masked

    def _chain_groups(self, label: str, now: int) -> list:
        """Groups that use this proxy now or used it within the quarantine time."""
        return [g for g in self.f["groups"] if g["proxy"] == label
                or any(h.get("p") == label and now - h.get("t", 0) < QUARANTINE_MS for h in g.get("pxOld") or [])]

    def _queue_delete(self, login: str, now: int) -> None:
        ent = self.f["roster"].get(login) or {}
        self.f["delQ"].setdefault(login, {"t": now, "name": ent.get("banCard") or self._card_name(login), "tries": 0})

    def _ban_chain(self, logins, now: int, src: str = "web", quiet: bool = False) -> None:
        """An account was found banned. Its proxy goes into a 7-day quarantine (nothing new is put on it; the admin may lift that
        or give the group another proxy). Every group that uses / used that proxy is held: it leaves its seat, so all its clients
        close and nothing of it is launched until the admin releases it in the attention tab. The other accounts of those groups:
        perma ban -> its Violet profile is queued for deletion; temp ban -> reported only; not banned -> listed under attention.
        Only a ban notice the site itself calls "Perma ban" ever leads to a deletion."""
        roster, batch, lines, done = self.f["roster"], set(logins), [], set()
        where = {x: g for g in self.f["groups"] for x in g["accounts"]}
        for login in logins:
            ent = roster.get(login)
            if not ent:
                continue
            g = where.get(login)
            label = (g["proxy"] if g else "") or clean_proxy(ent.get("proxy"))
            kind = ent.get("banKind") or "unknown"
            text = str(ent.get("banText") or "")[:200]
            lines.append(f"밴 감지 [{BAN_KO[kind]}] {self._shown(login)} · " + (f"그룹 {self._gname(g)}" if g else "그룹 없음")
                         + (f" · 프록시 {label}" if label else "") + (f" · {text}" if text else "") + (" · 손으로 표시" if src == "manual" else ""))
            if kind == "perma":
                self._queue_delete(login, now)
                lines.append("  → 영구 밴: Violet 프로필 삭제 " + ("예정" if self.f["chain"].get("autoDelete") else "대기 (주의 탭에서 확인)"))
            elif kind == "temp":
                lines.append("  → 기간 밴: 삭제하지 않고 보고만")
            groups = self._chain_groups(label, now) if label else []
            if g is not None and not any(h is g for h in groups):
                groups.append(g)
            if label:
                self.f["proxyQ"][label] = {"t": now, "until": now + QUARANTINE_MS, "by": login, "group": self._gname(g) if g else None}
                lines.append(f"  → 프록시 {label}: 7일 격리 ({time.strftime('%m-%d %H:%M UTC', time.gmtime((now + QUARANTINE_MS) / 1000))}까지, 관리자가 교체/해제 가능)")
            for h in groups:
                if h["id"] in done:
                    continue
                done.add(h["id"])
                if not h.get("hold"):
                    h["hold"] = {"t": now, "by": login, "proxy": label, "why": "ban"}
                notes = []
                for x in h["accounts"]:
                    if x in batch:
                        continue
                    e = roster.get(x) or {}
                    k = e.get("banKind") or "unknown"
                    if e.get("bad") and k == "perma":
                        self._queue_delete(x, now)
                        notes.append(f"{self._shown(x)} 영구 밴(삭제 대상)")
                    elif e.get("bad"):
                        notes.append(f"{self._shown(x)} {BAN_KO[k]} 밴(보고만)")
                    else:
                        notes.append(f"{self._shown(x)} 밴 아님(주의)")
                lines.append(f"  → 그룹 {self._gname(h)} 정지 · 주의 탭" + (": " + ", ".join(notes) if notes else ""))
        if not lines:
            return
        self.f["undo"] = None            # an undo snapshot from before the ban would bring the group back without its hold
        self._audit(f"밴 연쇄 처리: 계정 {len(batch)}개 · 정지한 그룹 {len(done)}개")
        self.farm._log("error", f"ban chain: {len(batch)} account(s), {len(done)} group(s) held")
        if not quiet:
            self._say(lines[:40])

    def chain_action(self, body: dict) -> dict:
        """Attention tab: {"action": "unhold"|"hold", "id"} · {"action": "release_proxy", "proxy"} · {"action": "auto_delete", "on"} ·
        {"action": "delete_now"|"delete_cancel", "login"}."""
        action = body.get("action")
        if action in ("unhold", "hold"):
            g = self._group_by_id(body.get("id"))
            if not g:
                return {"error": "unknown group"}
            if action == "hold":
                g.setdefault("hold", {"t": self._now(), "by": None, "proxy": g["proxy"], "why": "manual"})
                self._audit(f"그룹 {self._gname(g)}: 주의로 정지")
            else:
                g.pop("hold", None)
                self._audit(f"그룹 {self._gname(g)}: 주의 해제 (재개)")
            self._after_groups()
            return {"ok": True, "state": self._group_state(g)}
        if action == "release_proxy":
            label = clean_proxy(body.get("proxy"))
            if label not in self.f["proxyQ"]:
                return {"error": "proxy is not in quarantine"}
            del self.f["proxyQ"][label]
            self._audit(f"프록시 {label}: 7일 격리 해제")
            self._after_groups()
            return {"ok": True}
        if action == "auto_delete":
            self.f["chain"]["autoDelete"] = bool(body.get("on"))
            self._audit("영구 밴 프로필 자동 삭제 " + ("켬" if self.f["chain"]["autoDelete"] else "끔"))
            self._save()
            return {"ok": True, "autoDelete": self.f["chain"]["autoDelete"]}
        if action in ("delete_now", "delete_cancel"):
            login = str(body.get("login") or "")
            d = self.f["delQ"].get(login)
            if not d:
                return {"error": "not waiting for deletion"}
            if action == "delete_cancel":
                del self.f["delQ"][login]
                self._audit(f"프로필 삭제 취소: {login}")
            else:
                d.update(go=True, tries=0)
                d.pop("err", None)
                self.f["issued"].pop("d:" + login, None)
                self._audit(f"프로필 삭제 요청: {login}")
            self._save()
            return {"ok": True}
        return {"error": "unknown action"}

    def hook_action(self, body: dict) -> dict:
        """Discord webhook: {"action": "set", "url"} | "clear" | "test". The URL is write-only: no answer ever contains it."""
        if self.hook is None:
            return {"error": "webhook unavailable"}
        action = body.get("action")
        if action == "set":
            res = self.hook.set_url(body.get("url"))
            if res.get("ok"):
                self._audit("Discord 웹훅 저장")
        elif action == "clear":
            res = self.hook.clear()
            self._audit("Discord 웹훅 삭제")
        elif action == "test":
            res = {"ok": True} if self.hook.send("DASH 웹훅 테스트: 밴 보고가 이 채널로 와요.") else {"error": "no webhook configured"}
        else:
            return {"error": "unknown action"}
        self._save()
        return {**res, "webhook": self.hook.status()}

    def _attention(self, now: int) -> dict:
        roster, out = self.f["roster"], []
        free = self._free_proxies()
        for g in sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"])):
            h = g.get("hold")
            if not h:
                continue
            accts = []
            for login in g["accounts"]:
                ent, a = roster.get(login) or {}, self._acct(login) or {}
                item = {"login": login, "bad": self._acct_bad(login), "state": a.get("state"), "level": a.get("level")}
                if ent.get("bad"):
                    item["banKind"], item["banText"] = ent.get("banKind") or "unknown", ent.get("banText") or ""
                if login in self.f["delQ"]:
                    item["del"] = True
                accts.append(item)
            q = self.f["proxyQ"].get(g["proxy"]) if g["proxy"] else None
            out.append({"id": g["id"], "name": self._gname(g), "t": h.get("t"), "why": h.get("why"), "by": h.get("by"), "accounts": accts,
                        "proxy": g["proxy"], "proxyBad": g["proxy"] in self.f["proxyBad"],
                        "proxyUntil": q["until"] if q and q["until"] > now else None})
        taken = {g["proxy"]: self._gname(g) for g in self.f["groups"] if g["proxy"]}
        quar = [{"proxy": label, "t": q["t"], "until": q["until"], "group": taken.get(label), "by": q.get("by"), "listed": label in self.f["proxyPool"]}
                for label, q in sorted(self.f["proxyQ"].items(), key=lambda kv: kv[1]["until"]) if q["until"] > now]
        dels = [{"login": login, "name": d.get("name"), "t": d.get("t"), "tries": d.get("tries", 0), "go": bool(d.get("go")), "err": d.get("err")}
                for login, d in self.f["delQ"].items()]
        return {"groups": out, "quarantine": quar, "deletes": dels, "autoDelete": bool(self.f["chain"].get("autoDelete")),
                "freeProxies": free[:30], "webhook": self.hook.status() if self.hook is not None else {"set": False, "canStore": False}}

    def _delete_ops(self, pc: int) -> list:
        """At most one "delete" op per call, for a profile whose card shows a PERMA ban (and still does). Never a running profile,
        never when the tower's list does not hold exactly one profile of that name, never one linked to another profile id."""
        now, q = self._now(), self.f["delQ"]
        if not q or not self._prov_gap_ok(now):
            return []
        auto = bool(self.f["chain"].get("autoDelete"))
        for login in list(q):
            d, ent = q[login], self.f["roster"].get(login)
            if not ent or not ent.get("bad") or ent.get("banKind") != "perma":
                del q[login]                                           # no longer (perma) banned / gone: never delete
                continue
            if not (auto or d.get("go")) or d["tries"] >= DEL_MAX_TRY:
                continue
            hit = [p for p in self.f["profiles"] if p["name"].lower() == str(d["name"]).lower()]
            if len(hit) != 1:
                d["err"] = "타워가 읽은 목록에 이 이름의 프로필이 하나가 아니에요" if self.f["profiles"] else "타워가 프로필 목록을 아직 안 보냈어요"
                continue
            prof = hit[0]
            if ent.get("profileId") is not None and ent["profileId"] != prof["id"]:
                d["err"] = "연결된 프로필과 밴이 보인 카드가 달라요 (삭제 안 함)"
                continue
            a = self.farm.s["accounts"].get(str(prof["id"]))
            if prof.get("running") or self._web_running(login, now) or (a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS):
                continue
            rec = self.f["issued"].get("d:" + login)
            if rec and now - rec["t"] < LAUNCH_RETRY_MS:
                continue
            self.f["issued"]["d:" + login] = {"t": now}
            d["tries"] += 1
            d.pop("err", None)
            self.f["prov"]["last"] = now
            return [{"op": "delete", "login": login, "profile": prof["id"], "name": prof["name"]}]
        return []

    def _halt(self, reason: str, now: int) -> None:
        self.f["halt"] = {"on": True, "t": now, "reason": reason}
        self.f["prov"]["on"] = False
        self._audit(f"전체 정지: {reason}")
        self.farm._log("error", f"HALT: {reason}")
        self._say([f"전체 정지: {reason} (모든 클라이언트 종료, 새 실행 중단)"])

    def _ban_watch(self, profs: list, now: int, complete: bool) -> None:
        banned = {f"{p.get('name')}|{p.get('email', '')}" for p in profs if isinstance(p, dict) and p.get("banned")}
        seen = self.f["banSeen"]
        if seen is None:
            if complete:                                # bans that exist when we start watching are not "new"
                self.f["banSeen"] = {k: 0 for k in banned}
            return
        for k in banned:
            seen.setdefault(k, now)
        recent = sum(1 for t in seen.values() if t and now - t < HALT_WINDOW_MS)
        if recent >= HALT_BANS and not self.f["halt"]["on"]:
            self._halt(f"최근 1시간 새 밴 {recent}건", now)

    def halt_set(self, body: dict) -> dict:
        now, h = self._now(), self.f["halt"]
        if body.get("action") == "halt":
            self._halt("수동 정지", now)
        elif body.get("action") == "resume":
            for k, t in (self.f["banSeen"] or {}).items():
                if t:
                    self.f["banSeen"][k] = 0           # acknowledged: these bans must not trigger the stop again
            self.f["halt"] = {"on": False, "t": None, "reason": ""}
            self.f["resumedAt"] = now                  # every seat is due at once now: start them one after another
            self._audit("전체 정지 해제 (현재 밴은 확인한 것으로 처리)")
        else:
            return {"error": "unknown action"}
        self._save()
        return {"ok": True, "halt": self.f["halt"]}

    def _card_name(self, login: str) -> str:
        """The display name of this account's profile card on the Violet site (what the agent looks for / presses Launch on)."""
        ent = self.f["roster"].get(login) or {}
        return ent.get("webName") or ent.get("profName") or login

    def _web_resolve(self, profs: list, complete: bool):
        """Which profile cards belong to which roster login. Returns ({login: {"sure": [cards], "run": card name | None}}, ambiguous).
        A card counts only when it is the single card of its kind for the login: named like the profile we created, named like the
        login, or (old profiles) "<n>-<n>_<login>". A card that carries only a masked e-mail is used when nothing else fits, the read
        was complete, the mask fits this login alone (or this login alone among those on the card's proxy) and no other card fits.
        A card claimed by two logins belongs to nobody."""
        roster = self.f["roster"]
        cards = [p for p in profs[:2000] if isinstance(p, dict) and p.get("name")]
        by_name, by_bare, times = {}, {}, {}
        for p in cards:
            nm = str(p["name"])
            times[nm] = times.get(nm, 0) + 1
            by_name.setdefault(nm.lower(), []).append(p)
            if bare_login(nm) != nm:
                by_bare.setdefault(bare_login(nm).lower(), []).append(p)
        out, claims, unsure = {}, {}, set()
        for login, ent in roster.items():
            tiers = ([by_name.get(str(ent["profName"]).lower())] if ent.get("profName") else []) + [by_name.get(login.lower()), by_bare.get(login.lower())]
            sure = []
            for t in tiers:
                if t and len(t) == 1:
                    if not any(t[0] is x for x in sure):
                        sure.append(t[0])
                elif t:
                    unsure.add(login)
            if sure:
                out[login] = {"sure": sure, "run": None}
                for c in sure:
                    claims[id(c)] = claims.get(id(c), 0) + 1
        for login in list(out):
            keep = [c for c in out[login]["sure"] if claims[id(c)] == 1]
            if keep:
                out[login]["sure"] = keep
            else:
                del out[login]
                unsure.add(login)
        if complete:
            def mask_of(p):
                nm = str(p.get("name") or "")
                return str(p.get("email") or "") or (nm if "**" in nm else "")
            by_domain = {}
            for login in roster:
                if "@" in login:
                    by_domain.setdefault(login.split("@", 1)[1].lower(), []).append(login)
            fits = {}                                   # card -> logins its mask fits
            for p in cards:
                if id(p) in claims:
                    continue
                m = MASK_RE.match(mask_of(p).strip())
                if not m:
                    continue
                for login in by_domain.get(m.group(2).lower(), ()):
                    if mask_match(mask_of(p), login):
                        fits.setdefault(login, []).append(p)
                        p.setdefault("_fit", []).append(login)
            for login, cand in fits.items():
                if login in out or login in unsure:
                    continue
                mine = clean_proxy(roster[login].get("proxy"))
                cand = [p for p in cand if not (mine and clean_proxy(p.get("proxy")) and clean_proxy(p.get("proxy")) != mine)]
                same = [p for p in cand if mine and clean_proxy(p.get("proxy")) == mine]
                pick = None
                if len(cand) == 1 and len(cand[0]["_fit"]) == 1:
                    pick = cand[0]
                elif len(same) == 1 and sum(1 for l in same[0]["_fit"] if clean_proxy(roster[l].get("proxy")) == mine) == 1:
                    pick = same[0]                      # several logins fit the mask, but only this one sits on the card's proxy
                if pick is not None:
                    out[login] = {"sure": [pick], "run": None}
            for p in cards:
                p.pop("_fit", None)
        for login, hit in out.items():                  # the card to press Launch on: only a name that exists once on the page
            nm = str(hit["sure"][0]["name"])
            hit["run"] = nm if times.get(nm) == 1 else None
        return out, len(unsure - set(out))

    def web_sync(self, body: dict) -> dict:
        """What the browser agent read on the Violet site: {"computers": [{"name": "1", "online": bool}],
        "profiles": [{"name", "email", "proxy", "banned", "ban", "pcBadge"}], "complete": bool}. Computers named by a number are the PC
        numbers; a profile card that belongs to a roster login (see _web_resolve) and shows a ban notice marks that account banned
        (and un-marks it again, if the mark came from here)."""
        now = self._now()
        self.f["webSeen"] = now
        done = self._web_px_done(body.get("pxDone"), now)
        if body.get("ask"):                                 # the agent's 5-second look: anything urgent?
            launch = self._take_forced()
            res = {"ok": True, "readNow": bool(self.f["readNow"]), "launch": launch, "proxy": [] if launch else self._web_px_tasks(now)}
            if res["launch"] or res["proxy"] or done:
                self._save()
            return res
        self.f["readNow"] = False
        for k in [k for k, v in self.f["issued"].items() if now - v.get("t", 0) > ISSUED_KEEP_MS]:
            del self.f["issued"][k]
        comps = body.get("computers") if isinstance(body.get("computers"), list) else []
        for c in comps[:200]:
            name = str(c.get("name") or "").strip() if isinstance(c, dict) else ""
            if not name.isdigit() or not 1 <= int(name) <= 999:
                continue
            name = str(int(name))                           # "01" is PC 1
            if c.get("online"):
                self.ensure_pc(int(name))
                self.f["pcs"][name]["web"] = now
            elif name in self.f["pcs"]:
                self.f["pcs"][name]["web"] = None
        profs = body.get("profiles") if isinstance(body.get("profiles"), list) else []
        complete = bool(body.get("complete"))
        self._ban_watch(profs, now, complete)
        roster = self.f["roster"]
        hits, ambiguous = self._web_resolve(profs, complete)
        if complete:
            run = {}
            for p in profs[:2000]:
                if isinstance(p, dict) and p.get("name") and p.get("pcBadge"):
                    m = re.search(r"\d+", str(p["pcBadge"]))
                    run[str(p["name"])] = int(m.group(0)) if m else 0
            self.f["webRun"], self.f["webRunAt"] = run, now
            self.f["webNames"] = sorted({str(p["name"]).lower()[:120] for p in profs[:2000] if isinstance(p, dict) and p.get("name")})
            cnt = {}
            for p in profs[:2000]:
                if isinstance(p, dict) and p.get("name"):
                    k = str(p["name"]).lower()[:120]
                    cnt[k] = cnt.get(k, 0) + 1
            self.f["webDup"] = sorted(k for k, v in cnt.items() if v > 1)      # two cards with one name: the agent never edits those
            for login, ent in roster.items():
                nm = (hits.get(login) or {}).get("run")
                if nm and nm != (ent.get("profName") or login):
                    ent["webName"] = nm                     # an old profile under another name: this is the card to look for
                else:
                    ent.pop("webName", None)
                if self._card_name(login) in run:
                    ent.setdefault("webSince", now)
                    ent.pop("webTry", None)
                else:
                    ent.pop("webSince", None)
        marked = cleared = 0
        fresh = []
        for label in [k for k, q in self.f["proxyQ"].items() if q["until"] <= now]:
            del self.f["proxyQ"][label]                     # quarantine over
        for login, hit in hits.items():
            ent = roster[login]
            banned = [c for c in hit["sure"] if c.get("banned")]
            if banned:
                was = ent.get("banKind")
                ent["banText"] = str(banned[0].get("ban") or "")[:300]
                ent["banKind"] = ban_kind(" ".join(str(c.get("ban") or "") for c in banned))
                ent["banCard"] = str(banned[0]["name"])[:120]      # the card that shows the notice: the only profile a deletion may touch
                if not ent.get("bad"):
                    ent["bad"], ent["badSrc"] = True, "web"
                    marked += 1
                    fresh.append(login)
                elif ent["banKind"] == "perma" and was != "perma":
                    fresh.append(login)                     # known as banned (by hand / as a timed ban), now the site says perma
            elif ent.get("badSrc") == "web" and complete:
                for k in ("bad", "badSrc", "banText", "banKind", "banCard"):
                    ent.pop(k, None)
                cleared += 1
        if fresh:
            self._ban_chain(fresh, now)
        if marked or cleared:
            self._audit(f"Violet 웹 화면: 밴 {marked}개 표시, {cleared}개 해제")
        if marked or cleared or fresh:
            self.assign()
        self._save()
        launch = (self._take_forced() + self.web_launch())[:WEB_LAUNCH_MAX + 10]
        return {"ok": True, "marked": marked, "cleared": cleared, "ambiguous": ambiguous, "launch": launch,
                "proxy": [] if launch else self._web_px_tasks(now)}      # sessions first: proxies only when nothing is to be launched

    def _web_px_tasks(self, now: int) -> list:
        """프록시 적용 handed to the browser agent only where the tower cannot (it picks the proxy in the profile card's Edit form on the
        site): the tower is off, the profile is past the 512 cut of the tower's list, or the tower failed on it twice. Only a proxy Violet already has
        (the agent never types an address or a login), only a card whose name is unique on the site, never a running profile.
        One change goes to one side at a time ("x:<login>" in issued, shared with the tower's proxy ops)."""
        pa = self.f.get("pxApply") or {}
        if self.f["halt"]["on"] or not pa.get("on") or not self.f.get("webSeen") or now - self.f["webSeen"] > WEB_ALIVE_MS:
            return []
        tower_on = bool(self.pm.ctl_seen and now - self.pm.ctl_seen < 60_000)   # the tower goes first; the agent takes what it cannot
        profs = {x["id"]: x for x in self.f["profiles"]}
        by_label = {f"{x['ip']}:{x['port']}": x for x in self.f["proxies"] if not x.get("managed")}
        dup = set(self.f.get("webDup") or [])
        out = []
        for login, ent in self.f["roster"].items():
            label = ent.get("proxyFix")
            prof = profs.get(ent.get("profileId"))
            if not label or prof is None or label not in by_label or label != ent.get("proxy") or self._px_blocked(label):
                continue
            if int(ent.get("pxWebFail") or 0) >= WEB_PX_TRIES or not prof.get("name") or prof["name"].lower() in dup:
                continue
            if ent.get("pxWebT") and now - ent["pxWebT"] < 600_000:
                continue                                               # failed on the site a moment ago
            if tower_on and not prof.get("extra") and int(ent.get("pxTowerFail") or 0) < 2:
                continue                                               # the tower is on and can still do this one
            a = self._acct(login)
            if prof.get("running") or self._web_running(login, now) or (a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS):
                continue
            rec = self.f["issued"].get("x:" + login)
            if rec and now - rec["t"] < LAUNCH_RETRY_MS:
                continue
            self.f["issued"]["x:" + login] = {"t": now, "by": "web"}
            x = by_label[label]
            out.append({"login": login, "profile": prof["name"], "proxy": label, "proxyName": x.get("name") or ""})
            if len(out) >= WEB_PX_MAX:
                break
        return out

    def _web_px_done(self, items, now: int) -> int:
        """The agent's results: [{"login", "proxy", "ok", "error"}]. ok = the card showed the proxy after saving."""
        n = 0
        for it in (items if isinstance(items, list) else [])[:50]:
            if not isinstance(it, dict):
                continue
            login = str(it.get("login") or "")[:120]
            ent = self.f["roster"].get(login)
            if ent is None:
                continue
            n += 1
            if it.get("ok"):
                label = clean_proxy(it.get("proxy"))
                vid = next((x["id"] for x in self.f["proxies"] if f"{x['ip']}:{x['port']}" == label), None)
                for p in self.f["profiles"]:
                    if p["id"] == ent.get("profileId") and vid is not None:
                        p["proxyId"] = vid
                        if p.get("extra"):
                            self.f.setdefault("extraPx", {})[str(p["id"])] = vid
                if ent.get("proxyFix") == label:
                    ent.pop("proxyFix", None)
                ent.pop("pxWebFail", None); ent.pop("pxWebT", None)
                pa = self.f.get("pxApply")
                if pa and pa.get("on"):
                    pa["done"] = int(pa.get("done") or 0) + 1
                self.farm._log("info", f"web agent: proxy {label} on {login}")
            else:
                ent["pxWebFail"], ent["pxWebT"] = int(ent.get("pxWebFail") or 0) + 1, now
                err = str(it.get("error") or "?")[:120]
                (self.f.get("pxApply") or {})["err"] = f"{login}: 웹 에이전트 프록시 실패 {err}"
                self.f["issued"].pop("x:" + login, None) if ent["pxWebFail"] < WEB_PX_TRIES else None
        return n

    def _take_forced(self) -> list:
        now, keep, out = self._now(), [], []
        for x in self.f["forceLaunch"]:
            if now - x["t"] > 600_000 or self.f["halt"]["on"]:
                continue                                   # a request nobody picked up for 10 minutes is stale
            (out if len(out) < 10 else keep).append(x)
        self.f["forceLaunch"] = keep
        return [{"pc": x["pc"], "profile": x["profile"], "login": x["login"], "forced": True} for x in out]

    def _web_run(self, now=None) -> dict:
        """Profile names the site showed as "Active on N" at the last complete read; empty once that read is old (unknown, not "running")."""
        now = now if now is not None else self._now()
        return (self.f.get("webRun") or {}) if now - (self.f.get("webRunAt") or 0) < WEB_ALIVE_MS else {}

    def force_set(self, body: dict) -> dict:
        """Dashboard buttons: {"action": "refresh"} (agent reads again now) or {"logins": [...]} (press Launch now, ignoring the schedule)."""
        if body.get("action") == "refresh":
            self.f["readNow"] = True
            self._save()
            return {"ok": True}
        if self.f["halt"]["on"]:
            return {"error": "halt"}
        now, queued, skipped, running = self._now(), 0, [], []
        run = self._web_run(now)
        if isinstance(body.get("profiles"), list):      # 관리 > 기존 프로필: any Violet profile, on the PC the dashboard names
            pc = self._whole(body.get("pc"), 1, 999)
            if pc is None or str(pc) not in self.f["pcs"]:
                return {"error": "unknown pc"}
            by_id = {p["id"]: p for p in self.f["profiles"]}
            linked = {e["profileId"]: login for login, e in self.f["roster"].items() if e.get("profileId") is not None}
            for raw in body["profiles"][:30]:
                p = by_id.get(self._whole(raw, 0, 10 ** 12))
                if not p or not p.get("name"):
                    skipped.append(str(raw))
                    continue
                login = linked.get(p["id"])
                name, key = (self._card_name(login) if login else p["name"]), login or f"#{p['id']}"
                if name in run or p.get("running"):
                    running.append(name)
                    continue
                if any(x["login"] == key for x in self.f["forceLaunch"]):
                    continue
                self.f["forceLaunch"].append({"pc": pc, "profile": name, "login": key, "t": now})
                self.f["issued"]["w:" + key] = {"t": now}
                queued += 1
            if queued:
                self._audit(f"기존 프로필 켜기: {queued}개 → PC {pc}")
            self._save()
            return {"ok": True, "queued": queued, "skipped": skipped, "running": running}
        logins = body.get("logins") if isinstance(body.get("logins"), list) else []
        for login in [str(x) for x in logins][:30]:
            ent = self.f["roster"].get(login)
            seat = next((k for k, sl in self.f["slots"].items() if login in sl["members"]), None)
            if not ent or not seat:
                skipped.append(login)
                continue
            name = self._card_name(login)
            if name in run:
                running.append(login)
                continue
            if any(x["login"] == login for x in self.f["forceLaunch"]):
                continue
            self.f["forceLaunch"].append({"pc": int(seat.split("-")[0]), "profile": name, "login": login, "t": now})
            self.f["issued"]["w:" + login] = {"t": now}
            queued += 1
        self._save()
        return {"ok": True, "queued": queued, "skipped": skipped, "running": running}

    def _prev_end(self, slot: dict, before: int):
        """End of the last block of this seat that finished at or before `before` (any member)."""
        key = f"{slot['pc']}-{slot['n']}"
        ends = [e for _, _, e in self._seat_windows(slot, before - DAY, before + 1) if e <= before]
        return max(ends) if ends else None

    def _launch_ready(self, login: str, slot: dict, start: int, now: int) -> bool:
        """Load spreading: a seat is not started in the very moment its block opens (or the server came back, or a halt was lifted),
        but a fixed per-account, per-day delay later, and never before the seat's previous client had its time to close."""
        base = max(start, self._boot, self.f.get("resumedAt") or 0)
        prev = self._prev_end(slot, start)
        if prev is not None:
            base = max(base, prev + SPREAD_MAX_MS)
        return now >= base + spread_ms(self.f["seed"], login, base // DAY)

    def _web_hold(self, slot: dict, login: str, run: dict) -> bool:
        """Another account of this seat is still shown active on the site: a session runs one client at a time."""
        return any(self._card_name(m) in run for m in self._seat_others(slot, login))

    def _ctl_hold(self, slot: dict, login: str, now: int) -> bool:
        """Another account of this seat still has a reporting client (it is closing): wait, a session runs one client at a time."""
        for m in self._seat_others(slot, login):
            a = self._acct(m)
            if a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS:
                return True
        return False

    def web_launch(self) -> list:
        """Profiles the browser agent should start by pressing Launch on that computer's page: the scheduled account of each seat,
        not banned, not already running (the site shows "Active on N", or its controller reports), not while another account of
        the same seat is still active, each one after its own spreading delay. Dealt round the PCs: at most WEB_LAUNCH_PER_PC per PC and
        WEB_LAUNCH_MAX in all per report, and the PC the round starts with moves on every time (no PC is always last)."""
        now, out = self._now(), []
        if self.f["halt"]["on"]:
            return out
        run = self._web_run(now)
        fs = self.f.get("fast")
        only = fs["seat"] if fs and fs.get("only") and fs["t0"] <= now < fs["until"] else None
        keys = sorted(self.f["pcs"], key=int)
        if keys:
            self._web_rr = (getattr(self, "_web_rr", -1) + 1) % len(keys)
            keys = keys[self._web_rr:] + keys[:self._web_rr]
        per = []
        for key in keys:
            info, pc, mine = self.f["pcs"][key], int(key), []
            per.append(mine)
            if not (info.get("web") and now - info["web"] < WEB_ALIVE_MS):
                continue
            if not LAUNCH_VIA_WEB and info.get("lastSeen") and now - info["lastSeen"] < ALIVE_MS:
                continue                                          # a tower runs there and launches by itself
            for slot in self._pc_slots(pc):
                if only and f"{slot['pc']}-{slot['n']}" != only:
                    continue                                      # 시험 교대 "this seat only": no other seat is started meanwhile
                loc = self._locate(slot, now)
                if not loc["cur"]:
                    continue
                login = self._turn(slot, now, loc["cur"])         # the block's account, or the one that plays in its place today
                ent = self.f["roster"].get(login) if login else None
                a = self._acct(login) if login else None
                if not ent or ent.get("bad") or (a is not None and not self._runnable(a)):     # no farm record yet = never started = NEW
                    continue
                if a is not None and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS:
                    ent.pop("webTry", None)                       # its controller reports: it runs
                    continue
                name = self._card_name(login)
                if name in run or self._web_hold(slot, login, run) or self._ctl_hold(slot, login, now):
                    continue
                if not self._launch_ready(login, slot, loc["cur"]["start"], now):
                    continue
                rec = self.f["issued"].get("w:" + login)
                tries = int(ent.get("webTry") or 0)
                if rec and now - rec["t"] < (LAUNCH_RETRY_MS if tries < WEB_TRY_ALERT else WEB_RETRY_SLOW_MS):
                    continue
                mine.append((ent, tries, {"pc": pc, "profile": name, "login": login}))
                if len(mine) >= WEB_LAUNCH_PER_PC:
                    break
        for i in range(WEB_LAUNCH_PER_PC):                        # deal them round the PCs; only what is handed out counts as issued
            for mine in per:
                if i < len(mine) and len(out) < WEB_LAUNCH_MAX:
                    ent, tries, item = mine[i]
                    self.f["issued"]["w:" + item["login"]] = {"t": now}
                    ent["webTry"] = tries + 1                     # cleared when the site shows it active
                    out.append(item)
        return out

    # -------- undo (one step), audit log, layout export / import
    # -------- 집결 (gather): every worker game goes to one channel + map
    @staticmethod
    def _whole(value, lo: int, hi: int):
        """A whole number lo..hi from a JSON number or a string of digits; anything else (true, 1.5, "38a") is None."""
        if isinstance(value, bool):
            return None
        if isinstance(value, float) and value == int(value):
            value = int(value)
        if isinstance(value, str) and re.fullmatch(r"\d{1,12}", value.strip()):
            value = int(value.strip())
        return value if isinstance(value, int) and lo <= value <= hi else None

    def gather_set(self, body: dict) -> dict:
        g, now = self.f["gather"], self._now()
        if body.get("action") == "start":
            follow = body.get("follow") is True               # 타워 따라가기: the target is wherever the tower game stands
            if follow:
                tw = self._tower if self._tower and now - self._tower["t"] < ALIVE_MS else None
                ch, mp = (tw["ch"], tw["map"]) if tw else (g["channel"], None)      # no tower position yet: workers keep their normal work until it reports
            else:
                ch, mp = self._whole(body.get("channel"), 1, GATHER_CH_MAX), self._whole(body.get("map"), 1, GATHER_MAP_MAX)
                if ch is None:
                    return {"error": "bad channel"}
                if mp is None:
                    return {"error": "bad map"}
            if self.f["halt"]["on"]:
                return {"error": "halt"}
            label = re.sub(r"[\x00-\x1f]", " ", str(body.get("label") or "")).strip()[:60]
            g.update(on=True, follow=follow, channel=ch, map=mp, label=label, t=now)      # a new start replaces the old target: one target at a time
            self._gst = {}
            self._audit("집결 시작: 타워 따라가기" + (f" → 채널 {ch} · 맵 {mp}" if mp else " (타워 위치 대기)") if follow else
                        f"집결 시작: 채널 {ch} · 맵 {mp}" + (f" ({label})" if label else ""))
        elif body.get("action") == "release":
            if g["on"]:
                self._audit("집결 해제")
            g["on"] = False
            self._gst = {}
        else:
            return {"error": "unknown action"}
        self._save()
        return {"ok": True, "gather": dict(g)}

    def _note_where(self, aid: str, body: dict, pc: int, now: int) -> None:
        """Channel and map a worker reported (heartbeat / hello). Kept in memory only; a game that is not on a map has no position."""
        if aid not in self.farm.s["accounts"] or not body.get("stage") or body.get("role") == "tower":
            return
        ch, mp = self._whole(body.get("ch"), 0, 10_000), self._whole(body.get("map"), 0, GATHER_MAP_MAX)
        if body["stage"] != "FIELD" or (ch is None and mp is None):
            self._where.pop(aid, None)
            return
        name = body.get("mapName")
        self._where[aid] = {"t": now, "pc": pc, "ch": ch, "map": mp, "stage": "FIELD",
                            "mapName": re.sub(r"[\x00-\x1f]", " ", name)[:60] if isinstance(name, str) and name else None,
                            "char": str(body["charName"])[:64] if isinstance(body.get("charName"), str) else None}

    def _note_tower(self, body: dict, pc: int, now: int) -> None:
        """The tower game reports its own channel / map (role = "tower"): 집결 can follow it. Between two maps the last position stays."""
        if body.get("role") != "tower" or body.get("stage") != "FIELD":
            return
        ch, mp = self._whole(body.get("ch"), 0, GATHER_CH_MAX), self._whole(body.get("map"), 1, GATHER_MAP_MAX)
        if ch is None or mp is None:
            return
        name, char = body.get("mapName"), body.get("charName")
        self._tower = {"t": now, "pc": pc, "ch": ch, "map": mp, "x": self._coord(body.get("x")), "y": self._coord(body.get("y")),
                       "mapName": re.sub(r"[\x00-\x1f]", " ", name)[:60] if isinstance(name, str) and name else None,
                       "char": re.sub(r"[\x00-\x1f]", " ", char)[:64] if isinstance(char, str) and char else None}
        g = self.f["gather"]
        if g["on"] and g.get("follow") and (g["channel"], g["map"]) != (ch, mp):
            g.update(channel=ch, map=mp, t=now)          # a new target: the workers are spread out again
            self._gst = {}
            self._audit(f"집결: 타워가 옮겨감 → 채널 {ch} · 맵 {mp}")

    def _reply(self, out: dict, body: dict) -> dict:
        """What rides on every answer to a controller: the tower gets "loot" while a drop transfer runs (it picks up what lies at
        its feet); a game that reports its bag is told when the server wants it again and which ids / names to count."""
        if body.get("role") == "tower":
            x = self._xfer
            if x and x.get("kind", "drop") == "drop" and (x["on"] or self._now() - (x["end"] or 0) < 20_000):      # (a little longer: the last drops are still on the ground)
                out["loot"] = True
        aid = body.get("account") if body.get("account") is not None else body.get("current")
        try:
            ctl = int(body.get("ctl") or 0)
        except (TypeError, ValueError):
            ctl = 0
        if aid is not None and ctl >= HOLD_CTL:
            want = self.hold.wants_inv(str(aid), self._now())
            if want:
                out["wantInv"] = True            # 보유 현황: the server has no bag of this game (a restart, a new game, a changed list)
            if want or body.get("event") is None:
                out["invIds"] = self.hold.extra_ids()      # ... and which ids to count besides the scrolls (with every hello: once a minute)
                if ctl >= NAMES_CTL:
                    out["invNames"] = self.hold.extra_names()   # ... and the items wanted by name whose id no game has shown yet
        return out

    def _note_hold(self, aid: str, body: dict, now: int) -> None:
        """보유 현황: the meso / bag a controller reported. A game that is no account of the dashboard and no tower is not counted."""
        if body.get("role") == "tower":
            return self.hold.note(aid, body, "tower", "타워", now)
        a = self.farm.s["accounts"].get(aid)
        login = self._pc_login(aid) or (a["name"] if a else "")
        if login:
            self.hold.note(aid, body, "worker", login, now)
        m = body.get("meso")
        if a is not None and isinstance(m, int) and not isinstance(m, bool) and 0 <= m < 10 ** 13:
            self.farm.note_meso(a, m)

    def items_set(self, body: dict) -> dict:
        with self.farm._lock:
            out = self.hold.action(body)
            self.touch()
            return out

    # -------- 드롭 이전: a worker stands on the tower's spot and drops the named items; the tower picks them up.
    # Official SDK only: core.inventory.change_slot_position(tab, pos, 0, count) drops, core.input.loot() picks up, map:get_players()
    # says who else is on the map. A dropped item can be taken by anyone, so nothing is dropped while a character that is not one of
    # our own reporting games stands on the map. Items only: the SDK has no function that drops meso.
    @staticmethod
    def _coord(v):
        return int(v) if isinstance(v, (int, float)) and not isinstance(v, bool) and -10_000_000 < v < 10_000_000 else None

    def _own_chars(self, now: int) -> list:
        """Character names of every game that reports to this server right now (workers + tower): the only ones allowed on the map."""
        names = {w["char"] for w in self._where.values() if w.get("char") and now - w["t"] < ALIVE_MS}
        if self._tower and self._tower.get("char") and now - self._tower["t"] < ALIVE_MS:
            names.add(self._tower["char"])
        return sorted(names)[:300]

    def _tower_spot(self, now: int):
        tw = self._tower if self._tower and now - self._tower["t"] < ALIVE_MS else None
        if not tw or not tw.get("char"):
            return None, "tower_unknown"
        if tw.get("x") is None or tw.get("y") is None:
            return None, "tower_old"                          # the tower script is older than CTL 5: it does not say where it stands
        return tw, None

    def _on_tower_map(self, aid: str, tw: dict, now: int):
        w = self._where.get(aid)
        if not w or now - w["t"] >= ALIVE_MS or not w.get("char"):
            return None, "worker_unknown"
        if (w["ch"], w["map"]) != (tw["ch"], tw["map"]):
            return None, "not_same_map"
        return w, None

    def _xfer_items(self, raw) -> list | None:
        items = []
        for v in (raw if isinstance(raw, list) else [])[:XFER_MAX_ITEMS + 1]:
            n = self._whole(v, 1, 99_999_999)
            if n is None:
                return None
            if n not in items:
                items.append(n)
        return items if 0 < len(items) <= XFER_MAX_ITEMS else None

    def _xfer_start(self, aid: str, items: list, tw: dict, w: dict, now: int, kind: str = "drop", keep: int = 0) -> None:
        login = self._pc_login(aid) or self.farm.s["accounts"][aid]["name"]
        self._xfer = {"on": True, "t": now, "aid": aid, "login": login, "char": w["char"], "target": tw["char"], "items": items,
                      "kind": kind, "keep": keep, "st": "sent", "why": "", "n": 0, "drops": 0, "end": None}
        self._audit(f"드롭 이전 시작: {login} → {tw['char']} (아이템 {len(items)}종)" if kind == "drop" else f"메소 이전 시작: {login} → {tw['char']}의 상점 ({keep} 남김)")

    def _xfer_ended(self, now: int) -> None:
        """A single transfer is over: in a batch, note it and start the next worker still on the tower's map."""
        q, x = self._xq, self._xfer
        if not q or not q["on"]:
            return
        if x and x["aid"] == q.get("cur"):
            q["res"].append({"login": x["login"], "st": x["st"], "why": x["why"], "n": x["n"]})
            q["cur"] = None
        tw, why = self._tower_spot(now)
        while q["i"] < len(q["aids"]):
            aid = q["aids"][q["i"]]
            q["i"] += 1
            w, why2 = self._on_tower_map(aid, tw, now) if tw else (None, why)
            if w is None:
                q["res"].append({"login": self._pc_login(aid) or aid, "st": "skipped", "why": why2, "n": 0})
                continue
            if q.get("only") == "complete" and (self.farm.s["accounts"].get(aid) or {}).get("state") != "COMPLETE":
                q["res"].append({"login": self._pc_login(aid) or aid, "st": "skipped", "why": "not_complete", "n": 0})
                continue
            q["cur"] = aid
            self._xfer_start(aid, q["items"], tw, w, now, q.get("kind", "drop"), q.get("keep", 0))
            return
        q.update(on=False, end=now)
        self._audit(f"일괄 이전 끝: {len(q['res'])}명 · 아이템 {sum(r['n'] for r in q['res'])}개")

    def _xfer_tick(self, now: int) -> None:
        x = self._xfer
        if x and x["on"] and now - x["t"] > XFER_MAX_MS:     # a worker that stopped reporting ends here too
            x.update(on=False, st="timeout", end=now)
            self._xfer_ended(now)

    def xfer_set(self, body: dict) -> dict:
        now, x, act = self._now(), self._xfer, body.get("action")
        if act == "stop":
            if self._xq and self._xq["on"]:
                self._xq.update(on=False, end=now)
            if x and x["on"]:
                x.update(on=False, st="stopped", end=now)
            self._audit("드롭 이전 중단")
            return {"ok": True}
        if act not in ("start", "batch"):
            return {"error": "unknown action"}
        kind = "meso" if body.get("kind") == "meso" else "drop"
        keep = self._whole(body.get("keep") if body.get("keep") is not None else 0, 0, 10 ** 13)
        if keep is None:
            return {"error": "bad keep"}
        if act == "start":
            aid = str(body.get("aid"))
            if aid not in self.farm.s["accounts"]:
                return {"error": "no such account"}
        if kind == "meso":
            items = []                                       # 메소 이전: nothing is dropped; the worker buys from the tower's shop
        elif act == "start":
            items = self._xfer_items(body.get("items"))
        else:
            items = self._xfer_items(body["items"]) if body.get("items") else self._xfer_items(self.hold.it["watch"][:XFER_MAX_ITEMS])
        if items is None:
            return {"error": "bad items"}
        if self.f["halt"]["on"]:
            return {"error": "halt"}
        if (x and x["on"] and now - x["t"] < XFER_MAX_MS) or (self._xq and self._xq["on"]):
            return {"error": "busy"}
        tw, why = self._tower_spot(now)
        if not tw:
            return {"error": why}
        if act == "start":
            w, why = self._on_tower_map(aid, tw, now)
            if not w:
                return {"error": why}
            self._xq = None
            self._xfer_start(aid, items, tw, w, now, kind, keep)
            return {"ok": True}
        only = "complete" if body.get("only") == "complete" else None
        aids = sorted((a for a in self._where if a in self.farm.s["accounts"] and self._on_tower_map(a, tw, now)[0]
                       and self._where[a]["char"] != tw["char"]
                       and (only is None or self.farm.s["accounts"][a].get("state") == "COMPLETE")), key=lambda a: (len(a), a))
        if not aids:
            return {"error": "no_workers"}
        self._xq = {"on": True, "t": now, "aids": aids, "i": 0, "cur": None, "items": items, "kind": kind, "keep": keep, "only": only, "res": [], "end": None}
        self._audit(f"일괄 {'메소' if kind == 'meso' else '드롭'} 이전 시작: 워커 {len(aids)}명 → {tw['char']}")
        self._xfer_ended(now)
        return {"ok": True, "workers": len(aids)}

    def _xfer_cmd(self, aid: str, cmd: dict, body: dict, now: int):
        x = self._xfer
        if not x or not x["on"] or x["aid"] != aid:
            return None
        if now - x["t"] > XFER_MAX_MS:
            x.update(on=False, st="timeout", end=now)
            self._xfer_ended(now)
            return None
        held = isinstance(cmd, dict) and cmd.get("action") == "idle" and cmd.get("reason") == "hold"
        if not isinstance(cmd, dict) or (cmd.get("action") not in ("level", "rest", "gather") and not held) or (body.get("stage") or "") != "FIELD":
            return None
        try:
            ctl = int(body.get("ctl") or 0)
        except (TypeError, ValueError):
            ctl = 0
        if ctl < (SHOP_CTL if x.get("kind") == "meso" else XFER_CTL):
            x.update(on=False, st="old", end=now)
            self._xfer_ended(now)
            return None
        tw = self._tower if self._tower and now - self._tower["t"] < ALIVE_MS else None
        if not tw or tw.get("x") is None or tw.get("y") is None:
            x["st"], x["why"] = "wait", "tower"                # the tower stopped reporting: nothing is dropped where nobody picks it up
            return None
        if x.get("kind") == "meso":
            return {"action": "shopxfer", "id": x["t"], "target": tw["char"], "ch": tw["ch"], "map": tw["map"], "keep": x.get("keep", 0)}
        return {"action": "dropxfer", "id": x["t"], "items": x["items"], "x": tw["x"], "y": tw["y"], "ch": tw["ch"], "map": tw["map"], "allow": self._own_chars(now)}

    def _note_xfer(self, aid: str, body: dict, now: int) -> None:
        x, r = self._xfer, body.get("xfer")
        if not x or x["aid"] != aid or not isinstance(r, dict) or r.get("id") != x["t"]:
            return
        x["st"] = re.sub(r"[^a-z_]", "", str(r.get("st") or ""))[:20] or x["st"]
        x["why"] = re.sub(r"[\x00-\x1f]", " ", str(r.get("why") or ""))[:60]
        for key in ("n", "drops"):
            v = self._whole(r.get(key), 0, 10 ** 13)
            if v is not None:
                x[key] = v
        if x["on"] and x["st"] in ("done", "failed"):
            x.update(on=False, end=now)
            what = f"메소 {x['n']} / 구매 {x['drops']}번" if x.get("kind") == "meso" else f"아이템 {x['n']}개 / {x['drops']}번"
            self._audit(f"{'메소' if x.get('kind') == 'meso' else '드롭'} 이전 끝: {x['login']} · {x['st']}" + (f" ({x['why']})" if x["why"] else "") + f" · {what}")
            self._xfer_ended(now)

    def _xfer_view(self, now: int):
        self._xfer_tick(now)
        x, q = self._xfer, self._xq
        out = dict({k: x[k] for k in ("on", "login", "char", "target", "items", "st", "why", "n", "drops", "t", "end")}, kind=x.get("kind", "drop"), keep=x.get("keep", 0)) if x else None
        if q and out is not None:
            out = dict(out, items=x["items"][:12], nItems=len(x["items"]))
        if q:
            out = dict(out or {}, batch={"on": q["on"], "kind": q.get("kind", "drop"), "total": len(q["aids"]), "done": len(q["res"]), "items": len(q["items"]),
                                         "res": q["res"][-40:], "t": q["t"], "end": q["end"],
                                         "moved": sum(r["n"] for r in q["res"])})
        return out

    def hold_set(self, body: dict) -> dict:
        """수동 시험: for some minutes no game is told to close (not_seated / off_shift / daily_cap / an ERROR account: a game started
        by hand to try a script stays on), and a seated account plays even off its turn. Ends by itself: rotation needs those closes.
        The mass-ban stop still closes."""
        m = self._whole(body.get("minutes"), 0, HOLD_MAX_MIN)
        if m is None:
            return {"error": "bad minutes"}
        now = self._now()
        self._hold_until = self.f["holdUntil"] = now + m * 60_000 if m else 0
        self._save()
        self._audit(f"수동 시험 켬: {m}분 동안 종료 명령을 보내지 않아요" if m else "수동 시험 끔")
        return {"ok": True, "hold": self._hold_left(now)}

    def fast_set(self, body: dict) -> dict:
        """시험 교대: {"seat": "1-1", "minutes": 5..60, "only": bool} - that seat plays blocks of `minutes`, member A first, then B,
        C, A ... for at most FAST_MAX_MS (the off-turn game closes and the next one is launched, as at a real shift change, with the
        same spreading delays); only = no other seat is launched meanwhile. minutes 0 = off (the seat's own plan again)."""
        now = self._now()
        m = self._whole(body.get("minutes"), 0, FAST_MAX_MIN)
        if m is None or (m and m < FAST_MIN_MIN):
            return {"error": "bad minutes"}
        old = self.f.get("fast")
        if not m:
            self.f["fast"] = None
            if old:
                self._loc.pop(old.get("seat"), None)
                self._audit(f"시험 교대 끔: 세션 {old.get('seat')}")
            self._save()
            return {"ok": True}
        seat = str(body.get("seat") or "")
        if seat not in self.f["slots"]:
            return {"error": "no such seat"}
        if old:
            self._loc.pop(old.get("seat"), None)
        self.f["fast"] = {"seat": seat, "ms": m * 60_000, "t0": now, "until": now + FAST_MAX_MS, "only": bool(body.get("only", True))}
        self._loc.pop(seat, None)
        self._save()
        self._audit(f"시험 교대 켬: 세션 {seat}, {m}분씩 A → B → C" + (" (이 세션만 켜요)" if self.f["fast"]["only"] else ""))
        return {"ok": True, "fast": self._fast_view(seat, now)}

    def _fast_view(self, key: str, now: int):
        fs = self._fast(key, now)
        return {"min": fs["ms"] // 60_000, "left": fs["until"] - now, "only": bool(fs.get("only"))} if fs else None

    def _pc_login(self, aid: str):
        """Roster login of a Violet profile id, or None."""
        return next((lg for lg, e in self.f["roster"].items() if str(e.get("profileId")) == aid), None)

    def _hold_left(self, now: int) -> int:
        return max(0, self._hold_until - now)

    def _gather_cmd(self, aid: str, cmd: dict, body: dict) -> dict:
        """While 집결 is on, a worker that would level or rest in the field goes to the target instead. Everything that closes or
        holds a client (halt, finish, off shift, idle) keeps its command, and so does a game that still has to reach its character."""
        g, now = self.f["gather"], self._now()
        a = self.farm.s["accounts"].get(aid)
        xf = self._xfer_cmd(aid, cmd, body, now)
        if xf is not None:                               # 드롭 이전: the worker stands on the tower's spot and drops
            return xf
        held = isinstance(cmd, dict) and cmd.get("action") == "idle" and cmd.get("reason") == "hold"    # 수동 시험: a game started by hand
        if not g["on"] or g.get("map") is None or a is None or not isinstance(cmd, dict) or (cmd.get("action") not in ("level", "rest") and not held):
            self._gst.pop(aid, None)
            return cmd

        def put(st, why=""):
            self._gst[aid] = {"t": now, "st": st, "why": why}

        try:
            ctl = int(body.get("ctl") or 0)
        except (TypeError, ValueError):
            ctl = 0
        if ctl < GATHER_CTL:
            put("old")                                   # an older controller script does not know the action: it keeps its normal command
            return cmd
        w, prev, stage = self._where.get(aid), self._gst.get(aid), body.get("stage") or a.get("stage")
        if stage != "FIELD" or cmd.get("needCreate") or not w:
            if (prev and prev["st"] in ("sent", "channel", "moving", "arrived", "failed") and not cmd.get("needCreate")
                    and stage in ("LOADING", "INTER_STAGE", "UNKNOWN")):
                put(prev["st"], prev["why"])             # between two maps / channels: the command stays, the worker waits for the field
                return {"action": "gather", "channel": g["channel"], "map": g["map"], "id": g["t"]}
            put("wait", "not_field")                     # login / character select: the normal command brings it back in first
            return cmd
        want = cmd.get("charName")
        if want and (w.get("char") or "").lower() != str(want).lower():
            put("wait", "character")                     # first the right character (the normal command does that)
            return cmd
        if now < g["t"] + spread_ms(self.f["seed"], a["name"], g["t"], 0, GATHER_SPREAD_MS):
            put("wait", "turn")                          # load spreading: not every game changes channel in the same second
            return cmd
        if w.get("ch") == g["channel"] and w.get("map") == g["map"]:
            put("arrived")
        else:
            r = body.get("gather")
            if isinstance(r, dict) and r.get("id") == g["t"] and r.get("st") in ("channel", "moving", "wait", "failed"):
                put(r["st"], re.sub(r"[^a-z_]", "", str(r.get("why") or ""))[:40])
            else:
                put(prev["st"], prev["why"]) if prev and prev["st"] in ("channel", "moving", "failed") else put("sent")
        return {"action": "gather", "channel": g["channel"], "map": g["map"], "id": g["t"]}

    def _gather_view(self, now: int) -> dict:
        g = self.f["gather"]
        for store in (self._where, self._gst):
            for k in [k for k, v in store.items() if now - v["t"] > WHERE_KEEP_MS]:
                del store[k]
        by_pid = {str(e["profileId"]): login for login, e in self.f["roster"].items() if e.get("profileId") is not None}
        rows, arrived, total = [], 0, 0
        for aid in sorted(set(self._where) | set(self._gst), key=lambda x: (len(x), x)):
            a = self.farm.s["accounts"].get(aid)
            w, s = self._where.get(aid), self._gst.get(aid)
            if not a or not a.get("lastSeen") or now - a["lastSeen"] >= ALIVE_MS:
                continue
            live = s if s and g["on"] and now - s["t"] < ALIVE_MS else None
            if live:
                total += 1
                arrived += live["st"] == "arrived"
            w = w if w and now - w["t"] < ALIVE_MS else None
            if not w and not live:
                continue
            slot, _ = self._find_member(by_pid.get(aid) or a["name"])
            rows.append({"aid": aid, "login": by_pid.get(aid) or a["name"], "pc": a.get("pc"), "seat": f"{slot['pc']}-{slot['n']}" if slot else None,
                         "char": (w or {}).get("char") or a.get("charName"), "ch": (w or {}).get("ch"), "map": (w or {}).get("map"),
                         "mapName": (w or {}).get("mapName"), "st": live["st"] if live else None, "why": live["why"] if live else ""})
        tw = self._tower
        tower = ({"ch": tw["ch"], "map": tw["map"], "mapName": tw["mapName"], "char": tw["char"], "pc": tw["pc"], "age": now - tw["t"]}
                 if tw and now - tw["t"] < WHERE_KEEP_MS else None)
        return {"on": g["on"], "follow": bool(g.get("follow")), "channel": g["channel"], "map": g["map"], "label": g["label"], "t": g["t"], "chMax": GATHER_CH_MAX,
                "arrived": arrived, "total": total, "n": len(rows), "workers": rows[:300], "tower": tower, "xfer": self._xfer_view(now), "hold": self._hold_left(now)}

    def _audit(self, msg: str) -> None:
        log = self.f["audit"]
        log.append({"t": self._now(), "msg": msg})
        if len(log) > MAX_AUDIT:
            del log[: len(log) - MAX_AUDIT]

    def _snapshot(self, label: str) -> None:
        keys = ("roster", "order", "proxyPool", "proxyBad", "groups", "groupMode")
        data = json.loads(json.dumps({k: self.f[k] for k in keys}))
        data["seats"] = {k: [s.get("group"), list(s["members"])] for k, s in self.f["slots"].items()}
        self.f["undo"] = {"t": self._now(), "label": label, "data": data}

    def _undo_live(self):
        u = self.f.get("undo")
        if u and self._now() - u["t"] > UNDO_MS:
            self.f["undo"] = u = None
        return u

    def undo(self, body: dict | None = None) -> dict:
        u = self._undo_live()
        if not u:
            return {"error": "nothing to undo"}
        data = u["data"]
        marks = {login: {k: e[k] for k in BAN_KEYS if k in e} for login, e in self.f["roster"].items() if e.get("bad")}
        px_bad = dict(self.f["proxyBad"])
        for k in ("roster", "order", "proxyPool", "proxyBad", "groups", "groupMode"):
            self.f[k] = data[k]
        for login, m in marks.items():                # a ban is taken off only by 밴 해제, never by going back to an older layout
            if login in self.f["roster"]:
                self.f["roster"][login].update(m)
        for label, v in px_bad.items():
            if label in self.f["proxyPool"]:
                self.f["proxyBad"].setdefault(label, v)
        for key, (gid, members) in data["seats"].items():
            if key in self.f["slots"]:
                self.f["slots"][key]["group"], self.f["slots"][key]["members"] = gid, members
        self.f["undo"] = None
        self._audit(f"되돌리기: {u['label']}")
        self._match()
        self.assign()
        self._save()
        return {"ok": True, "label": u["label"]}

    def export_layout(self) -> dict:
        """Account ids and proxy host:port only: nothing secret is stored here, so nothing secret can be exported."""
        with self.farm._lock:
            roster = self.f["roster"]
            return {"v": 1, "exportedAt": self._now(),
                    "accounts": [x for x in self.f["order"] if x in roster],
                    "accountBad": [x for x in self.f["order"] if x in roster and roster[x].get("bad")],
                    "proxies": list(self.f["proxyPool"]), "proxyBad": [p for p in self.f["proxyPool"] if p in self.f["proxyBad"]],
                    "groups": [{"bundle": g["bundle"], "n": g["n"], "accounts": list(g["accounts"]), "proxy": g["proxy"], **({"hold": True} if g.get("hold") else {})}
                               for g in self.f["groups"]]}

    def import_layout(self, body: dict) -> dict:
        lay = body.get("layout")
        if not isinstance(lay, dict) or lay.get("v") != 1 or not all(isinstance(lay.get(k), list) for k in ("accounts", "proxies", "groups")):
            return {"error": "not a layout file"}
        accounts = []
        for x in lay["accounts"][:MAX_ROSTER]:
            login = str(x or "").strip()[:120]
            if login and login not in accounts:
                accounts.append(login)
        pool = []
        for x in lay["proxies"][:MAX_ROSTER]:
            label = clean_proxy(x)
            if label and label not in pool:
                pool.append(label)
        aset, pset, seen_a, seen_p, names, groups = set(accounts), set(pool), set(), set(), set(), []
        for i, g in enumerate(lay["groups"][:MAX_GROUPS]):
            try:
                bundle, n = int(g["bundle"]), int(g["n"])
                members = [str(x) for x in g["accounts"]][:PER_SLOT]
                proxy = clean_proxy(g.get("proxy"))
            except (KeyError, TypeError, ValueError):
                return {"error": f"bad group #{i + 1}"}
            if (bundle, n) in names or bundle < 1 or n < 1 or not members or any(m not in aset or m in seen_a for m in members) or (proxy and (proxy not in pset or proxy in seen_p)):
                return {"error": f"bad group #{i + 1}"}
            names.add((bundle, n)); seen_a.update(members)
            if proxy:
                seen_p.add(proxy)
            groups.append({"id": i + 1, "bundle": bundle, "n": n, "accounts": members, "proxy": proxy,
                           **({"hold": {"t": self._now(), "by": None, "proxy": proxy, "why": "import"}} if g.get("hold") else {})})
        self._snapshot("배치 가져오기")
        old = self.f["roster"]
        bad = {str(x) for x in lay.get("accountBad") or []}
        self.f["roster"] = {}
        for login in accounts:
            ent = old.get(login) or {"login": login, "proxy": "", "profileId": None, "match": "none"}
            ent["proxy"] = ""
            if login in bad:                          # a layout adds ban marks; the ones already here stay (밴 해제 takes them off)
                ent["bad"] = True
            self.f["roster"][login] = ent
        self.f["order"] = accounts
        self.f["proxyPool"] = pool
        self.f["proxyBad"] = {**{p: v for p, v in self.f["proxyBad"].items() if p in pset},
                              **{p: {"t": self._now()} for p in (clean_proxy(x) for x in lay.get("proxyBad") or []) if p in pset and p not in self.f["proxyBad"]}}
        self.f["groups"] = groups
        for g in groups:
            self._set_group_proxy(g, g["proxy"])
        self.f["groupsUsed"] = bool(groups) or bool(self.f.get("groupsUsed"))
        self._mode()
        for slot in self.f["slots"].values():
            slot["group"], slot["members"] = None, [None] * PER_SLOT
        self._audit(f"배치 가져오기: 계정 {len(accounts)} · 프록시 {len(pool)} · 그룹 {len(groups)}")
        self._match()
        self.assign()
        self._save()
        return {"ok": True, "accounts": len(accounts), "proxies": len(pool), "groups": len(groups)}

    def set_pc(self, body: dict) -> dict:
        try:
            pc = int(body.get("pc"))
        except (TypeError, ValueError):
            return {"error": "bad pc"}
        if not 1 <= pc <= 999:
            return {"error": "pc must be 1..999"}
        if body.get("action") == "delete":
            self.f["pcs"].pop(str(pc), None)
            self._rebuild_slots()
            self.farm._log("info", f"PC{pc} removed")
        else:
            try:
                sessions = int(body.get("sessions"))
            except (TypeError, ValueError):
                return {"error": "bad sessions"}
            if not 0 <= sessions <= 100:
                return {"error": "sessions must be 0..100"}
            self.ensure_pc(pc, sessions)
            self.farm._log("info", f"PC{pc}: {sessions} sessions")
        self._save()
        return {"ok": True}

    def import_roster(self, body: dict) -> dict:
        entries = body.get("accounts")
        if not isinstance(entries, list):
            return {"error": "accounts must be a list"}
        roster, order = self.f["roster"], self.f["order"]
        incoming, added, updated = [], 0, 0
        for e in entries[:MAX_ROSTER]:
            if not isinstance(e, dict):
                continue
            login = str(e.get("id") or "").strip()[:120]     # passwords arrive only through secrets_import()
            if not login or login in incoming:
                continue
            incoming.append(login)
            has_proxy = "proxy" in e
            proxy = clean_proxy(e.get("proxy"))
            if login in roster:
                if has_proxy and roster[login].get("proxy") != proxy:
                    roster[login]["proxy"] = proxy
                    updated += 1
            else:
                roster[login] = {"login": login, "proxy": proxy, "profileId": None, "match": "none"}
                order.append(login)
                added += 1
        removed = 0
        if body.get("mode") == "replace":
            gone = [login for login in roster if login not in incoming]
            if gone:
                self._snapshot(f"목록에 없는 계정 삭제 {len(gone)}개")
                self._drop_accounts(gone)
                removed = len(gone)
        self._match()
        self._mode()
        self.assign()
        self.farm._log("info", f"import: {added} added, {updated} updated, {removed} removed")
        if added or removed:
            self._audit(f"계정 등록: 새 계정 {added} · 삭제 {removed} (총 {len(self.f['roster'])})")
        self._save()
        return {"ok": True, "added": added, "updated": updated, "removed": removed, "total": len(roster)}

    def set_proxy_pool(self, body: dict) -> dict:
        if body.get("from") == "violet":       # the proxies already on the Violet account (web menu: Proxies); Violet keeps their logins
            if not self.f["proxies"]:
                return {"error": "no violet proxy list"}
            body = {"proxies": [f"{x['ip']}:{x['port']}" for x in self.f["proxies"] if not x.get("managed")], "mode": "add"}
        items = body.get("proxies")
        if not isinstance(items, list):
            return {"error": "proxies must be a list"}
        labels = []
        for raw in items[:2000]:
            label = clean_proxy(raw)
            if label and label not in labels:
                labels.append(label)
        pool, mode = self.f["proxyPool"], body.get("mode")
        before = len(pool)
        if mode in ("replace", "remove"):
            gone = [p for p in pool if (p not in labels) == (mode == "replace")]
            if gone:
                self._snapshot(f"프록시 삭제 {len(gone)}개")
                self._drop_proxies(gone)
        if mode != "remove":
            pool.extend(p for p in labels if p not in pool)
        if len(pool) != before:
            self._audit(f"프록시 등록: {before} → {len(pool)}개")
        self.assign()
        self._save()
        return {"ok": True, "added": max(0, len(pool) - before), "total": len(pool)}

    # -------- credentials (option B): stored encrypted, write-only, used to create Violet profiles
    def secrets_export(self, body: dict, export_key: str | None) -> dict:
        """The stored accounts as "id:password" lines, for the owner's own backup. Guarded by a SEPARATE key (EXPORT_KEY, set in the
        service variables): the dashboard token alone, which the logo unlock hands out, never opens this. No key configured = disabled.
        Five wrong keys in 15 minutes lock it for the rest of that window. The passwords are never written to a log or the audit
        trail (only that an export happened and how many lines)."""
        if not self.sec or not self.sec.ready:
            return {"error": "secret store unavailable"}
        if not export_key:
            return {"error": "export_disabled"}
        now = self._now()
        fails = [t for t in getattr(self, "_exp_fail", []) if now - t < 15 * 60_000]
        self._exp_fail = fails
        if len(fails) >= 5:
            return {"error": "locked"}
        given = str(body.get("key") or "")
        if not hmac.compare_digest(given.encode("utf-8"), export_key.encode("utf-8")):
            fails.append(now)
            return {"error": "bad_key"}
        self._exp_fail = []
        lines = [f"{login}:{rec.get('pw', '')}" for login, rec in self.sec.data["accounts"].items() if rec.get("pw")]
        self._audit(f"저장된 계정 {len(lines)}개 내보내기")
        return {"ok": True, "count": len(lines), "text": "\n".join(lines) + ("\n" if lines else "")}

    def secrets_import(self, body: dict) -> dict:
        """Records [{id, pw, og, ogpw, proxy: {ip, port, user, pw}}]. Registers the account and the proxy label
        in the roster/pool exactly like the plain import does, and keeps the passwords in the secret store only."""
        if not self.sec or not self.sec.ready:
            return {"error": "secret store unavailable: " + ((self.sec.error if self.sec else None) or "not configured")}
        entries = body.get("accounts")
        if not isinstance(entries, list):
            return {"error": "accounts must be a list"}
        accts, proxies, roster_in, labels = [], [], [], []
        for e in entries[:MAX_ROSTER]:
            if not isinstance(e, dict):
                continue
            login = str(e.get("id") or "").strip()[:120]
            if not login:
                continue
            px = e.get("proxy") if isinstance(e.get("proxy"), dict) else {}
            label = clean_proxy(f"{str(px.get('ip') or '').strip()}:{str(px.get('port') or '').strip()}") if px.get("ip") else ""
            accts.append({"id": login, "pw": e.get("pw"), "og": e.get("og"), "ogpw": e.get("ogpw")})
            item = {"id": login}
            if label:
                item["proxy"] = label
                labels.append(label)
                proxies.append({"label": label, "user": px.get("user"), "pw": px.get("pw")})
            roster_in.append(item)
        for px in (body.get("proxies") if isinstance(body.get("proxies"), list) else [])[:2000]:
            if isinstance(px, dict):
                label = clean_proxy(f"{str(px.get('ip') or '').strip()}:{str(px.get('port') or '').strip()}")
                if label:
                    labels.append(label)
                    proxies.append({"label": label, "user": px.get("user"), "pw": px.get("pw")})
        res = self.sec.put(accts, proxies)
        if "error" in res:
            return res
        r1 = self.import_roster({"accounts": roster_in, "mode": "add"})
        r2 = self.set_proxy_pool({"proxies": labels, "mode": "add"}) if labels else {"added": 0}
        self._audit(f"비밀번호 저장: 계정 {res['accounts']} · 프록시 {res['proxies']}")
        return {"ok": True, "stored": res["accounts"], "storedProxies": res["proxies"],
                "added": r1.get("added", 0), "proxiesAdded": r2.get("added", 0), "total": r1.get("total", 0), "poolTotal": len(self.f["proxyPool"])}

    def prov_set(self, body: dict) -> dict:
        p = self.f["prov"]
        if body.get("action") == "stop":
            p["on"], p["left"], p["armed"] = False, 0, False
            self._audit("프로필 생성 중지")
        elif body.get("action") == "start":
            try:
                pc, count = int(body.get("pc")), int(body.get("count"))
            except (TypeError, ValueError):
                return {"error": "bad pc/count"}
            kind = body.get("type")
            if pc < 1 or not 1 <= count <= 500 or kind not in ("socks5", "http"):
                return {"error": "pc >= 1, count 1..500, type socks5|http"}
            if not self.sec or not self.sec.ready:
                return {"error": "secret store unavailable"}
            if not self.f["groups"]:
                return {"error": "no groups: make groups first (profiles are created per group)"}
            p.update(on=True, pc=pc, type=kind, left=count, cur=None, err="", settings=str(body.get("settings") or "").strip()[:100],
                     armed=True)         # armed: PC / proxy type / settings profile are chosen, so refilled groups may get their profiles later
            for ent in self.f["roster"].values():
                ent.pop("provTry", None)
            self._audit(f"프로필 생성 시작: PC{pc} · 그룹 {count}개 · {kind}")
        else:
            return {"error": "unknown action"}
        self._save()
        return {"ok": True}

    def _prov_status(self) -> dict:
        p, now = self.f["prov"], self._now()
        recent = [t for t in p["times"] if now - t < 3_600_000]
        waiting = sum(1 for g in self.f["groups"] for l in g["accounts"]
                      if self.f["roster"].get(l, {}).get("profileId") is None and self.sec and self.sec.account_credentials(l))
        return {"on": p["on"], "armed": bool(p.get("armed")), "auto": bool(self.f.get("autoRefill")), "refill": len(p.get("refill") or []),
                "fix": sum(1 for e in self.f["roster"].values() if e.get("proxyFix")),
                "pc": p["pc"], "type": p["type"], "settings": p.get("settings", ""), "left": p["left"], "done": p["done"],
                "agentToken": bool(self.agent_token), "hour": len(recent), "hourMax": PROV_PER_HOUR, "settingsList": list(self.farm.s.get("profiles") or [])[:200], "waiting": waiting, "groups": len(self.f["groups"]), "err": p["err"],
                "store": self.sec.counts() if self.sec else {"ready": False, "error": "not configured", "accounts": 0, "proxies": 0}}

    def _prov_gap_ok(self, now: int) -> bool:
        """Load spreading for profile / proxy requests: the next one goes out 15..75 s after the last (the gap differs every time)."""
        last = self.f["prov"].get("last") or 0
        return now - last >= spread_ms(self.f["seed"], "prov", last, PROV_GAP_MIN_MS, PROV_GAP_MAX_MS)

    def _prov_name(self, g: dict, login: str) -> str:
        """"<bundle>-<n>-A|B|C" by the account's place in its group. Decided once per account and then kept (a retry must find its
        own earlier profile). A name that another account or any profile seen in Violet already uses is never taken: the controller
        treats an existing profile of that name as "already created", which would tie this login to somebody else's profile."""
        ent = self.f["roster"][login]
        if ent.get("provName"):
            return ent["provName"]
        used = {str(e[k]).lower() for l, e in self.f["roster"].items() if l != login for k in ("profName", "provName") if e.get(k)}
        used |= {str(p["name"]).lower() for p in self.f["profiles"]} | set(self.f.get("webNames") or [])
        base, idx = self._gname(g), g["accounts"].index(login)
        name = next((n for n in (f"{base}-{chr(65 + i)}" for i in [idx] + [j for j in range(26) if j != idx]) if n.lower() not in used), f"{base}-{login}"[:100])
        ent["provName"] = name
        return name

    def _create_ops(self, pc: int) -> list:
        """At most one profile creation per call. Work goes group by group: a group's accounts (that have stored credentials and no
        Violet profile yet) are created one after another, named "<bundle>-<n>-A|B|C", with the group's proxy. `left` counts groups.
        Groups refilled by autoRefill come first and do not count against `left`; they are served whenever provisioning is armed
        (started once and not stopped). Violet allows 30 profile creates per hour and 500 profiles per account; we hand out
        PROV_PER_HOUR, never two within PROV_GAP_MIN_MS."""
        p, now = self.f["prov"], self._now()
        auto = bool(self.f.get("autoRefill") and p.get("armed") and p.get("refill"))
        if self.f["halt"]["on"] or not (p["on"] or auto) or p["pc"] != pc or not self.sec or not self.sec.ready:
            return []
        p["times"] = [t for t in p["times"] if now - t < 3_600_000]
        if len(p["times"]) >= PROV_PER_HOUR or not self._prov_gap_ok(now):
            return []
        if len(self.f["profiles"]) >= PROV_MAX_PROFILES:
            p["on"], p["armed"], p["err"] = False, False, f"프로필 {len(self.f['profiles'])}개: 계정당 500개 한도 근처라 중지"
            return []
        groups = sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"]))
        by_id = {g["id"]: g for g in groups}

        def todo(g):                      # accounts of the group that still need a profile
            if self._group_state(g) != "ok":
                return []                 # held by the ban chain, a banned account, its proxy banned / in quarantine, short, no proxy:
                                          # no profile is made for it (a banned account's profile got made with a banned proxy, 2026-12-08)
            return [login for login in g["accounts"] if (ent := self.f["roster"].get(login)) and ent.get("profileId") is None
                    and not self._acct_bad(login) and not self._px_blocked(g.get("proxy") or ent.get("proxy") or "")
                    and ent.get("match") != "ambiguous"       # its profile may already exist (masked email fits more than one): never a second one
                    and int(ent.get("provTry") or 0) < PROV_MAX_TRY and self.sec.account_credentials(login)]

        def pending(g):                   # ... and were not asked for a moment ago
            return [login for login in todo(g) if not ((rec := self.f["issued"].get("c:" + login)) and now - rec["t"] < LAUNCH_RETRY_MS)]

        p["refill"] = [gid for gid in p.get("refill") or [] if gid in by_id and todo(by_id[gid])]
        cur = by_id.get(p.get("cur"))
        if cur is not None and not todo(cur):
            cur = p["cur"] = None
        target = cur if cur is not None and pending(cur) else None
        waiting = cur is not None and target is None                  # the current group still has an unanswered request
        if target is None and p.get("armed"):
            for gid in p["refill"]:
                if pending(by_id[gid]):
                    target = by_id[gid]
                    break
            waiting = waiting or (target is None and bool(p["refill"]))
        if target is None and cur is None and p["on"] and p["left"] > 0:
            target = next((g for g in groups if pending(g)), None)
            if target:
                p["cur"], p["left"] = target["id"], p["left"] - 1
        if not target:
            if p["on"] and not waiting:
                p["on"], p["err"] = False, ("완료" if p["left"] <= 0 else "생성할 그룹 없음 (비밀번호가 저장된 미연결 계정이 있는 정상 그룹이 없음 · 밴 · 격리 · 멈춘 그룹은 건너뜀)")
            return []
        login = pending(target)[0]
        ent, cred = self.f["roster"][login], self.sec.account_credentials(login)
        op = {"op": "create", "login": login, "email": login, "password": cred["pw"], "name": self._prov_name(target, login)}
        if p.get("settings"):
            op["settings"] = p["settings"]          # settings profile NAME; the controller looks its id up (core.profiles.list)
        label = target.get("proxy") or ent.get("proxy")
        if label:
            op["proxy"] = self._proxy_payload(label)
        self.f["issued"]["c:" + login] = {"t": now, "name": op["name"]}
        ent["provTry"] = int(ent.get("provTry") or 0) + 1
        p["times"].append(now)
        p["last"] = now
        return [op]

    def _proxy_payload(self, label: str) -> dict:
        host, _, port = label.rpartition(":")
        cred = (self.sec.proxy_credentials(label) if self.sec else None) or {}
        return {"ip": host, "port": int(port), "type": self.f["prov"]["type"], "user": cred.get("user", ""), "pw": cred.get("pw", "")}

    # -------- 프록시 적용: profiles that already exist (e.g. made on the Violet site from the account bank) get their group's proxy
    def pxapply_set(self, body: dict) -> dict:
        a = self.f.setdefault("pxApply", {"on": False})
        if body.get("action") == "stop":
            a["on"] = False
            self._audit("프록시 적용 중지")
        elif body.get("action") == "start":
            try:
                pc = int(body.get("pc"))
            except (TypeError, ValueError):
                return {"error": "bad pc/count"}
            kind = body.get("type")
            if pc < 1 or kind not in ("socks5", "http"):
                return {"error": "pc >= 1, count 1..500, type socks5|http"}
            if not self.f["groups"]:
                return {"error": "no groups: make groups first (profiles are created per group)"}
            a.update(on=True, pc=pc, type=kind, t=self._now(), done=0, err="")
            self._mark_pxfix()
            self._audit(f"프록시 적용 시작: PC{pc} · {kind} · {sum(1 for e in self.f['roster'].values() if e.get('proxyFix'))}개")
        else:
            return {"error": "unknown action"}
        self._save()
        return {"ok": True}

    def _mark_pxfix(self) -> None:
        """Every linked group member whose Violet profile does not carry the group's proxy gets proxyFix (pushed by _proxy_ops)."""
        profs = {x["id"]: x for x in self.f["profiles"]}
        labels = {x["id"]: f"{x['ip']}:{x['port']}" for x in self.f["proxies"]}
        for g in self.f["groups"]:
            if not g.get("proxy") or self._px_blocked(g["proxy"]):
                continue
            for login in g["accounts"]:
                ent = self.f["roster"].get(login)
                prof = profs.get((ent or {}).get("profileId"))
                if ent is not None and prof is not None and labels.get(prof.get("proxyId")) != g["proxy"]:
                    ent["proxyFix"] = g["proxy"]

    def _pxapply_view(self) -> dict:
        a = self.f.get("pxApply") or {"on": False}
        profs = {x["id"]: x for x in self.f["profiles"]}
        labels = {x["id"]: f"{x['ip']}:{x['port']}" for x in self.f["proxies"]}
        members = [(l, g["proxy"]) for g in self.f["groups"] for l in g["accounts"]]
        linked = [(l, px) for l, px in members if (self.f["roster"].get(l) or {}).get("profileId") in profs]
        ok = sum(1 for l, px in linked if px and labels.get(profs[self.f["roster"][l]["profileId"]].get("proxyId")) == px)
        return {"on": bool(a.get("on")), "pc": a.get("pc"), "type": a.get("type"), "members": len(members), "linked": len(linked), "ok": ok,
                "left": sum(1 for l, _ in linked if self.f["roster"][l].get("proxyFix")), "inViolet": len(self.f["proxies"]),
                "missing": len({px for _, px in members if px and px not in set(labels.values())}), "err": a.get("err", ""),
                "web": bool(self.f.get("webSeen") and self._now() - self.f["webSeen"] < WEB_ALIVE_MS)}

    def _proxy_ops(self, pc: int) -> list:
        """A group's proxy is not (yet) on its existing Violet profiles - replaced by hand / autoRefill, or 프록시 적용 for profiles made
        elsewhere: hand the tower one "proxy" op at a time (create_proxy if Violet does not have it yet, then update the profile).
        Only while provisioning or 프록시 적용 is armed on that PC (the proxy type was chosen there), never for a running profile.
        An update with a proxy Violet already has goes out every PXSET_GAP; one that needs a new Violet proxy keeps the creation pace."""
        p, now = self.f["prov"], self._now()
        pa = self.f.get("pxApply") or {}
        on = (p.get("armed") and p["pc"] == pc) or (pa.get("on") and pa.get("pc") == pc)
        if self.f["halt"]["on"] or not on or not self.sec or not self.sec.ready:
            return []
        if pa.get("on") and pa.get("pc") == pc and now - (pa.get("marked") or 0) > 60_000:
            pa["marked"] = now
            self._mark_pxfix()                                         # profiles linked later (the tower's list grows) join in
        last = pa.get("last") or 0
        quick_ok = now - last >= spread_ms(self.f["seed"], "pxset", last, PXSET_GAP_MIN_MS, PXSET_GAP_MAX_MS)
        slow_ok = self._prov_gap_ok(now) and len([t for t in p["times"] if now - t < 3_600_000]) < PROV_PER_HOUR
        if not quick_ok:
            return []
        profs = {x["id"]: x for x in self.f["profiles"]}
        labels = {x["id"]: f"{x['ip']}:{x['port']}" for x in self.f["proxies"]}
        have = set(labels.values())
        for login, ent in self.f["roster"].items():
            label = ent.get("proxyFix")
            if not label:
                continue
            prof = profs.get(ent.get("profileId"))
            if label != ent.get("proxy") or self._px_blocked(label) or label not in self.f["proxyPool"]:
                ent.pop("proxyFix", None)                              # replaced again / gone: nothing to push any more
                continue
            if prof is None:
                continue                                               # not linked (yet): we do not know which profile to change
            if labels.get(prof.get("proxyId")) == label:
                ent.pop("proxyFix", None)                              # Violet already shows the new proxy on it
                continue
            a = self._acct(login)
            if prof.get("running") or self._web_running(login, now) or (a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS):
                continue
            rec = self.f["issued"].get("x:" + login)
            if rec and now - rec["t"] < LAUNCH_RETRY_MS:
                continue
            if label not in have and not slow_ok:
                continue                                               # needs a new Violet proxy: at the creation pace only
            self.f["issued"]["x:" + login] = {"t": now}
            pa["last"] = now
            if label not in have:
                p["last"] = now
                p["times"].append(now)
            payload = self._proxy_payload(label)
            if pa.get("on") and pa.get("pc") == pc and pa.get("type"):
                payload["type"] = pa["type"]
            return [{"op": "proxy", "login": login, "profile": prof["id"], "proxy": payload}]
        return []

    def roster_action(self, body: dict) -> dict:
        login = str(body.get("login") or "")
        if login not in self.f["roster"]:
            return {"error": "unknown account"}
        if body.get("action") == "remove":
            self._snapshot("계정 삭제 1개")
            self._drop_accounts([login])
            self._audit(f"계정 삭제: {login}")
            self._mode()
        elif body.get("action") == "set_proxy":
            if self.f["groupMode"] and any(login in g["accounts"] for g in self.f["groups"]):
                return {"error": "proxy comes from the group"}
            label = clean_proxy(body.get("proxy"))
            if label and label not in self.f["proxyPool"]:
                return {"error": "proxy is not in the list"}
            self.f["roster"][login]["proxy"] = label
        else:
            return {"error": "unknown action"}
        self.assign()
        self._save()
        return {"ok": True}

    def _match(self) -> None:
        tp = set(self.f["towerPids"])
        profs = [p for p in self.f["profiles"] if p["id"] not in tp]      # the tower's own profile is not an account (also not through its masked name)
        ids = {p["id"] for p in profs}
        taken = {e["profileId"] for e in self.f["roster"].values() if e.get("profileId") in ids}
        by_name, masked = {}, []            # indexed once: a 600 x 600 scan on every hello was the slowest part of a report
        for p in profs:
            by_name.setdefault(p["name"].lower(), []).append(p)
            if bare_login(p["name"]) != p["name"]:
                by_name.setdefault(bare_login(p["name"]).lower(), []).append(p)
            if "***" in p["name"]:
                masked.append(p)
        for login in self.f["order"]:
            ent = self.f["roster"].get(login)
            if not ent:
                continue
            if ent.get("profileId") in ids or ent.get("pidOnly"):     # a profile-only entry keeps its profile even past a cut (512) list
                ent["match"] = "ok"
                continue
            ent["profileId"] = None
            found = ([p for p in by_name.get((ent.get("profName") or "").lower(), ()) if p["id"] not in taken] if ent.get("profName") else []) \
                or ([p for p in by_name.get(login.lower(), ()) if p["id"] not in taken]
                     or [p for p in masked if p["id"] not in taken and mask_match(p["name"], login)])
            if len(found) == 1:
                ent["profileId"], ent["match"] = found[0]["id"], "ok"
                taken.add(found[0]["id"])
            else:
                ent["match"] = "ambiguous" if found else "none"
        self._merge_pid_only()

    def _merge_pid_only(self) -> None:
        """One game account, one entry: a bank account added later whose login fits exactly one profile-only entry (the profile's
        original name, a masked email) takes that entry's place, its profile and its group seat. Two that fit = left alone, never guessed."""
        holders = [(l, e) for l, e in self.f["roster"].items() if e.get("pidOnly")]
        if not holders:
            return
        for login in list(self.f["order"]):
            ent = self.f["roster"].get(login)
            if not ent or ent.get("pidOnly") or ent.get("match") == "ok":
                continue
            fit = [(l, e) for l, e in holders if l in self.f["roster"] and (e.get("maskName") or "").lower() == login.lower()
                   or ("***" in (e.get("maskName") or "") and mask_match(e["maskName"], login))]
            fit = [x for x in fit if x[0] in self.f["roster"]]
            if len(fit) > 1:
                ent["match"] = "ambiguous"
            if len(fit) != 1:
                continue
            old, oe = fit[0]
            for k in ("profileId", "proxy", "proxyFix"):
                if oe.get(k) is not None:
                    ent[k] = oe[k]
            ent["match"] = "ok"
            for g in self.f["groups"]:
                g["accounts"] = [login if x == old else x for x in g["accounts"]]
            for slot in self.f["slots"].values():
                slot["members"] = [login if x == old else x for x in slot["members"]]
            if login in self.f["order"]:
                self.f["order"].remove(login)
            self.f["order"][self.f["order"].index(old)] = login
            del self.f["roster"][old]
            holders = [(l, e) for l, e in holders if l != old]
            self._audit(f"중복 정리: {old} → {login}")

    # -------- controller API
    def _ingest(self, body: dict) -> int:
        """The PC a request comes from. A tower (and a worker of the old kind) says its PC number. A worker without one (PC_ID = -1,
        the worker files) is placed by the seat of its account: the server itself decided which PC's group that account plays in.
        0 = not placed (an account that has no seat): such a game is still counted and answered, but it is on no PC."""
        raw = body.get("pc")
        if raw is None and (body.get("account") is not None or body.get("current") is not None):
            pc = self._pc_of_account(body.get("account") if body.get("account") is not None else body.get("current"))
            if pc:
                self.f["pcs"][str(pc)]["lastSeen"] = self._now()
            return pc
        try:
            pc = int(raw)
        except (TypeError, ValueError):
            raise ValueError("pc is required")
        if not 1 <= pc <= 999:
            raise ValueError("pc must be 1..999")
        self.ensure_pc(pc)
        self.f["pcs"][str(pc)]["lastSeen"] = self._now()
        return pc

    def _pc_of_account(self, aid) -> int:
        """Violet profile id -> the PC of the seat (group slot) its account plays in; else the PC it was last placed on; else 0."""
        now = self._now()
        if self._pid_login is None or now - self._pid_login[0] > PID_MAP_TTL_MS:
            self._pid_login = (now, {str(e["profileId"]): login for login, e in self.f["roster"].items() if e.get("profileId") is not None})
        login = self._pid_login[1].get(str(aid))
        slot = (self._find_member(login)[0] or self._fill_slot(login, leaving=True)) if login else None
        if slot is not None and slot["pc"] in self._by_pc_ids():
            return slot["pc"]
        a = self.farm.s["accounts"].get(str(aid))
        last = a.get("pc") if a else None
        return last if isinstance(last, int) and str(last) in self.f["pcs"] else 0

    def _by_pc_ids(self) -> set:
        return {int(k) for k in self.f["pcs"]}

    def _gets_ops(self, body: dict) -> bool:
        """Profile / proxy / delete / launch requests go to the tower, or to a controller that told its PC number (older workers).
        A worker without a PC number never gets one."""
        return body.get("pc") is not None or body.get("role") == "tower"

    def _preflight(self, now: int) -> list:
        """시작 전 점검: what must be in place before the groups run. Each row {k, ok, text}; ok None = optional, not a blocker."""
        f, st = self.f, self.farm.s["settings"]
        groups = f["groups"]
        tower_on = bool(self.pm.ctl_seen and now - self.pm.ctl_seen < 60_000)
        tctl = int(f.get("towerCtl") or 0)
        seats = sum(int(p.get("sessions") or 0) for p in f["pcs"].values())
        names = {str(x).lower() for x in self.farm.s.get("profiles") or []}
        jobs = [c for c in self.farm.s["classes"] if c not in (st.get("excluded") or [])]
        need = [self.farm._create_profile_for(c) for c in jobs] + [self.farm._profile_for(c) for c in jobs]
        missing = [x for x in need if x and x.lower() not in names]
        members = [m for g in groups for m in g["accounts"] if m]
        unlinked = sum(1 for m in members if f["roster"].get(m, {}).get("profileId") is None)
        vpx = {f"{x['ip']}:{x['port']}" for x in f["proxies"]}
        nopx = sum(1 for g in groups if not g.get("proxy"))
        notin = sum(1 for g in groups if g.get("proxy") and g["proxy"] not in vpx)
        label = {x["id"]: f"{x['ip']}:{x['port']}" for x in f["proxies"]}
        prof = {p["id"]: p for p in f["profiles"]}
        pend = 0                                           # a profile that does not carry its group's proxy yet (as Violet's list shows it)
        for g in groups:
            for m in g["accounts"]:
                p = prof.get(f["roster"].get(m, {}).get("profileId")) if m else None
                if p is not None and g.get("proxy") and label.get(p.get("proxyId")) != g["proxy"]:
                    pend += 1
        agent = self._agent_state(now)
        rows = [
            {"k": "halt", "ok": not f["halt"]["on"], "text": "전체 정지 아님" if not f["halt"]["on"] else "전체 정지 중이에요"},
            {"k": "tower", "ok": tower_on and tctl >= EXTRA_CTL,
             "text": "타워 켜짐 · 스크립트 최신" if tower_on and tctl >= EXTRA_CTL else "타워가 꺼져 있어요" if not tower_on else "타워 스크립트가 옛 버전이에요 (v0.7.2로 교체)"},
            {"k": "agent", "ok": agent == "on", "text": "웹 에이전트 연결됨" if agent == "on" else "웹 에이전트가 꺼져 있어요 (세션을 켤 수 없어요)"},
            {"k": "groups", "ok": bool(groups), "text": f"그룹 {len(groups)}개" if groups else "그룹이 없어요"},
            {"k": "seats", "ok": bool(groups) and seats >= len(groups),
             "text": f"세션 {seats}개 ≥ 그룹 {len(groups)}개" if seats >= len(groups) else f"세션이 모자라요: 세션 {seats}개 < 그룹 {len(groups)}개 (스케줄 › PC · 세션)"},
            {"k": "linked", "ok": bool(members) and not unlinked,
             "text": "그룹 계정이 모두 프로필과 연결됨" if not unlinked else f"프로필과 연결 안 된 그룹 계정 {unlinked}개"},
            {"k": "proxy", "ok": bool(groups) and not (nopx or notin or pend),
             "text": "그룹 프록시가 모두 달림" if not (nopx or notin or pend) else
                     " · ".join(x for x in (f"프록시 없는 그룹 {nopx}개" if nopx else "", f"Violet에 없는 프록시 {notin}개" if notin else "",
                                            f"그룹 프록시가 아직 안 달린 프로필 {pend}개 (PROFILE › 계정 › 적용 시작)" if pend else "") if x)},
            {"k": "profiles", "ok": bool(names) and not missing,
             "text": "생성 · 육성 프로필 있음 (" + ", ".join(need) + ")" if names and not missing else
                     "설정 프로필 목록을 아직 못 받았어요 (타워를 켜 주세요)" if not names else "설정 프로필이 없어요: " + ", ".join(missing)},
            {"k": "quests", "ok": True if st.get("runQuests") else None,
             "text": f"21 run 퀘스트 ID {len(st['runQuests'])}개" if st.get("runQuests") else "21 run 퀘스트 ID가 비어 있어요 (레벨만 봐요)"},
        ]
        return rows

    def _tower_pid(self, body: dict) -> None:
        """A game that says role = "tower" is remembered by its profile id (never an account); a worker file started in that profile later undoes it."""
        cur = body.get("current")
        if isinstance(cur, bool) or not isinstance(cur, (int, float)):
            return
        cur, tp = int(cur), self.f["towerPids"]
        if body.get("role") == "tower":
            try:
                self.f["towerCtl"] = int(body.get("ctl") or 0)
            except (TypeError, ValueError):
                pass
            if cur not in tp and len(tp) < 20:
                tp.append(cur)
        elif cur in tp:
            tp.remove(cur)

    @staticmethod
    def _tower_cmd(body: dict, cmd_fn):
        return (lambda aid: {"action": "idle", "reason": "tower"}) if body.get("role") == "tower" else cmd_fn

    def hello(self, body: dict, trusted: bool = True) -> dict:
        """trusted = False: the caller holds only the dashboard token while a separate controller token is configured. It still
        gets its command, but never an op that carries a password (create / proxy)."""
        with self.farm._lock:
            pc = self._ingest(body)
            self._tower_pid(body)
            profs = []
            for p in (body.get("profiles") or [])[:MAX_PROFILES]:
                if isinstance(p, dict) and isinstance(p.get("id"), (int, float)):
                    ent = {"id": int(p["id"]), "name": str(p.get("name") or "")[:120],
                           "running": bool(p.get("running")),
                           "proxyId": int(p["proxyId"]) if isinstance(p.get("proxyId"), (int, float)) else None}
                    if isinstance(p.get("game"), str):                     # "gms" | "classic" (controllers before v2 do not send it)
                        ent["game"] = p["game"][:20]
                        ent["settingsId"] = int(p["settingsId"]) if isinstance(p.get("settingsId"), (int, float)) else None
                    profs.append(ent)
            got_list = bool(profs or body.get("profiles") == [])
            if got_list and body.get("profilesCut") and isinstance(body.get("profilesExtra"), list):
                have, xp = {p["id"] for p in profs}, self.f.setdefault("extraPx", {})
                for p in body["profilesExtra"][:MAX_PROFILES]:      # past Violet's 512 cut, named by the tower's saved accounts list
                    if isinstance(p, dict) and isinstance(p.get("id"), (int, float)) and int(p["id"]) not in have:
                        pid = int(p["id"])
                        profs.append({"id": pid, "name": str(p.get("name") or "")[:120], "running": bool(p.get("running")),
                                      "proxyId": xp.get(str(pid)), "game": "classic", "settingsId": None, "extra": True})
                        have.add(pid)
            if got_list:
                self.f["profiles"] = profs
                self.f["profilesCut"] = bool(body.get("profilesCut"))
            if isinstance(body.get("settingsList"), list):                 # settings profiles with their ids (core.profiles.list)
                self.f["settingsList"] = [{"id": int(x["id"]), "name": str(x.get("name") or "")[:100]} for x in body["settingsList"][:500]
                                          if isinstance(x, dict) and isinstance(x.get("id"), (int, float))]
            proxies = []
            for p in (body.get("proxies") or [])[:MAX_PROFILES]:
                if isinstance(p, dict) and isinstance(p.get("id"), (int, float)):
                    proxies.append({"id": int(p["id"]), "name": str(p.get("name") or "")[:100],
                                    "ip": str(p.get("ip") or "")[:100], "port": int(p.get("port") or 0),
                                    **({"managed": True} if p.get("managed") is True else {})})    # a Violet proxy: only for its own game account
            if proxies or body.get("proxies") == []:
                self.f["proxies"] = proxies
            self._match()
            ctl = self.pm.seen(body, self._now())
            if got_list and ctl:                                           # (a list from an older controller lacks game / settings ids)
                self.pm.on_list(self._now())
            self.assign()
            accounts = [{"id": str(e["profileId"]), "name": login} for login, e in self.f["roster"].items()
                        if e.get("profileId") is not None]
            current = body.get("current")
            farm_body = {"current": current, "accounts": accounts, "classes": body.get("classes"),
                         "stage": body.get("stage"), "level": body.get("level"), "profiles": body.get("settingsProfiles")}
            if current is not None:
                a = self.farm.s["accounts"].get(str(current))
                if a is not None:
                    if pc:
                        a["pc"] = pc
                    self._tick_play(a, self._now())
            self._note_tower(body, pc, self._now())
            if current is not None:
                self._note_where(str(current), body, pc, self._now())
                self._note_xfer(str(current), body, self._now())
                self._note_hold(str(current), body, self._now())
            res = self.farm.hello(farm_body, decide=self._tower_cmd(body, lambda aid: self._gather_cmd(aid, self._decide(aid, pc), body)))
            if current is not None and str(current) in self.farm.s["accounts"]:
                if pc:
                    self.farm.s["accounts"][str(current)]["pc"] = pc
            self._save()
            return self._reply({"cmd": res["cmd"], "ops": self._ops(pc, trusted, ctl) if self._gets_ops(body) else []}, body)

    def report(self, body: dict, trusted: bool = True) -> dict:
        with self.farm._lock:
            pc = self._ingest(body)
            aid = str(body["account"]) if body.get("account") is not None else None
            if aid in self.farm.s["accounts"]:
                if pc:
                    self.farm.s["accounts"][aid]["pc"] = pc
                self._tick_play(self.farm.s["accounts"][aid], self._now())
            if body.get("event") == "op_result":
                self._op_result(pc, body)
            self._note_tower(body, pc, self._now())
            if aid is not None:
                self._note_where(aid, body, pc, self._now())
                self._note_xfer(aid, body, self._now())
                self._note_hold(aid, body, self._now())
                self._note_refused(aid, body, self._now())
            res = self.farm.report(body, decide=self._tower_cmd(body, lambda x: self._gather_cmd(x, self._decide(x, pc), body)))
            self._save()
            return self._reply({"cmd": res["cmd"], "ops": self._ops(pc, trusted, self.pm.seen(body, self._now())) if self._gets_ops(body) else []}, body)

    def _note_refused(self, aid: str, body: dict, now: int) -> None:
        """The game refused an account at character select (worker: login_refused). Counted per PROXY, not against the account:
        REFUSE_HOLD within REFUSE_WINDOW_MS stop its group (hold, why "refused") so its seat goes on with the next group and nobody
        keeps knocking on the same IP; the admin swaps the proxy (or takes it as banned) and resumes."""
        if body.get("event") != "error" or body.get("code") != "login_refused":
            return
        login = self._pc_login(aid)
        ent = self.f["roster"].get(login) if login else None
        label = (ent or {}).get("proxy") or ""
        if not label:
            return
        rec = self.f.setdefault("pxRefuse", {})
        hits = [h for h in rec.get(label) or [] if now - h[0] < REFUSE_WINDOW_MS] + [[now, login]]
        rec[label] = hits[-20:]
        self.farm._log("warn", f"게임 입장 거부: {login} (프록시 {label}, 최근 30분 {len(hits)}번)", aid)
        if len(hits) < REFUSE_HOLD:
            return
        rec[label] = []
        for g in self.f["groups"]:
            if g["proxy"] == label and not g.get("hold"):
                g["hold"] = {"t": now, "by": None, "proxy": label, "why": "refused"}
                self._audit(f"그룹 {self._gname(g)}: 프록시 {label} 에서 게임 입장이 {len(hits)}번 거부돼 멈춤 (프록시 교체 또는 밴 표시 뒤 재개)")
                self._say([f"⚠️ 그룹 {self._gname(g)}: 프록시 {label} 에서 캐릭터 선택 뒤 게임 입장이 {len(hits)}번 거부됐어요. 그룹을 멈췄어요."])
        self._after_groups()

    def _op_result(self, pc: int, body: dict) -> None:
        ok = bool(body.get("ok"))
        if body.get("op") == "update":
            return self.pm.result(pc, body, self._now())
        if body.get("op") == "proxy":
            login = str(body.get("login") or "")[:120]
            ent = self.f["roster"].get(login)
            if ok:
                if ent is not None:
                    pid, label = ent.get("profileId"), ent.get("proxyFix") or ent.get("proxy")
                    if any(p["id"] == pid and p.get("extra") for p in self.f["profiles"]):   # its proxy is not shown by Violet's list: remembered here
                        vid = next((x["id"] for x in self.f["proxies"] if f"{x['ip']}:{x['port']}" == label), None)
                        if vid is not None:
                            self.f.setdefault("extraPx", {})[str(pid)] = vid
                            for p in self.f["profiles"]:
                                if p["id"] == pid:
                                    p["proxyId"] = vid
                    ent.pop("proxyFix", None)
                    ent.pop("pxTowerFail", None)
                pa = self.f.get("pxApply")
                if pa and pa.get("on"):
                    pa["done"] = int(pa.get("done") or 0) + 1
                self.farm._log("info", f"PC{pc} profile proxy updated: {login}")
                return
            err, text = str(body.get("error") or "?")[:40], str(body.get("message") or "")[:200]
            if ent is not None:
                ent["pxTowerFail"] = int(ent.get("pxTowerFail") or 0) + 1      # twice: the browser agent may take it
            self.f["prov"]["err"] = f"{login}: 프록시 변경 실패 {err}" + (f" | {text}" if text else "")
            if self.f.get("pxApply"):
                self.f["pxApply"]["err"] = self.f["prov"]["err"]
            self.farm._log("warn", f"PC{pc} proxy update {login} failed: {err}" + (f" | {text}" if text else ""))
            if err in ("rate_limited", "busy"):
                self.f["issued"].pop("x:" + login, None)
            return
        if body.get("op") == "delete":
            login = str(body.get("login") or "")[:120]
            d = self.f["delQ"].get(login)
            err, text = str(body.get("error") or "?")[:40], str(body.get("message") or "")[:200]
            if d is None:
                return
            if ok or err == "not_found":                               # not_found: Violet has no such profile any more
                ent = self.f["roster"].get(login) or {}
                shown, pid = self._shown(login), ent.get("profileId")
                self.f["profiles"] = [p for p in self.f["profiles"] if p["id"] != pid and p["name"].lower() != str(d["name"]).lower()]
                self._drop_accounts([login])
                self._audit(f"영구 밴 프로필 삭제: {login}")
                self.farm._log("warn", f"PC{pc} deleted the perma-banned profile of {login}")
                self._say([f"영구 밴 프로필 삭제 완료: {shown}"])
                self._after_groups()
                self.touch()
                return
            d["err"] = f"{err}" + (f" | {text}" if text else "")
            self.farm._log("warn", f"PC{pc} delete {login} failed: {err}" + (f" | {text}" if text else ""))
            if err in ("rate_limited", "busy", "running"):
                self.f["issued"].pop("d:" + login, None)
                d["tries"] = max(0, d["tries"] - 1)                     # Violet was busy / the game still open: not a real try
            return
        if body.get("op") == "create":
            login = str(body.get("login") or "")[:120]
            if ok:
                pid = body.get("profileId")
                ent = self.f["roster"].get(login)
                rec = self.f["issued"].get("c:" + login) or {}
                if isinstance(pid, (int, float)) and any(e.get("profileId") == int(pid) for l, e in self.f["roster"].items() if l != login):
                    self.f["prov"]["err"] = f"{login}: 보고된 프로필 id {int(pid)}는 이미 다른 계정의 것이라 연결하지 않음"
                    self.farm._log("warn", f"PC{pc} create {login}: reported profile id {int(pid)} already belongs to another account")
                    return
                self.f["prov"]["done"] += 1
                if ent is not None:
                    name = rec.get("name") or ent.get("provName")
                    if name:
                        ent["profName"] = name                             # the profile no longer carries the login in its name
                    if isinstance(pid, (int, float)):
                        ent["profileId"], ent["match"] = int(pid), "ok"
                    ent.pop("provTry", None)
                self.f["prov"]["err"] = f"{login}: 프로필 id {pid if isinstance(pid, (int, float)) else '?'} 생성 보고"
                return
            err, text = str(body.get("error") or "?")[:40], str(body.get("message") or "")[:200]
            self.f["prov"]["err"] = f"{login}: {err}" + (f" | {text}" if text else "")
            self.farm._log("warn", f"PC{pc} create {login} failed: {err}" + (f" | {text}" if text else ""))
            if err in ("rate_limited", "busy"):
                self.f["issued"].pop("c:" + login, None)
                ent = self.f["roster"].get(login)
                if ent and ent.get("provTry"):
                    ent["provTry"] -= 1                                    # Violet was busy: that was not a try of this profile
            elif err in ("limit", "no_computer", "computer_offline", "settings_profile_not_found"):
                self.f["prov"]["on"] = self.f["prov"]["armed"] = False
            return
        name = next((l for l, e in self.f["roster"].items() if e.get("profileId") == body.get("profile")), str(body.get("profile")))
        ent = self.f["roster"].get(name)
        if ok:
            if ent:
                ent.pop("launchMsg", None)
            return
        text = str(body.get("message") or "")[:300]
        if ent and (text or body.get("error")):
            ent["launchMsg"] = {"t": self._now(), "error": str(body.get("error") or "")[:40], "msg": text}
        self.farm._log("warn", f"PC{pc} {body.get('op')} {name} failed: {body.get('error') or '?'}" + (f" | {text}" if text else ""))
        if body.get("error") in ("rate_limited", "busy"):
            self.f["issued"].pop(str(body.get("profile")), None)    # retry on the next report

    # -------- decisions
    def _scheduled(self, login: str):
        """(slot, idx, window or None). window (the seat's current block) is set only while it is this account's turn: its own
        block, or somebody else's whose account is done for the day (see _turn)."""
        slot, idx = self._find_member(login)
        now = self._now()
        if slot is None:
            hit = self._fill_slot(login, leaving=True)         # 빈 시간 채우기: no seat of its own, filling another one's idle time
            if hit is None:
                return None, None, None
            loc = self._locate(hit, now)
            if self._turn(hit, now, loc["cur"]) != login:
                return hit, None, None
            cur = loc["cur"] or {"start": now, "end": loc["next"]["start"] if loc["next"] else now + GAP_MAX_MS}
            return hit, None, cur
        cur = self._locate(slot, now)["cur"]
        return slot, idx, (cur if cur and self._turn(slot, now, cur) == login else None)

    def _decide(self, aid: str, pc: int) -> dict:
        farm = self.farm
        farm._sweep_timers()
        if self.f["halt"]["on"]:                       # mass-ban stop: every running client closes itself
            a0 = farm.s["accounts"].get(aid)
            if a0:
                a0["activity"] = "idle"
            return {"action": "finish", "mode": "terminate", "reason": "halt"}
        a = farm.s["accounts"].get(aid)
        if not a:
            return {"action": "idle", "reason": "unknown_account"}
        if not self._runnable(a):
            a["activity"] = "idle"
            return self._leave(aid, pc, reason="error" if a.get("state") == "ERROR" else "off")
        self._day_rules(a, self._now())             # (the report that reached the target level turned it to WAIT a moment ago)
        slot, idx, win = self._scheduled(a["name"])
        if slot is None:
            a["activity"] = "idle"
            return self._leave(aid, pc, reason="not_seated")
        now = self._now()
        if win is None and self._hold_left(now):        # 수동 시험: a seated account plays even when it is not its turn (no close)
            win = {"start": now, "end": now + self._hold_left(now)}
        if win is None:
            if a["activity"] == "resting":
                a["activity"] = "idle"
            return self._leave(aid, pc, reason="off_shift" if self._can_play(a["name"], now) else "daily_cap")
        if a["activity"] == "leveling" and farm._eligible(a):
            return farm._level_cmd(a)
        if farm._eligible(a):
            cmd = farm._start_task(a)
            if cmd:
                return cmd
            return self._leave(aid, pc, reason="error")     # _start_task marked it ERROR
        if a["state"] == "WAIT" and a["charName"]:
            if self._tail_on(a, now):
                end = a["tailUntil"]                       # the 1-2 h after the target level (may run past the block: see _turn)
            else:
                cap = self._day_cap(a, a["name"], now)
                end = win["end"] if cap is None else min(win["end"], now + max(0, cap - self._played(a, now)))
            if a["activity"] != "resting" or abs((a["restUntil"] or 0) - end) > 60_000:
                a.update(activity="resting", restUntil=end, restMinutes=round((end - now) / 60_000))
            return farm._rest_cmd(a)
        return {"action": "idle", "reason": "waiting"}

    def _web_running(self, login, now=None) -> bool:
        """The Violet site shows this profile as "Active on N" (read by the browser agent a moment ago)."""
        return bool(login and self._card_name(login) in self._web_run(now))

    def _alive(self, b: dict, pc: int) -> bool:
        return b.get("pc") == pc and bool(b.get("lastSeen")) and self._now() - b["lastSeen"] < ALIVE_MS

    LEAVE_WHY = {"not_seated": "자리가 없어요 (그룹 · 세션 수에 들어가 있지 않아요)", "off_shift": "지금 이 계정의 차례가 아니에요",
                 "daily_cap": "오늘 플레이 한도를 채웠어요",
                 "error": "오류로 멈춘 계정이에요 (RESET 하면 다시 시작해요)", "off": "꺼져 있거나 끝난 계정이에요"}

    def _note_leave(self, aid: str, reason: str) -> None:
        """Why the server closes a game, once per account and reason per half hour, in the event log (the game closes before anyone can read its console)."""
        now, key = self._now(), (aid, reason)
        if now - self._leave_logged.get(key, -10 ** 15) < 30 * 60_000:
            return
        if len(self._leave_logged) > 2000:
            self._leave_logged.clear()
        self._leave_logged[key] = now
        self.farm._log("warn", "종료 명령: " + self.LEAVE_WHY.get(reason, reason), aid)

    def _leave(self, aid: str, pc: int, reason: str = "off_shift") -> dict:
        """Not this account's time: close the client. Web launch mode: the browser agent starts the next one, so nothing has to
        stay; an off-shift client closes a fixed per-account delay after its block ended (load spreading: clients whose blocks end
        together, or that all come back after a restart, do not close in the same moment).
        Tower launch mode: never the last client of a PC while a scheduled account still has to be launched (it launches it)."""
        if self._hold_left(self._now()):
            return {"action": "idle", "reason": "hold"}
        if reason == "not_seated" and self._now() - self._boot < BOOT_GRACE_MS:
            a0 = self.farm.s["accounts"].get(aid)
            if a0 and a0["name"] not in self._grouped() and (self._pc_login(aid) or "") not in self._grouped():
                return {"action": "idle", "reason": "boot"}  # the server just (re)started: a game that is in no group (started by hand) is not closed in that moment
        if LAUNCH_VIA_WEB:
            a = self.farm.s["accounts"].get(aid)
            slot, idx = self._find_member(a["name"]) if a else (None, None)
            if reason == "off_shift" and slot is not None:
                now = self._now()
                key = f"{slot['pc']}-{slot['n']}"
                ends = [e for i, _, e in self._seat_windows(slot, now - DAY, now + 1) if i == idx and e <= now]
                # (after a server restart every off-shift client reports at once: count from the restart then)
                if ends and now < max(max(ends), self._boot) + spread_ms(self.f["seed"], a["name"], max(ends) // DAY):
                    return {"action": "idle", "reason": "closing"}
            self._note_leave(aid, reason)
            return {"action": "finish", "mode": "terminate", "reason": reason}
        for b in self.farm.s["accounts"].values():
            if b["id"] == aid or not self._alive(b, pc) or not self._runnable(b):
                continue
            _, _, win = self._scheduled(b["name"])
            if win is not None:
                return {"action": "finish", "mode": "terminate", "reason": reason}
        return {"action": "idle", "reason": "keeper"}

    def _proxy_for(self, ent: dict, pid: int):
        label = ent.get("proxy")
        if not label:
            return None
        host, _, port = label.rpartition(":")
        for p in self.f["proxies"]:
            if p["ip"] == host and str(p["port"]) == port:
                prof = next((x for x in self.f["profiles"] if x["id"] == pid), None)
                return p["id"] if not prof or prof.get("proxyId") != p["id"] else None
        return None

    def _ops(self, pc: int, trusted: bool = True, ctl: bool = False) -> list:
        if self.f["halt"]["on"]:
            return []
        now, ops = self._now(), []
        running = {p["id"]: p["running"] for p in self.f["profiles"]}
        for slot in self._pc_slots(pc):
            loc = self._locate(slot, now)
            if not loc["cur"]:
                continue
            login = self._turn(slot, now, loc["cur"])
            ent = self.f["roster"].get(login) if login else None
            a = self._acct(login) if login else None
            if not ent or not self._runnable(a) or ent.get("profileId") is None:
                continue
            if LAUNCH_VIA_WEB:
                continue
            pid = ent["profileId"]
            if running.get(pid) or (a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS):
                continue
            rec = self.f["issued"].get(str(pid))
            if rec and now - rec["t"] < LAUNCH_RETRY_MS:
                continue
            op = {"op": "launch", "profile": pid}
            proxy_id = self._proxy_for(ent, pid)
            if proxy_id is not None:
                op["proxyId"] = proxy_id
            ops.append(op)
            self.f["issued"][str(pid)] = {"t": now}
            if len(ops) >= MAX_OPS:
                break
        if len(ops) < MAX_OPS:
            ops.extend(self._delete_ops(pc) or ((self._proxy_ops(pc) or self._create_ops(pc)) if trusted else []))
        if ctl and len(ops) < MAX_OPS:                  # 기존 프로필 관리: only to a controller that knows the `update` op
            ops.extend(self.pm.ops(now, MAX_OPS - len(ops)))
        return ops

    # -------- dashboard
    def touch(self) -> None:
        """A dashboard action changed something: the next state request must not come from the cache."""
        self._rev += 1

    def state_response(self, view: str = "main", pc_sel=None, gid=None):
        """(etag, json bytes, gzip bytes) for one dashboard view. Built at most once per STATE_TTL_S per view
        (and again right after a dashboard action); the etag ignores the clock, so an unchanged view is a 304."""
        key = (view, pc_sel, gid)
        hit = self._cache.get(key)
        t = time.monotonic()
        if hit and hit[0] == self._rev and t - hit[1] < STATE_TTL_S:
            return hit[2], hit[3], hit[4]
        state = self.public_state(view, pc_sel, gid)
        now = state.pop("now")
        rest = json.dumps(state, ensure_ascii=False, separators=(",", ":"))
        etag = '"' + hashlib.sha1(rest.encode("utf-8")).hexdigest()[:20] + '"'
        if hit and hit[2] == etag:
            body, packed = hit[3], hit[4]           # same content: keep the bytes (their "now" is a little old, the client reads X-Now)
        else:
            body = ('{"now":%d,' % now + rest[1:]).encode("utf-8")
            packed = gzip.compress(body, 5) if len(body) > 600 else None
        if len(self._cache) > 64:
            self._cache.clear()
        self._cache[key] = (self._rev, t, etag, body, packed)
        return etag, body, packed

    def _member(self, login, now):
        if login is None:
            return None
        ent = self.f["roster"].get(login, {})
        a = self._acct(login) or {}
        ctl, web = bool(a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS), self._web_running(login, now)
        m = {"login": login, "match": ent.get("match", "none"), "state": a.get("state"), "activity": a.get("activity"), "level": a.get("level"),
             "online": ctl or web}
        if ent.get("bad"):
            m["bad"] = True
        if a.get("id") is not None:
            m["acctId"] = a["id"]
        run = a.get("run") or a.get("lastRun")
        if run:
            need = run.get("quests") or []
            m["run"] = {"n": run.get("n"), "class": run.get("class"), "target": run.get("target"), "done": a.get("state") == "COMPLETE",
                        "main": bool(run.get("main")), "q": [sum(1 for q in need if (a.get("quests") or {}).get(str(q)) == 2), len(need)]}
        if a.get("state") == "COMPLETE":
            m["runDone"] = True              # COMPLETE: not played until it is set READY again by hand
        if a.get("state") and a.get("name"):                  # today's play time (UTC day), in minutes so the view changes once a minute
            cap = self._day_cap(a, login, now)
            m["day"] = {"min": self._played(a, now) // 60_000, "cap": None if cap is None else cap // 60_000,
                        "done": a.get("dayDone") == self._day(now), "tail": self._tail_on(a, now)}
        if web and not ctl:
            m["web"] = True                  # known only from the site's "Active on N": no controller of ours reports from that game
            if self._no_ctl(login, now):
                m["noCtl"] = True
        if int(ent.get("webTry") or 0) >= WEB_TRY_ALERT:
            m["launchFail"] = int(ent["webTry"])
        return m

    def _no_ctl(self, login: str, now: int) -> bool:
        """Shown active on the site for a while, but no farm controller reports from it: the server cannot see its level, cannot move
        it to WAIT and cannot close it when its block ends."""
        ent = self.f["roster"].get(login) or {}
        a = self._acct(login) or {}
        return bool(ent.get("webSince") and now - ent["webSince"] > CTL_GRACE_MS and self._web_running(login, now)
                    and not (a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS))

    def _run_alerts(self, now: int) -> dict:
        run, out = self._web_run(now), {"noCtl": 0, "launchFail": 0, "held": 0, "proxyFix": 0}
        for slot in self.f["slots"].values():
            for login in slot["members"]:
                ent = self.f["roster"].get(login) if login else None
                if not ent:
                    continue
                out["noCtl"] += self._no_ctl(login, now)
                out["launchFail"] += int(ent.get("webTry") or 0) >= WEB_TRY_ALERT
                out["proxyFix"] += bool(ent.get("proxyFix"))
            cur = self._locate(slot, now)["cur"]
            login = self._turn(slot, now, cur) if cur else None
            if login and self._card_name(login) not in run and self._web_hold(slot, login, run):
                out["held"] += 1
        return out

    def _agent_state(self, now: int) -> str:
        seen = self.f.get("webSeen")
        return "never" if not seen else "on" if now - seen < WEB_ALIVE_MS else "off"

    @staticmethod
    def _bucket(state, activity) -> str:
        return "ERR" if state in ("ERROR", "BANNED") else "CPL" if state == "COMPLETE" else state if state in ("WAIT", "ON") else "NEW"

    def _stats_view(self) -> dict:
        """통계: per job, the finished New runs (to WAIT) and 21 runs - how long they played and what meso the character ended with."""
        recs = self.farm.s.get("stats") or []
        jobs = {}
        for r in recs:
            j = jobs.setdefault(r.get("cls") or "?", {"new": [], "r21": []})
            j["new" if r["kind"] == "new" else "r21"].append(r)

        def agg(rs):
            if not rs:
                return None
            play = sorted(r["play"] for r in rs)
            gain = [(r["meso1"] or 0) - (r["meso0"] or 0) for r in rs if r.get("meso1") is not None]
            per_h = [g / (r["play"] / HOUR) for g, r in zip(gain, [r for r in rs if r.get("meso1") is not None]) if r["play"] >= 600_000]
            return {"n": len(rs), "playAvg": sum(play) // len(play), "playMed": play[len(play) // 2], "playMin": play[0], "playMax": play[-1],
                    "wallAvg": sum((r["t1"] or 0) - (r["t0"] or r["t1"] or 0) for r in rs) // len(rs),
                    "mesoAvg": int(sum(gain) / len(gain)) if gain else None, "mesoPerH": int(sum(per_h) / len(per_h)) if per_h else None}
        rows = [{"cls": c, "new": agg(v["new"]), "r21": agg(v["r21"]), "r21main": agg([r for r in v["r21"] if r.get("main")]),
                 "r21newc": agg([r for r in v["r21"] if not r.get("main")])} for c, v in jobs.items()]
        rows.sort(key=lambda r: r["cls"])
        names = {a["id"]: a["name"] for a in self.farm.s["accounts"].values()}
        recent = [dict(r, acct=names.get(r.get("acct"), r.get("acct"))) for r in recs[-60:]][::-1]
        return {"jobs": rows, "recent": recent, "total": len(recs)}

    def _counts(self, logins) -> dict:
        c = {"NEW": 0, "WAIT": 0, "ON": 0, "CPL": 0, "ERR": 0}
        roster = self.f["roster"]
        for login in logins:
            if not login:
                continue
            a = self._acct(login) or {}
            c["ERR" if roster.get(login, {}).get("bad") else self._bucket(a.get("state"), a.get("activity"))] += 1
        return c

    def _pcs_view(self, now) -> list:
        live = {}
        for b in self.farm.s["accounts"].values():
            if b.get("pc") and b.get("lastSeen") and now - b["lastSeen"] < ALIVE_MS:
                live[b["pc"]] = live.get(b["pc"], 0) + 1
        if now - (self.f.get("webRunAt") or 0) < WEB_ALIVE_MS:       # profiles the site shows as "Active on N" count as running there
            seen = {}
            for pcn in (self.f.get("webRun") or {}).values():
                seen[pcn] = seen.get(pcn, 0) + 1
            for pcn, c in seen.items():
                live[pcn] = max(live.get(pcn, 0), c)
        out = []
        for key in sorted(self.f["pcs"], key=int):
            info, n = self.f["pcs"][key], live.get(int(key), 0)
            signal = bool(info.get("lastSeen") and now - info["lastSeen"] < ALIVE_MS)    # a controller (any profile, even one not in the roster) reported in
            web = bool(info.get("web") and now - info["web"] < WEB_ALIVE_MS)            # the browser agent saw this computer online on the Violet site
            item = {"pc": int(key), "sessions": info["sessions"], "clients": n, "online": n > 0 or signal or web}
            if not item["online"] and info.get("lastSeen"):
                item["lastSeen"] = info["lastSeen"]
            out.append(item)
        return out

    def _group_tally(self) -> dict:
        seat = {s["group"] for s in self.f["slots"].values() if s.get("group") is not None}
        t = {"total": len(self.f["groups"]), "bundles": len({g["bundle"] for g in self.f["groups"]}), "seated": 0, "noSeat": 0,
             "hold": 0, "ban": 0, "proxy": 0, "short": 0, "noproxy": 0}
        for g in self.f["groups"]:
            st = self._group_state(g)
            if st != "ok":
                t[st] += 1
            elif g["id"] in seat:
                t["seated"] += 1
            else:
                t["noSeat"] += 1
        t["dead"] = t["hold"] + t["ban"] + t["proxy"] + t["short"] + t["noproxy"]
        return t

    def public_state(self, view: str = "all", pc_sel=None, gid=None) -> dict:
        with self.farm._lock:
            now = self._now()
            roster = self.f["roster"]
            if self.farm._sweep_timers():
                self._save()
            pcs = self._pcs_view(now)
            seated = sum(1 for s in self.f["slots"].values() for m in s["members"] if m)
            out = {"now": now, "view": view, "pcs": pcs, "halt": dict(self.f["halt"]), "agent": self._agent_state(now),
                   "counts": {"total": len(roster), "matched": sum(1 for e in roster.values() if e.get("match") == "ok"),
                              "seated": seated, "queued": len(roster) - seated, "proxies": len(self.f["proxyPool"]), "groups": len(self.f["groups"]),
                              "attention": sum(1 for g in self.f["groups"] if g.get("hold"))}}

            if view == "attention":
                out["attention"] = self._attention(now)
            if view == "profiles":
                out["pm"] = self.pm.view(now)
            if view == "wealth":
                pid = {lg: str(e["profileId"]) for lg, e in self.f["roster"].items() if e.get("profileId") is not None}
                groups = [(g["id"], self._gname(g), [pid[a] for a in g["accounts"] if a in pid])
                          for g in sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"]))]
                out["wealth"] = self.hold.view(now, groups)

            if view in ("all", "part"):
                if view == "part" and not any(p["pc"] == pc_sel for p in pcs):
                    pc_sel = pcs[0]["pc"] if pcs else None
                out["sel"] = pc_sel
                slots = []
                for slot in (self._ordered_slots() if view == "all" else self._pc_slots(pc_sel)):
                    key = f"{slot['pc']}-{slot['n']}"
                    loc = self._locate(slot, now)
                    span = [{"idx": i, "start": s, "end": e} for i, s, e in
                            sorted(self._seat_windows(slot, now - 30 * HOUR, now + 30 * HOUR), key=lambda w: w[1])]
                    turn = self._turn(slot, now, loc["cur"])
                    filler = turn if turn and turn not in slot["members"] else None
                    slots.append({"key": key, "pc": slot["pc"], "n": slot["n"], "members": [self._member(m, now) for m in slot["members"]],
                                  "turn": slot["members"].index(turn) if turn and not filler else None,
                                  "fill": self._member(filler, now) if filler else None,
                                  "group": self._gname_by_id(slot.get("group")), "cur": loc["cur"], "next": loc["next"], "span": span,
                                  "fast": self._fast_view(key, now)})
                out["slots"] = slots

            if view in ("all", "manage"):
                grouped = self._grouped()
                taken = {g["proxy"] for g in self.f["groups"] if g["proxy"]}
                violet = self._violet_proxy_labels()
                bad_accts = sum(1 for x in roster if self._acct_bad(x))
                free_p = self._free_proxies()
                out["accounts"] = {"total": len(roster), "grouped": sum(1 for x in roster if x in grouped), "unplaced": sum(1 for x in roster if x not in grouped),
                                   "bad": bad_accts, "linked": out["counts"]["matched"], "unlinked": len(roster) - out["counts"]["matched"],
                                   "free": len(self._free_accounts()), "violet": bool(self.f["profiles"])}
                out["proxies"] = {"total": len(self.f["proxyPool"]), "grouped": sum(1 for p in self.f["proxyPool"] if p in taken),
                                  "unused": sum(1 for p in self.f["proxyPool"] if p not in taken), "bad": len(self.f["proxyBad"]),
                                  "quarantine": sum(1 for p in self.f["proxyPool"] if self._quarantined(p, now)),
                                  "linked": sum(1 for p in self.f["proxyPool"] if p in violet), "unlinked": sum(1 for p in self.f["proxyPool"] if p not in violet),
                                  "free": len(free_p), "violet": bool(violet)}
                seat = {s["group"]: f"{s['pc']}-{s['n']}" for s in self.f["slots"].values() if s.get("group") is not None}
                # compact rows [id, bundle, n, state, seat]: the list only draws number chips, details come on a click (v=group)
                out["groups"] = [[g["id"], g["bundle"], g["n"], self._group_state(g), seat.get(g["id"])]
                                 for g in sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"]))]
                out["groupTally"] = self._group_tally()
                out["prov"] = self._prov_status()
                out["pxApply"] = self._pxapply_view()
                out["groupMode"] = self.f["groupMode"]
                out["autoRefill"] = bool(self.f.get("autoRefill"))
                u = self._undo_live()
                out["undo"] = {"label": u["label"], "t": u["t"], "until": u["t"] + UNDO_MS} if u else None
                out["audit"] = self.f["audit"][-30:]

            if view == "group":
                g = self._group_by_id(gid)
                if g:
                    seat = next((f"{s['pc']}-{s['n']}" for s in self.f["slots"].values() if s.get("group") == g["id"]), None)
                    members = []
                    for login in g["accounts"]:
                        m = self._member(login, now)
                        m["bad"] = self._acct_bad(login)
                        m["note"] = (self._acct(login) or {}).get("note", "")
                        m["launchMsg"] = self.f["roster"].get(login, {}).get("launchMsg")
                        m["banText"] = self.f["roster"].get(login, {}).get("banText")
                        m["banKind"] = self.f["roster"].get(login, {}).get("banKind")
                        members.append(m)
                    out["group"] = {"id": g["id"], "name": self._gname(g), "bundle": g["bundle"], "state": self._group_state(g), "seat": seat,
                                    "accounts": members, "proxy": g["proxy"], "proxyBad": g["proxy"] in self.f["proxyBad"],
                                    "hold": bool(g.get("hold")),
                                    "proxyUntil": (self.f["proxyQ"].get(g["proxy"]) or {}).get("until") if g["proxy"] and self._quarantined(g["proxy"], now) else None,
                                    "proxyLinked": g["proxy"] in self._violet_proxy_labels(),
                                    "freeAccounts": len(self._free_accounts()), "freeProxies": self._free_proxies()[:30]}
                else:
                    out["group"] = None

            if view == "stats":
                out["stats"] = self._stats_view()
            if view in ("all", "main"):
                farm = self.farm
                out["summary"] = {"accounts": self._counts(roster), "queued": out["counts"]["queued"]}
                runs = {"new": 0, "wait": 0, "r21": 0}            # Run kinds of the games playing right now
                for a in farm.s["accounts"].values():
                    if a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS and a["state"] in ("NEW", "WAIT", "ON"):
                        runs[{"NEW": "new", "WAIT": "wait", "ON": "r21"}[a["state"]]] += 1
                out["summary"]["runs"] = runs
                # 그룹 한눈에: per group one letter per account (N/W/R/C = State, E = banned / error, - = empty), who is playing, group state
                code = {"NEW": "N", "WAIT": "W", "ON": "R", "COMPLETE": "C"}
                grid = []
                for g in sorted(self.f["groups"], key=lambda g: (g["bundle"], g["n"])):
                    letters, live = "", ""
                    for i in range(PER_SLOT):
                        login = g["accounts"][i] if i < len(g["accounts"]) else None
                        a = self._acct(login) if login else None
                        letters += "-" if not login else "E" if self._acct_bad(login) or (a and a["state"] in ("BANNED", "ERROR")) else code.get((a or {}).get("state"), "N")
                        live += "1" if login and ((a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS) or self._web_running(login, now)) else "0"
                    grid.append([g["id"], self._gname(g), letters, live, self._group_state(g)])
                out["grid"] = grid
                cards, sess = [], {"total": 0, "on": 0, "waiting": 0, "empty": 0}
                for p in pcs:
                    sq, mem = [], []
                    for s in self._pc_slots(p["pc"]):
                        mem += s["members"]
                        loc = self._locate(s, now)
                        login = self._turn(s, now, loc["cur"]) if loc["cur"] else None
                        a = self._acct(login) if login else None
                        # between two blocks nobody is scheduled for a few minutes: the seat is still taken, not empty
                        kind = "on" if (a and a.get("lastSeen") and now - a["lastSeen"] < ALIVE_MS) or self._web_running(login, now) else "part" if login or (not loc["cur"] and any(s["members"])) else "empty"
                        sq.append(kind)
                        sess["total"] += 1
                        sess["on" if kind == "on" else "waiting" if kind == "part" else "empty"] += 1
                    cards.append({"pc": p["pc"], "sq": "".join(k[0] for k in sq), "counts": self._counts(mem), "accounts": sum(1 for m in mem if m)})
                out["pcCards"] = cards
                out["summary"]["sessions"] = sess
                lv, soon = [], []
                by_pid = {str(e["profileId"]): login for login, e in roster.items() if e.get("profileId") is not None}
                for a in farm.s["accounts"].values():
                    login = by_pid.get(a["id"])
                    if not login:
                        continue
                    if a["activity"] == "leveling":
                        slot, _ = self._find_member(login)
                        lv.append({"login": login, "seat": f"{slot['pc']}-{slot['n']}" if slot else None, "level": a.get("level") or 0})
                    elif a["state"] == "WAIT" and a.get("waitUntil"):
                        soon.append({"login": login, "until": a["waitUntil"]})
                lv.sort(key=lambda x: -x["level"])
                soon.sort(key=lambda x: x["until"])
                out["leveling"] = {"n": len(lv), "top": lv[:12], "target": farm.s["settings"]["targetLevel"]}
                out["soonOn"] = {"n": len(soon), "top": soon[:8]}
                out["events"] = farm.s["events"][-30:]
                out["settings"] = farm.s["settings"]
                out["names"] = farm.names_view()
                out["classes"] = farm.s["classes"]
                out["settingsProfiles"] = [str(x)[:100] for x in farm.s["profiles"][:200]]     # names the job -> profile choice offers
                tally = self._group_tally()
                # before Violet has ever reported its profiles nothing can be linked yet: that is not an alert
                unlinked = sum(1 for s in self.f["slots"].values() for m in s["members"] if m and roster.get(m, {}).get("match") != "ok") if self.f["profiles"] else 0
                out["alerts"] = {k: v for k, v in {
                    "hold": tally["hold"], "quarantine": sum(1 for q in self.f["proxyQ"].values() if q["until"] > now),
                    "delWait": len(self.f["delQ"]),
                    "ban": tally["ban"], "proxy": tally["proxy"], "short": tally["short"], "noproxy": tally["noproxy"], "noSeat": tally["noSeat"],
                    "badAccounts": sum(1 for x in roster if self._acct_bad(x)), "badProxies": len(self.f["proxyBad"]),
                    "unlinked": unlinked, **self._run_alerts(now),
                    "agentOff": int(self._agent_state(now) == "off" and bool(self.f["pcs"]))}.items() if v}
                out["groupTally"] = tally
                out["preflight"] = self._preflight(now)
                out["gather"] = self._gather_view(now)
            return out

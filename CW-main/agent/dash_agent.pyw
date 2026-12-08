# DASH agent launcher: double-click this file (Python 3 on Windows). No console window.
# It starts violet_read.py for you: Firefox opens once for the Violet login, then the agent continues without a window.
import json, os, queue, re, subprocess, sys, threading, time
import tkinter as tk
from tkinter import messagebox

HERE = os.path.dirname(os.path.abspath(__file__))
SETTINGS = os.path.join(HERE, "agent_settings.json")
BG, CARD, EDGE, TEXT, DIM, ACC, GOOD, WARN, BAD = "#0d0916", "#17112a", "#2a2145", "#f1ecff", "#8d82ad", "#7c3aed", "#34d399", "#fbbf24", "#f87171"
FONT = "Malgun Gothic"


def parse_line(line, stats):
    """Pick the numbers for the tiles out of the agent's own output. Returns a colour tag for the log line."""
    m = re.match(r"컴퓨터 (\S+): 온라인\s+프로필 (\d+)개(?:/(\d+))?\s+밴 (\d+)개", line)
    if m:
        if not m.group(3) or m.group(2) == m.group(3) or int(m.group(2)) > stats.get("profiles", 0):
            stats["profiles"], stats["of"], stats["bans"] = int(m.group(2)), m.group(3) or m.group(2), int(m.group(4))
        stats["pcs"] = stats.get("pcs", set()) | {m.group(1)}
        return "dim"
    if "읽기 완료" in line:
        stats["last"] = time.strftime("%H:%M:%S")
        return "good"
    if "Launch 눌렀음" in line:
        stats["launches"] = stats.get("launches", 0) + 1
        return "acc"
    if "프록시 바꿈:" in line:
        stats["proxies"] = stats.get("proxies", 0) + 1
        return "acc"
    if any(w in line for w in ("실패", "없음", "오류", "Traceback", "Error", "건너뜀")):
        return "bad"
    if "로그인" in line:
        return "warn"
    return "dim"


class App:
    def __init__(self, root):
        self.root, self.proc, self.q, self.stats = root, None, queue.Queue(), {}
        root.title("DASH 에이전트")
        root.configure(bg=BG)
        root.geometry("760x640")
        root.minsize(640, 520)
        try:
            root.iconbitmap(os.path.join(HERE, "violet.ico"))
        except Exception:
            pass
        cfg = {"server": "https://hcw.up.railway.app", "token": "", "launch": True, "proxy": True, "hide": False, "loop": 20}
        try:
            with open(SETTINGS, encoding="utf-8") as fh:
                cfg.update(json.load(fh))
        except Exception:
            pass
        self.cfg = cfg
        head = tk.Frame(root, bg=BG); head.pack(fill="x", padx=22, pady=(20, 6))
        try:
            self.logo = tk.PhotoImage(file=os.path.join(HERE, "logo.png"))
            tk.Label(head, image=self.logo, bg=BG).pack(side="left", padx=(0, 10))
        except Exception:
            pass
        tk.Label(head, text="DASH", bg=BG, fg=ACC, font=("Georgia", 22, "bold")).pack(side="left")
        tk.Label(head, text=" 에이전트", bg=BG, fg=TEXT, font=("Georgia", 20)).pack(side="left")
        self.dot = tk.Label(head, text="● 멈춤", bg=BG, fg=DIM, font=(FONT, 11)); self.dot.pack(side="right")

        form = tk.Frame(root, bg=CARD, highlightbackground=EDGE, highlightthickness=1); form.pack(fill="x", padx=22, pady=8)
        self.server = self.field(form, "서버", cfg["server"], 0)
        self.token = self.field(form, "토큰", cfg["token"], 1, show="•")
        opts = tk.Frame(form, bg=CARD); opts.grid(row=2, column=0, columnspan=2, sticky="w", padx=14, pady=(2, 12))
        self.v_launch, self.v_hide = tk.BooleanVar(value=cfg["launch"]), tk.BooleanVar(value=cfg["hide"])
        self.v_proxy = tk.BooleanVar(value=cfg.get("proxy", True))
        for var, text in ((self.v_launch, "스케줄대로 Launch 자동으로 누르기"), (self.v_proxy, "프록시 적용도 웹에서 하기"), (self.v_hide, "로그인 뒤 창 숨기기 (백그라운드)")):
            tk.Checkbutton(opts, text=text, variable=var, bg=CARD, fg=TEXT, selectcolor=BG, activebackground=CARD, activeforeground=TEXT,
                           font=(FONT, 10), bd=0, highlightthickness=0).pack(side="left", padx=(0, 18))
        form.columnconfigure(1, weight=1)

        tiles = tk.Frame(root, bg=BG); tiles.pack(fill="x", padx=22, pady=4)
        self.tile = {}
        for i, (key, label) in enumerate((("last", "마지막 읽기"), ("pcs", "켜진 PC"), ("profiles", "프로필"), ("bans", "밴"), ("launches", "Launch 누름"), ("proxies", "프록시 바꿈"))):
            f = tk.Frame(tiles, bg=CARD, highlightbackground=EDGE, highlightthickness=1)
            f.grid(row=0, column=i, sticky="nsew", padx=(0 if i == 0 else 8, 0)); tiles.columnconfigure(i, weight=1)
            tk.Label(f, text=label, bg=CARD, fg=DIM, font=(FONT, 9)).pack(anchor="w", padx=12, pady=(8, 0))
            self.tile[key] = tk.Label(f, text="-", bg=CARD, fg=TEXT, font=(FONT, 15, "bold")); self.tile[key].pack(anchor="w", padx=12, pady=(0, 8))

        bar = tk.Frame(root, bg=BG); bar.pack(fill="x", padx=22, pady=8)
        self.btn = tk.Button(bar, text="시작", command=self.toggle, bg=ACC, fg="white", activebackground="#6d28d9", activeforeground="white",
                             font=(FONT, 12, "bold"), bd=0, padx=26, pady=8, cursor="hand2"); self.btn.pack(side="left")
        tk.Label(bar, text="처음 한 번은 Firefox 창이 떠요. Violet에 로그인하면 알아서 창이 숨겨져요.", bg=BG, fg=DIM, font=(FONT, 9)).pack(side="left", padx=14)

        box = tk.Frame(root, bg=CARD, highlightbackground=EDGE, highlightthickness=1); box.pack(fill="both", expand=True, padx=22, pady=(4, 20))
        self.log = tk.Text(box, bg=CARD, fg=DIM, bd=0, font=("Consolas", 10), wrap="word", state="disabled", padx=10, pady=8)
        sb = tk.Scrollbar(box, command=self.log.yview); self.log.configure(yscrollcommand=sb.set)
        sb.pack(side="right", fill="y"); self.log.pack(fill="both", expand=True)
        for tag, color in (("good", GOOD), ("acc", "#c4b5fd"), ("warn", WARN), ("bad", BAD), ("dim", DIM), ("txt", TEXT)):
            self.log.tag_configure(tag, foreground=color)
        root.protocol("WM_DELETE_WINDOW", self.close)
        root.after(150, self.pump)

    def field(self, parent, label, value, row, show=None):
        tk.Label(parent, text=label, bg=CARD, fg=DIM, font=(FONT, 10), width=5, anchor="w").grid(row=row, column=0, padx=(14, 6), pady=(12 if row == 0 else 4, 4))
        e = tk.Entry(parent, bg=BG, fg=TEXT, insertbackground=TEXT, bd=0, font=("Consolas", 11), show=show or "", highlightbackground=EDGE, highlightthickness=1)
        e.insert(0, value); e.grid(row=row, column=1, sticky="ew", padx=(0, 14), pady=(12 if row == 0 else 4, 4), ipady=6)
        return e

    def say(self, text, tag="txt"):
        self.log.configure(state="normal")
        self.log.insert("end", text.rstrip() + "\n", tag)
        self.log.see("end")
        self.log.configure(state="disabled")

    def python(self):
        exe = sys.executable
        if exe.lower().endswith("pythonw.exe"):
            exe = exe[:-len("pythonw.exe")] + "python.exe"
        return exe

    def toggle(self):
        if self.proc and self.proc.poll() is None:
            return self.stop()
        token, server = self.token.get().strip(), self.server.get().strip()
        if not token or not server:
            return messagebox.showwarning("DASH 에이전트", "서버 주소와 토큰을 넣어 주세요.")
        self.cfg.update(server=server, token=token, launch=self.v_launch.get(), proxy=self.v_proxy.get(), hide=self.v_hide.get())
        try:
            with open(SETTINGS, "w", encoding="utf-8") as fh:        # holds the token: agent_settings.json is in .gitignore, keep it on this PC
                json.dump(self.cfg, fh, ensure_ascii=False)
        except Exception:
            pass
        self.stats = {}
        self.btn.configure(text="중지", bg="#3b3358")
        self.dot.configure(text="● 시작하는 중", fg=WARN)
        threading.Thread(target=self.run, args=(server, token), daemon=True).start()

    def run(self, server, token):
        py, flags = self.python(), getattr(subprocess, "CREATE_NO_WINDOW", 0)
        # the token goes to the agent in its environment, not on its command line (any program on the PC can read command lines)
        env = dict(os.environ, PYTHONIOENCODING="utf-8", PYTHONUTF8="1", DASH_TOKEN=token)
        try:
            if subprocess.run([py, "-c", "import playwright"], cwd=HERE, creationflags=flags, capture_output=True).returncode != 0:
                self.q.put(("warn", "처음 한 번: Firefox 조종 도구를 설치해요. 몇 분 걸려요..."))
                for cmd in ([py, "-m", "pip", "install", "playwright"], [py, "-m", "playwright", "install", "firefox"]):
                    r = subprocess.run(cmd, cwd=HERE, creationflags=flags, capture_output=True, text=True, encoding="utf-8", errors="replace")
                    if r.returncode != 0:
                        self.q.put(("bad", "설치 실패: " + (r.stderr or r.stdout)[-400:])); self.q.put(("end", "")); return
            cmd = [py, "-u", "violet_read.py", "--server", server, "--all", "--loop", str(int(self.cfg.get("loop", 20)))]
            if self.cfg["launch"]:
                cmd.append("--launch")
            if self.cfg.get("proxy"):
                cmd.append("--proxy")
            if self.cfg["hide"]:
                cmd.append("--auto-headless")
            self.proc = subprocess.Popen(cmd, cwd=HERE, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, creationflags=flags,
                                         text=True, encoding="utf-8", errors="replace")
            self.q.put(("run", ""))
            for line in self.proc.stdout:
                self.q.put(("line", line))
            self.proc.wait()
        except Exception as exc:
            self.q.put(("bad", "시작하지 못했어요: " + str(exc)))
        self.q.put(("end", ""))

    def stop(self):
        if self.proc and self.proc.poll() is None:
            # On Windows terminate() ends only python.exe: the browser it started would stay behind, keep the firefox-profile folder
            # locked and make the next start fail. taskkill /T ends the whole process tree.
            if os.name == "nt":
                try:
                    subprocess.run(["taskkill", "/F", "/T", "/PID", str(self.proc.pid)], capture_output=True,
                                   creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0), timeout=15)
                except Exception:
                    pass
            if self.proc.poll() is None:
                self.proc.terminate()

    def pump(self):
        try:
            while True:
                kind, text = self.q.get_nowait()
                if kind == "line":
                    if text.strip():
                        self.say(text, parse_line(text.strip(), self.stats))
                elif kind == "run":
                    self.dot.configure(text="● 돌아가는 중", fg=GOOD)
                elif kind == "end":
                    self.btn.configure(text="시작", bg=ACC)
                    self.dot.configure(text="● 멈춤", fg=DIM)
                else:
                    self.say(text, kind)
        except queue.Empty:
            pass
        s = self.stats
        self.tile["last"].configure(text=s.get("last", "-"))
        self.tile["pcs"].configure(text=str(len(s["pcs"])) if s.get("pcs") else "-")
        self.tile["profiles"].configure(text=("%s/%s" % (s["profiles"], s["of"])) if "profiles" in s else "-")
        self.tile["bans"].configure(text=str(s["bans"]) if "bans" in s else "-", fg=BAD if s.get("bans") else TEXT)
        self.tile["launches"].configure(text=str(s.get("launches", 0)))
        self.tile["proxies"].configure(text=str(s.get("proxies", 0)))
        self.root.after(300, self.pump)

    def close(self):
        self.stop()
        self.root.destroy()


if __name__ == "__main__":
    r = tk.Tk()
    App(r)
    r.mainloop()

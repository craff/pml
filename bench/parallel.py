#!/usr/bin/env python3
"""Draw the speedup of bench/pi.pml, and what each thread does.

Usage: bench/parallel.py [options], from the root of the repository. It requires
matplotlib. The dashed line is the best possible speedup on this machine: it is
measured with independent computations that run at the same time."""

import argparse, os, re, subprocess, sys, tempfile, time

parser = argparse.ArgumentParser(description=__doc__)
def ints(s): return [int(x) for x in s.split(",")]
cpus = os.cpu_count() or 1
default = [w for w in (1, 2, 4, 8, 16, 32, 64) if w <= cpus]
parser.add_argument("-d", "--digits", type=ints, default=[100, 200, 300, 400, 600],
                    help="numbers of binary digits (100,200,300,400,600)")
parser.add_argument("-w", "--workers", type=ints, default=default,
                    help="numbers of workers (1,2,4... up to the number of processors)")
parser.add_argument("-r", "--runs", type=int, default=5,
                    help="number of runs for each point, the median is kept (5)")
parser.add_argument("-o", "--output", default="parallel.png",
                    help="file to write, .png, .pdf or .svg (parallel.png)")
args = parser.parse_args()
workers = sorted(set([1] + args.workers))
digits = sorted(args.digits)

try:
    import matplotlib
except ImportError:
    sys.exit("matplotlib is required: pip install matplotlib")
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

BLUE, ORANGE, GREEN, TEXT, GREY = "#257de0", "#f47230", "#00b894", "#191919", "#666666"
SHADES = ["#9cc4f2", "#257de0", "#123f73", "#f47230", "#8f3a10", "#00b894", "#005e4c"]
plt.rcParams.update({"text.color": TEXT, "axes.labelcolor": GREY, "xtick.color": GREY,
                     "ytick.color": GREY, "axes.spines.top": False,
                     "axes.spines.right": False, "axes.edgecolor": "#cccccc"})

tmp = tempfile.TemporaryDirectory()
source = open("bench/pi.pml", encoding="utf8").read()

def compile_pi(n):
    main = f"val main : {{}} = print_man {n} (pi_16th {n + 2}); print \"\\n\"\n"
    text, k = re.subn(r"val main : .*\n", lambda _: main, source)
    assert k == 1
    name = os.path.join("bench", f"pi_{n}_tmp.pml")
    exe = os.path.join(tmp.name, f"pi{n}")
    try:
        with open(name, "w", encoding="utf8") as f: f.write(text)
        r = subprocess.run(["dune", "exec", "--", "pml", "-c", name, "-o", exe],
                           capture_output=True, text=True)
        if r.returncode: sys.exit(r.stdout + r.stderr)
    finally:
        for f in (name, name[:-4] + ".pmi", name[:-4] + ".mem"):
            if os.path.exists(f): os.remove(f)
    return exe

def run(exe, w, copies=1, **env):
    """Time of some copies that run at the same time."""
    env = dict(os.environ, PML_WORKERS=str(w), **env)
    start = time.time()
    ps = [subprocess.Popen([exe], env=env, stdout=subprocess.DEVNULL)
          for _ in range(copies)]
    if any([p.wait() for p in ps]): sys.exit(f"{exe} failed")
    return time.time() - start

def median(l): return sorted(l)[len(l) // 2]

exes = {n: compile_pi(n) for n in digits}
times, best = {}, {}
for n in digits:
    samples = {}
    for _ in range(args.runs):              # interleaved: the machine may change
        for w in workers:
            samples.setdefault(w, []).append(run(exes[n], w))
            samples.setdefault(-w, []).append(run(exes[n], 1, w) / w)
    for w in workers:
        times[n, w], best[n, w] = median(samples[w]), median(samples[-w])
    print(f"{n:5} digits: " + ", ".join(
        f"{w} worker{'s' * (w > 1)} {times[n, w]:.3f} s"
        + (f" (x{times[n, 1] / times[n, w]:.2f}, at best x{times[n, 1] / best[n, w]:.2f})"
           if w > 1 else "") for w in workers), flush=True)

def trace(n, w):
    """Intervals (thread, kind, start, end). The kinds are R: the thread runs, G: minor
    GC, M: major GC, whose thread is -1."""
    name = os.path.join(tmp.name, "trace")
    run(exes[n], w, PML_TRACE=name)
    events = sorted((float(t), int(i), k) for t, i, k in (l.split()[:3] for l in open(name)))
    start, opened, result = events[0][0], {}, []
    for t, i, k in events:
        if k == "C": continue                # the tasks: see bench/trace.py
        key = i, {"T": "R"}.get(k.upper(), k.upper())
        if k.isupper(): opened[key] = t - start
        elif key in opened: result.append((*key, opened.pop(key), t - start))
    return result, events[-1][0] - start

def occupation(intervals, step, nb):
    """Part of each step covered by the intervals."""
    result = [0.0] * nb
    for _, _, a, b in intervals:
        i = min(int(a / step), nb - 1)
        while i < nb and i * step < b:
            result[i] += (min(b, (i + 1) * step) - max(a, i * step)) / step
            i += 1
    return [min(x, 1) for x in result]

def draw_trace(ax, intervals, end, title, limit):
    nb = 700
    step = limit / nb
    x = [i * step for i in range(nb)]
    threads = sorted({i for i, k, _, _ in intervals if k == "R"}) + [-1]
    for y, i in enumerate(threads):
        def part(kind):
            return occupation([v for v in intervals if v[:2] == (i, kind)], step, nb)
        def fill(low, high, color):
            ax.fill_between(x, [low[j] * .8 - y - .4 for j in range(nb)],
                            [high[j] * .8 - y - .4 for j in range(nb)],
                            step="post", color=color, lw=0)
        zero = [0] * nb
        if i == -1: fill(zero, part("M"), GREEN)
        else:
            total = part("R")
            gc = [min(g, t) for g, t in zip(part("G"), total)]
            program = [t - g for g, t in zip(gc, total)]
            fill(zero, program, BLUE)
            fill(program, total, ORANGE)
        ax.axhline(-y - .4, color="#e6e6e6", lw=.8, zorder=0)
    names = ["major GC" if i == -1 else "main" if i == 0 else f"worker {i}"
             for i in threads]
    ax.set_yticks([-y for y in range(len(threads))], names)
    ax.tick_params(axis="y", length=0)
    ax.spines["left"].set_visible(False)
    ax.set_xlim(0, limit)
    ax.set_ylim(-len(threads) + .45, .55)
    ax.axvline(end, color=GREY, lw=1)
    ax.set_title(f"{title}: {end:.2f} s", loc="left", fontweight="bold")

n, last = digits[-1], workers[-1]
traces = [(w, *trace(n, w)) for w in sorted({1, last})]
rows = [len({i for i, k, _, _ in t if k == "R"}) + 1 for _, t, _ in traces]
heights = [4.2] + [.6 + .36 * r for r in rows]
fig = plt.figure(figsize=(11, sum(heights) + 1.2 + .5 * len(rows)), layout="constrained")
grid = fig.add_gridspec(len(heights), 2, height_ratios=heights)
fig.suptitle(f"π with parallel computations, {cpus} processors", fontsize=15,
             fontweight="bold")

ax = fig.add_subplot(grid[0, 0])
for k, w in enumerate(workers):
    ax.plot(digits, [times[d, w] for d in digits], "-o", mec="white",
            color=SHADES[k % len(SHADES)], label=f"{w} worker{'s' * (w > 1)}")
ax.set(xlabel="binary digits", ylabel="seconds", ylim=(0, None))
ax.set_title("Time", loc="left", fontweight="bold")
ax.grid(axis="y", color="#e6e6e6")
ax.legend(frameon=False)

ax = fig.add_subplot(grid[0, 1])
for k, w in enumerate(workers):
    if w == 1: continue
    color = SHADES[k % len(SHADES)]
    ax.plot(digits, [times[d, 1] / times[d, w] for d in digits], "-o", mec="white",
            color=color, label=f"{w} workers")
    ax.plot(digits, [times[d, 1] / best[d, w] for d in digits], "--", lw=1.2,
            color=color, label="at best on this machine")
ax.set(xlabel="binary digits", ylim=(0, None))
ax.set_title("Speedup", loc="left", fontweight="bold")
ax.grid(axis="y", color="#e6e6e6")
if last > 1: ax.legend(frameon=False)

limit = max(end for _, _, end in traces) * 1.01
for k, (w, intervals, end) in enumerate(traces):
    ax = fig.add_subplot(grid[k + 1, :])
    draw_trace(ax, intervals, end, f"{n} digits, {w} worker{'s' * (w > 1)}", limit)
ax.set_xlabel("seconds")
ax.legend(handles=[Patch(color=BLUE, label="program"), Patch(color=ORANGE, label="minor GC"),
                   Patch(color=GREEN, label="major GC")], frameon=False, loc="lower right")
fig.savefig(args.output, dpi=130)
print("written:", args.output)

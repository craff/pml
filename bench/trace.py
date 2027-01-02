#!/usr/bin/env python3
"""Draw what each thread of a compiled program does, and how busy it is.

Usage: bench/trace.py [-w WORKERS] [-o FILE] PROGRAM, for a program compiled by PML. The
colours are the functions that contain the word parallel. It requires matplotlib, and nm
for the names of the functions."""

import argparse, os, re, subprocess, tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("program", help="compiled program")
parser.add_argument("-w", "--workers", type=int, default=os.cpu_count(),
                    help="number of workers (the number of processors)")
parser.add_argument("-o", "--output", default="trace.png",
                    help="file to write, .png, .pdf or .svg (trace.png)")
args = parser.parse_args()

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

with tempfile.TemporaryDirectory() as tmp:
    trace = os.path.join(tmp, "trace")
    env = dict(os.environ, PML_WORKERS=str(args.workers), PML_TRACE=trace)
    subprocess.run([os.path.abspath(args.program)], env=env, check=True,
                   stdout=subprocess.DEVNULL)
    lines = sorted((float(l[0]), int(l[1]), *l[2:]) for l in map(str.split, open(trace)))
events = [l for l in lines if l[2] != "C"]

# Intervals of each thread, T: it runs, G: minor GC, M: major GC, whose thread is -1.
start, end = events[0][0], events[-1][0]
total = max(end - start, 1e-9)
opened, intervals = {}, {}
for t, i, k in events + [(end, i, k.lower()) for _, i, k in events if k.isupper()]:
    key = i, k.upper()
    if k.isupper(): opened[key] = t - start
    elif key in opened:
        a = opened.pop(key)
        intervals.setdefault(key, []).append((a, t - start - a))

threads = sorted({i for i, k in intervals if k == "T"})

# Names of the functions, without the number added by the compiler. Two functions with
# the same name are distinguished by a letter.
symbols = {}
for l in subprocess.run(["nm", args.program], capture_output=True, text=True).stdout.split("\n"):
    if len(l.split()) == 3: symbols[int(l.split()[0], 16)] = l.split()[2]
codes = {int(l[3], 16) for l in lines if l[2] == "C"} - {0}
short = {c: re.sub(r"_\d+$", "", symbols.get(c, hex(c))) for c in codes}
def task_name(c):
    if c == 0: return "main program"
    same = sorted(d for d in codes if short[d] == short[c])
    return short[c] + (f" ({'abcdefgh'[same.index(c) % 8]})" if len(same) > 1 else "")

# Parts of the intervals T for each task.
def cut(runs, a, b):
    return [(max(a, x), min(b, x + d) - max(a, x)) for x, d in runs if x < b and x + d > a]
tasks = {}
for i in threads:
    changes = [(0, 0)] + [(l[0] - start, int(l[3], 16)) for l in lines
                          if l[2] == "C" and l[1] == i] + [(total, 0)]
    for (a, c), (b, _) in zip(changes, changes[1:]):
        if b > a: tasks.setdefault((i, c), []).extend(cut(intervals[i, "T"], a, b))
def time(i, k): return sum(d for _, d in intervals.get((i, k), []))
def name(i): return "main" if i == 0 else f"worker {i}"

ORANGE, GREEN, GREY = "#f47230", "#00b894", "#666666"
SHADES = ["#257de0", "#8e44ad", "#e8b90c", "#123f73", "#d6336c", "#9cc4f2", "#7f8c8d"]
def total_time(c): return sum(d for (_, e), l in tasks.items() if e == c for _, d in l)
order = sorted({c for _, c in tasks if total_time(c) > 0}, key=total_time, reverse=True)
color = {c: SHADES[min(n, len(SHADES) - 1)] for n, c in enumerate(order)}

rows = len(threads) + 1
fig, (left, right) = plt.subplots(1, 2, figsize=(13, 1.9 + .42 * rows), sharey=True,
                                  width_ratios=[3, 1], layout="constrained")
for y, i in enumerate(threads):
    x = 0
    for c in order:
        l = tasks.get((i, c), [])
        left.broken_barh(l, (y - .4, .8), color=color[c], lw=0)
        width = 100 * sum(d for _, d in l) / total
        right.barh(y, width, .8, left=x, color=color[c])
        x += width
    # the GC is above the task that needs memory
    left.broken_barh(intervals.get((i, "G"), []), (y - .4, .22), color=ORANGE, lw=0)
    right.text(x + 2, y, f"{x:.0f} %", va="center", color=GREY)
left.broken_barh(intervals.get((-1, "M"), []), (rows - 1.4, .8), color=GREEN, lw=0)
left.set_yticks(range(rows), [name(i) for i in threads] + ["major GC"])
left.invert_yaxis()
left.set_xlim(0, total)
left.set_xlabel("seconds")
right.set_xlim(0, 115)
right.set_xticks([0, 50, 100])
right.set_xlabel("% of the total time")
for ax in (left, right):
    ax.spines[["top", "right", "left"]].set_visible(False)
    ax.tick_params(axis="y", length=0)
busy = sum(time(i, "T") for i in threads) / total
left.set_title(f"{total:.2f} s, {busy:.1f} threads busy on average", loc="left",
               fontweight="bold")
fig.legend(handles=[Patch(color=color[c], label=task_name(c)) for c in order]
           + [Patch(color=ORANGE, label="minor GC"), Patch(color=GREEN, label="major GC")],
           loc="outside lower center", ncols=5, frameon=False)
fig.savefig(args.output, dpi=130)
for i in threads:
    l = [(sum(d for _, d in tasks.get((i, c), [])), task_name(c)) for c in order]
    print(f"{name(i):10} {100 * time(i, 'T') / total:4.0f} %, GC {100 * time(i, 'G') / total:.0f} %: "
          + ", ".join(f"{n} {100 * t / total:.0f} %" for t, n in sorted(l, reverse=True) if t > .005 * total))
print(f"written: {args.output}")

#!/usr/bin/env python3
"""Draw what each thread of a compiled program does, and how busy it is.

Usage: bench/trace.py [-w WORKERS] [-o FILE] PROGRAM, for a program compiled by PML, or a
trace written with PML_TRACE. It requires matplotlib."""

import argparse, os, subprocess, tempfile

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("program", help="compiled program, or trace")
parser.add_argument("-w", "--workers", type=int, default=os.cpu_count(),
                    help="number of workers (the number of processors)")
parser.add_argument("-o", "--output", default="trace.png",
                    help="file to write, .png, .pdf or .svg (trace.png)")
args = parser.parse_args()

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

def read(name):
    return sorted((float(t), int(i), k) for t, i, k in map(str.split, open(name)))

if os.access(args.program, os.X_OK):
    with tempfile.TemporaryDirectory() as tmp:
        name = os.path.join(tmp, "trace")
        env = dict(os.environ, PML_WORKERS=str(args.workers), PML_TRACE=name)
        subprocess.run([os.path.abspath(args.program)], env=env, check=True,
                       stdout=subprocess.DEVNULL)
        events = read(name)
else: events = read(args.program)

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
def time(i, k): return sum(d for _, d in intervals.get((i, k), []))
def name(i): return "main" if i == 0 else f"worker {i}"

BLUE, ORANGE, GREEN, GREY = "#257de0", "#f47230", "#00b894", "#666666"
rows = len(threads) + 1
fig, (left, right) = plt.subplots(1, 2, figsize=(13, 1.6 + .42 * rows), sharey=True,
                                  width_ratios=[3, 1], layout="constrained")
for y, i in enumerate(threads):
    run, gc = time(i, "T"), time(i, "G")
    left.broken_barh(intervals[i, "T"], (y - .4, .8), color=BLUE, lw=0)
    left.broken_barh(intervals.get((i, "G"), []), (y - .4, .8), color=ORANGE, lw=0)
    right.barh(y, 100 * (run - gc) / total, .8, color=BLUE)
    right.barh(y, 100 * gc / total, .8, left=100 * (run - gc) / total, color=ORANGE)
    right.text(100 * run / total + 2, y, f"{100 * run / total:.0f} %", va="center",
               color=GREY)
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
fig.legend(handles=[Patch(color=BLUE, label="program"), Patch(color=ORANGE, label="minor GC"),
                    Patch(color=GREEN, label="major GC")],
           loc="outside lower center", ncols=3, frameon=False)
fig.savefig(args.output, dpi=130)
for i in threads:
    print(f"{name(i):10} {100 * time(i, 'T') / total:4.0f} %, "
          f"including {100 * time(i, 'G') / total:.0f} % of GC")
print(f"written: {args.output}")

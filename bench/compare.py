#!/usr/bin/env python3
"""Compare PML and OCaml, for all the programs bench/*.ml, and C if there is a program bench/*.c.

Usage: bench/compare.py [-r RUNS] [-f SWITCH] [-o FILE] [PROGRAM...], from the root of
the repository. It needs matplotlib.

-O3 only changes OCaml with flambda: SWITCH is an opam switch which has it. The programs
use one worker, and we keep the best user time."""
import argparse, glob, os, resource, subprocess, sys, tempfile

p = argparse.ArgumentParser()
p.add_argument("-r", "--runs", type=int, default=7)
p.add_argument("-f", "--flambda", metavar="SWITCH")
p.add_argument("-o", "--output", default="compare.png")
p.add_argument("programs", nargs="*")
args = p.parse_args()

names = args.programs or sorted(f[6:-3] for f in glob.glob("bench/*.ml"))
hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
env = dict(os.environ, PML_WORKERS="1")
pml = ["dune", "exec", "--", "pml"]
ocaml3 = ["opam", "exec", "--switch=" + args.flambda, "--"] if args.flambda else None

# name, colour, then label and command for each level of optimisation
def pml_with(level):
    return lambda n, exe: pml + [level, "-c", f"bench/{n}.pml", "-o", exe]
def ocaml(prefix, flags):
    return lambda n, exe: prefix + ["ocamlopt"] + flags + [exe + ".ml", "-o", exe]
series = [
    ("PML", "#f47230", "#fac7ab", [("PML, -O2", pml_with("-O2")),
                                   ("PML, -O3", pml_with("-O3"))]),
    ("OCaml", "#00b894", "#99e3d4", [("OCaml", ocaml([], []))]
        + ([("OCaml, flambda, -O3", ocaml(ocaml3, ["-O3"]))] if ocaml3 else [])),
    ("C", "#6c7a89", "#6c7a89",
     [("clang, -O2", lambda n, exe: ["clang", "-O2", f"bench/{n}.c", "-o", exe])]),
]
all_keys = [(i, j) for i, s in enumerate(series) for j in range(len(s[3]))]
def keys(n):
    return [k for k in all_keys if series[k[0]][0] != "C" or os.path.exists(f"bench/{n}.c")]

def progress(msg):
    """The current step, on a single line of the terminal."""
    if sys.stderr.isatty():
        print(f"\r\033[K{msg}", end="", file=sys.stderr, flush=True)
    elif msg:
        print(msg, file=sys.stderr, flush=True)

def run(exe):
    with tempfile.TemporaryFile() as out:
        pid = subprocess.Popen([exe], stdout=out, env=env)
        _, status, usage = os.wait4(pid.pid, 0)
        pid.returncode = status
        if status:
            sys.exit(f"{exe} failed")
        out.seek(0)
        return usage.ru_utime, out.read()

times = {}
with tempfile.TemporaryDirectory() as tmp:
    exe = lambda n, k: f"{tmp}/{n}{k[0]}{k[1]}"
    for n in names:
        for k in keys(n):
            with open(f"bench/{n}.ml") as src, open(exe(n, k) + ".ml", "w") as dst:
                dst.write(src.read())
            progress(f"[{names.index(n) + 1}/{len(names)}] compiling {n}: {series[k[0]][3][k[1]][0]}")
            r = subprocess.run(series[k[0]][3][k[1]][1](n, exe(n, k)),
                               capture_output=True, text=True)
            if r.returncode:
                sys.exit(r.stderr)
    # the versions alternate, in case the speed of the machine changes
    for i in range(args.runs):
        for n in names:
            progress(f"run {i + 1}/{args.runs} [{names.index(n) + 1}/{len(names)}] {n}")
            results = set()
            for k in keys(n):
                t, out = run(exe(n, k))
                results.add(out)
                times[n, k] = min(t, times.get((n, k), t))
            if len(results) > 1:
                sys.exit(f"{n}: the results are different")

progress("")
for n in names:
    print(f"{n:12}", "  ".join(f"{series[i][3][j][0]}: {times[n, (i, j)]:.2f}"
                               for i, j in keys(n)))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

# first line of each language, with a space between them
start = [sum(len(s[3]) + .6 for s in series[:i]) for i in range(len(series) + 1)]
rows = (len(names) + 2) // 3
fig, axes = plt.subplots(rows, 3, figsize=(13, 1.4 + 2.9 * rows), dpi=130, squeeze=False)
for ax in axes.flat[len(names):]:
    ax.axis("off")
colour = lambda k: series[k[0]][1 if k[1] else 2]
for ax, n in zip(axes.flat, names):
    top = max(times[n, k] for k in keys(n))
    for i, j in keys(n):
        t, y = times[n, (i, j)], start[i] + j
        ax.barh(y, t, height=.93, color=colour((i, j)), zorder=3)
        ax.text(t + top * .02, y, f"{t:.2f}", va="center", fontsize=9.5, zorder=4,
                bbox=dict(facecolor="white", edgecolor="none", pad=1))
    # the same place for all the languages, even without a program in C
    ax.set_yticks([start[i] + (len(s[3]) - 1) / 2 for i, s in enumerate(series)],
                  [s[0] for s in series])
    ax.set_ylim(start[-1] - 1, -.6)
    ax.set_xlim(0, top * 1.18)
    ax.locator_params(axis="x", nbins=4)
    ax.grid(axis="x", color="#e6e6e6", zorder=0)
    ax.tick_params(length=0)
    ax.spines[:].set_visible(False)
    ax.set_title(n, loc="left", fontweight="bold")
fig.suptitle("User time (s), one worker. Each graph has its own scale.", x=.045, ha="left")
fig.legend(handles=[Patch(color=colour(k), label=series[k[0]][3][k[1]][0]) for k in all_keys],
           loc="lower center", ncol=len(all_keys), frameon=False)
fig.tight_layout(rect=(0, .7 / (1.4 + 2.9 * rows), 1, .98))
fig.savefig(args.output, facecolor="white")
print("graph:", args.output)

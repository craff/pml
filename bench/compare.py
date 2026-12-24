#!/usr/bin/env python3
"""Compare PML with LLVM, PML with GCC and OCaml, for all the programs bench/*.ml.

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
def pml_with(flags, level):
    return lambda n, exe: pml + flags + [level, "-c", f"bench/{n}.pml", "-o", exe]
def ocaml(prefix, flags):
    return lambda n, exe: prefix + ["ocamlopt"] + flags + [exe + ".ml", "-o", exe]
series = [
    ("LLVM", "#f47230", "#fac7ab", [("PML, LLVM, -O2", pml_with(["--llvm"], "-O2")),
                                    ("PML, LLVM, -O3", pml_with(["--llvm"], "-O3"))]),
    ("GCC", "#257de0", "#a7cbf3", [("PML, GCC, -O2", pml_with([], "-O2")),
                                   ("PML, GCC, -O3", pml_with([], "-O3"))]),
    ("OCaml", "#00b894", "#99e3d4", [("OCaml", ocaml([], []))]
        + ([("OCaml, flambda, -O3", ocaml(ocaml3, ["-O3"]))] if ocaml3 else [])),
]
keys = [(i, j) for i, s in enumerate(series) for j in range(len(s[3]))]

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
        for k in keys:
            with open(f"bench/{n}.ml") as src, open(exe(n, k) + ".ml", "w") as dst:
                dst.write(src.read())
            r = subprocess.run(series[k[0]][3][k[1]][1](n, exe(n, k)),
                               capture_output=True, text=True)
            if r.returncode:
                sys.exit(r.stderr)
    # the versions alternate, in case the speed of the machine changes
    for _ in range(args.runs):
        for n in names:
            results = set()
            for k in keys:
                t, out = run(exe(n, k))
                results.add(out)
                times[n, k] = min(t, times.get((n, k), t))
            if len(results) > 1:
                sys.exit(f"{n}: the results are different")

for n in names:
    print(f"{n:12}", "  ".join(f"{series[i][3][j][0]}: {times[n, (i, j)]:.2f}"
                               for i, j in keys))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

rows = (len(names) + 2) // 3
fig, axes = plt.subplots(rows, 3, figsize=(13, 1.4 + 2.9 * rows), dpi=130, squeeze=False)
for ax in axes.flat[len(names):]:
    ax.axis("off")
colour = lambda k: series[k[0]][1 if k[1] else 2]
for ax, n in zip(axes.flat, names):
    top = max(times[n, k] for k in keys)
    for i, j in keys:
        t, y = times[n, (i, j)], 2.6 * i + j
        ax.barh(y, t, height=.93, color=colour((i, j)), zorder=3)
        ax.text(t + top * .02, y, f"{t:.2f}", va="center", fontsize=9.5, zorder=4,
                bbox=dict(facecolor="white", edgecolor="none", pad=1))
    ax.set_yticks([2.6 * i + (len(s[3]) - 1) / 2 for i, s in enumerate(series)],
                  [s[0] for s in series])
    ax.invert_yaxis()
    ax.set_xlim(0, top * 1.18)
    ax.locator_params(axis="x", nbins=4)
    ax.grid(axis="x", color="#e6e6e6", zorder=0)
    ax.tick_params(length=0)
    ax.spines[:].set_visible(False)
    ax.set_title(n, loc="left", fontweight="bold")
fig.suptitle("User time (s), one worker. Each graph has its own scale.", x=.045, ha="left")
fig.legend(handles=[Patch(color=colour(k), label=series[k[0]][3][k[1]][0]) for k in keys],
           loc="lower center", ncol=len(keys), frameon=False)
fig.tight_layout(rect=(0, .7 / (1.4 + 2.9 * rows), 1, .98))
fig.savefig(args.output, facecolor="white")

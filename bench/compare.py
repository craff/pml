#!/usr/bin/env python3
"""Compare PML, OCaml and C, for the programs of bench/ which are also in OCaml or in C.

Usage: bench/compare.py [-r RUNS] [-f SWITCH] [-d SWITCH] [-w WORKERS] [-m LIBRARY] [-o FILE]
[PROGRAM...], from the root of the repository. It needs matplotlib.

-O3 only changes OCaml with flambda: the option -f gives an opam switch which has it. The
programs use one worker, and we keep the best user time.

The programs with "parallel", or in bench/multicore, use 1, 2, 4... workers, and we keep the best elapsed time. Their
versions in OCaml and C are in bench/multicore. This needs OCaml 5: the option -d gives an opam
switch which has it, if this is not the current one. Otherwise, and for the programs which are
not there, OCaml uses one thread.

The C programs are also measured with mimalloc instead of the [malloc] and [free] of the system, which may
be slow, in particular with several threads. It is found in /usr/lib (package libmimalloc2.0), or given by the option
-m."""
import argparse, glob, os, resource, shutil, subprocess, sys, tempfile, time

p = argparse.ArgumentParser()
p.add_argument("-r", "--runs", type=int, default=7)
p.add_argument("-f", "--flambda", metavar="SWITCH")
p.add_argument("-d", "--domains", metavar="SWITCH")
p.add_argument("-w", "--workers", type=int, default=min(8, os.cpu_count() or 1),
               help="maximal number of workers (8, or the number of processors)")
p.add_argument("-m", "--malloc", metavar="LIBRARY",
               default=next(iter(glob.glob("/usr/lib*/libmimalloc.so*") + glob.glob("/usr/lib/*/libmimalloc.so*")), None))
p.add_argument("-o", "--output", default="compare.png", help="with .svg or .pdf, to zoom")
p.add_argument("programs", nargs="*")
args = p.parse_args()
if not args.malloc: print("mimalloc is not installed: C only uses the malloc of the system", file=sys.stderr)

workers = [2 ** i for i in range(args.workers.bit_length())]
def is_parallel(n):
    if os.path.exists(f"bench/multicore/{n}.ml"): return True
    with open(f"bench/{n}.pml") as f:
        return "parallel {" in f.read()
names = args.programs or sorted(
    {os.path.splitext(os.path.basename(f))[0] for d in ("bench", "bench/multicore")
     for f in glob.glob(d + "/*.ml") + glob.glob(d + "/*.c")} - {"pool"}, key=lambda n: (is_parallel(n), n))
hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
pml = ["dune", "exec", "--", "pml"]
def switch(name):
    return ["opam", "exec", "--switch=" + name, "--"] if name else []
def has_domains():
    r = subprocess.run(switch(args.domains) + ["ocamlopt", "-version"], capture_output=True, text=True)
    return r.returncode == 0 and int(r.stdout.split(".")[0]) >= 5
domains = has_domains()

# name, colour, then label and command for each level of optimisation
def pml_with(level):
    return lambda n, dir: pml + [level, "-c", f"bench/{n}.pml", "-o", f"{dir}/exe"]
def ocaml(prefix, flags, *modules):
    return lambda n, dir: prefix + ["ocamlopt", "-I", dir] + flags \
        + [f"{dir}/{m}.ml" for m in modules + (n,)] + ["-o", f"{dir}/exe"]
def c(src, *flags):
    return lambda n, dir: ["clang", "-O2", "-ffp-contract=off", *flags, f"{src}/{n}.c", "-o", f"{dir}/exe", "-lm"]
other_malloc = "clang, -O2, mimalloc"
def c_mallocs(*args_c):
    return [("clang, -O2", c(*args_c))] + ([(other_malloc, c(*args_c))] if args.malloc else [])
sequential = [
    ("PML", "#f47230", "#fac7ab", [("PML, -O2", pml_with("-O2")),
                                   ("PML, -O3", pml_with("-O3"))]),
    ("OCaml", "#00b894", "#99e3d4", [("OCaml", ocaml([], []))]
        + ([("OCaml, flambda, -O3", ocaml(switch(args.flambda), ["-O3"]))] if args.flambda else [])),
    ("C", "#8e7cc3", "#6c7a89", c_mallocs("bench")),
]
parallel = [
    ("PML", "#f47230", "#fac7ab", [("PML, -O3", pml_with("-O3"))]),
    ("OCaml", "#00b894", "#99e3d4", [("OCaml 5", ocaml(switch(args.domains), ["-O3"], "pool"))]),
    ("C", "#6c7a89", "#8e7cc3", c_mallocs("bench/multicore", "-pthread")),
]
one_thread = ("OCaml", "#00b894", "#99e3d4", [("OCaml, one thread", ocaml([], []))])

# for each program: the series, with the directory of the program and the numbers of workers
def versions(n):
    if not is_parallel(n):
        l = [(s, "bench", [1]) for s in sequential]
    else:
        l = [(s, "bench/multicore", workers) for s in parallel]
        if not (domains and os.path.exists(f"bench/multicore/{n}.ml")):
            l[1] = (one_thread, "bench", [1])
    return l
def keys(n):
    ext = {"OCaml": ".ml", "C": ".c"}
    return [(i, j) for i, (s, src, _) in enumerate(versions(n)) for j in range(len(s[3]))
            if s[0] not in ext or os.path.exists(f"{src}/{n}{ext[s[0]]}")]
def label(n, k):
    return versions(n)[k[0]][0][3][k[1]][0]

def progress(msg):
    """The current step, on a single line of the terminal."""
    if sys.stderr.isatty():
        print(f"\r\033[K{msg}", end="", file=sys.stderr, flush=True)
    elif msg:
        print(msg, file=sys.stderr, flush=True)

def run(exe, workers, elapsed, malloc=None):
    with tempfile.TemporaryFile() as out:
        start = time.perf_counter()
        env = dict(os.environ, PML_WORKERS=str(workers), **({"LD_PRELOAD": malloc} if malloc else {}))
        pid = subprocess.Popen([exe], stdout=out, env=env)
        _, status, usage = os.wait4(pid.pid, 0)
        total = time.perf_counter() - start
        pid.returncode = status
        if status:
            sys.exit(f"{exe} failed")
        out.seek(0)
        return total if elapsed else usage.ru_utime, out.read()

times = {}    # for each number of workers
with tempfile.TemporaryDirectory() as tmp:
    place = lambda n, k: f"{tmp}/{n}{k[0]}{k[1]}"
    for n in names:
        for k in keys(n):
            s, src, _ = versions(n)[k[0]]
            os.mkdir(place(n, k))
            for f in glob.glob(f"{src}/{n}.ml") + glob.glob(f"{src}/pool.ml"):
                shutil.copy(f, place(n, k))
            progress(f"[{names.index(n) + 1}/{len(names)}] compiling {n}: {label(n, k)}")
            r = subprocess.run(s[3][k[1]][1](n, place(n, k)), capture_output=True, text=True)
            if r.returncode:
                sys.exit(r.stderr)
    # the versions alternate, in case the speed of the machine changes
    for i in range(args.runs):
        for n in names:
            progress(f"run {i + 1}/{args.runs} [{names.index(n) + 1}/{len(names)}] {n}")
            results = set()
            for k in keys(n):
                for w in versions(n)[k[0]][2]:
                    malloc = args.malloc if label(n, k) == other_malloc else None
                    t, out = run(place(n, k) + "/exe", w, is_parallel(n), malloc)
                    results.add(out)
                    best = times.setdefault((n, k), {})
                    best[w] = min(t, best.get(w, t))
            if len(results) > 1:
                sys.exit(f"{n}: the results are different")

progress("")
for n in names:
    print(f"{n:14}", "  ".join(f"{label(n, k)}: " + "/".join(f"{t:.2f}" for t in times[n, k].values())
                               for k in keys(n)))

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch

rows = (len(names) + 2) // 3
fig = plt.figure(figsize=(13, 1.4 + 2.9 * rows), dpi=130, layout="constrained")
fig.get_layout_engine().set(w_pad=.12, h_pad=.1)
# a frame for each program
frames = fig.subfigures(rows, 3, wspace=.02, hspace=.02, squeeze=False)
for f in frames.flat[:len(names)]:
    f.patch.set(facecolor="white", edgecolor="#b8b8b8", linewidth=.8)
axes = [f.subplots() for f in frames.flat[:len(names)]]
def shade(colour, w):
    """Darker with more workers."""
    a = .35 + .65 * (workers.index(w) + 1) / len(workers)
    return tuple(1 - a * (1 - int(colour[i:i + 2], 16) / 255) for i in (1, 3, 5))
def bar(ax, y, top, times, colour):
    """A bar for one worker, where the end of each part is the time with more workers. The times are
    under it."""
    last = None
    for w, t in sorted(times.items(), key=lambda p: -p[1]):
        ax.barh(y - .16, t, height=.56, zorder=3, edgecolor="white", linewidth=.8 if len(times) > 1 else 0,
                color=shade(colour, w) if len(times) > 1 else colour)
        # no number of workers when the times are too close
        if len(times) > 1 and (last is None or last - t > top * .04):
            ax.text(t - top * .008, y - .16, w, ha="right", va="center_baseline", fontsize=8, zorder=4)
            last = t
    ax.text(0, y + .3, " / ".join(f"{t:.2f}" for t in times.values()), va="center", fontsize=8.5, zorder=2,
            bbox=dict(facecolor="white", edgecolor="none", pad=.5))
for ax, n in zip(axes, names):
    series = [s for s, _, _ in versions(n)]
    # first line of each language, with a space between them
    start = [sum(len(s[3]) + .6 for s in series[:i]) for i in range(len(series) + 1)]
    top = max(t for k in keys(n) for t in times[n, k].values())
    for i, j in keys(n):
        colour = series[i][2 if bool(j) == is_parallel(n) else 1]
        bar(ax, start[i] + j, top, times[n, (i, j)], colour)
    # the same place for all the languages, even without a program in one of them
    ax.set_yticks([start[i] + (len(s[3]) - 1) / 2 for i, s in enumerate(series)],
                  ["OCaml\n1 thread" if s is one_thread else s[0] for s in series])
    ax.set_ylim(start[-1] - 1, -.6)
    ax.set_xlim(0, top * 1.02)
    ax.locator_params(axis="x", nbins=4)
    ax.grid(axis="x", color="#e6e6e6", zorder=0)
    ax.tick_params(length=0)
    ax.spines[:].set_visible(False)
    ax.set_title(n + (" (parallel)" if is_parallel(n) else ""), loc="left", fontweight="bold")
title = "User time (s), one worker. Each graph has its own scale."
if any(map(is_parallel, names)):
    title += f"\nParallel programs: elapsed time with {', '.join(map(str, workers))} workers"
    title += ", PML -O3, OCaml 5, clang -O2." if domains else "."
fig.suptitle(title, x=.01, ha="left")
handles = [Patch(color=s[1 if j else 2], label=l) for s in sequential for j, (l, _) in enumerate(s[3])]
fig.legend(handles=handles, loc="outside lower center", ncol=len(handles), frameon=False)
fig.savefig(args.output, facecolor="white", bbox_inches="tight", pad_inches=.12)
print("graph:", args.output)

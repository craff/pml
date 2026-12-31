#!/usr/bin/env python3
"""Where does the time of a parallel program go? The result is a text to read or to send.

Usage: bench/diagnose.py PROGRAM.pml [WORKERS...], from the root of the repository. The version in C of
bench/multicore is measured too, if there is one. It uses perf when it is available. The
program is measured about 25 times for each number of workers: each title gives the time since the start."""

import os, re, resource, shutil, subprocess, sys, tempfile, time

source = sys.argv[1]
workers = [int(w) for w in sys.argv[2:]] or [w for w in (1, 2, 4, 8) if w <= (os.cpu_count() or 1)]
name = os.path.splitext(os.path.basename(source))[0]
tmp = tempfile.TemporaryDirectory()
null = subprocess.DEVNULL
RUNS = 3
start = time.time()

def text(*command, **env):
    r = subprocess.run(command, capture_output=True, text=True, env=dict(os.environ, LC_ALL="C", **env))
    return r.stdout + r.stderr

def compiled():
    exe = os.path.join(tmp.name, name)
    r = subprocess.run(["dune", "exec", "--", "pml", "--quiet", "-c", source, "-o", exe],
                       capture_output=True, text=True)
    if r.returncode: sys.exit(r.stdout + r.stderr)
    yield "PML", exe
    c = f"bench/multicore/{name}.c"
    if os.path.exists(c) and shutil.which("clang"):
        exe += "_c"
        subprocess.run(["clang", "-O2", "-pthread", c, "-o", exe, "-lm"], check=True)
        yield "C", exe

# Without any program in PML: what 1, 2, 4... processors can do at the same time.
MACHINE = """
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  unsigned long x = 1;
  if (!strcmp(argv[0] + strlen(argv[0]) - 6, "memory")) {
    size_t n = 8 << 20;
    unsigned long *t = malloc(n * 8);
    for (int k = 0; k < 40; k++) for (size_t i = 0; i < n; i++) t[i] = i * k;
    x = t[argc];
  } else for (long i = 0; i < 700000000; i++) { x = x * 6364136223846793005UL + 1; x ^= x >> 33; }
  return x == 42;
}"""

def machine():
    if not shutil.which("clang"): return
    c = os.path.join(tmp.name, "machine.c")
    with open(c, "w") as f: f.write(MACHINE)
    for n in ("computation", "memory"):
        exe = os.path.join(tmp.name, n)
        subprocess.run(["clang", "-O1", c, "-o", exe], check=True)
        yield n, exe

def measure(exe, w, copies=1, runs=RUNS, **options):
    """Elapsed, user and system times of the fastest run, for some copies at the same time."""
    def once():
        a, t = resource.getrusage(resource.RUSAGE_CHILDREN), time.time()
        l = [subprocess.Popen([exe], env=dict(os.environ, PML_WORKERS=str(w), **options), stdout=null)
             for _ in range(copies)]
        for p in l: p.wait()
        t, b = time.time() - t, resource.getrusage(resource.RUSAGE_CHILDREN)
        return t, (b.ru_utime - a.ru_utime) / copies, (b.ru_stime - a.ru_stime) / copies
    return min(once() for _ in range(runs))

def print(*args, show=print):
    show(*args, flush=True)
def title(s):
    print(f"\n==== {s}  [{time.time() - start:.0f} s]")

print(text("git", "log", "--oneline", "-1").strip())
print("\n".join(l for l in text("lscpu").split("\n") if re.search(r"Model name|^CPU\(s\)|L2|L3", l)))
for n, exe in machine():
    title(f"The machine, copies at the same time, {n} only: elapsed, user, system")
    for w in workers: print(f"{w} copies    %.3f  %.3f  %.3f" % measure(exe, 1, w, 3))
programs = list(compiled())
for language, exe in programs:
    title(f"{language}: elapsed, user, system")
    for w in workers:
        print(f"{w} threads   %.3f  %.3f  %.3f" % measure(exe, w))
    print("-- copies with one thread, at the same time: what the memory and the clock of the processor allow")
    for w in workers:
        print(f"{w} copies    %.3f  %.3f  %.3f" % measure(exe, 1, w))

title("Greatest size of the minor heaps: elapsed / user, for " + ", ".join(map(str, workers)) + " threads")
for size in (256, 1024, 4096, 16384):
    l = [measure(programs[0][1], w, 1, RUNS, PML_GC=f"max={size}") for w in workers]
    print(f"{size:5}K  " + "   ".join("%.3f / %.3f" % t[:2] for t in l))

title("Collector")
for w in workers:
    print(f"-- {w} threads")
    print(text(programs[0][1], PML_WORKERS=str(w), PML_GC="stats").strip())

def allowed():
    try:
        with open("/proc/sys/kernel/perf_event_paranoid") as f: return int(f.read()) <= 2 or os.geteuid() == 0
    except OSError: return False

if not shutil.which("perf"): pass
elif not allowed():
    print("\nperf is not allowed here. To use it: sudo sysctl kernel.perf_event_paranoid=1")
else:
    events = "task-clock,context-switches,page-faults,cycles,instructions,cache-misses"
    for language, exe in programs:
        for w in (workers[0], workers[-1]):
            title(f"{language}, {w} threads: perf stat")
            r = text("perf", "stat", "-e", events, exe, PML_WORKERS=str(w))
            print("\n".join(l for l in r.split("\n") if re.search(r"^ +[\d.,<]", l)) or r)
    data = os.path.join(tmp.name, "perf")
    for w in (workers[0], workers[-1]):
        title(f"PML, {w} threads: functions")
        log = text("perf", "record", "-q", "-o", data, programs[0][1], PML_WORKERS=str(w))
        r = text("perf", "report", "-i", data, "--stdio", "--sort", "symbol")
        print("\n".join([l for l in r.split("\n") if re.search(r"^ +\d.*%", l)][:20]) or log)

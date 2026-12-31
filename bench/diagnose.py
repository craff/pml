#!/usr/bin/env python3
"""Where does the time of a parallel program go? The result is a text to read or to send.

Usage: bench/diagnose.py PROGRAM.pml [WORKERS...], from the root of the repository. The version in C of
bench/multicore is measured too, if there is one. It uses perf when it is available."""

import os, re, resource, shutil, subprocess, sys, tempfile, time

source = sys.argv[1]
workers = [int(w) for w in sys.argv[2:]] or [w for w in (1, 2, 4, 8) if w <= (os.cpu_count() or 1)]
name = os.path.splitext(os.path.basename(source))[0]
tmp = tempfile.TemporaryDirectory()
null = subprocess.DEVNULL
RUNS = 7

def text(*command, **env):
    r = subprocess.run(command, capture_output=True, text=True, env=dict(os.environ, **env))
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

def measure(exe, w, copies=1):
    """Elapsed, user and system times of the fastest run, for some copies at the same time."""
    def once():
        a, t = resource.getrusage(resource.RUSAGE_CHILDREN), time.time()
        l = [subprocess.Popen([exe], env=dict(os.environ, PML_WORKERS=str(w)), stdout=null)
             for _ in range(copies)]
        for p in l: p.wait()
        t, b = time.time() - t, resource.getrusage(resource.RUSAGE_CHILDREN)
        return t, (b.ru_utime - a.ru_utime) / copies, (b.ru_stime - a.ru_stime) / copies
    return min(once() for _ in range(RUNS))

print(text("git", "log", "--oneline", "-1").strip())
print("\n".join(l for l in text("lscpu").split("\n") if re.search(r"Model name|^CPU\(s\)|L2|L3", l)))
programs = list(compiled())
for language, exe in programs:
    print(f"\n==== {language}: elapsed, user, system")
    for w in workers:
        print(f"{w} threads   %.3f  %.3f  %.3f" % measure(exe, w))
    print("-- copies with one thread, at the same time: what the memory and the clock of the processor allow")
    for w in workers:
        print(f"{w} copies    %.3f  %.3f  %.3f" % measure(exe, 1, w))

print("\n==== Collector")
for w in workers:
    print(f"-- {w} threads")
    print(text(programs[0][1], PML_WORKERS=str(w), PML_GC="stats").strip())

if shutil.which("perf"):
    events = "task-clock,context-switches,page-faults,cycles,instructions,cache-misses"
    for language, exe in programs:
        for w in workers:
            print(f"\n==== {language}, {w} threads: perf stat")
            r = text("perf", "stat", "-r", "3", "-e", events, exe, PML_WORKERS=str(w), LC_ALL="C")
            print("\n".join(l for l in r.split("\n") if re.search(r"^ +[\d.,<]", l)))
    data = os.path.join(tmp.name, "perf")
    for w in (workers[0], workers[-1]):
        print(f"\n==== PML, {w} threads: functions")
        text("perf", "record", "-q", "-o", data, programs[0][1], PML_WORKERS=str(w))
        r = text("perf", "report", "-i", data, "--stdio", "--sort", "symbol", LC_ALL="C")
        print("\n".join([l for l in r.split("\n") if re.search(r"^ +\d.*%", l)][:20]))

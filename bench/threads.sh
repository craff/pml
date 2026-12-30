#!/bin/sh
# Why does a parallel program not become faster with more threads? The time and the statistics
# of the GC for 1, 2, 4 and 8 threads, and several sizes of the minor heaps.
#   bench/threads.sh PROGRAM.pml
exe=$(mktemp)
trap 'rm -f "$exe" "$exe.stats"' EXIT
dune exec -- pml --quiet -c "$1" -o "$exe" 2> /dev/null || exit 1
for threads in 1 2 4 8; do
  for size in default 256 1536 8192; do
    options=stats
    [ $size = default ] || options=stats,max=$size
    best=
    for i in 1 2 3; do
      t0=$(date +%s%N)
      PML_WORKERS=$threads PML_GC=$options "$exe" 2> "$exe.stats" > /dev/null
      t=$((($(date +%s%N) - t0) / 1000000))
      if [ -z "$best" ] || [ $t -lt "$best" ]; then best=$t; stats=$(cat "$exe.stats"); fi
    done
    echo "== $threads threads, max=$size: $best ms"
    echo "$stats" | sed 's/^/   /'
  done
done

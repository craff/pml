#!/bin/sh
# Compare the policies for the minor heaps on compiled programs.
# Usage: bench/gc.sh [files], from the root of the repository.
ulimit -s unlimited 2> /dev/null
[ $# = 0 ] && set -- bench/stream.pml bench/queue.pml bench/tree.pml \
  bench/subsets.pml bench/sort.pml bench/run_nat_bin.pml
dir=$(mktemp -d)
for f in "$@"; do
  dune exec -- pml -c "$f" -o "$dir/a.exe" 2> "$dir/log" \
    || { cat "$dir/log"; exit 1; }
  printf "\n%-34s %7s %7s %9s %9s\n" "$(basename "$f" .pml)" \
    "time" "GC" "promoted" "pause"
  for o in heaps=1,size=512 heaps=2,size=256 heaps=3,size=256 \
           heaps=1,size=2048 heaps=2,size=1024 heaps=3,size=1024 \
           heaps=1,size=8192 heaps=2,size=4096 heaps=3,size=4096 \
           heaps=1 heaps=2 heaps=3; do
    case $o in *size*) p=$o,dynamic=0;; *) p=$o; o=$o,dynamic;; esac
    for i in 1 2 3; do
      PML_GC=$p,stats /usr/bin/time -f "time: %U" "$dir/a.exe" 2>&1 > /dev/null \
        | tr '\n' ' ' | sed 's/[;,%]/ /g'
      echo
    done | awk -v o="$o" '
      { for (i = 1; i <= NF; i++) {
          if ($i == "GC:") gc[NR] += $(i + 2);
          if ($i == "promoted:") pr = $(i + 1);
          if ($i == "pause:") pa = $(i + 1);
          if ($i == "time:") t = $(i + 1) }
        if (NR == 1 || t < best) { best = t; g = gc[NR]; q = pr; r = pa } }
      END { printf "  %-32s %7.2f %7.3f %8s%% %9s\n", o, best, g, q, r }'
  done
done
rm -r "$dir"

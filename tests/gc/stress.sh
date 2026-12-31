#!/bin/sh
# Random test of compiled programs, with several threads and random pauses:
# stress.pml with many seeds, and some programs of tests/compute.
# Usage: tests/gc/stress.sh [SECONDS [THREADS [SEED]]], from the root of the repository.
# THREADS is the number of threads that run together (PML_WORKERS), and 0 means all
# the values from 1 to 8. SEED is the first seed.
seconds=${1:-60}
threads=${2:-0}
first=${3:-0}
case $seconds$threads$first in
  *[!0-9]*) echo "usage: $0 [SECONDS [THREADS [SEED]]]" >&2; exit 2;;
esac

dune build ./src/pml.exe || exit 2
pml=$PWD/_build/default/src/pml.exe
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT

# The files that the programs include, only once: two compilers must not write them at the same time.
"$pml" --quiet $(sed -n 's/^include \([a-z0-9_.]*\).*/\1/p' tests/gc/stress.pml tests/compute/*.pml \
                 | sort -u | sed 's,\.,/,g; s,$,.pml,') > /dev/null 2>&1

# Compile the program number $1 in $2, and compute its result with one thread.
compile() {
  case $1 in
    0) src=tests/compute/parallel_shared.pml;;
    1) src=tests/compute/parallel.pml;;
    2) src=tests/compute/callcc_frames.pml;;
    3) src=tests/compute/many_args.pml;;
    4) src=tests/compute/parallel_wait.pml;;
    5) src=tests/compute/update.pml;;
    6) src=tests/compute/parallel_update.pml;;
    7) src=tests/compute/parallel_mixed.pml;;
    8) src=tests/compute/parallel_arrays.pml;;
    9) src=tests/compute/float_string.pml;;
    *) src=$2.pml
       digits=$(awk -v s="$1" 'BEGIN {
         s = s * 7919 % 262144; split("a b c d e f", x)
         for (i = 1; i <= 6; i++) {
           printf "%s%s = D%d", (i > 1 ? ", " : ""), x[i], s % 8; s = int(s / 8)
         } }')
       sed "s/^val seed .*/val seed : key = { $digits }/" tests/gc/stress.pml > "$src";;
  esac
  "$pml" --quiet --constants 0 --clang "clang -include $PWD/tests/gc/pause.h" \
    -c "$src" -o "$2" > "$2.log" 2>&1 \
    && PML_WORKERS=1 "$2" > "$2.ref" && ! grep -q wrong "$2.ref"
}

end=$(($(date +%s) + seconds))

# Run with the seeds [seed], [seed + step], ...
loop() {
  seed=$1
  exe=$dir/$1
  while [ "$(date +%s)" -lt "$end" ]; do
    if ! compile "$seed" "$exe"; then
      echo "FAILED: compilation, seed $seed"; cat "$exe.log"
      echo "$seed" >> "$dir/failed"
    else
      n=0
      while [ $n -lt 24 ] && [ "$(date +%s)" -lt "$end" ]; do
        case $((n % 12)) in
          0|4|8) opts=size=1,min=1,max=2;;
          1|5|9) opts=size=1,min=1,max=2,heaps=1;;
          2)     opts=size=1,min=1,max=1;;
          3)     opts=size=4,min=2,max=8;;
          6|7)   opts=size=4,min=4,max=4,stress;;
          10)    opts=size=4,min=4,max=4,stress,heaps=1;;
          11)    opts=size=1,min=1,max=2,sync;;
        esac
        workers=$threads
        [ "$workers" = 0 ] && workers=$(((seed + n + n / 8) % 8 + 1))
        PML_GC=$opts PML_WORKERS=$workers timeout 120 "$exe" > "$exe.out" 2> "$exe.err"
        code=$?
        if [ $code != 0 ] || ! cmp -s "$exe.out" "$exe.ref"; then
          echo "FAILED: PML_GC=$opts PML_WORKERS=$workers seed $seed, code $code:" \
               "$(head -n 1 "$exe.err")"
          echo "$seed" >> "$dir/failed"
        fi
        echo "$seed" >> "$dir/runs$1"
        n=$((n + 1))
      done
    fi
    seed=$((seed + $2))
  done
}

# the files of lib must not be compiled several times at the same moment
compile 0 "$dir/first" || { cat "$dir/first.log"; exit 1; }

# the threads often sleep
jobs=$((3 * $(getconf _NPROCESSORS_ONLN)))
i=0
while [ $i -lt "$jobs" ]; do
  loop $((first + i)) "$jobs" &
  i=$((i + 1))
done
wait
runs=$(cat "$dir"/runs* 2> /dev/null | wc -l)
failed=$(cat "$dir/failed" 2> /dev/null | wc -l)
echo "$((runs)) runs, $((failed)) failed"
[ "$failed" -eq 0 ] && [ "$runs" -gt 0 ]

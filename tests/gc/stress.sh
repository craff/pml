#!/bin/sh
# Random test of the garbage collector: run stress.c with many seeds.
# Usage: tests/gc/stress.sh [SECONDS [THREADS]], from the root of the repository.
# THREADS is the number of threads that run together (PML_WORKERS), and 0 means all
# the values from 1 to 8.
seconds=${1:-60}
threads=${2:-0}
case $seconds$threads in
  *[!0-9]*) echo "usage: $0 [SECONDS [THREADS]]" >&2; exit 2;;
esac

dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
${CC:-cc} -O2 -g -fno-strict-aliasing -pthread tests/gc/stress.c -o "$dir/stress" \
  || exit 2

end=$(($(date +%s) + seconds))

# Run with the seeds [first], [first + step], ...
loop() {
  seed=$1
  while [ "$(date +%s)" -lt "$end" ]; do
    steps=2000
    case $((seed / 8 % 7)) in
      0) opts=size=1,min=1,max=2;;
      1) opts=size=1,min=1,max=2,heaps=1;;
      2) opts=size=1,min=1,max=1;;
      3) opts=size=4,min=2,max=8;;
      4) opts=size=4,min=4,max=4,stress; steps=150;;
      5) opts=size=4,min=4,max=4,stress,heaps=1; steps=150;;
      6) opts=size=1,min=1,max=2,sync; steps=300;;
    esac
    workers=$threads
    [ "$workers" = 0 ] && workers=$((seed % 8 + 1))
    if ! PML_GC=$opts PML_WORKERS=$workers "$dir/stress" $seed $steps \
         2> "$dir/err$1"; then
      echo "FAILED: PML_GC=$opts PML_WORKERS=$workers stress $seed $steps:" \
           "$(head -n 1 "$dir/err$1")"
      echo $seed >> "$dir/failed"
    fi
    echo $seed >> "$dir/runs$1"
    seed=$((seed + $2))
  done
}

# the threads often sleep
jobs=$((3 * $(getconf _NPROCESSORS_ONLN)))
i=0
while [ $i -lt "$jobs" ]; do
  i=$((i + 1))
  loop $i "$jobs" &
done
wait
runs=$(cat "$dir"/runs* | wc -l)
failed=$(cat "$dir/failed" 2> /dev/null | wc -l)
echo "$((runs)) runs, $((failed)) failed"
[ "$failed" -eq 0 ]

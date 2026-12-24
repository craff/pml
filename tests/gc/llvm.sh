#!/bin/sh
# Random test of programs compiled by LLVM, with several threads and random pauses.
# Usage: tests/gc/llvm.sh [SECONDS], from the root of the repository.
end=$(($(date +%s) + ${1:-60}))
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
programs="parallel_shared parallel callcc_frames many_args"
for p in $programs; do
  dune exec -- pml --llvm --clang "clang -include $PWD/tests/gc/pause.h" \
    -c "tests/compute/$p.pml" -o "$dir/$p" 2> "$dir/log" || { cat "$dir/log"; exit 2; }
  dune exec -- pml -c "tests/compute/$p.pml" -o "$dir/ref.exe" 2> "$dir/log" \
    && "$dir/ref.exe" > "$dir/$p.ref" || { cat "$dir/log"; exit 2; }
done

runs=0
failed=0
while [ "$(date +%s)" -lt "$end" ]; do
  for opts in stress stress,heaps=1 size=1,min=1,max=2 size=1,min=1,max=2,heaps=1 \
              size=4,min=2,max=16 size=1,min=1,max=2,sync; do
    for p in $programs; do
      workers=$((runs % 7 + 1))
      if ! PML_GC=$opts PML_WORKERS=$workers timeout 120 "$dir/$p" > "$dir/out" \
           2> "$dir/err" || ! cmp -s "$dir/out" "$dir/$p.ref"; then
        echo "FAILED: PML_GC=$opts PML_WORKERS=$workers $p: $(head -n 1 "$dir/err")"
        failed=$((failed + 1))
      fi
      runs=$((runs + 1))
    done
  done
done
echo "$runs runs, $failed failed"
[ "$failed" -eq 0 ]

#!/bin/sh
# Compare the programs compiled by PML, by OCaml, and by clang for some of them: time (s)
# and memory (Mb).
# Usage: bench/run.sh [pml options], from the root of the repository.
# PML_WORKERS=1 is needed for a comparison with one thread, as in OCaml.
ulimit -s unlimited 2> /dev/null
dir=$(mktemp -d)
printf "%-12s %14s %14s %14s\n" "" "pml" "ocaml" "c"
for f in bench/*.ml; do
  n=$(basename "$f" .ml)
  dune exec -- pml -c "bench/$n.pml" -o "$dir/$n.pml.exe" "$@" 2> "$dir/log" \
    || { cat "$dir/log"; exit 1; }
  cp "$f" "$dir/$n.ml"
  ocamlopt -O3 -o "$dir/$n.ml.exe" "$dir/$n.ml" 2> "$dir/log" \
    || { cat "$dir/log"; exit 1; }
  /usr/bin/time -o "$dir/t1" -f "%e %M" "$dir/$n.pml.exe" > "$dir/r1"
  /usr/bin/time -o "$dir/t2" -f "%e %M" "$dir/$n.ml.exe" > "$dir/r2"
  cmp "$dir/r1" "$dir/r2" || exit 1
  times="$dir/t1 $dir/t2"
  if [ -f "bench/$n.c" ]; then
    clang -O2 -o "$dir/$n.c.exe" "bench/$n.c" || exit 1
    /usr/bin/time -o "$dir/t3" -f "%e %M" "$dir/$n.c.exe" > "$dir/r3"
    cmp "$dir/r1" "$dir/r3" || exit 1
    times="$times $dir/t3"
  fi
  printf "%-12s" "$n"
  for t in $times; do
    awk '{ printf " %7.2f %6d", $1, $2 / 1024 }' "$t"
  done
  echo
done
rm -r "$dir"

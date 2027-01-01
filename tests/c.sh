#!/bin/sh
# Programs that call functions of C: they are not evaluated, and only print "ok". The ones of
# tests/c/refused have a type which is not the one of C: the error is in their first line.
# To run from the root of the repository.
dir=$(mktemp -d)
code=0
for f in tests/c/*.pml; do
  if ! dune exec -- pml --quiet -c "$f" -o "$dir/exe" 2> "$dir/log" || ! "$dir/exe" > "$dir/out" \
     || ! PML_GC=size=1,min=1,max=2 "$dir/exe" >> "$dir/out" \
     || ! grep -q '^ok$' "$dir/out" || grep -vq '^ok$' "$dir/out"; then
    echo "FAILED: $f"; cat "$dir/log" "$dir/out"; code=1
  fi
done
# These servers never end: they are only compiled.
for f in bench/http_*.pml; do
  dune exec -- pml --quiet -c "$f" -o "$dir/exe" 2> "$dir/log" || { echo "FAILED: $f"; cat "$dir/log"; code=1; }
done
for f in tests/c/refused/*.pml; do
  msg=$(sed -n '1s,^// ERROR: ,,p' "$f")
  if dune exec -- pml --quiet -c "$f" -o "$dir/exe" > "$dir/log" 2>&1 || ! grep -qF "$msg" "$dir/log"; then
    echo "NOT REFUSED: $f"; cat "$dir/log"; code=1
  fi
done
rm -rf "$dir" pml_test_file.txt
exit $code

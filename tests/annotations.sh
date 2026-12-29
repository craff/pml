#!/bin/sh
# The compiler must refuse these programs, with the error given in their first line.
# To run from the root of the repository.
out=$(mktemp)
code=0
for f in tests/annotations/*.pml; do
  msg=$(sed -n '1s,^// ERROR: ,,p' "$f")
  if dune exec -- pml --quiet -c "$f" -o "$out" 2> /dev/null; then
    echo "ACCEPTED: $f"; code=1
  elif ! dune exec -- pml --quiet -c "$f" -o "$out" 2>&1 | grep -qF "$msg"; then
    echo "FAILED: $f"; dune exec -- pml --quiet -c "$f" -o "$out"; code=1
  fi
done
rm "$out"
exit $code

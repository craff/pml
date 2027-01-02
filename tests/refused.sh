#!/bin/sh
# These programs prove false, loop or stop with an error, so they must be refused.
# To run from the root of the repository.
code=0
for f in tests/refused/*.pml; do
  out=$(timeout 60 dune exec -- pml --quiet "$f" 2>&1)
  if [ $? != 1 ] || ! echo "$out" | grep -qF '[ERR]'; then
    echo "NOT REFUSED: $f"; echo "$out" | tail -5; code=1
  fi
done
exit $code

#!/bin/sh
# The evaluation of these programs must only do what the flow graph allows.
# To run from the root of the repository.
code=0
for f in "$@"; do
  if dune exec -- pml --quiet --check-flow --recompile "$f" 2>&1 | grep -a missing | grep -vq ' 0 missing'; then
    echo "FLOW: $f"; code=1
  fi
done
exit $code

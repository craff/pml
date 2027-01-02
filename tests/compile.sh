#!/bin/sh
# Compile the given programs and compare their output with the interpreter.
# To run from the root of the repository, after "make tests".
dir=$(mktemp -d)
code=0
for f in "$@"; do
  dune exec -- pml --quiet --recompile "$f" 2> /dev/null \
    | grep -v '^\[.*\.pml\] [0-9.]*s$' > "$dir/ref"
  step=compilation
  if dune exec -- pml -c "$f" -o "$dir/exe" 2> "$dir/log" \
     && step=run && "$dir/exe" > "$dir/out" && cmp "$dir/ref" "$dir/out" \
     && step="compilation without constants" \
     && dune exec -- pml --constants 0 -c "$f" -o "$dir/exe" 2> "$dir/log" \
     && step="run, GC stress" && PML_GC=stress "$dir/exe" > "$dir/out" && cmp "$dir/ref" "$dir/out" \
     && step="run, small heaps" && PML_GC=size=3,min=3,max=3 "$dir/exe" > "$dir/out" \
     && cmp "$dir/ref" "$dir/out" \
     && step=temporal && dune exec -- pml --temporal -c "$f" > "$dir/log" 2>&1 \
     && grep -q ", 0 errors" "$dir/log"
  then :
  else echo "FAILED: $f ($step)"; cat "$dir/log"; code=1
  fi
done
rm -r "$dir"
exit $code

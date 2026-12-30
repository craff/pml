#!/bin/sh
# Compile the tests on Linux for another system, and execute them there.
#   tests/cross.sh TARGET DIR FILES: the programs, their results on this system, and [run.sh]
#   sh run.sh, in DIR on the other system: compare the results
target=$1 dir=$2; shift 2
pml="$PWD/_build/default/src/pml.exe"
mkdir -p "$dir" || exit 1
for f in "$@"; do
  name=$(basename "$f" .pml)
  "$pml" --quiet -c "$f" -o "$dir/here" > "$dir/log" 2>&1 \
    && "$dir/here" > "$dir/$name.ref" \
    && "$pml" --quiet --target "$target" --zig "${ZIG:-zig}" -c "$f" -o "$dir/$name.exe" > "$dir/log" 2>&1 \
    || { echo "FAILED: $f"; cat "$dir/log"; exit 1; }
done
rm -f "$dir/here" "$dir/log"
cat > "$dir/run.sh" <<'EOF'
#!/bin/sh
# EMULATOR and PML_GC may be given
failed=0
for ref in *.ref; do
  name=${ref%.ref}
  chmod +x "$name.exe"
  if $EMULATOR "./$name.exe" > "$name.out" && cmp -s "$ref" "$name.out"; then echo "$name: ok"
  else echo "$name: FAILED"; failed=1; fi
done
exit $failed
EOF

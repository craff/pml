#!/bin/sh
# Ctrl-C prints the position that is reached. To run from the root of the repository.
dir=$(mktemp -d)
trap 'rm -rf "$dir"' EXIT
code=0
printf 'include lib.nat\nval rec f : nat ⇒ nat = fun n { f S[n] }\n' > "$dir/typing.pml"
cp "$dir/typing.pml" "$dir/other.pml"
dune build src/pml.exe || exit 1
# Interrupt the program after 3 seconds.
try() {
  _build/default/src/pml.exe "$@" > "$dir/log" 2>&1 &
  sleep 3; kill -INT $! $(pgrep -P $!); wait $!
  if ! grep -q "typing.pml\":2:" "$dir/log" || ! grep -q "Interrupted" "$dir/log"; then
    echo "FAILED: $*"; cat "$dir/log"; code=1
  fi
}
try "$dir/typing.pml"
try -j 2 "$dir/typing.pml" "$dir/other.pml"
exit $code

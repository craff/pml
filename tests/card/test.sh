#!/bin/sh
# The card must give the same pictures as the processor: see card.pml. The argument is the program that is already compiled.
out=$("$1") || exit 1
echo "$out"
test "$(echo "$out" | grep -c '^ok ')" = 12

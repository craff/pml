#!/bin/sh
# The card and the processor draw the same pictures, except for some pixels on the edges. It needs node, and a card for Vulkan
# or the one that Mesa simulates. To run from the root of the repository.
set -e
dir=$(mktemp -d)
here=$PWD
dune exec -- pml --quiet -c tests/webgpu/shaders.pml -o "$dir/shaders"
cp tests/webgpu/run.mjs "$dir"; cd "$dir"
npm install --silent webgpu
./shaders
node run.mjs triangle 320 240; node run.mjs bands 320 240; node run.mjs round 320 240 0.25 -0.5 0.4
cd "$here"; rm -r "$dir"

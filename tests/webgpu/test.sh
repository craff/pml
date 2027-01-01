#!/bin/sh
# The card and the processor draw the same pictures, except for some pixels on the edges. It needs node, and a card for Vulkan
# or the one that Mesa simulates. To run from the root of the repository.
set -e
dir=$(mktemp -d)
here=$PWD
for f in shaders scene; do dune exec -- pml --quiet -c "tests/webgpu/$f.pml" -o "$dir/$f"; done
cp tests/webgpu/run.mjs "$dir"; cd "$dir"
npm install --silent webgpu
./shaders; ./scene
for s in triangle bands round mandelbrot; do node run.mjs $s 320 240 $s; done
node run.mjs scene 320 240 scene_0 scene_1 scene_2
cd "$here"; rm -r "$dir"

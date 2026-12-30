f=tests/compute/float_string.pml
dune build src/pml.exe; P=_build/default/src/pml.exe
$P --quiet --recompile $f 2>/dev/null | grep -v '^\[.*\.pml\]$' > ref
$P --constants 0 -c $f -o exe 2>/dev/null; $P --constants 0 -c $f -o exe.ll 2>/dev/null; md5sum exe exe.ll; clang --version | head -1
n=0; k=0; g=0
while [ $k -lt 1500 ]; do k=$((k+1))
  PML_GC=stress ./exe > out 2> err
  if cmp -s ref out; then g=$((g+1)); [ $g -lt 40 ] && echo "good $(cat err)"
  else n=$((n+1)); echo "bad $(cat err)"; fi
done; echo "$n / $k"
n=0; k=0; while [ $k -lt 200 ]; do k=$((k+1)); PML_GC=stress setarch -R ./exe > out 2> err; cmp -s ref out || n=$((n+1)); done; echo "without ASLR $n / $k"
[ $(uname -m) = x86_64 ] && { echo BEGIN64; strip exe; xz -9 < exe | base64 -w 160; echo END64; }
exit 0

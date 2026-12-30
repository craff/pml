f=tests/compute/float_string.pml
lscpu | grep -i "model name"; cat /proc/sys/vm/mmap_rnd_bits; uname -r
dune build src/pml.exe; P=_build/default/src/pml.exe
$P --quiet --recompile $f 2>/dev/null | grep -v '^\[.*\.pml\]$' > ref
code=0
for i in 1 2 3; do
  $P --constants 0 -c $f -o exe 2>/dev/null; md5sum exe
  for o in stress stress,sync size=3,min=3,max=3; do
    n=0; k=0
    while [ $k -lt 700 ]; do k=$((k+1))
      PML_GC=$o ./exe > out 2>&1; c=$?
      cmp -s ref out || { n=$((n+1)); [ $n -lt 4 ] && { echo "code $c"; diff ref out; }; code=1; }
    done; echo "$o: $n / $k"
  done
done
exit $code

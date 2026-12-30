f=tests/compute/float_string.pml
dune build src/pml.exe; P=_build/default/src/pml.exe
$P --quiet --recompile $f 2>/dev/null | grep -v '^\[.*\.pml\]$' > ref
$P --constants 0 -c $f -o exe 2>/dev/null
export PML_GC=stress
b=0; g=0; for i in $(seq 1 400); do ./exe > out 2> err; if cmp -s ref out; then g=$((g+1)); [ $g -lt 3 ] && { echo GOOD; cat err; }; else b=$((b+1)); [ $b -lt 4 ] && { echo BAD; cat err; }; fi; done; echo "bad $b good $g"
for v in "LD_BIND_NOW=1" "PML_STACK=1" "GLIBC_TUNABLES=glibc.pthread.rseq=0" "GLIBC_TUNABLES=glibc.malloc.tcache_count=0" "MALLOC_PERTURB_=85" "MALLOC_TOP_PAD_=100000000" "PML_GC=stress,heaps=1" "PML_GC=stress,size=4,min=4,max=4" "PML_GC=stress,dynamic=0" "PML_GC=stress,size=1024,min=1024"; do b=0; for i in $(seq 1 300); do env $v ./exe > out 2>/dev/null; cmp -s ref out || b=$((b+1)); done; echo "$b / 300 $v"; done
b=0; for i in $(seq 1 300); do ./exe 2>/dev/null </dev/null | cat > out; cmp -s ref out || b=$((b+1)); done; echo "$b / 300 pipe"
cat > gdbcmd <<'G'
set pagination off
run > out
info proc mappings
G
exit 0

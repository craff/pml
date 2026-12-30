f=tests/compute/float_string.pml
dune build src/pml.exe; P=_build/default/src/pml.exe
$P --quiet --recompile $f 2>/dev/null | grep -v '^\[.*\.pml\]$' > ref
$P --constants 0 -c $f -o exe 2>/dev/null
[ $(uname -m) = x86_64 ] && L="7f69da000000 7ef96a000000 7fe733800000" || L="ff7779200000 fff99e400000 ffd77f200000"
try() { n=0; for a in $L; do PML_AT=$a "$@" > out 2>/dev/null; cmp -s ref out || n=$((n+1)); done; echo "$n / 3 bad: $*"; }
ulimit -s; ulimit -Hs; lscpu | grep -i "l3\|^CPU(s)"; cat /sys/kernel/mm/transparent_hugepage/enabled; getconf PAGESIZE; ldd --version | head -1
export PML_GC=stress
try ./exe
try setarch -R ./exe
try env LD_BIND_NOW=1 ./exe
try env -i PML_GC=stress sh -c 'PML_AT=$0 ./exe' 7f69da000000
try env PML_STACK=1 ./exe
try env GLIBC_TUNABLES=glibc.malloc.hugetlb=0:glibc.malloc.tcache_count=0 ./exe
try env MALLOC_ARENA_MAX=1 ./exe
try env MALLOC_TOP_PAD_=100000000 ./exe
try env MALLOC_PERTURB_=85 ./exe
try taskset -c 0 ./exe
for g in stress,heaps=1 stress,sync stress,size=4,min=4,max=4 stress,size=1024,min=1024 stress,dynamic=0 size=1,min=1,max=1 size=2,min=2,max=2 size=1,min=1,max=1,heaps=1; do PML_GC=$g; try ./exe; echo "   ^ $g"; done
ls -l exe; exit 0

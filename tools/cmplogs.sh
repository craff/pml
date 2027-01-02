#!/bin/bash
# Compare the logs of the typing of two versions of pml: cmplog.sh OLD NEW [SECONDS]
# To run from the root of the repository, for instance: cmplog.sh HEAD~1 HEAD
ulimit -s unlimited
T=${3:-120}; D=$(mktemp -d)
for v in 1 2; do
  git worktree add -q --detach $D/$v ${!v} || exit 1
  (cd $D/$v && dune build --root . src/pml.exe 2> /dev/null) || exit 1
done
run() { (cd $D/$1; timeout $T _build/default/src/pml.exe --quiet --no-memo --recompile $3 $2 2>&1); }
cd $D/1
for f in $(git ls-files 'lib/*.pml' 'tests/*.pml' 'examples/*.pml'); do
  if [ ! -f $D/2/$f ]; then echo "absent $f"; continue; fi
  # first the .pmi of the included files, whose logs are compared with these files
  run 1 $f > /dev/null & run 2 $f > /dev/null; wait
  r=$(cmp <(run 1 $f "--log acestuzgmo") <(run 2 $f "--log acestuzgmo") 2>&1)
  case "$r" in
    "")      echo "same   $f" ;;
    *EOF*)   echo "start  $f ($r)" ;;
    *)       echo "DIFF   $f ($r)" ;;
  esac
done | tee /tmp/cmplog.txt
cd - > /dev/null
for v in 1 2; do git worktree remove --force $D/$v; done
echo "same: $(grep -c ^same /tmp/cmplog.txt), start: $(grep -c ^start /tmp/cmplog.txt)"
grep "^DIFF\|^absent" /tmp/cmplog.txt

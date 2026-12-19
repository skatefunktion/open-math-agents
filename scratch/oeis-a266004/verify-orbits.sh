#!/bin/sh
# From this directory with Lean 4.33.1 on PATH.
# Only Std is needed for these files. For the finite bound run
# (cd million && sh verify.sh) separately.
set -eu
export LEAN_PATH=".:${LEAN_PATH:-}"
for mod in A266004Counting A266004CoprimeClass A266004MoreClasses \
  A266004CoprimeCoverage A266004PairwisePell A266004DoublePell \
  A266004PellSix A266004Pell A266004PellClasses
do
  lean -o "$mod.olean" "$mod.lean"
  leanchecker --verbose "$mod"
done

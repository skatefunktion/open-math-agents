#!/bin/sh
# Use stock Lean with the pinned Mathlib and dependencies on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for m in A266004Seed A266004Local A266004Lift A266004Separation A266004FortySeven A266004EveryModulus
do
    echo "Verifying $m"
    lean -j 2 -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
done
echo 'Module replay complete'

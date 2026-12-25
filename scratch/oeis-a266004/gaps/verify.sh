#!/bin/sh
# Run in an environment with the pinned Mathlib on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for mod in A266004Example A266004TripleRoot A266004Osculation A266004Sextic A266004Tripling A266004Twice A266004Contact A266004Seed A266004Crossing A266004Obstruction A266004GapCore A266004Gaps
do
    echo "Verifying $mod"
    lean -o "$mod.olean" "$mod.lean"
    leanchecker --verbose "$mod"
done
echo 'Module replay complete'

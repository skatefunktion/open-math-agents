#!/bin/sh
# Run in an environment with the pinned Mathlib on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for mod in A266004CubicPath A266004Isogeny A266004CubicNorm A266004FiveRows A266004ResidueData A266004Lift A266004Projection A266004Prescribed A266004Twist
do
    echo "Verifying $mod"
    lean -o "$mod.olean" "$mod.lean"
    leanchecker --verbose "$mod"
done
echo 'Module replay complete'

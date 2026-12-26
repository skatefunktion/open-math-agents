#!/bin/sh
# Use stock Lean with the pinned Mathlib and dependencies on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for m in A266004SquarePell A266004SquareFamily A266004Inert A266004LocalSquare A266004CubicExample A266004PrimeSquare
do
    echo "Verifying $m"
    lean -j 2 -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
done
echo 'Module replay complete'

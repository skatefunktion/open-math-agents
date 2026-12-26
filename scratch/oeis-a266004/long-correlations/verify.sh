#!/bin/sh
# Use stock Lean with the pinned Mathlib and dependencies on LEAN_PATH.
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for m in A266004Sine A266004Window A266004Average A266004Criterion A266004Phase A266004Smooth A266004Sharp
do
    echo "Verifying $m"
    lean -j 2 -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
done
echo 'Module replay complete'

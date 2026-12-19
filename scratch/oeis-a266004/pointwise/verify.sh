#!/bin/sh
set -eu
cd "$(dirname "$0")"
export LEAN_PATH=".:${LEAN_PATH:-}"
lean --version
for mod in A266004Universal A266004Rational A266004Multiplicity A266004Progressions A266004Avoid A266004AvoidCorollary A266004PrimitiveAll A266004PairwiseAll A266004Descent A266004NoMordell A266004Rigidity A266004Residues A266004Barrier A266004RotatedPlus
do
    echo "Verifying $mod"
    lean -o "$mod.olean" "$mod.lean"
    leanchecker --verbose "$mod"
done
echo "Lean verification complete"

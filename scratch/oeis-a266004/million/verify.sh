#!/bin/sh
# Certificate for every n in [1, 1000000], using Lean 4.33.1 and its standard library.
# In this directory run: sh verify.sh
# A block stores one 68-bit record per integer, lowest record first:
# 16 low bits for x, then 21 for y and 31 for z. A266004Cert.sound verifies
# y^3 = x^4 + z^2 + n and advances to n+1. The leaf proofs use decide +kernel.
# One shared witness also satisfies y <= n^2, 50*y <= 1011*n, and if
# n >= 47579 then y <= n. See A266004Finite.bounded_through_one_million.
# The separate lower bound at n = 50 proves the factor 1011/50 is optimal.
# Final theorem: A266004Finite.optimal_linear_bound.
set -eu
export LEAN_PATH=".:${LEAN_PATH:-}"
lean -o A266004Cert.olean A266004Cert.lean
for src in A266004Block*.lean; do
  lean -o "${src%.lean}.olean" "$src"
done
lean -o A266004Million.olean A266004Million.lean
lean -o A266004Min50.olean A266004Min50.lean
lean -o A266004Sharp.olean A266004Sharp.lean
leanchecker A266004Cert
for src in A266004Block*.lean; do
  leanchecker "${src%.lean}"
done
leanchecker A266004Million
leanchecker A266004Min50
leanchecker A266004Sharp

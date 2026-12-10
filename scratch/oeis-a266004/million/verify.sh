#!/bin/sh
# Certificate for every n in [1, 1000000], using Lean 4.33.1 and its standard library.
# In this directory run: sh verify.sh
# A block stores one 68-bit record per integer, lowest record first:
# 16 low bits for x, then 21 for y and 31 for z. A266004Cert.sound verifies
# y^3 = x^4 + z^2 + n and advances to n+1. The leaf proofs use decide +kernel.
# The aggregate theorem is A266004Finite.through_one_million.
set -eu
export LEAN_PATH=".:${LEAN_PATH:-}"
lean -o A266004Cert.olean A266004Cert.lean
for src in A266004Block*.lean; do
  lean -o "${src%.lean}.olean" "$src"
done
lean -o A266004Million.olean A266004Million.lean
leanchecker A266004Cert
for src in A266004Block*.lean; do
  leanchecker "${src%.lean}"
done
leanchecker A266004Million

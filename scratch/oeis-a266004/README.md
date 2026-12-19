# A266004 · partial results

The [OEIS question](https://oeis.org/A266004) asks whether every positive integer
has a representation $y^3=x^4+z^2+n$ in nonnegative integers.
Write $a(n)$ for the smallest such $y$, or $-1$ if there is no representation.
**The universal statement remains open in this work.** This directory contains
Lean theorems and a separate analytic research draft.

The [fixed-target results](pointwise/README.md) include six exact
arithmetic progressions, rational points at every positive integer,
and primitive constructions with controlled multipliers. They also
identify restrictions on the quadratic Pell approach.

## Lean results

The following additions use Lean 4.33.1 with its standard library. The checks on
concrete data use kernel reduction. All declarations listed below have been
compiled and the modules replayed with leanchecker. No extra axioms were used.

| File or directory | Result |
| --- | --- |
| [million/A266004Million.lean](million/A266004Million.lean) | For every $1\le n\le10^6$ one witness has $y\le n^2$, $50y\le1011n$, and $y\le n$ if $n\ge47579$. |
| [million/A266004Min50.lean](million/A266004Min50.lean) | $a(50)=1011$. The witness is $(78,1011,31565)$. A strict test between successive squares excludes every smaller cube base. |
| [million/A266004Sharp.lean](million/A266004Sharp.lean) | For $q>0$, the bound $qa(n)\le pn$ with existence throughout the interval holds exactly when $1011q\le50p$. No optimality is claimed for the threshold 47579. |
| [A266004Counting.lean](A266004Counting.lean) | For every integer $t\ge1$, at least $4t^9$ targets in $[t^9,7t^9)$ have no solution with $12(y-\lfloor\sqrt[3]n\rfloor)<t^2$. The conclusion permits missing targets. |
| [A266004CoprimeClass.lean](A266004CoprimeClass.lean) | Every $n>0$ has one fixed $d>0$ with $\gcd(n,d)=\gcd(n,16)$ for which $nd^2$ admits positive solutions with unbounded $x$. |
| [A266004CoprimeCoverage.lean](A266004CoprimeCoverage.lean) and [additional cases](A266004MoreClasses.lean) | A fixed coprime multiplier is possible for at least 75 of the 128 residue classes. These include odd $n$, $4\bmod16$, $48\bmod64$ and $0\bmod128$. |
| [A266004PairwisePell.lean](A266004PairwisePell.lean) | Arbitrarily large odd $h$ solve $t^2=2h^2+2$. Each such $h\ge3$ gives a fixed target $4(h^2+4)^2(2h^2-1)$ with unbounded positive solutions whose three coordinates are pairwise coprime. |
| [A266004DoublePell.lean](A266004DoublePell.lean) | A second infinite family with $x\equiv2\bmod4$ and every common divisor of the three coordinates at most two. |
| [A266004PellSix.lean](A266004PellSix.lean) | For $D=3600s^2+576s+24$ and $T(s)=4D^2(2D-9)$, each $T(s)$ has positive solutions with unbounded $x$. The $k+1$ targets $T(2k),\ldots,T(3k)$ belong to distinct rational square classes. |
| [A266004Pell.lean](A266004Pell.lean) and [A266004PellClasses.lean](A266004PellClasses.lean) | A family avoiding the square classes of all divisors of any prescribed positive integer, and a quantitative separation argument. |

For example $h=7$ gives the target $1089892$ and the coprime triple
$(371,2697,25910)$. Two positive targets belong to the same rational
square class if their ratio is the square of a rational number.
The degree-six result immediately yields at least a constant times $X^{1/6}$
such classes below $X$ for large $X$. This last asymptotic formulation is
a consequence on paper. A representation of $nd^2$ need not descend to $n$.

Run the two checks from this directory with Lean 4.33.1 on PATH.
The second replays all 31 certificate blocks and the lower bound at 50.

~~~
sh verify-orbits.sh
(cd million && sh verify.sh)
~~~

The previous [gap and local results](A266004.lean) and
[progression count](A266004Density.lean) use Mathlib. The earlier
[exact constructions](A266004Exact.lean) use the standard library.
They are independent of these two checks.

## Analytic draft

[A cube minus a square and a fourth power](A266004AlmostAll.tex)
is a paper argument. It has not been peer reviewed or checked in Lean.
The main claims, subject to that qualification, are as follows.

* Sections 1–6 give $O_\varepsilon(X^{13/14+\varepsilon})$
  possible exceptions up to $X$, with positive witnesses in the indicated box.
* Section 7 counts targets with $a(n)-\lfloor n^{1/3}\rfloor=H$
  for any fixed positive integer $H$ in every fixed residue class.
  The order is $X^{5/6}$, with a leading constant and a power-saving error.
* Section 8 puts $a(n)-n^{1/3}$ between $n^{2/9}/\omega(n)$ and
  $n^{2/9}\omega(n)$ outside a set of natural density zero, for any positive
  function $\omega(n)\to\infty$. The argument also gives a power saving
  for $\omega(n)=n^\eta$, $\eta>0$.
* Section 9 separately derives an exponent of $11/12$ assuming a sixth
  moment bound for cubic sums. Sections 1–8 do not require this assumption.

A zero-density exceptional set can still be infinite. These estimates give no
decision for a prescribed exceptional integer. No claim of priority is made.

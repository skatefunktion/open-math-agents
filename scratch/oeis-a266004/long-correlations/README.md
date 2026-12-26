# A266004 at a prescribed integer

The [question in OEIS A266004](https://oeis.org/A266004) asks whether, for
each positive integer $n$, there are nonnegative integers $x,y,z$ with
$y^3=x^4+z^2+n$. **This research directory leaves the universal
existence statement open.** It contains partial results by skatefunktion.
No official proof file is changed.

## Distant correlations

All the estimates fix $n$ before the height tends to infinity. The papers
use their own normalizations. In particular, the first uses a raw weighted
count $R$, and the next two incorporate the factor $Q^{-1/6}$ in $R$.

* [JointCorrelations](JointCorrelations.tex) treats shifts of both
  the modulus and the frequency at once. With $Q$ the scale of $z$,
  the respective ranges have lengths of order $Q^{17/12}$ and $Q^{3/4}$.
  At smooth resolutions $Q^{1+\epsilon}$ and $Q^{5/12+\epsilon}$
  the argument gives a correlation main term equal to the smoothed
  overlap times $(R/Q^{1/6}-c_n)^2$. This uses the two prior arithmetic
  estimates identified in the paper. A vector field built from a divided
  difference separates distinct switched divisors.
* [LongShifts](LongShifts.tex) gives a sharp interval result. For example,
  if there are finitely many representations, shifts in an interior
  interval of length $Q^{17/20}$ at distance comparable to $Q$ have a
  positive correlation main term even for frequency windows separated
  by order $Q^{199/200}$.
* [FarModes](FarModes.tex) bounds nonconstant rational modes separately
  for denominators $1<d\le Q^{9/32}$ coprime to $6n$ and on average
  in larger dyadic ranges. [MixedArcs](MixedArcs.tex) derives an estimate
  by differencing on a growing union of arcs. Its complement is unresolved.

**The outstanding step** is visible in the first paper. A missing integer
would force a positive distant correlation $c_n^2P(d)$ in the limit
at each fixed shift with overlap $P(d)>0$. A strict upper bound below
that value on some unbounded sequence for one such shift would suffice
for that integer. Removing the common Fourier profile also removes the
contribution of actual solutions. The papers do not give this strict bound.

## A finite test from arbitrarily distant frequencies

[Counting squares](A266004Sine.tex) considers $M$ candidates with
$0\le D=y^3-x^4-n<H^2$. Form the sum $G(i)$ of $\cos(2\pi i\sqrt D)$
over those candidates. A length $2H$ sliding mean iterated $r$ times
gives the count of squares within $M/2^r$, uniformly in the starting
frequency. If $2^r>2M$ the nearest integer is the exact count.
The paper also treats the corresponding correlation of two disjoint
blocks at arbitrary distance. The two blocks use the same candidate
in each product.

The exact linear formula with fixed coefficients that works for every
starting point and all $D$ at that height has minimum span $2H(H-1)$.
The coefficient polynomial is the normalized product over all nonsquares
of the quadratics with roots $\exp(\pm2\pi\sqrt{-1}\sqrt D)$.
The paper proves that all coefficients are positive, symmetric and
strictly increasing to the center. In particular a nonempty list
without a square forces both signs in every block of $2H(H-1)+1$
samples. This conclusion follows from a positive weighted average and
a Vandermonde determinant. Existence of a height with average above
one half for every prescribed $n$ remains unproved.

## Constructions and restrictions

* [A266004Smooth](A266004Smooth.tex) gives actual solutions for every
  $n=2^a3^b5^c7^d t^{12}$ with nonnegative exponents and $t\ge1$.
  It proves $0<y\le n^2$ and $50y^3\le1011^3 n$. At $n=50$,
  $(78,1011,31565)$ attains the second bound and no smaller $y$ works.
  The family has density zero. The proof uses 20,736 base triples
  and weighted scaling.
* [A266004Sections](A266004Sections.tex) classifies rational polynomial
  identities for cubic $x$, quartic $y$ and $\deg z\le5$. They force
  $n=432u^6$. Its sextic exclusion needs the additional symmetry stated
  in the paper. [A266004Conic](A266004Conic.tex) restricts a low-degree
  Pell-conic construction. These restrictions do not exclude isolated
  integral solutions.

## Verification

Use Lean 4.33.1 and the matching Mathlib from the parent project.
With the dependencies on LEAN_PATH, run `sh verify.sh`. In a Lake checkout
use `lake env sh verify.sh` from this directory with dependencies built.
The script builds each module and invokes leanchecker on it.

| Module | Checked statement |
| --- | --- |
| [A266004Sine](A266004Sine.lean) | Square sign test and the implication from a positive quadratic form |
| [A266004Window](A266004Window.lean) | Unit-step exact filter, finite dependence and existence on a list |
| [A266004Average](A266004Average.lean) | Error and window bounds for the iterated average |
| [A266004Criterion](A266004Criterion.lean) | Half-threshold equivalence on boxes and the quantifier over all starting points |
| [A266004Phase](A266004Phase.lean) | Divided-difference identity and finite row and column sum inequality |
| [A266004Smooth](A266004Smooth.lean) | Existence and both upper bounds on the stated infinite family |
| [A266004Sharp](A266004Sharp.lean) | Minimality and attainment at 50 |

The analytic estimates, the strict positivity of the optimal coefficients,
the eigenvalue converse and polynomial classifications are paper arguments.
The finite and symbolic tests are independent diagnostics. They use
Python 3, SymPy and mpmath with assertions enabled.

```sh
for f in check_*.py verify_*.py
do
    python3 "$f" || exit 1
done
python3 verify_smooth.py 50 156921418836050
```

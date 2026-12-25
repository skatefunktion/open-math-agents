# A266004 at a fixed positive integer

Fix $n>0$ **before** choosing any coordinates. The [OEIS question](https://oeis.org/A266004)
is whether there are $x,y,z\ge0$ in the integers with $y^3=x^4+z^2+n$.
**This work does not settle the conjecture.** The target is unchanged.
There are no edits to the official proof, statement or reduction directories.

## What Lean proves

* [Prescription](A266004Prescribed.lean) proves that for every such input, every
  signed integer $R$ and every $k\ge0$, there are integers $y,f,g$ with
  $y^3=f^2+g^2+n$ and $f\equiv R\pmod{385^k}$. The proof works also at $n=0$.
* [Twist](A266004Twist.lean) fixes any positive $x$ dividing a power of 385.
  For any signed residue $u$ and any $k,B\ge0$, there exist nonnegative
  $y,z$ and a signed integer $d$ with $y>B$, $|d|>B$,
  $d\equiv u\pmod{385^k}$ and $y^3=x^4 d^2+z^2+n$.
* [CubicNorm](A266004CubicNorm.lean) and [FiveRows](A266004FiveRows.lean)
  give the identity and integral starting points. [ResidueData](A266004ResidueData.lean)
  checks $5(5^2+7^2+11^2)=975$ certificates by kernel reduction.
  [Lift](A266004Lift.lean) and [Projection](A266004Projection.lean) handle
  the passage from residues to arbitrarily high powers.
* [CubicPath](A266004CubicPath.lean) gives the linear parametrization from
  an admissible seed, its converse, injectivity, the cubic identity, and
  unbounded cube bases on this auxiliary surface.
  [Isogeny](A266004Isogeny.lean) checks three polynomial identities
  for the rational point construction.

Run `sh verify.sh` with Lean 4.33.1 and Mathlib available on `LEAN_PATH`.
The script compiles the nine files and replays each module with `leanchecker`.
The finite tables use `decide +kernel`. The proofs use only the standard
axioms `propext`, `Classical.choice`, `Quot.sound` or subsets.

## What the papers add

These arguments are research drafts. The sieve, rational approximation,
singularity classification and analytic estimates have not been formalized.

1. [Prescribing one coordinate](A266004Prescription.tex) explains the Lean
   results. At $n=4974$, both $584^3=6161^2+12697^2+4974$ and
   $20^3=5^4+49^2+4974$ hold. The first uses
   $6161=1+16\cdot385=61\cdot101$, which lies strictly between two squares.
   The second is an actual solution to the original equation.
2. [Gaussian norms](A266004Gaussian.tex) fixes $n,M,B>0$ and any positive
   $x$ that is odd unless $n\equiv8\pmod{16}$, in which case $x$ must be
   twice an odd integer. For these inputs there are infinitely many triples
   $y,z,d>B$ with $y^3=x^4d^2+z^2+n$, $d\equiv1\pmod M$, $\gcd(d,nx)=1$,
   and $\Omega(d)\le9$, counting prime factors with multiplicity. All primes
   dividing $d$ exceed $B$. The proof uses [integral Hilbert irreducibility](https://arxiv.org/abs/2009.07254)
   and [Richert's theorem for integer inputs](https://arxiv.org/pdf/1410.3333#page=1).
3. [A cubic path](A266004Four.tex) obtains $\Omega(d)\le4$ when $n$ is
   $0,3,4,6,7$ modulo 8 and is not $8$ modulo 32. Here $x$ is chosen from an
   unbounded set of primes, doubled for $n\equiv24\pmod{32}$. This uses the
   [earlier line identity](../pointwise/RotatedPlus.md) with a primitive
   seed away from two. It includes a different proof of the nonaxial case
   of the [earlier repeated-root result](../gaps/A266004TripleRoot.md).
4. [Row shears](A266004Shear.tex) excludes a constant times a polynomial
   square along every single rational row shear of the stated type.
   A finite search suffices for each degree-eight case with square leading
   coefficient. Individual square values do occur.
5. [Isogeny](A266004Isogeny.tex) gives arbitrarily large positive rational
   points integral at any specified finite set of primes away from 2, 3, 7,
   with 11 a unit in all coordinates. The 2, 3, 7 part of the least $m$
   making $m^3x,m^4y,m^6z$ integral divides 84. There is an absolute bound
   on $\Omega(m)$, without retaining the old numerical bound or splitting
   conditions from the [previous construction](../gaps/A266004Contact.tex).
6. [A correlation at one prescribed integer](FixedDelta.tex) gives a positive
   main term and a diagonal estimate. The off-diagonal inequality (3)
   remains a sufficient condition, with no proof of that inequality here.

Even a positive $d$ with $d\equiv1\pmod M$ and very few prime factors
can have prime factors to odd powers. The constructions can change with
$M$. For a positive square $d=s^2$ the true fourth-power base would be
$xs$. The square condition is still missing in general. Rational points
can have other denominator primes outside the specified set.

## Reproduction

* `python3 integral_lift.py 4974 1 3` constructs a point at a prescribed
  target, signed residue, and exponent. Without arguments it checks the
  table, 512 prescriptions, 96 twists, and both examples. Use Python 3.9+
  with the adjacent Lean data file. The table is read as text.
* `python3 check_gaussian.py` and `python3 verify_isogeny.py` need only
  the standard library. They check the finite inputs to the papers.
* `python3 verify_shear.py` and `python3 verify_descent.py` use SymPy
  (tested with 1.13.3). Keep Python assertions enabled.
* Each TeX source is independently typesettable with Tectonic. For background
  see the earlier [contact identity](../gaps/A266004Contact.lean) and
  [singular series](../pointwise/A266004Pointwise.tex).

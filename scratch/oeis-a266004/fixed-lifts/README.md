# Fixed inputs, actual solutions and congruence tests

The [OEIS A266004 question](https://oeis.org/A266004) asks whether
every positive integer $n$ admits $y^3=x^4+z^2+n$ with nonnegative
integer $x,y,z$. **The universal assertion remains open in this work.**
This research directory is separate from the official proof tree.

## Exact answers and a limitation of a restricted formula

For every $T\ge0$, the target $343+47T^2$ has an exact solution
$(x,y,z)=(T,T^2+7,T^3+10T)$. A tempting alternative sets
$y=4u^2+7$ and $z=8u^3+21u$. When $T=4^s$, this would require
$x^4+47\cdot2^{4s}=147u^2$. It has solutions modulo every positive
integer and a rational solution, yet no integral solution.
For example $390$ has the unrestricted solution $(1,8,11)$.

[A266004Direct](A266004Direct.tex) gives the proof and three further
paper results. The modular and integral conclusions extend to products
of primes congruent to one modulo 168. Replacing seven by a variable
$a$ gives $G(a,u,x)=a^3+3a^2u^2-x^4$. This expression covers all
residues, but any finite list of rational $a$ fails simultaneously at
infinitely many represented inputs in every progression. Even with
arbitrary integer $a$, at most
$O(N^{3/4}\log(2N)+X^{5/3}\log(2X))$ positive inputs up to $N$
arise from $G$ with $|x|\le X$. This says nothing about the existence
of solutions with unrestricted height.

[fixed_input.py](fixed_input.py) tests a larger family of exact solutions.
For example, run `python3 fixed_input.py 390 1095 10`. A miss is
inconclusive. Without arguments it checks examples, local gradients
and 861 explicit Chinese remainder certificates. The function
`exclude_centers(h, residue, modulus)` produces an exact solution and
a prime witness against every integer $a$ in $[-h,h]$.

## The square multiplier

[A266004Lift](A266004Lift.tex) constructs, for every fixed $n,M>0$,
arbitrarily large positive $x,y,z,m$ satisfying
$y^3=x^4+z^2+nm^2$, $M\mid x$, and $m\equiv1\pmod M$.
For all integer inputs in the indicated family one has $|m|>1$.
A separate paper proof gives all reduced residue classes for $m$,
at most four prime factors counted with multiplicity, and coprimality
to $nxyz$ and all primes up to a prescribed bound. The multiplier
here changes $n$. The separate factor $d$ in the fifth paper below
changes the fourth-power term instead.

## Other paper arguments

- [A266004Parabola](A266004Parabola.tex) classifies formulas on
  $nt^2$ with constant or linear fourth-power base.
- [A266004Induction](A266004Induction.tex) bounds which prime inputs
  can be reached from smaller integers by a finite list of rational
  maps subject to the stated homology hypothesis.
- [A266004Seven](A266004Seven.tex) gives $\Omega(d)\le7$ for
  $n\equiv2\pmod8$ in $y^3=x^4d^2+z^2+n$. A square $d$ would
  solve the problem, but the bound on $\Omega$ does not ensure this.
- [A266004DegreeSix](A266004DegreeSix.tex) treats a restricted
  polynomial ansatz for a Pell construction.
- [A266004Optimal](A266004Optimal.tex) finds the common weighted
  denominator for a specified family of rational points.
- [ShiftedRoots](ShiftedRoots.tex) derives consequences of an exception
  for modular root sums. The required control of distant correlations
  is missing. This article builds on the earlier cited drafts.

## Verification

The Lean modules use Lean 4.33.1 and Mathlib. With the matching Mathlib
build and its dependencies on `LEAN_PATH`, run `sh verify.sh` from a
writable copy. It builds all six modules and runs Lean's `leanchecker`.
The formal scope is limited to the following statements and helpers.

| Module | Scope |
| --- | --- |
| A266004Seed | Earlier finite-field and lifting lemmas, included to make the directory self-contained |
| A266004Local | The initial cubic expression takes the value one modulo every positive integer |
| A266004Lift | The positive unbounded construction with the multiplier in the class of one |
| A266004Separation | Both unit values excluded in that family. Exact solutions at $3u^2$ |
| A266004FortySeven | The exact solution, restricted identity and impossibility for powers of four |
| A266004EveryModulus | Solutions of the restricted congruence at every square parameter and every modulus |

The other mathematical arguments are research drafts subject to review.
The Python programs use Python 3, with SymPy for symbolic calculations.
Run each with assertions enabled. The finite and symbolic checks do not
verify the sieve, analytic, algebraic-geometric or topological arguments.
The TeX articles compile independently with Tectonic.

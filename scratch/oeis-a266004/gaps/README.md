# A266004 · prescribed minima and integer solutions

The [OEIS question](https://oeis.org/A266004) asks whether for every
positive integer $n$ there exist nonnegative integers $x,y,z$ with
$y^3=x^4+z^2+n$. **The universal assertion remains open in this work.**
These files are partial results. No change to the target or the formal
proof directory is proposed.

## Prescribing the value of the sequence relative to the cube root

For **every** modulus $m>0$, residue $a$, gap $H\ge0$, required count
$j\ge1$ and bound $B$, there exists a noncube $n>B$ in the chosen class
such that the least possible cube base is
$Y=\lceil\sqrt[3]{n}\rceil+H$. At that least base there are at least
$j$ positive solutions with distinct fourth-power bases $x$, each
divisible by $m$. The minimum is taken over **all** nonnegative solutions.

* [A266004Gaps.prescribed](A266004Gaps.lean) proves this with $k=j-1$.
  [ExactGap](A266004GapCore.lean) gives the full quantified statement.
  The target $n$ is constructed after the other data are fixed.
* [Seed](A266004Seed.lean) solves $y^3-z^2\equiv a\pmod m$ at every
  modulus. [Tripling](A266004Tripling.lean) gives a single offset with
  arbitrarily many decompositions into a fourth power and a square.
  [Obstruction](A266004Obstruction.lean) excludes an earlier cube by
  an inert prime. [Crossing](A266004Crossing.lean) places $n$ between
  consecutive cubes. [GapCore](A266004GapCore.lean) combines these
  ingredients using the Chinese remainder theorem.
* [Example](A266004Example.lean) checks all solutions with $y\le20$
  at $n=4974$. The ceiling cube root is 18 and the minimum is 20.
  The pairs $(x,z)$ are exactly $(1,55),(5,49),(7,25)$.
* [Twice](A266004Twice.lean) gives another construction with two
  distinct witnesses. [The counting paper](A266004Clusters.tex)
  derives lower bounds for any prescribed count, and matching powers
  $X^{2/3}$ up to logarithms for two witnesses at a prescribed gap.

## Fixed targets with unbounded positive coordinates

* [TripleRoot](A266004TripleRoot.lean) proves this for every
  $n=432u^6$, $u>0$, and proves these targets are never cubes.
  The family is $x=t^3$, $y=t^4+12u^2$, $z=6ut^4+36u^3$.
  [The accompanying note](A266004TripleRoot.md) classifies a related
  family of quadratic paths by a rational descent.
* [Sextic](A266004Sextic.lean) proves unboundedness for $n=343H^6$
  whenever $H>0$ and $Hu^2=24r^2+13$ has a natural solution.
  [The note](A266004Sextic.md) derives the formula and its limitation.
* [Polynomial sections](Sections345.tex) classifies positive constant
  remainders for $\deg X=3,\deg Y=4,\deg Z\le4$ and rules out all
  nonconstant linear remainders there. For degree five of $Z$ the
  exclusion is **finite**, through height 65535 of its normalized
  fourth-degree coefficient. The other coefficients have no height cap.

## Rational constructions and analytic estimates

* [Line contacts](A266004Contact.tex) gives solutions at
  $n(d_0m)^{12}$ for every $n>0$, with $d_0\mid924$ and arbitrarily
  large $m$ supported on primes $1\bmod4$ outside a prescribed finite
  set, with at most 324 factors counted with multiplicity. The paper
  explains optimality within this construction. [Lean](A266004Contact.lean)
  checks the core algebra. The sieve and the optimality proof are on paper.
* [Parabolic contact](A266004Osculation.tex) removes prescribed inert
  prime powers from the denominator of a special family of rational
  points. Other primes can enter. [Lean](A266004Osculation.lean) proves
  the identities, divisibilities and resulting scaled integer equation.
* [Short intervals](SquarefreeIntervals.tex) bounds the exceptional set
  in $[N,N+T]$ for $N^{12/13}\le T\le N$. For $T=N$ the number of
  exceptions with $xyz$ required squarefree is
  $O_\varepsilon(N^{41/42+\varepsilon})$.
* [Signed estimates](AbsoluteMinorArcs.tex) shows why a direct estimate
  with absolute values loses a power. At a fixed positive $n$, Proposition 3
  obtains a positive main term on an enlarged union of arcs. The integral
  on its complement could still cancel that main term. The argument uses
  [the earlier singular series paper](../pointwise/A266004Pointwise.tex).

The TeX and Markdown arguments are research drafts. Only the results
explicitly stated in the Lean sources have kernel checks.

## Reproduction

Use Lean 4.33.1 and a compatible Mathlib environment on LEAN_PATH.
From this directory run the following commands. The Lean script compiles
the twelve modules and replays each with leanchecker. The last two Python
checks use SymPy 1.13.3. The sieve uses C++17 and no third-party libraries.

```sh
sh verify.sh
python3 check_contact.py
python3 contact_examples.py 50 --through 500
python3 check_osculation.py
python3 verify_sections.py
python3 verify_triple_root.py
c++ -std=c++17 -O3 search5.cpp -o search5
./search5
```

Each TeX article builds independently with Tectonic. The signed estimates
use the notation of the short interval article.

# A266004 · six progressions and fixed targets

The question asks whether $y^3=x^4+z^2+n$ has a solution in nonnegative
integers for every positive $n$. **The universal integer statement is open
in this work.** The files here distinguish exact integral results, rational
solutions, results at multiples and restrictions on specific methods.

## Where the original equation is solved

Put $M=7530804509065488$, $D=23518$, $K=MD^{12}$ and $S=16791852$.
The three forms in [A266004Universal.lean](A266004Universal.lean) have
degrees 3, 4 and 6 and satisfy

$$Y(T,V)^3-X(T,V)^4-Z(T,V)^2=KTV^{11}.$$

* [A266004Progressions.lean](A266004Progressions.lean) proves the exact
  natural-number conclusion for every positive multiple of $K$ and for
  $n=M(Dt+rv)v^{11}$ with natural $t,v$ and
  $r\in\{887,7273,7971,15825,15853,22937\}$. Taking $v=1$ gives six
  progressions with common difference 177109460444202146784.
  For example the first starts at 6679823599541087856, represented by
  $(x,y,z)=(7757049,4966143921,344756873972952)$.
* [A266004Multiplicity.lean](A266004Multiplicity.lean) proves that for
  each $k\ge0$ every positive multiple of $(S 2^k)^{12}$ has at least
  $k+1$ positive solutions. The powers of two dividing the fourth-power
  bases are exactly $2^{3+3i}$ for $0\le i\le k$.
* [A266004Barrier.lean](A266004Barrier.lean) includes a different exact
  family. For $n=3u^6$ with $u$ odd, the smallest fourth-power base is one.

## Results at each prescribed positive integer

* [A266004Rational.lean](A266004Rational.lean) proves the cleared
  equations for every $n(Sd)^{12}$, $d>0$. They give infinitely many
  rational solutions at $n$, with unbounded $x$ and denominators
  supported on $2,3,7,11,17,1069$ by taking $d=2^j$.
* [A266004Avoid.lean](A266004Avoid.lean) and
  [the corollaries](A266004AvoidCorollary.lean) give positive
  representations at $nd^6$ with $d$ arbitrarily large and coprime to
  any prescribed positive modulus. Each $n$ is the exact gcd of two
  distinct, arbitrarily large represented integers of this form.
* [A266004PrimitiveAll.lean](A266004PrimitiveAll.lean) gives unbounded
  positive primitive solutions at $nm^2$ with $m$ coprime to $nx$.
  [A266004PairwiseAll.lean](A266004PairwiseAll.lean) gives a second
  family with $x,y,z$ pairwise coprime and $m$ coprime to $n$.
  In both results the multiplier varies. Neither gives $m=1$ in general.

## Limits of two approaches

[A266004Rigidity.lean](A266004Rigidity.lean) and
[A266004Descent.lean](A266004Descent.lean) force an integral
representation $n=v^3-s^2$ whenever a centered quadratic Pell identity
gives the required integral sample. [A266004Residues.lean](A266004Residues.lean)
and [A266004Barrier.lean](A266004Barrier.lean) restrict such targets to
at most 60 classes modulo 448. [A266004NoMordell.lean](A266004NoMordell.lean)
rules out $v^3=s^2+3u^6$ for odd $u$.

Allowing both square coordinates to be cubic gives exactly 19 possible
classes modulo 32 across all integral targets in that family. See
[A266004RotatedPlus.lean](A266004RotatedPlus.lean) and the
[normalization and examples](RotatedPlus.md). The preliminary
normalizations from rational coefficients are on paper. Neither
obstruction applies to arbitrary integral solutions.

## Reproduce the checks

Use Lean 4.33.1 with leanchecker, and Python 3 with assertions enabled.
The Lean modules need only the standard library. The first command writes
local .olean files and replays all 14 modules.

~~~
sh verify.sh
python3 verify_universal.py
python3 check_pointwise.py 2000
~~~

The second command reconstructs the polynomial coefficients with exact
fractions and checks all six transformations. The last one compares the
prime formula with direct counts for all 277045 residues over 301 primes
from 5 through 1999. These are finite tests.

## Paper arguments

The following drafts have not been peer reviewed. Only the portions
explicitly linked to Lean declarations above are formalized. There is
no claim of priority. Each source is a standalone TeX document.

1. [Six progressions and rational points](A266004SixProgressions.tex)
   derives the forms and classifies their integral values. Within this
   family $K$ is the least common multiplier and $S$ the least common
   weighted scale. Rational solutions are dense on the real surface
   when denominators are unrestricted. A separate application of
   Iwaniec's theorem gives squarefree $m$ with at most two prime factors
   outside any prescribed finite set for the target $nm^2$.
2. [The singular series at a fixed integer](A266004Pointwise.tex)
   obtains a positive major-arc main term and denominator truncation
   error $O_n(Q^{-1/6})$. The pointwise minor-arc term is uncontrolled.
3. [Rational sections and Pell conics](A266004Conics.tex) treats
   parametrizations at fixed $n$ and explains the descent to the
   centered construction.
4. [Obstructions to progression formulas](A266004Progressions.tex)
   treats rational formulas for $At+B$ with nonzero $A$. A formula giving
   integral triples at every sufficiently large integer on an odd-step
   progression requires fourth-power base of degree at least six and
   a reduced coefficient denominator divisible by 16.

Real density, local solvability, a positive arithmetic factor and
integral representations of multiples each leave open the possibility
of an exceptional positive integer.

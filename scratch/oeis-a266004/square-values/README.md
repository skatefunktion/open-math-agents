# Exact square coefficients at a fixed positive integer

The [A266004 question](https://oeis.org/A266004) asks if every positive
integer $n$ admits nonnegative integers $X,y,z$ with
$y^3=X^4+z^2+n$. **The universal statement remains unresolved in
this work.** The goal here is to fix $n$ first and to realize the
coefficient $d$ in $y^3=x^4d^2+z^2+n$ as a genuine square $s^2$,
giving $X=xs$. These are partial results outside the official proof tree.

## Prime squares for almost all inputs

The main analytic result of this set of drafts is in
[PrimeAlmostAll](PrimeAlmostAll.tex). Fix any positive integers $x,m$
and any residue $r$ coprime to $m$. For every fixed $K>0$, outside at most
$O_{x,m,K}(N/(\log N)^K)$ integers in $[N,2N]$, there is an exact solution
with $d=p^2$, $p$ prime, $p\equiv r\pmod m$, $p\nmid nyz$ and
$xp,y,z$ of orders $N^{1/4},N^{1/3},N^{1/2}$. In particular one can take
$x=1$, $r=1$. This argument averages over $n$ and gives no guarantee
for an individual input. The paper uses the earlier signed
circle method estimates, with a new treatment of the prime weights.
It is a paper proof subject to review, outside the Lean verification.

## Two tests that produce actual solutions

1. [Pell lift](A266004SquarePell.lean). Suppose positive integers $c,h,u$
   and a nonnegative integer $t$ satisfy
   $n=4c^2h^3(2c-9h)$ and $t^2+c^2+6h^2=cu^2+6ch$, with $c$ nonsquare.
   Then $x=cu$ works for every modulus $M>0$ and bound $B$.
   There are $s,y,z>B$ with $s\equiv1\pmod M$ and
   $y^3=x^4(s^2)^2+z^2+n$. [SquareFamily](A266004SquareFamily.lean)
   certifies an infinite family, a quaternion identity and $n=67760$.
   Every input of this form also has an elementary solution with $X=0$.
   The lift adds unbounded positive solutions. The [paper](A266004SquarePell.tex)
   proves termination of the seed search. Large Pell units can slow it down.
2. [Prime square](A266004PrimeSquare.lean). Try $d=p^2$ with $p$ prime
   and ask whether $(n+(xp)^4-b^3)/(3b^2)=u^2$ for a positive integer $u$.
   Then $y=4u^2+b$, $z=8u^3+3bu$ work. The file also proves
   $\gcd(y,z)=1$ for odd $b$ coprime to $u$.
   At $x=1$, the [bounded test](PrimeSquare.tex) gives solutions with a
   prime fourth-power base and pairwise coprime positive coordinates.
   The paper obtains order $T^{3/4}$ distinct successful inputs in
   $[T,2T]$ in each fixed arithmetic progression and gives a shorter
   interval result. This particular bounded family has density zero. The analytic result above allows general $y,z$ and therefore reaches a larger set of targets.

~~~sh
python3 square_seed.py 100 --modulus 1 --bound 0
python3 prime_square.py 104156309
python3 prime_square.py 174954579 --x 5
~~~

The first command gives $s=305$ and
$465129^3=1525^4+317211158^2+100$. The second gives $p=101$ and
$30846919^3=101^4+171323796457^2+104156309$.
A negative test only excludes that construction.

## Other Lean results

* [Inert](A266004Inert.lean) proves the least possible fourth-power
  base is one at $n=3u^2$ if $u=a^3 b$ is coprime to six and each prime
  divisor of $b$ is two modulo three. It uses a lattice argument and
  descent. The identity at $X=1$ holds for all $u$.
* [LocalSquare](A266004LocalSquare.lean) gives an explicit octic in the
  equation at $n=x=1$. For every modulus there is an input giving a
  square unit modulo it, but no integer input gives a square on the
  indicated progression. The original equation at one is soluble.
* [CubicExample](A266004CubicExample.lean) constructs positive solutions
  with $d=1$ for a family parametrized by $u>0$, $k\ge10(1+u^2)$.
  It proves $4n\ge7k^6$ for the resulting target.

## Additional paper arguments

These drafts require separate review. The counting estimates, local to
global arguments and analytic bounds are not Lean theorems.

* [Counting seeds](QuaternionCountExtended.tex) proves a lower bound
  of order $T^{1/4}/(\log T)^5$ in any fixed residue class containing
  one seed, with a bound on the number of prime factors of $n$.
* [The least base](A266004Inert.tex) includes a split-prime extension.
  [Binary cubics](A266004Thue.tex) gives a finite list of Thue equations
  for deciding whether $X=0$ at $3u^2$ for $u$ coprime to six. A residue
  test gives least base one for $3\cdot13^{2j}$.
* [Local squares](A266004LocalSquare.tex) constructs polynomials at each
  fixed $n$ that pass every local square test and miss both signs of
  an actual square. [Two-prime tests](A266004Patterns.tex) replaces a
  finiteness argument by matching characters of a finite group of
  square classes. [Cubic paths](A266004CubicLocal.tex) treats nineteen
  classes modulo 32 and also exhibits a cubic retaining a square.
* [Fixed-input count](InertModulus.tex) starts from the earlier
  singular series and removes the three coordinate planes in a
  transformed count. The error for that removal in the longer range
  is $O_{n,\varepsilon}(Q^{-2/39+\varepsilon})$ in root mean square.
  The correlations between distinct terms with three nonzero frequencies
  remain uncontrolled. This is not an error bound for the entire count.

## Reproduction

Use Lean 4.33.1 with the corresponding Mathlib on LEAN_PATH.
The six modules use standard axioms only. The script compiles each and
runs leanchecker. Python 3.9 or newer suffices. Only the cubic symbolic
check requires SymPy. Keep Python assertions enabled.

~~~sh
sh verify.sh
python3 square_seed.py
python3 prime_square.py
python3 verify_quaternion_count.py
python3 check_thue.py
python3 verify_inert.py
python3 check_prime_series.py
python3 verify_cubic_local.py
~~~

Each TeX file is standalone. The numerical checks verify identities
and small cases. They do not verify the asymptotic claims.

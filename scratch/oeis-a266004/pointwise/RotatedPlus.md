# Quadratic paths with two cubic coordinates

Let $N$ be a positive integer. Suppose $Y,P,Z$ are polynomials over
$\mathbb Q$ with $\deg Y=2$ and
$$
Y(t)^3=P(t)^2+Z(t)^2+N.
$$
If $Y(t_0)$ is integral at a rational argument $t_0$, then
$$
N\bmod 8\in\{0,3,4,6,7\},\qquad N\not\equiv8\pmod{32}.
$$
Every one of these nineteen residue classes modulo 32 is attained with two cubics of degree three
and positive integers $X,Y(t_0),Z(t_0)$ satisfying $P(t_0)=X^2$.
The exclusion concerns these polynomial identities only. It does not
exclude individual solutions of the original equation.

## Proof

A translation over $\mathbb Q$ puts $Y(t)=a t^2+b$. Comparing leading
terms shows that $a>0$, both square coordinates have degree at most
three and their cubic coefficients $l,m$ satisfy $l^2+m^2=a^3$.
Use a new variable $q=a t$ and polynomials
$$
\widehat Y=aY(q/a)=q^2+A,\qquad
Q=lP(q/a)+mZ(q/a),\qquad R=mP(q/a)-lZ(q/a).
$$
Then $Q$ is a monic cubic, $R$ has degree at most two and
$\widehat Y^3=Q^2+R^2+a^3 N$. Write
$Q=q^3+Bq^2+Cq+D$ and $R=cq^2+eq+f$.

Coefficient comparison gives $B=0$, $3A=2C+c^2$, $D=-ce$,
$3A^2=C^2+2cf+e^2$, $e(f-cC)=0$, and $A^3=D^2+f^2+a^3N$.
If $e\ne0$, then $f=cC$ and $e^2=3(A-C)^2$, impossible over
$\mathbb Q$ for nonzero $e$. Thus $e=D=0$. For $V=A-C$ and $S=f-cC$
the same equations become
$$
A+2V=c^2,\qquad 2cS=3V^2,\qquad V^3=S^2+a^3N.
$$

Set $v=V/a$, $y=Y(t_0)$, and $T=2S(a t_0)/a^2$ with $t_0$ translated
along with the polynomials. The preceding equations imply
$$
v^3-N=(Sl/a^3)^2+(Sm/a^3)^2,\qquad
T^2+9v^4=4(v^3-N)(y+2v).
$$
Write $v=j/k$ in lowest terms with $k>0$. Then
$$
(k^2T)^2+9j^4=4(j^3-Nk^3)(ky+2j).
$$
The rational number $k^2T$ has integral square and is therefore integral.
Reducing modulo four forces $j$ even, hence $k$ odd.

The integer $(jk)^3-Nk^6$ is a sum of two rational squares. If
$D^2((jk)^3-Nk^6)=U^2+W^2$ with integers $D>0,U,W$, every factor
two in $D$ forces both $U,W$ even by reduction modulo four.
Cancel these factors until $D$ is odd. Modulo eight the left side is
$-N$ while a sum of two squares is $0,1,2,4$ or $5$. This proves the
restriction modulo eight.

For the remaining exclusion suppose $N\equiv8\pmod{32}$. If
$j\equiv2\pmod4$, then $j^3-Nk^3$ is divisible by $16$.
The equation for $(k^2T)^2$ then gives $16\mid(k^2T)^2$, so
$4\mid k^2T$. Dividing the equation by $16$ yields
$$
(k^2T/4)^2+9(j/2)^4\equiv0\pmod4,
$$
impossible for odd $j/2$. It follows that $4\mid j$.
Now $(jk)^3-Nk^6\equiv24\pmod{32}$. Division by eight preserves the
property of being a sum of two rational squares, since
$(U^2+W^2)/8=((U+W)/4)^2+((U-W)/4)^2$.
The resulting integer is $3\bmod4$, impossible by the same
odd-denominator argument.

## An exact criterion for a prescribed point

Suppose $N>0$ and a point $U=(X^2,Z)$ and $y$ are given with
$R=\lVert U\rVert^2=y^3-N>0$. There is a rational quadratic path
through this point, with both square coordinates of degree at most
three, if and only if the quartic
$$
T^2=-v^4+4yv^3-8Nv-4Ny
$$
has a rational point $(v,T)$. Necessity follows by expanding the
second identity for $T$ above.

For sufficiency let $J(p,q)=(-q,p)$ and set
$$
D=2y^2+2yv-v^2,\qquad W=\frac{D U+T JU}{2R},\qquad
F=U-(y-v)W.
$$
The quartic gives $D^2+T^2=4R(y+2v)$. Hence
$\lVert W\rVert^2=y+2v$ and $U\cdot W=D/2$. Substitution yields
$F\cdot W=3v^2/2$ and $\lVert F\rVert^2=v^3-N$. This last quantity
is positive. If $F=0$, then $F\cdot W=0$ forces $v=0$, contradicting
$N>0$. Define
$$
W(t)=W+tJF,\qquad Y(t)=\lVert W(t)\rVert^2-2v,\qquad
U(t)=F+(Y(t)-v)W(t).
$$
The leading coefficient of $Y(t)$ is $\lVert F\rVert^2>0$.
At $t=0$ this recovers the prescribed point. At every $t$ the dot
product $F\cdot W(t)=3v^2/2$ stays fixed, giving
$$
\lVert U(t)\rVert^2=v^3-N+3v^2(Y(t)-v)+(Y(t)+2v)(Y(t)-v)^2=Y(t)^3-N.
$$
This criterion describes which points lie on these paths. It does not
construct an initial integral point for a given $N$. The converse is
a paper argument.

## Sharpness modulo 32

In the table below put $a=l^2+m^2$, $c=3v^2/2$, $N=v^3-a$ and
$$
\begin{aligned}
Y(q)&=(q^2+c^2)/a-2v,\\
P(q)&=m+(mc-lq)(Y(q)-v)/a,\\
Z(q)&=l+(lc+mq)(Y(q)-v)/a.
\end{aligned}
$$
Both cubics have nonzero leading coefficients. Expansion gives
$$
P^2+Z^2=a+3v^2(Y-v)+(Y+2v)(Y-v)^2=Y^3-N.
$$
At the specified argument $q$, each row has $P(q)=X^2$.

| $N\bmod32$ | $N$ | $v$ | $l$ | $m$ | $q$ | $X$ | $Y(q)$ | $Z(q)$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 32 | 4 | 4 | 4 | 24 | 2 | 28 | 148 |
| 3 | 3 | 2 | 2 | 1 | 3 | 1 | 5 | 11 |
| 4 | 164 | 6 | 6 | 4 | 36 | 2 | 69 | 573 |
| 6 | 6 | 2 | 1 | 1 | 6 | 1 | 32 | 181 |
| 7 | 39 | 4 | 3 | 4 | 32 | 2 | 56 | 419 |
| 11 | 395 | 8 | 6 | 9 | 144 | 3 | 240 | 3718 |
| 12 | 12 | 4 | 6 | 4 | 16 | 2 | 8 | 22 |
| 14 | 206 | 6 | 3 | 1 | 18 | 1 | 312 | 5511 |
| 15 | 47 | 4 | 4 | 1 | 6 | 1 | 28 | 148 |
| 16 | 112 | 8 | 12 | 16 | 128 | 4 | 48 | 332 |
| 19 | 19 | 10 | 30 | 9 | 45 | 3 | 5 | 5 |
| 20 | 84 | 10 | 30 | 4 | 20 | 2 | 5 | 5 |
| 22 | 54 | 6 | 9 | 9 | 54 | 3 | 24 | 117 |
| 23 | 87 | 14 | 49 | 16 | 96 | 4 | 8 | 13 |
| 24 | 24 | 4 | 6 | -2 | -28 | 8 | 26 | 116 |
| 27 | 27 | 4 | 6 | 1 | 4 | 1 | 8 | 22 |
| 28 | 220 | 8 | 6 | 16 | 256 | 4 | 240 | 3718 |
| 30 | 126 | 6 | 3 | 9 | 162 | 3 | 312 | 5511 |
| 31 | 255 | 8 | 16 | 1 | 6 | 1 | 20 | 88 |

## Correspondence with the Lean file

After centering, take a positive integer $H$ clearing the denominator
of the translated $t_0$ and substitute $t=k/H$. The sampled $k$ is
integral. Choose a positive common multiple $d$ of all denominators in
the new polynomial coefficients. Multiplying the quadratic by $d^2$
and each cubic by $d^3$ gives integer coefficients, target $d^6N$,
and sampled quadratic value $d^2 y$. These are precisely the hypotheses
of `A266004Descent.two_cubic_residues_32` in `A266004RotatedPlus.lean`.

The Lean proof works entirely with integers after this change of variables.
To preserve integral coefficients it uses $q=a^3k$ and multiplies the
quadratic by $a^5$ and the dot product and determinant by $a^6$. The
interpolation argument in `multiples` extends the resulting identity
from multiples of $a^3$ to all integer arguments. The theorem
`A266004Descent.sharp_32` checks all nineteen examples individually
with $d=l^2+m^2$ and proves the equivalence for every residue class. The preliminary
passage from rational coefficients to integer coefficients is the
elementary substitution above and lies outside the Lean statements.

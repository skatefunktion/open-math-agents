# Which quadratic paths have a cubic coordinate with a repeated root?

**Result.** Let $N$ be a positive integer. Suppose rational polynomials satisfy

$$
 Y^3=P^2+Z^2+N,\qquad \deg Y=2,\quad \deg P=3,
$$

and $P$ has a repeated root. Then $N=432u^6$ for a positive integer
$u$. For some nonconstant rational affine parameter $s$ we have

$$
 P=s^3,\qquad Y=s^2+12u^2,\qquad Z=\pm(6us^2+36u^3).
$$

In particular an exact double root is impossible. Conversely these
formulas work for all $u$. Substituting $s=t^2$ gives

$$
 (t^4+12u^2)^3=(t^3)^4+(6ut^4+36u^3)^2+432u^6.
$$

For each fixed positive $u$ all three coordinates can exceed any
prescribed bound. Since $432u^6=2(6u^2)^3$, the target is never a cube.
[A266004TripleRoot.lean](A266004TripleRoot.lean) verifies this identity,
the noncube assertion and the unbounded witnesses. The classification
argument below is a paper proof.

## Normalization of a quadratic path

The initial reduction follows the coefficient method for two cubic
coordinates. After translation write $Y=A t^2+B$ with $A>0$ and let
$U=(P,Z)$. The vector $L=(l,m)$ of cubic coefficients has
$\lVert L\rVert^2=A^3$, since neither square on the right can cancel
a higher leading degree. Put $J=(m,-l)$, $q=At$, $b=AB$ and use
$Q=L\cdot U$ and $R=J\cdot U$ as polynomials in $q$. Thus

$$
 (q^2+b)^3=Q^2+R^2+A^3N.
$$

Here $Q$ is monic cubic, $R$ has degree at most two, and the quintic
coefficient forces the quadratic coefficient of $Q$ to vanish.
Writing $Q=q^3+Cq+D$, $R=cq^2+eq+f$ gives

$$
 3b=2C+c^2,\quad D=-ce,\quad
 3b^2=C^2+2cf+e^2,\quad e(f-cC)=0.
$$

If $e\ne0$ then $f=cC$ and $e^2=3(b-C)^2$, impossible over the
rationals. Thus $e=D=0$. With $V=b-C$ and $S=f-cC$, the other
equations, including the constant term, give

$$
 c^2=b+2V,\qquad 2cS=3V^2,\qquad V^3=S^2+A^3N.
$$

Consequently $V>0$ and $S\ne0$. Set

$$
 v=V/A,\qquad F=SJ/A^3,\qquad W=(qL+cJ)/A^2.
$$

Recovering $U$ from its two projections gives the identities

$$
 U=F+(Y-v)W,\qquad \lVert W\rVert^2=Y+2v,\qquad
 d:=\lVert F\rVert^2=v^3-N>0,\qquad
 k:=F\cdot W=3v^2/2.
$$

## Tangency

The determinant $r=\det(F,W)$ is a nonconstant affine coordinate
since the direction of $W$ is perpendicular to $F$. With
$F^\perp=(-F_2,F_1)$ we obtain

$$
 W=(kF+rF^\perp)/d,\qquad Y=(k^2+r^2)/d-2v .
$$

A repeated root of a rational cubic is rational, as two conjugate
multiple roots would have total multiplicity at least four.
Evaluate at that root, using $y=Y>0$ and $z=Z$. Both $P$ and its
derivative vanish there. In particular $\det(U,dU/dr)=0$, and direct
differentiation gives

$$
 0=2r^2+d(y-v)+k(y-v)^2.
$$

Substitute $r^2=d(y+2v)-k^2$, $d=v^3-N$ and $k=3v^2/2$. This yields

$$
 2N(y+v)=v^2y^2,\qquad
 z^2=\frac{y^2(2y^2+2yv-v^2)}{2(y+v)},\qquad
 r^2=\frac{v^2(v-y)}{2y^2}z^2.
$$

Here $z\ne0$, since $2(y/v)^2+2(y/v)-1=0$ has irrational roots.
Thus $v-y=2w^2$ with $w=ry/(vz)$ rational.

If $w\ne0$, take $X=y/w^2$ and $T=2z/(yw)$. Substituting
$v=y+2w^2$ gives

$$
 T^2=\frac{3X^2-4}{X+1}.
$$

Putting $a=3(X+1)$ and $b=aT$ now gives $b^2=a(a^2-6a-3)$ with
$a>0$. The descent below rules this out.

It follows that $w=r=0$ and $y=v$. In particular $F=(0,z)$,
$z^2=3v^3/4$ and $N=v^3/4$. Write $h=2z/(3v)$ so $v=3h^2$ and
$4N=27h^6$. The denominator of $h$ in lowest terms has sixth power
dividing 27, hence $h$ is integral. As $N$ is integral, $h$ is even.
Put $u=|h|/2$. Then $v=12u^2$, $|z|=36u^3$ and $N=432u^6$.
Along the full path $W=(s,k/z)$ for a nonconstant affine $s$, and
$k/z=\pm6u$ has the sign of $z$. Therefore $Y=s^2+v$ and
$U=F+s^2 W$, as claimed.

## Elementary descent

Suppose $b^2=a(a^2-6a-3)$ for some positive rational $a$. Choose such
a point with the smallest positive denominator of $a$. That
denominator is a square because any negative prime valuation of $a$
gives three times that valuation on the right. At positive valuations
of $a$ away from 3 the second factor is a unit, so the numerator is
a square or three times a square.

If $a=3m^2/n^2$ in lowest terms, then

$$
 (bn^3/(3m))^2=3m^4-6m^2n^2-n^4.
$$

The expression being squared is integral, since its square is.
Modulo 3 both it and $n$ are divisible by 3, forcing $3\mid m$ by
reduction modulo 9, a contradiction.

Thus $a=m^2/n^2$ with coprime positive integers $m,n$. We obtain an
integer $U$ with

$$
 U^2=m^4-6m^2n^2-3n^4.
$$

If $n$ is odd and $m$ even, the right side is 5 modulo 8. If both
are odd, it is 8 modulo 16. Both are impossible. Thus $n$ is even,
$m$ odd, and $3\nmid m$ by reduction modulo 9. The two integers

$$
 \frac{m^2-3n^2+U}{2},\qquad \frac{m^2-3n^2-U}{2}
$$

are positive because $m^2/n^2>3+2\sqrt{3}$, and their product is
$3n^4$. Their sum is coprime to $3n$, so they are coprime.
Up to order they must be $c^4$ and $3d^4$ with $n=cd$. In particular

$$
 m^2=c^4+3c^2d^2+3d^4.
$$

If $d$ were odd then $c$ would be even, giving $m^2=3$ modulo 4.
Hence $d$ is even. Set

$$
 a'=\frac{2c^2+3d^2+2m}{d^2},\qquad b'=\frac{2c a'}{d}.
$$

The identity $(2c^2+3d^2)^2-4m^2=-3d^4$ implies
$(a')^2-6a'-3=4c^2a'/d^2$, giving another point with $a'>0$.
The numerator of $a'$ is divisible by four since $c,m$ are odd.
Its reduced denominator is at most $d^2/4<n^2$, a contradiction.

## Polynomial solutions with cubic fourth-power base

**Corollary.** Suppose rational polynomials $x,y,z$ satisfy
$y^3=x^4+z^2+N$ for a fixed positive integer $N$ and

$$
 \deg x=3,\qquad \deg y=4,\qquad \deg z\le4.
$$

Then $N=432u^6$ for a positive integer $u$, and the solution is the
displayed family up to signs and a rational affine change of parameter.
This statement does not address degrees five or six in $z$.
The following argument is an independent check with a constant
remainder. For the case of a general affine remainder, see
[Sections345.tex](Sections345.tex).

Write $X,Y$ for the leading coefficients of $x,y$. As $Y^3=X^4$,
taking $\lambda=Y/X$ gives $X=\lambda^3$, $Y=\lambda^4$.
Rescale the argument by $1/\lambda$ and translate to remove the
quadratic term in $x$. The degree-eleven coefficient removes the
cubic term of $y$, leaving

$$
 x=t^3+e t+f,\quad y=t^4+a t^2+b t+c.
$$

In all cases the coefficients of degrees ten and nine give
$e=3a/4$, $f=3b/4$.

First suppose $\deg z\le3$, allowing $z=0$. The coefficients of
degrees eight and seven give $c=a^2/8$ and $ab=0$. If $a=0$, then
$y(0)=0$, impossible for $N>0$. Otherwise $b=f=0$, and

$$
 y^3-x^4=\frac{a^6}{512}+\frac{3a^5}{64}t^2+
 \frac{27a^4}{256}t^4+\frac{a^3}{16}t^6.
$$

Thus $z$ is cubic and its square is even, forcing $z$ odd. But
the coefficient of $t^4$ squared minus four times the product of
the coefficients of $t^2,t^6$ is $-39a^8/65536$, whereas for the
square of an odd cubic it would be zero.

For quartic $z$ choose its sign so its leading coefficient $p$ is
positive. Substitute $t=\sqrt{p}\,T$ and divide $x,y,z$ by
$p^{3/2},p^2,p^3$, respectively. This makes all three polynomials
monic, with the target divided by $p^6$. The new coefficients are real
and need not all be rational. Reuse the letters $t,a,b,c,e,f$ and set

$$
 z=t^4+q t^3+r t^2+s t+h,\qquad E=y^3-x^4-z^2.
$$

Eliminate $e,f,c,q,r,s,h$ in order by equating to zero the coefficients
of $E$ from degrees ten through four. At each step the equation is linear
in the indicated variable with nonzero constant coefficient.

Suppose $b\ne0$. For $i=1,2,3$ take the coefficient of $t^i$ after
elimination, dividing it by $b$ if $i$ is odd. Each result is a
polynomial $E_i$ in $a$ and $v=b^2$ over the rationals.
[verify_triple_root.py](verify_triple_root.py) reproduces the
following exact calculation by polynomial arithmetic. Up to a nonzero
constant factor, the gcd of $\operatorname{Res}_v(E_1,E_3)$ and
$\operatorname{Res}_v(E_2,E_3)$ is

$$
 a(3a^2+8)^2(81a^6+504a^4+3584a^2+6144).
$$

A simultaneous zero of the three polynomials must annul both
resultants, so $a=0$. But $E_3(0,v)$ is a nonzero constant times $v$,
a contradiction.

Consequently $b=0$, also before the real rescaling. Return to our
rational coordinates. Since $f=0$, we have $x=t(t^2+e)$, $y$ even
and $z^2$ even. The quartic $z$ is also even. Writing $T=t^2$
now gives a rational quadratic path with cubic coordinate
$P(T)=T(T+e)^2$ and a repeated root. The preceding theorem
forces a triple root, so $e=0$ and $P(T)=T^3$. Its affine cube
root must be $T$ itself, proving the corollary.

# Infinitely many positive witnesses at a fixed cube target

For positive $H$, suppose $H u^2=24r^2+13$ for some nonnegative
integers $u,r$. In particular we can take $H=24r^2+13$ for any
$r$. Then for every bound there is a solution

$$
 y^3=x^4+z^2+343H^6
$$

in which *each* of $x,y,z$ exceeds the bound. The target is
$(7H^2)^3$, so its representation with $x=z=0$ is immediate.
The theorem supplies unbounded positive coordinates at the same target.

[A266004Sextic.lean](A266004Sextic.lean) formalizes this assertion as
`A266004Sextic.unbounded_of_seed` and the special case as
`A266004Sextic.unbounded`. Its polynomial identity uses

$$
 Y=4H^2(9s^6+12s^4+10s^2+2),\qquad
 Z=4H^3s(54s^8+108s^6+126s^4+70s^2+21).
$$

Direct expansion gives

$$
 Y^3-Z^2=H^6(24s^2+13)^2+343H^6.
$$

Put $D=24H$ and solve $W^2-Ds^2=13H$, starting from
$(W,s)=(Hu,r)$. Then $x=HW$ works. Since $H$ is odd,
$D\equiv8\pmod{16}$ is nonsquare. Choose $A>1,B>0$ with
$A^2-DB^2=1$ by Pell's theorem. The step

$$
 (W,s)\longmapsto(AW+DBs,BW+As)
$$

preserves the equation and strictly increases both coordinates.
For example, at $H=13$, $(A,B)=(53,3)$ takes $(13,0)$ to
$(689,39)$, giving $x=8957$.

## Derivation and limitation

The following coefficient argument is separate from the Lean proof.
Consider a sextic polynomial $y$, a polynomial $z$ of degree nine
and a quadratic $P$ over the rationals with $y^3-z^2=P^2+n$.
The leading coefficients of $y,z$ are $a^2,a^3$, respectively.
Translate the parameter $t$ to remove the quintic term. Write

$$
 y/a^2=Q^2+R,\quad Q=t^3+bt+c,\quad R=wt^2+rt+e,
 \quad U=w^2t+2wr.
$$

Here $U$ is the polynomial quotient of $R^2$ by $Q$.
Matching high coefficients forces
$z/a^3=Q^3+3QR/2+3U/8$, since its square already agrees with
$(Q^2+R)^3$ in all degrees at least nine. Their difference is

$$
 \tfrac34 Q^2(R^2-QU)+R^3-\tfrac98 QRU-\tfrac9{64}U^2.
$$

If $w=0$, then $U=0$, and either this difference vanishes or it
has degree at least six. Otherwise vanishing of degrees eight and
seven gives $r^2+2ew=bw^2$ and $2re=2bwr+cw^2$. Now the
degree-five coefficient is $-3w^2r/8$. Hence $r=c=0$,
$b=2e/w$, and degree six forces $w^3=6e^2$. Writing $q=e/w$
gives $w=6q^2,e=6q^3$. The difference becomes

$$
 27q^7t^4+\tfrac{351}4q^8t^2+216q^9.
$$

Completing its square leaves $(21q^3/4)^3$, so
$n=a^6(21q^3/4)^3$ must be a rational cube, hence an integer cube
when integral. Choosing $q=3,t=3s,a=2H/9$ gives the displayed
identity. This construction cannot handle noncube targets.

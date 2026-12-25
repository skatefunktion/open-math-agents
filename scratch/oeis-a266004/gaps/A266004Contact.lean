import Std.Tactic

/-!
# Two quadratic contacts on a quartic

The first contact has multiplicity three. Reflect its fourth point and
interpolate with multiplicity two at the original point. The resulting
fourth point has displacement U/H and value V/H². This file proves the
cleared algebraic identity over the integers. The local choices and
nonvanishing argument are separate.
-/

namespace A266004Contact

def E (a b d r : Int) : Int := -d^2-4*a*r*d-4*b*r^2

def L (a b d r : Int) : Int := d^2+4*a*r*d+8*b*r^2

def H (a b d r : Int) : Int :=
  d^3+8*a*d^2*r+8*b*d*r^2+16*a^2*d*r^2+32*a*b*r^3+16*r^4

set_option maxHeartbeats 1000000 in
private theorem core (a b d r e l h : Int)
    (he : e=E a b d r) (hl : l=L a b d r) (hh : h=H a b d r) :
    (h^2-4*a*r*l*h+2*e*l^2)^2 =
      h^4-8*a*r*l*h^3+16*(a^2+b)*r^2*l^2*h^2-64*(r+a*b)*r^3*l^3*h+
      64*(b^2-d)*r^4*l^4 := by
  rw [he,hl,hh]
  unfold E L H
  grind only

theorem contact (z a f₂ f₃ f₄ b d r e l h u v : Int)
    (hb : b=4*z^2*f₂-a^2) (hd : d=b^2-64*z^6*f₄)
    (hr : r=8*z^4*f₃-a*b)
    (he : e=E a b d r) (hl : l=L a b d r) (hh : h=H a b d r)
    (hu : u= -8*z^2*r*l) (hv : v=z*(h^2-4*a*r*l*h+2*e*l^2)) :
    v^2 = z^2*h^4+a*u*h^3+f₂*u^2*h^2+f₃*u^3*h+f₄*u^4 := by
  have hs := core a b d r e l h he hl hh
  have q := congrArg (fun i => z^2*i) hs
  rw [show a^2+b=4*z^2*f₂ by grind only,show r+a*b=8*z^4*f₃ by grind only,
      show b^2-d=64*z^6*f₄ by grind only] at q
  rw [hv,hu]
  grind only

theorem line (x y z n c h u v : Int)
    (hp : y^3=x^4+z^2+n)
    (hq : v^2=z^2*h^4+(3*y^2*c-4*x^3)*u*h^3+
      (3*y*c^2-6*x^2)*u^2*h^2+(c^3-4*x)*u^3*h-u^4) :
    (y*h+c*u)^3*h=(x*h+u)^4+v^2+n*h^4 := by
  have := congrArg (fun i => i*h^4) hp
  grind only


/-- Under inversion t = 1/x, after removing the factors t²,t⁴,t⁸,t⁶
from a,b,d,r the new entries are A,B,D,-r with q=t z². -/
theorem inversion (a b d r q : Int) :
    let A := 4*q-a
    let B := b-4*q*a+8*q^2
    let D := d+8*q*r
    L A B D (-r) = L a b d r ∧
    H A B D (-r) = H a b d r - 8*q*r*L a b d r := by
  dsimp [H,L]
  grind only

#print axioms inversion

#print axioms contact
#print axioms line
end A266004Contact

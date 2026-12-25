import Std.Tactic
/-!
Cubic norm, before clearing the powers of two. Everything here is a
polynomial identity over the integers. Both occurrences of n are the
same input. There is no rescaling of n in the integral conclusion.
-/
namespace A266004Fixed
def F (n u v p q r s : Int) :=
  u^3-3*u*v^2+n*(p^3-3*p*q^2)+n^2*(r^3-3*r*s^2)-
  3*n*(u*(p*r-q*s)-v*(p*s+q*r))
def G (n u v p q r s : Int) :=
  3*u^2*v-v^3+n*(3*p^2*q-q^3)+n^2*(3*r^2*s-s^3)-
  3*n*(v*(p*r-q*s)+u*(p*s+q*r))
def Y (n u v p q r s : Int) := u^2+v^2+2*n*(p*r+q*s)
def U (n h p q r s : Int) := q*(p^2+q^2)-s*(h^2+n*(r^2+s^2))
def V (n h p q r s : Int) := r*(h^2+n*(r^2+s^2))-p*(p^2+q^2)

def rawF (n h d p q r s : Int) :=
  F n (U n h p q r s) (V n h p q r s) (2*d*p) (2*d*q) (2*d*r) (2*d*s)
def rawG (n h d p q r s : Int) :=
  G n (U n h p q r s) (V n h p q r s) (2*d*p) (2*d*q) (2*d*r) (2*d*s)
def rawY (n h d p q r s : Int) :=
  Y n (U n h p q r s) (V n h p q r s) (2*d*p) (2*d*q) (2*d*r) (2*d*s)

private def B (n u v p q r s : Int) := 2*(u*p+v*q)+n*(r^2+s^2)
private def C (u v p q r s : Int) := p^2+q^2+2*(u*r+v*s)
set_option maxHeartbeats 1800000 in
theorem norm (n u v p q r s : Int) :
    let y := Y n u v p q r s
    let b := B n u v p q r s
    let c := C u v p q r s
    (F n u v p q r s)^2 + (G n u v p q r s)^2 =
      y^3+n*b^3+n^2*c^3-3*n*y*b*c := by
  dsimp [Y,B,C,F,G]
  grind only

theorem identity (n h d p q r s : Int) (hd : p*s-q*r=d) :
    rawY n h d p q r s ^3 =
    rawF n h d p q r s ^2 + rawG n h d p q r s ^2 + n*(2*d*h)^6 := by
  have hb : B n (U n h p q r s) (V n h p q r s) (2*d*p) (2*d*q) (2*d*r) (2*d*s)
      = -(2*d*h)^2 := by
    rw [← hd]
    unfold B U V
    grind only
  have hc : C (U n h p q r s) (V n h p q r s) (2*d*p) (2*d*q) (2*d*r) (2*d*s)
      = 0 := by
    rw [← hd]
    unfold C U V
    grind only
  have e := norm n (U n h p q r s) (V n h p q r s) (2*d*p) (2*d*q) (2*d*r) (2*d*s)
  dsimp only at e
  rw [hb,hc] at e
  unfold rawY rawF rawG
  grind only

theorem clear (n h d p q r s y f g : Int) (hd : p*s-q*r=d) (hh : 2*d*h≠0)
    (hy : rawY n h d p q r s=(2*d*h)^2*y)
    (hf : rawF n h d p q r s=(2*d*h)^3*f)
    (hg : rawG n h d p q r s=(2*d*h)^3*g) :
    y^3=f^2+g^2+n := by
  have e := identity n h d p q r s hd
  rw [hy,hf,hg] at e
  have h6 : (2*d*h)^6 ≠ 0 := Int.pow_ne_zero hh
  apply Int.eq_of_mul_eq_mul_left h6
  grind only
end A266004Fixed
#print axioms A266004Fixed.clear

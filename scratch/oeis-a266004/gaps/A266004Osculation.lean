import Std.Tactic

/-! A cubic on a parabola, tangent to order three at q = 0.
This file uses signed coordinates and homogeneous parameters q,j. -/
namespace A266004Osculation

def A (m r : Int) := m^2-3*r^2
def B (m r : Int) := m^2-r^2
def C (m r : Int) := 8*A m r^2*(m+r)*(m^2-6*m*r-3*r^2)
def D (m r : Int) := 6*A m r*(m+r)*(m-3*r)*(m+3*r)^2
def Y (m r q j : Int) :=
  A m r*B m r*j^2 + 2*A m r*(m+r)*q*j + (m+3*r)^2*q^2
def Z (m r q j : Int) :=
  A m r^2*B m r*j^3 + 3*A m r*B m r*(m+r)*q*j^2 +
  3*A m r*(m+r)*(m+3*r)*q^2*j + (m+3*r)^3*q^3

set_option maxHeartbeats 3000000 in
theorem parabola (m r q j : Int) :
    Y m r q j^3 - Z m r q j^2 = r^2 *
      (2*A m r^3*B m r^2*j^6 + q^3*j^2*(C m r*j + D m r*q)) := by
  unfold Y Z C D A B
  grind only

theorem residual (m r v q j : Int) (hq : q=C m r) (hj : j=v^4-D m r) :
    Y m r q j^3 - Z m r q j^2 =
      r^2 * (2*A m r^3*B m r^2*j^6 + (v*q)^4*j^2) := by
  rw [parabola, ← hq]
  grind only

#print axioms parabola
#print axioms residual
end A266004Osculation

namespace A266004Osculation

private theorem correction (m r : Int) :
    C m r - m*D m r = 2*m^7 + r *
    (-64*m^6-66*m^5*r+504*m^4*r^2+558*m^3*r^3-864*m^2*r^4-1134*m*r^5-216*r^6) := by
  unfold C D A
  grind only

private theorem power_shapes (m r q j : Int) :
    ∃ a b : Int, Y m r q j = (m^2*j+m*q)^2+r*a ∧
                Z m r q j = (m^2*j+m*q)^3+r*b := by
  refine ⟨(-4*m^2*r+3*r^3)*j^2+2*(m^2-3*m*r-3*r^2)*q*j+(6*m+9*r)*q^2,
     (-7*m^4*r+15*m^2*r^3-9*r^5)*j^3+
     3*(m^4-4*m^3*r-4*m^2*r^2+3*m*r^3+3*r^4)*q*j^2+
     3*(4*m^3-12*m*r^2-9*r^3)*q^2*j+(9*m^2+27*m*r+27*r^2)*q^3, ?_, ?_⟩
  · unfold Y A B
    grind only
  · unfold Z A B
    grind only

theorem clear (m P v q j : Int) (hq : q=C m (P^6)) (hj : j=v^4-D m (P^6))
    (hc : P^2 ∣ v^4+2*m^6) :
    ∃ y z : Int, Y m (P^6) q j = P^4*y ∧ Z m (P^6) q j = P^6*z := by
  obtain ⟨w,hw⟩ := hc
  obtain ⟨a,b,hY,hZ⟩ := power_shapes m (P^6) q j
  let r := P^6
  let e := -64*m^6-66*m^5*r+504*m^4*r^2+558*m^3*r^3-864*m^2*r^4-1134*m*r^5-216*r^6
  let t := m*(m*w+P^4*e)
  have ht : m^2*j+m*q = P^2*t := by
    have he : C m (P^6)-m*D m (P^6)=2*m^7+P^6*e := correction m (P^6)
    rw [hj,hq]
    calc
      _ = m^2*(v^4+2*m^6)+m*(C m (P^6)-m*D m (P^6)-2*m^7) := by grind only
      _ = _ := by rw [hw,he]; unfold t; grind only
  refine ⟨t^2+P^2*a,t^3+b,?_,?_⟩
  · rw [hY,ht]
    grind only
  · rw [hZ,ht]
    grind only

theorem scaled (m P v q j : Int) (hp : P≠0)
    (hq : q=C m (P^6)) (hj : j=v^4-D m (P^6))
    (hc : P^2 ∣ v^4+2*m^6) :
    ∃ y z : Int, y^3-z^2-(v*q*j^2)^4=2*A m (P^6)^3*B m (P^6)^2*j^12 := by
  obtain ⟨Y₀,Z₀,hy,hz⟩ := clear m P v q j hq hj hc
  refine ⟨Y₀*j^2,Z₀*j^3,?_⟩
  have h := residual m (P^6) v q j hq hj
  rw [hy,hz] at h
  have hn : P^12≠0 := Int.pow_ne_zero hp
  apply Int.eq_of_mul_eq_mul_left hn
  have := congrArg (fun x : Int => x*j^6) h
  grind only

#print axioms clear
#print axioms scaled
end A266004Osculation

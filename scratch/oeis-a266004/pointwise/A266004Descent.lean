import Std.Tactic

/-!
# An integrality obstruction for descent along quadratic Pell identities

If v³ = s² + N and 2sX² + v³ + 2N = 3v²Y for rational v,s and integral
N,X,Y, then v and s must be integral. Write v=V/d² and |s|=S/d³.
Both signs of s are allowed. Eliminating s gives a monic polynomial
of degree six for v. The proof below clears denominators, reduces
V/d² to lowest terms and proves that its reduced denominator divides 1.

Consequently any successful integral descent in this class of identities
already requires a representation of N with fourth-power coordinate zero.
-/

namespace A266004Descent

private theorem square_both_signs (a b c : Nat) (h : a+b=c ∨ b=c+a) :
    b^2+c^2=a^2+2*b*c := by
  rcases h with h|h
  · rw [← h]; grind only
  · rw [h]; grind only

private theorem monic (V S N d X Y : Nat)
    (hv : V^3 = S^2 + N*d^6)
    (hs : 2*S*X^2*d^3 + V^3 + 2*N*d^6 = 3*V^2*Y*d^2 ∨
      V^3 + 2*N*d^6 = 3*V^2*Y*d^2 + 2*S*X^2*d^3) :
    let D := d^2
    V^6 + D*(4*N^2*D^5+9*V^4*Y^2*D+4*N*V^3*D^2+4*N*D^5*X^4) =
      D*(4*V^3*D^2*X^4+6*V^5*Y+12*N*V^2*Y*D^3) := by
  rw [Nat.add_assoc] at hs
  have e := square_both_signs _ _ _ hs
  have f := congrArg (fun t => 4*t*d^6*X^4) hv
  grind only

/-- Rational root theorem for the particular monic equation above. -/
private theorem denominator (V D N X Y : Nat) (hd : 0 < D)
    (h : V^6 + D*(4*N^2*D^5+9*V^4*Y^2*D+4*N*V^3*D^2+4*N*D^5*X^4) =
      D*(4*V^3*D^2*X^4+6*V^5*Y+12*N*V^2*Y*D^3)) :
    D ∣ V := by
  let g := Nat.gcd V D
  let a := V/g
  let b := D/g
  have hg : 0<g := Nat.gcd_pos_of_pos_right V hd
  have hab : Nat.gcd a b = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_right hd
  have ha : V=g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left V D)).symm
  have hb : D=g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right V D)).symm
  have hred : a^6 + b*(4*N^2*b^5+9*a^4*Y^2*b+4*N*a^3*b^2+4*N*b^5*X^4) =
      b*(4*a^3*b^2*X^4+6*a^5*Y+12*N*a^2*Y*b^3) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=6) hg)
    rw [ha,hb] at h
    grind only
  have hdiv : b ∣ a^6 := by
    apply (Nat.dvd_add_left (Nat.dvd_mul_right b
        (4*N^2*b^5+9*a^4*Y^2*b+4*N*a^3*b^2+4*N*b^5*X^4))).mp
    rw [hred]
    exact Nat.dvd_mul_right _ _
  have h₁ : b = 1 := by
    have co : Nat.gcd (a^6) b = 1 := Nat.gcd_pow_left_of_gcd_eq_one hab
    rw [Nat.gcd_eq_right hdiv] at co
    exact co
  rw [ha,hb,h₁,Nat.mul_one]
  exact Nat.dvd_mul_right _ _

theorem integral_obstruction (V S N d X Y : Nat) (hd : 0 < d)
    (hv : V^3 = S^2 + N*d^6)
    (hs : 2*S*X^2*d^3 + V^3 + 2*N*d^6 = 3*V^2*Y*d^2 ∨
      V^3 + 2*N*d^6 = 3*V^2*Y*d^2 + 2*S*X^2*d^3) :
    d^2 ∣ V ∧ d^3 ∣ S ∧ ∃ v s : Nat, V=d^2*v ∧ S=d^3*s ∧ v^3=s^2+N := by
  have hV := denominator V (d^2) N X Y (Nat.pow_pos hd) (monic V S N d X Y hv hs)
  have hS : d^3 ∣ S := by
    apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [← Nat.pow_mul, show 3*2=6 by decide]
    apply (Nat.dvd_add_left (Nat.dvd_mul_left (d^6) N)).mp
    rw [← hv, show 6=2*3 by decide, Nat.pow_mul]
    exact (Nat.pow_dvd_pow_iff (by decide)).mpr hV
  refine ⟨hV,hS,?_⟩
  obtain ⟨v,hv'⟩ := hV
  obtain ⟨s,hs'⟩ := hS
  refine ⟨v,s,hv',hs',?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=6) hd)
  rw [hv',hs'] at hv
  grind only

end A266004Descent

#print axioms A266004Descent.integral_obstruction

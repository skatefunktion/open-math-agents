import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-! A bounded search for prime square multipliers. The proof of
the number of successful inputs is separate from this identity. -/
namespace A266004PrimeSquare

def Y (b u : ℕ) := 4*u^2+b
def Z (b u : ℕ) := 8*u^3+3*b*u

theorem identity (b u : ℕ) :
    (Y b u)^3 = (Z b u)^2+b^3+3*(b*u)^2 := by
  unfold Y Z
  ring

/-- The fourth-power base is exactly x*p and the coefficient is p².
The paper takes x = 1 to get a prime fourth-power base. -/
theorem fixed (n x p b u : ℕ) (hp : p.Prime) (hb : 0<b) (hu : 0<u)
    (he : n+(x*p)^4=b^3+3*(b*u)^2) :
    ∃ d y z : ℕ, d=p^2 ∧ IsSquare d ∧ 1<d ∧ 0<y ∧ 0<z ∧
      y^3=x^4*d^2+z^2+n ∧ y^3=(x*p)^4+z^2+n := by
  have hf : (Y b u)^3=(x*p)^4+(Z b u)^2+n := by
    rw [identity,add_assoc,← he]
    ring
  refine ⟨p^2,Y b u,Z b u,rfl,⟨p,sq p⟩,?_,?_,?_,?_,hf⟩
  · exact one_lt_pow₀ hp.one_lt (by decide)
  · unfold Y; positivity
  · unfold Z; positivity
  · rw [hf]; ring

/-- If b is odd and coprime to u then the two other bases are coprime. -/
theorem coprime (b u : ℕ) (ho : Nat.Coprime b 2) (hu : Nat.Coprime b u) :
    Nat.Coprime (Y b u) (Z b u) := by
  have hd : Nat.Coprime b (4*u^2) := by
    simpa using ((ho.pow_right 2).mul_right (hu.pow_right 2))
  have h1 : Nat.Coprime (Y b u) (4*u^2) := by
    unfold Y
    rw [Nat.add_comm, Nat.coprime_add_self_left]
    exact hd
  have h2 : Nat.Coprime (Y b u) (4*u^3) := by
    apply (h1.pow_right 2).of_dvd_right
    exact ⟨4*u,by ring⟩
  have hz : Z b u+4*u^3=3*u*Y b u := by unfold Y Z; ring
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.eq_one_of_dvd_one
  let g := Nat.gcd (Y b u) (Z b u)
  have hgy : g ∣ Y b u := Nat.gcd_dvd_left _ _
  have hgz : g ∣ Z b u := Nat.gcd_dvd_right _ _
  have hgs : g ∣ Z b u+4*u^3 := by rw [hz]; exact dvd_mul_of_dvd_right hgy _
  have hgu : g ∣ 4*u^3 := (Nat.dvd_add_right hgz).mp hgs
  exact h2.gcd_eq_one ▸ Nat.dvd_gcd hgy hgu

#print axioms fixed
#print axioms coprime
end A266004PrimeSquare

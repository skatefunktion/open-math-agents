import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra

/-! A congruence excluding representations at a prescribed earlier base.
The polynomial F(u) = (u+1)^3 - u^3 supplies an inert prime in the
Gaussian integers, with exact valuation one after a possible lift. -/

namespace A266004Obstruction

private theorem prime_three (n : ℕ) (h : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, k, hk⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    rcases hp.eq_two_or_odd with h2 | ho
    · rw [hk,h2] at h
      omega
    rcases Nat.odd_mod_four_iff.mp ho with h1 | h3
    · have hk3 : k % 4 = 3 := by
        rw [hk,Nat.mul_mod,h1,one_mul,Nat.mod_mod] at h
        exact h
      have hkn : k < n := by
        have hle := Nat.mul_le_mul_right k hp.two_le
        omega
      obtain ⟨q,hq,hq3,hqk⟩ := ih k hkn hk3
      exact ⟨q,hq,hq3,hk ▸ dvd_mul_of_dvd_right hqk p⟩
    · exact ⟨p,hp,h3,k,hk⟩

private def F (u : ℕ) := 3*u^2 + 3*u + 1

private theorem avoid {u p : ℕ} (hp : p.Prime) (h : p ∣ F u) :
    ¬ p ∣ 3 ∧ ¬ p ∣ u := by
  have hnd : ¬p ∣ 3*u^2 + 3*u :=
    fun hd => hp.not_dvd_one ((Nat.dvd_add_iff_right hd).mpr h)
  exact ⟨fun h3 => hnd (dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_left h3 _)),
    fun hu => hnd (dvd_add (dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) _)
      (dvd_mul_of_dvd_right hu _))⟩

private theorem lift {u p : ℕ} (hp : p.Prime) (h : p ∣ F u) :
    ∃ v, p ∣ F v ∧ ¬p^2 ∣ F v := by
  by_cases h₂ : p^2 ∣ F u
  · have h1 : F (u+p) = F u + 3*p^2 + p*(6*u+3) := by unfold F; ring
    have ha : p^2 ∣ F u + 3*p^2 := dvd_add h₂ (dvd_mul_left _ _)
    refine ⟨u+p, ?_, ?_⟩
    · rw [h1]
      exact dvd_add (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) ha) (dvd_mul_right p _)
    · rw [h1, ← Nat.dvd_add_iff_right ha, sq, mul_dvd_mul_iff_left hp.ne_zero]
      intro hc
      have he : (6*u+3)^2 + 3 = 12*F u := by unfold F; ring
      apply (avoid hp h).1
      apply (Nat.dvd_add_iff_right (dvd_pow hc (by decide : 2 ≠ 0))).mpr
      rw [he]
      exact dvd_mul_of_dvd_right h _
  · exact ⟨u,h,h₂⟩

private theorem choose_prime (L j : ℕ) (hl : 0 < L) (hj : 0 < j) :
    ∃ p v, Nat.Prime p ∧ p % 4 = 3 ∧ ¬p ∣ L*j ∧ p ∣ F v ∧ ¬p^2 ∣ F v := by
  obtain ⟨k, r, hr, he⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.mul_pos hl hj).ne'
  have hF : F (2*r) % 4 = 3 := by
    obtain ⟨v,hv⟩ := hr
    rw [hv,show F (2*(2*v+1)) = 4*(12*v^2+15*v+4)+3 by unfold F; ring]
    omega
  obtain ⟨p,hp,h3,hd⟩ := prime_three _ hF
  obtain ⟨v,hv,hv'⟩ := lift hp hd
  refine ⟨p,v,hp,h3,?_,hv,hv'⟩
  rw [he]
  apply hp.not_dvd_mul
  · exact fun h => (avoid hp hd).2 (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow h) _)
  · exact fun h => (avoid hp hd).2 (dvd_mul_of_dvd_right h _)

private theorem inert {p a b : ℕ} (hp : p.Prime) (h3 : p % 4 = 3)
    (h : p ∣ a^2+b^2) : p^2 ∣ a^2+b^2 := by
  let : Fact p.Prime := ⟨hp⟩
  have he := (ZMod.natCast_eq_zero_iff _ p).mpr h
  rw [Nat.cast_add,Nat.cast_pow,Nat.cast_pow] at he
  have he' := eq_neg_of_add_eq_zero_left he
  have ha : (a : ZMod p) = 0 := by
    by_contra hh
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hh he' h3
  have hb : (b : ZMod p) = 0 := by
    by_contra hh
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hh he' h3
  exact dvd_add (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp ha) 2)
    (pow_dvd_pow_of_dvd ((ZMod.natCast_eq_zero_iff _ p).mp hb) 2)

/-- Prescribe a progression of large cube bases preventing solutions
at the base that is exactly j smaller, with modulus coprime to L. -/
theorem obstacle (L j : ℕ) (hl : 0 < L) (hj : 0 < j) :
    ∃ P b : ℕ, 0 < P ∧ L.Coprime P ∧ ∀ Y s d t x z n : ℕ,
      Y ≡ b [MOD P] → s ≡ 0 [MOD P] → Y = t + j →
      Y^3 = d*s^4+n → t^3 = x^4+z^2+n → False := by
  obtain ⟨p,v,hp,h3,hnd,hv,hv'⟩ := choose_prime L j hl hj
  have hL : p.Coprime L := hp.coprime_iff_not_dvd.mpr
    (fun hh => hnd (dvd_mul_of_dvd_left hh j))
  have hJ : p.Coprime j := hp.coprime_iff_not_dvd.mpr
    (fun hh => hnd (dvd_mul_of_dvd_right hh L))
  refine ⟨p^2,v*j+j,pow_pos hp.pos _,hL.symm.pow_right 2,?_⟩
  intro Y s d t x z n hY hs hYt hY3 ht3
  have ht : t ≡ v*j [MOD p^2] := by
    rw [hYt] at hY
    exact Nat.ModEq.add_right_cancel (Nat.ModEq.refl j) hY
  have hd : Y^3 ≡ n [MOD p^2] := by
    rw [hY3]
    simpa using ((hs.pow 4).mul_left d).add_right n
  have he : (v*j+j)^3 = j^3*F v + (v*j)^3 := by unfold F; ring
  have he' : j^3*F v + t^3 ≡ Y^3 [MOD p^2] := by
    have hh := (ht.pow 3).add_left (j^3*F v)
    rw [← he] at hh
    exact hh.trans (hY.pow 3).symm
  have hsum : p^2 ∣ j^3*F v + (x^4+z^2) := by
    apply Nat.modEq_zero_iff_dvd.mp
    apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl n)
    rw [Nat.zero_add, Nat.add_assoc, ← ht3]
    exact he'.trans hd
  have hsum' : p ∣ x^4+z^2 :=
    (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hv (j^3))).mpr
      (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsum)
  have hsq : p^2 ∣ x^4+z^2 := by
    rw [show x^4 = (x^2)^2 by ring] at hsum' ⊢
    exact inert hp h3 hsum'
  exact hv' (((hJ.pow_left 2).pow_right 3).dvd_of_dvd_mul_left
    ((Nat.dvd_add_iff_left hsq).mpr hsum))

#print axioms obstacle
end A266004Obstruction

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination

/-!
# Every residue is a cube minus a square

In odd characteristic p = 1 mod 3 a missing value would force
(y³-a)^((p-1)/2) to be constantly -1. Its sum over the field
instead has exactly one nonzero binomial term. At the other primes
we use the cube map directly. Lift a nonsingular solution and use CRT.
-/
namespace A266004Seed
open Finset

private theorem noncube_case {p : ℕ} [Fact p.Prime] (h₁ : p%3=1) (hp : p%2=1)
    (a : ZMod p) (ha : a ≠ 0) : ∃ y z : ZMod p, y^3 = a+z^2 := by
  have h2 := (Fact.out : p.Prime).two_le
  let h := p / 2
  let j := p / 3
  have hcard : 2*h=p-1 := by unfold h; omega
  have hj : 3*j=p-1 := by unfold j; omega
  by_contra bad
  have nonsq (y : ZMod p) : ¬ IsSquare (y^3-a) := by
    rw [isSquare_iff_exists_sq]
    rintro ⟨z,hz⟩
    exact bad ⟨y,z,by linear_combination hz⟩
  have hval (y : ZMod p) : (y^3-a)^h = -1 := by
    have hn : y^3-a ≠ 0 := by
      intro e
      exact nonsq y (by rw [e]; exact ⟨0,by simp⟩)
    have hs : ((y^3-a)^h)^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm, hcard, ZMod.pow_card_sub_one_eq_one hn]
    exact (sq_eq_one_iff.mp hs).resolve_left (fun e => nonsq y ((ZMod.euler_criterion p hn).mpr e))
  have hzero : ∑ y : ZMod p, (y^3-a)^h = 0 := by
    simp_rw [hval]
    simp [ZMod.card]
  have sole : ∑ y : ZMod p, y^(3*j) = -1 := by
    rw [hj, ← sum_erase_add _ _ (mem_univ (0 : ZMod p))]
    rw [zero_pow (by omega : p-1≠0), add_zero]
    rw [sum_congr (rfl : univ.erase (0 : ZMod p) = _) (g := fun _ => (1:ZMod p))
      (fun _ hy => ZMod.pow_card_sub_one_eq_one (mem_erase.mp hy).1)]
    simp only [sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul, mul_one]
    rw [Nat.cast_sub (by omega)]
    simp
  have other (i : ℕ) (hi : i ∈ range (h+1)) (hne : i ≠ j) :
      ∑ y : ZMod p, y^(3*i) = 0 := by
    have hi' := mem_range.mp hi
    by_cases lt : 3*i < p-1
    · exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)
    let s := 3*i-(p-1)
    have hs : 0 < s := by unfold s; omega
    have red (y : ZMod p) : y^(3*i) = y^s := by
      by_cases hy : y=0
      · rw [hy, zero_pow (by omega : 3*i≠0),zero_pow (by omega : s≠0)]
      rw [show 3*i=p-1+s by unfold s; omega, pow_add, ZMod.pow_card_sub_one_eq_one hy, one_mul]
    simp_rw [red]
    exact FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; unfold s; omega)
  have bin : (↑(h.choose j) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hf : p ∣ h.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial (show j≤h by omega)]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
    have := ((Fact.out : p.Prime).dvd_factorial).mp hf
    omega
  simp_rw [sub_eq_add_neg, add_pow, ← pow_mul] at hzero
  rw [sum_comm] at hzero
  simp_rw [← sum_mul] at hzero
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega)) (by
    intro i hi hne
    rw [other i hi hne, zero_mul, zero_mul]), sole] at hzero
  exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr ha))) bin) hzero

theorem prime_seed {p : ℕ} (hp : p.Prime) (a : ZMod p) :
    ∃ y z : ZMod p, y^3 = a+z^2 ∧ (3*y^2≠0 ∨ 2*z≠0) := by
  by_cases h2 : p=2
  · subst p
    exact (by decide : ∀ b : ZMod 2, ∃ y z : ZMod 2, y^3=b+z^2 ∧ (3*y^2≠0 ∨ 2*z≠0)) a
  by_cases h3 : p=3
  · subst p
    exact (by decide : ∀ b : ZMod 3, ∃ y z : ZMod 3, y^3=b+z^2 ∧ (3*y^2≠0 ∨ 2*z≠0)) a
  let : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hge : 3<p := by omega
  have nz (k : ℕ) (hk : 0<k) (hlt : k<p) : (k:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk hlt
  have n2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have n3 : (3:ZMod p)≠0 := nz 3 (by decide) hge
  by_cases ha : a=0
  · exact ⟨1,1,by simp [ha],Or.inr (by simpa using n2)⟩
  have hex : ∃ y z : ZMod p, y^3=a+z^2 := by
    by_cases hm : p%3=1
    · exact noncube_case hm (hp.eq_two_or_odd.resolve_left h2) a ha
    have hm₀ : p%3 ≠ 0 := fun h =>
      h3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
        (Nat.dvd_of_mod_eq_zero h)).symm
    refine ⟨a^(2*(p/3)+1),0,?_⟩
    rw [← pow_mul,show (2*(p/3)+1)*3=(p-1)*2+1 by omega,
        pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one ha]
    simp
  obtain ⟨y,z,he⟩ := hex
  refine ⟨y,z,he,?_⟩
  by_contra! bad
  have hy : y=0 := by simpa [n3] using bad.1
  have hz : z=0 := by simpa [n2] using bad.2
  exact ha (by simpa [hy,hz] using he.symm)

private def residual (a y z : ℤ) := y^3-z^2-a
private def slope (y z j k : ℤ) := 3*y^2*j-2*z*k

private theorem taylor (a y z j k h : ℤ) :
    ∃ u : ℤ, residual a (y+h*j) (z+h*k) = residual a y z + h*slope y z j k + h^2*u := by
  refine ⟨3*y*j^2+h*j^3-k^2,?_⟩
  unfold residual slope
  ring

private theorem lift_step {p : ℕ} [Fact p.Prime] (a y z j k d : ℤ)
    (hp : (p : ℤ) ∣ d) (h : d ∣ residual a y z)
    (hs : (slope y z j k : ZMod p) ≠ 0) :
    ∃ Y Z : ℤ, d * p ∣ residual a Y Z ∧ (slope Y Z j k : ZMod p) ≠ 0 := by
  obtain ⟨b,hb⟩ := h
  let D := slope y z j k
  let c : ℤ := ((-(b : ZMod p) / (D : ZMod p)).val : ℕ)
  have hc : (c : ZMod p) = -(b : ZMod p) / (D : ZMod p) := by
    simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hzero : ((b + c*D : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hc, div_mul_cancel₀ _ hs, add_neg_cancel]
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  obtain ⟨s,hds⟩ := hp
  obtain ⟨u,hu⟩ := taylor a y z j k (d*c)
  refine ⟨y+d*c*j,z+d*c*k,?_,?_⟩
  · refine ⟨w+s*c^2*u,?_⟩
    rw [hu,hb]
    change d*b+d*c*D+(d*c)^2*u = _
    calc
      _ = d*(b+c*D)+d*d*c^2*u := by ring
      _ = _ := by rw [hw,hds]; ring
  · have hdp := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr (Dvd.intro s hds.symm)
    simpa [slope,hdp] using hs

theorem prime_power {p : ℕ} (hp : p.Prime) (a k : ℕ) :
    ∃ y z : ℕ, y^3 ≡ a+z^2 [MOD p^k] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨y,z,he,hn⟩ := prime_seed hp (a:ZMod p)
  have hinit : (p : ℤ) ∣ residual a y.val z.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [residual,he]
  have hdir : ∃ j l : ℤ, (slope y.val z.val j l : ZMod p) ≠ 0 := by
    rcases hn with hy|hz
    · exact ⟨1,0,by simpa [slope] using hy⟩
    · exact ⟨0,1,by simpa [slope] using hz⟩
  obtain ⟨j,l,hdir⟩ := hdir
  have allPow (r : ℕ) : ∃ Y Z : ℤ, (p:ℤ)^(r+1) ∣ residual a Y Z ∧
      (slope Y Z j l : ZMod p) ≠ 0 := by
    induction r with
    | zero => exact ⟨y.val,z.val,by simpa using hinit,hdir⟩
    | succ r ih =>
      obtain ⟨Y,Z,hv,hd⟩ := ih
      simpa only [← pow_succ] using lift_step a Y Z j l ((p:ℤ)^(r+1))
        (dvd_pow_self _ (by omega)) hv hd
  cases k with
  | zero => exact ⟨0,0,by simp [Nat.ModEq]; omega⟩
  | succ k =>
    let m := p^(k+1)
    have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨Y,Z,hv,_⟩ := allPow k
    have hv' : (m:ℤ) ∣ residual a Y Z := by simpa [m] using hv
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hv'
    simp [residual] at h0
    refine ⟨(Y:ZMod m).val,(Z:ZMod m).val,?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← sub_eq_zero]
    convert h0 using 1
    ring

theorem mod_all (a : ℕ) : ∀ m : ℕ, 0<m → ∃ y z : ℕ, y^3 ≡ a+z^2 [MOD m] := by
  refine Nat.recOnPrimeCoprime (motive := fun q => 0<q →
    ∃ y z : ℕ, y^3 ≡ a+z^2 [MOD q]) ?_ ?_ ?_
  · exact fun h => (Nat.lt_irrefl 0 h).elim
  · exact fun p k hp _ => prime_power hp a k
  · intro m n hm hn hc hmSol hnSol _
    obtain ⟨ym,zm,hM⟩ := hmSol (by omega)
    obtain ⟨yn,zn,hN⟩ := hnSol (by omega)
    obtain ⟨y,hym,hyn⟩ := Nat.chineseRemainder hc ym yn
    obtain ⟨z,hzm,hzn⟩ := Nat.chineseRemainder hc zm zn
    exact ⟨y,z,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨(hym.pow 3).trans (hM.trans ((hzm.pow 2).add_left a).symm),
       (hyn.pow 3).trans (hN.trans ((hzn.pow 2).add_left a).symm)⟩⟩

theorem seed (m a : ℕ) (hm : 0<m) :
    ∃ y z : ℕ, 0<z ∧ y^3%m=(a+z^2)%m := by
  obtain ⟨y,z,h⟩ := mod_all a m hm
  have hs : z+m ≡ z [MOD m] := by simp [Nat.ModEq]
  exact ⟨y,z+m,by omega,h.trans ((hs.pow 2).add_left a).symm⟩

end A266004Seed

#print axioms A266004Seed.seed

import A266004Seed
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Every positive T supplies an exact answer at n=343+47T².
For T=4^s, the narrower substitution y=4u²+7, z=8u³+21u
works modulo every positive integer, but never over the integers.
-/
namespace A266004FortySeven

theorem direct (T : ℕ) :
    (T^2+7)^3=T^4+(T^3+10*T)^2+(343+47*T^2) := by ring

theorem restricted (x u n : ℤ) :
    (4*u^2+7)^3=x^4+(8*u^3+21*u)^2+343+n ↔ x^4+n=147*u^2 := by
  constructor <;> intro h <;> linear_combination -h

private theorem absmod (x : ℤ) : |x|^2=x^2 := sq_abs x

set_option maxHeartbeats 600000 in
private theorem small : ∀ i j : Fin 16, (j.val:ℤ)<8 →
    (i.val:ℤ)^2+47=3*(j.val:ℤ)^2 → (j.val:ℤ)%2=0 →
    ((i.val:ℤ)*(j.val:ℤ))%7≠0 := by decide

private theorem impossible (a b : ℤ) (ha : 0≤a) (hb : 0≤b)
    (he : a^2+47=3*b^2) (hp : b%2=0) (hd : 7 ∣ a*b) : False := by
  have hab : a<2*b := by
    by_contra! h
    nlinarith only [he,mul_nonneg (sub_nonneg.mpr h) (show 0≤a+2*b by omega)]
  by_cases hs : b<8
  · let i : Fin 16 := ⟨a.toNat,by omega⟩
    let j : Fin 16 := ⟨b.toNat,by omega⟩
    have h1 : (i.val:ℤ)=a := Int.toNat_of_nonneg ha
    have h2 : (j.val:ℤ)=b := Int.toNat_of_nonneg hb
    have h := small i j
    rw [h1,h2] at h
    exact h hs he hp (Int.emod_eq_zero_of_dvd hd)
  have hba : 3*b<2*a := by
    by_contra! h
    nlinarith only [he,hs,mul_nonneg (sub_nonneg.mpr h) (show 0≤3*b+2*a by omega)]
  let c := 7*a-12*b
  let d := 7*b-4*a
  have hc : c^2+47=3*d^2 := by
    unfold c d
    linear_combination he
  have hd' : 7 ∣ c*d := by
    obtain ⟨k,hk⟩ := hd
    refine ⟨7*a*b-4*a^2-12*b^2+48*k,?_⟩
    unfold c d
    linear_combination 48*hk
  have hcd : 7 ∣ |c| * |d| := by
    rw [← abs_mul]
    rcases le_total 0 (c*d) with e|e
    · rwa [abs_of_nonneg e]
    · rw [abs_of_nonpos e]; exact dvd_neg.mpr hd'
  have hlt : |d| < b := by
    unfold d
    rw [abs_lt]
    omega
  have hpar : |d|%2=0 := by
    unfold d
    rcases le_total 0 (7*b-4*a) with h|h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  exact impossible |c| |d| (abs_nonneg _) (abs_nonneg _) (by simpa [absmod] using hc) hpar hcd
termination_by b.toNat
decreasing_by
  change (|d|).toNat < b.toNat
  omega

set_option maxHeartbeats 900000 in
private theorem mod16 : ∀ i j : Fin 16,
    ((i.val:ℤ)^4+47)%16=(147*(j.val:ℤ)^2)%16 → (j.val:ℤ)%2=0 := by decide

set_option maxHeartbeats 900000 in
private theorem mod16' : ∀ i j : Fin 16,
    ((i.val:ℤ)^4)%16=(147*(j.val:ℤ)^2)%16 →
      (i.val:ℤ)%2=0 ∧ (j.val:ℤ)%4=0 := by decide

private theorem rest (x : ℤ) : ∃ i : Fin 16, (i.val:ℤ)=x%16 :=
  ⟨⟨(x%16).toNat, by omega⟩, by simp; omega⟩

theorem no_integer (s : ℕ) (x u : ℤ) : x^4+47*((2:ℤ)^s)^4 ≠ 147*u^2 := by
  induction s generalizing x u with
  | zero =>
    intro he
    simp only [pow_zero,one_pow,mul_one] at he
    obtain ⟨i,hi⟩ := rest x
    obtain ⟨j,hj⟩ := rest u
    have h := mod16 i j
    rw [hi,hj] at h
    have hxu : (x%16)^4+47 ≡ 147*(u%16)^2 [ZMOD 16] := by
      have ex : x%16 ≡ x [ZMOD 16] := by simp [Int.ModEq]
      have eu : u%16 ≡ u [ZMOD 16] := by simp [Int.ModEq]
      exact ((ex.pow 4).add_right 47).trans (by rw [he]; exact ((eu.pow 2).mul_left 147).symm)
    have hu := h hxu
    apply impossible (x^2) |7*u| (sq_nonneg _) (abs_nonneg _)
    · rw [sq_abs]; linear_combination he
    · rcases le_total 0 (7*u) with h1|h1
      · rw [abs_of_nonneg h1]; omega
      · rw [abs_of_nonpos h1]; omega
    · apply dvd_mul_of_dvd_right
      rcases le_total 0 (7*u) with e|e
      · rw [abs_of_nonneg e]; exact dvd_mul_right _ _
      · rw [abs_of_nonpos e]; exact dvd_neg.mpr (dvd_mul_right _ _)
  | succ s ih =>
    intro he
    rw [pow_succ] at he
    obtain ⟨i,hi⟩ := rest x
    obtain ⟨j,hj⟩ := rest u
    have h := mod16' i j
    rw [hi,hj] at h
    have ex : x%16 ≡ x [ZMOD 16] := by simp [Int.ModEq]
    have eu : u%16 ≡ u [ZMOD 16] := by simp [Int.ModEq]
    have e : x^4 ≡ 147*u^2 [ZMOD 16] := by
      rw [← he]
      exact Int.modEq_iff_add_fac.mpr ⟨47*((2:ℤ)^s)^4,by ring⟩
    obtain ⟨hx,hu⟩ := h ((ex.pow 4).trans (e.trans ((eu.pow 2).mul_left 147).symm))
    obtain ⟨a,ha⟩ : (2:ℤ) ∣ x := by omega
    obtain ⟨b,hb⟩ : (4:ℤ) ∣ u := by omega
    rw [ha,hb] at he
    apply ih a b
    apply mul_left_cancel₀ (by decide : (16:ℤ)≠0)
    linear_combination he

end A266004FortySeven
#print axioms A266004FortySeven.no_integer
#print axioms A266004FortySeven.direct

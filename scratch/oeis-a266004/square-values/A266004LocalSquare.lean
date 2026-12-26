import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
A single fixed-target Gaussian shear with one genuine square at t = 0.
On its progression t = 1 + 11*u the coefficient is everywhere a local
square unit but is never a square at an integral input.
-/

namespace A266004LocalSquare

def P (t : ℤ) : ℤ :=
  186624*t^8 - 373248*t^7 + 429840*t^6 - 316872*t^5 + 160488*t^4 -
  55512*t^3 + 12834*t^2 - 1800*t + 121

def Y (t : ℤ) : ℤ :=
  5184*t^6 - 7776*t^5 + 7380*t^4 - 4104*t^3 + 1452*t^2 - 288*t + 27

def Z (t : ℤ) : ℤ :=
  -373248*t^9 + 839808*t^8 - 1065312*t^7 + 880632*t^6 - 511272*t^5 +
  210708*t^4 - 61020*t^3 + 11808*t^2 - 1368*t + 71

theorem identity (t : ℤ) : (Y t)^3 = (P t)^2 + (Z t)^2 + 1 := by
  unfold Y P Z
  ring

theorem solution : (27 : ℤ)^3 = 11^4 + 71^2 + 1 := by decide

private def A (t : ℤ) : ℤ :=
  1728*t^4 - 1728*t^3 + 1126*t^2 - 341*t + 35

private theorem gap_large (t : ℤ) (ht : 3 ≤ t ∨ t ≤ -3) :
    0 < A t ∧ (A t)^2 < 16*P t ∧ 16*P t < (A t+1)^2 := by
  rcases ht with ht | ht
  · obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t = j+3 := ⟨t-3,by omega,by omega⟩
    unfold A P
    refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity
  · obtain ⟨j,hj,rfl⟩ : ∃ j : ℤ, 0 ≤ j ∧ t = -j-3 := ⟨-t-3,by omega,by omega⟩
    unfold A P
    refine ⟨?_,sub_pos.mp ?_,sub_pos.mp ?_⟩ <;> ring_nf <;> positivity

private theorem between {a p : ℤ} (ha : 0 < a)
    (l : a^2 < 16*p) (r : 16*p < (a+1)^2) : 0 < p ∧ ∀ x : ℤ, p ≠ x^2 := by
  refine ⟨by nlinarith, ?_⟩
  intro x he
  rcases (show 4*x ≤ -(a+1) ∨ a+1 ≤ 4*x ∨ (-a ≤ 4*x ∧ 4*x ≤ a) by omega) with h|h|h
  · nlinarith [mul_self_le_mul_self (show 0 ≤ a+1 by omega) (show a+1 ≤ -(4*x) by omega)]
  · nlinarith [mul_self_le_mul_self (show 0 ≤ a+1 by omega) h]
  · nlinarith [mul_nonneg (show 0 ≤ a-4*x by omega) (show 0 ≤ a+4*x by omega)]

theorem unique_square (t : ℤ) (ht : t ≠ 0) : 0 < P t ∧ ∀ x : ℤ, P t ≠ x^2 := by
  by_cases h : 3 ≤ t ∨ t ≤ -3
  · obtain ⟨a,b,c⟩ := gap_large t h
    exact between a b c
  rcases (show t = -2 ∨ t = -1 ∨ t = 1 ∨ t = 2 by omega) with rfl|rfl|rfl|rfl
  · exact between (a:=46693) (by decide) (by decide) (by decide)
  · exact between (a:=4959) (by decide) (by decide) (by decide)
  · exact between (a:=824) (by decide) (by decide) (by decide)
  · exact between (a:=17682) (by decide) (by decide) (by decide)
private theorem bez {m l : ℕ} (h : m.Coprime l) :
    ∃ u v : ℤ, (m:ℤ)*u + (l:ℤ)*v = 1 := by
  refine ⟨m.gcdA l,m.gcdB l,?_⟩
  rw [← Nat.gcd_eq_gcd_ab,h.gcd_eq_one]
  rfl

private theorem join {m l : ℕ} (h : m.Coprime l) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD l] := by
  obtain ⟨u,v,e⟩ := bez h
  exact ⟨m*u*y+l*v*x,Int.modEq_iff_dvd.mpr ⟨u*(x-y),by linear_combination -x*e⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(y-x),by linear_combination -y*e⟩⟩

private theorem split (m : ℕ) (hm : 0 < m) :
    ∃ k l : ℕ, m = 11^k*l ∧ Nat.Coprime 11 l := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases d : 11 ∣ m
    · obtain ⟨t,rfl⟩ := d
      obtain ⟨k,l,e,hc⟩ := ih t (by omega) (by omega)
      exact ⟨k+1,l,by rw [e,pow_succ]; ring,hc⟩
    · exact ⟨0,m,by simp,(show Nat.Prime 11 by decide).coprime_iff_not_dvd.mpr d⟩

private theorem root (k : ℕ) :
    ∃ s : ℤ, s ≡ 2 [ZMOD 11] ∧ (11:ℤ)^k ∣ 42475-s^2 := by
  induction k with
  | zero => exact ⟨2,.refl _,by simp⟩
  | succ k ih =>
    obtain ⟨s,hs,he⟩ := ih
    let e := 42475-s^2
    have hz : e ≡ 0 [ZMOD 11] :=
      ((Int.ModEq.refl 42475).sub (hs.pow 2)).trans (by decide)
    refine ⟨s+3*e,(hs.add (hz.mul_left 3)).trans (by decide),?_⟩
    have hc : 11 ∣ (1-6*s-9*e) :=
      Int.modEq_zero_iff_dvd.mp ((((Int.ModEq.refl 1).sub (hs.mul_left 6)).sub
        (hz.mul_left 9)).trans (by decide))
    rw [pow_succ, show 42475-(s+3*e)^2=e*(1-6*s-9*e) by dsimp [e]; ring]
    exact mul_dvd_mul he hc

private theorem compatible {n a b : ℤ} (h : a ≡ b [ZMOD n]) : P a ≡ P b [ZMOD n] := by
  have h₁ := ((h.pow 8).mul_left 186624).sub ((h.pow 7).mul_left 373248)
  have h₂ := (h₁.add ((h.pow 6).mul_left 429840)).sub ((h.pow 5).mul_left 316872)
  have h₃ := (h₂.add ((h.pow 4).mul_left 160488)).sub ((h.pow 3).mul_left 55512)
  exact ((h₃.add ((h.pow 2).mul_left 12834)).sub (h.mul_left 1800)).add (.refl _)

def d (u : ℤ) := P (1+11*u)

theorem never_square (u : ℤ) : 0 < d u ∧ ∀ s : ℤ, d u ≠ s^2 :=
  unique_square (1+11*u) (by omega)

theorem local_square (m : ℕ) (hm : 0 < m) :
    ∃ u s i : ℤ, d u ≡ s^2 [ZMOD m] ∧ s*i ≡ 1 [ZMOD m] := by
  obtain ⟨k,l,rfl,h⟩ := split m hm
  have co := h.pow_left (k+1)
  obtain ⟨t,ht,ht'⟩ := join co 1 0
  obtain ⟨b,_,hb⟩ := root (k+1)
  have hpow : b^2 ≡ 42475 [ZMOD ((11^(k+1):ℕ):ℤ)] := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact Int.modEq_iff_dvd.mpr hb
  obtain ⟨s,hs,hs'⟩ := join co b 11
  obtain ⟨a,A,ha⟩ := bez ((by decide : Nat.Coprime 11 42475).pow_left (k+1))
  obtain ⟨c,C,hc⟩ := bez h
  obtain ⟨i,hi,hi'⟩ := join co (b*A) c
  have hc' : (11:ℤ)*c ≡ 1 [ZMOD l] := by
    norm_num at hc
    exact Int.modEq_iff_dvd.mpr ⟨C,by linear_combination -hc⟩
  have ha' : (42475:ℤ)*A ≡ 1 [ZMOD ((11^(k+1):ℕ):ℤ)] := by
    exact Int.modEq_iff_dvd.mpr ⟨a,by change ((11^(k+1):ℕ):ℤ)*a + 42475*A=1 at ha; linear_combination -ha⟩
  have hma : s*i ≡ 1 [ZMOD ((11^(k+1):ℕ):ℤ)] := by
    refine (hs.mul hi).trans ?_
    rw [← mul_assoc,← sq]
    exact (hpow.mul_right A).trans ha'
  have m11 : (11:ℤ) ∣ ((11^(k+1):ℕ):ℤ) := by
    rw [Nat.cast_pow,Nat.cast_ofNat]
    exact dvd_pow_self 11 (by omega)
  obtain ⟨u,hu⟩ := Int.modEq_iff_dvd.mp (Int.ModEq.of_dvd m11 ht.symm)
  have htu : t = 1+11*u := by omega
  have combine {x y : ℤ} (hx : x ≡ y [ZMOD ((11^(k+1):ℕ):ℤ)])
      (hy : x ≡ y [ZMOD l]) : x ≡ y [ZMOD ((11^k*l:ℕ):ℤ)] := by
    rw [Nat.cast_mul]
    have M : (11^(k+1):ℕ) = 11^k*11 := pow_succ _ _
    have hd : ((11^k:ℕ):ℤ) ∣ ((11^(k+1):ℕ):ℤ) := by
      rw [M,Nat.cast_mul]
      exact dvd_mul_right _ _
    exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h.pow_left k)).mp
      ⟨Int.ModEq.of_dvd hd hx,hy⟩
  refine ⟨u,s,i,?_,combine hma ((hs'.mul hi').trans hc')⟩
  unfold d
  rw [← htu]
  apply combine
  · have hP : P 1 = 42475 := by decide
    exact (compatible ht).trans (by rw [hP];exact ((hs.pow 2).trans hpow).symm)
  · have hP : P 0 = 11^2 := by decide
    exact (compatible ht').trans (by rw [hP];exact (hs'.pow 2).symm)
end A266004LocalSquare

#print axioms A266004LocalSquare.identity
#print axioms A266004LocalSquare.never_square
#print axioms A266004LocalSquare.local_square

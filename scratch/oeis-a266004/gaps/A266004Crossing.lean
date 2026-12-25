import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Prescribing the distance from the next cube
A discrete crossing of two quadratic polynomials, with both parameters
in prescribed residue classes. No estimates in the reals are needed. -/
namespace A266004Crossing

private def width (t h : ℕ) := 3*h*t^2 + 3*h^2*t + h^3

private theorem formula (t h : ℕ) :
    (t+h)^3 = t^3 + width t h := by unfold width; ring

private def cutoff (l h : ℕ) := 6*h*(l+1) + 3*h^2 + width (l+1) h + 1

private theorem overlap (l h t : ℕ) (ht : cutoff l h ≤ t) :
    width (t+l+1) h < width t (h+1) := by
  have ht' : 1 ≤ t := by unfold cutoff at ht; omega
  have h₁ := Nat.mul_le_mul_right t ht
  have h₂ := Nat.mul_le_mul_left (width (l+1) h) ht'
  unfold cutoff at h₁
  unfold width at h₁ h₂ ⊢
  nlinarith only [h₁,h₂,Nat.zero_le (h*t),Nat.zero_le t,Nat.zero_le (t^2),
    Nat.zero_le (h^3),Nat.zero_le (h^2),Nat.zero_le h]

private theorem crossing (f : ℕ → ℕ) (D : ℕ) (h₀ : f 0 ≤ D) (he : ∃ i, D < f i) :
    ∃ i, f i ≤ D ∧ D < f (i+1) := by
  have hh := Nat.find_spec he
  have hp : Nat.find he ≠ 0 := by intro h; rw [h] at hh; omega
  refine ⟨Nat.find he - 1,?_,?_⟩
  · exact Nat.le_of_not_gt (Nat.find_min he (by omega))
  · rwa [Nat.sub_add_cancel (by omega)]

theorem window (L B C H d bound : ℕ) (hl : 0<L) (hd : 0<d) :
    ∃ T s n Y : ℕ, bound < n ∧ 0<s ∧ Y=T+1+H ∧
      Y ≡ B [MOD L] ∧ s ≡ C [MOD L] ∧
      T^3 < n ∧ n < (T+1)^3 ∧ Y^3 = d*s^4+n := by
  let T₀ := B + (L-1)*(H+1) + L*(bound+1+cutoff L H)
  let t (i : ℕ) := T₀ + L*i
  have hb : bound + 1 + cutoff L H ≤ T₀ :=
    le_trans (Nat.le_mul_of_pos_left _ hl) (Nat.le_add_left _ _)
  let f (i : ℕ) := width (t i) (H+1)
  let s := C + L*(f 0 + 1)
  have hs : f 0 + 1 ≤ s := le_trans (Nat.le_mul_of_pos_left _ hl) (Nat.le_add_left _ _)
  let D := d*s^4
  have hD : f 0 ≤ D := le_trans (by omega : f 0 ≤ s)
    (le_trans (Nat.le_self_pow (by decide) _) (Nat.le_mul_of_pos_left _ hd))
  have hex : ∃ i, D < f i := by
    refine ⟨D+1,?_⟩
    have h₁ : D+1 ≤ t (D+1) := le_trans (Nat.le_mul_of_pos_left _ hl) (Nat.le_add_left _ _)
    have h₂ := Nat.le_mul_of_pos_left (t (D+1)) (show 0 < 3*(H+1)^2 by positivity)
    unfold f width
    omega
  obtain ⟨i,lo,hi⟩ := crossing f D hD hex
  let T := t (i+1)
  let Y := T+1+H
  have hT : bound < T := by unfold T t; omega
  have hstep : T = t i + L := by unfold T t; ring
  have hw : width (T+1) H < D := by
    rw [hstep]
    exact lt_of_lt_of_le (overlap L H (t i) (by unfold t; omega)) lo
  have hY : Y^3 = T^3 + f (i+1) := by
    rw [show Y = T+(H+1) by unfold Y; omega]
    exact formula _ _
  have hY' : Y^3 = (T+1)^3 + width (T+1) H := formula _ _
  let n := Y^3 - D
  have hn : T^3 < n := by unfold n; omega
  refine ⟨T,s,n,Y,lt_of_le_of_lt (le_trans hT.le (Nat.le_self_pow (by decide) _)) hn,
    by omega,rfl,?_,?_,hn,by unfold n; omega,?_⟩
  · have heq : Y = B+L*((H+1)+(bound+1+cutoff L H)+(i+1)) := by
      unfold Y T t T₀
      have hmul := congrArg (fun q => q*(H+1)) (Nat.sub_add_cancel hl)
      dsimp at hmul
      nlinarith only [hmul]
    rw [heq]
    simp [Nat.ModEq]
  · simp [s,Nat.ModEq]
  · change Y^3 = D + (Y^3-D)
    omega

end A266004Crossing
#print axioms A266004Crossing.window

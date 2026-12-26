import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Positive integral points from the cubic in the final section of
A266004CubicLocal. The hypotheses on residue classes of u and k
in the paper are needed for the reduction modulo 5, not positivity.
-/

namespace A266004CubicExample

def X (k u : ℤ) := 3*k*u+1
def Y (k : ℤ) := 5*k^2+1
def Z (k u : ℤ) := 11*k^3+4*k-3*k*u^2-2*u
def A (k u : ℤ) := (9*u^2-3)*k^2+6*k*u
def B (k u : ℤ) := 2*k^3+k-3*k*u^2-2*u
def N (k u : ℤ) := 8*k^6-(A k u)^2-(B k u)^2

theorem identity (k u : ℤ) : (Y k)^3 = (X k u)^4 + (Z k u)^2 + N k u := by
  unfold Y X Z N A B
  ring

private theorem bounds {k u : ℤ} (hu : 0 < u) (hk : 10*(1+u^2) ≤ k) :
    0 < A k u ∧ 2*A k u ≤ 3*k^3 ∧ 0 < B k u ∧ B k u < 2*k^3 := by
  have hp : 0 < k := by nlinarith
  have hs : 1 ≤ u^2 := by nlinarith
  have hsu : u ≤ u^2 := by nlinarith
  have hua : u ≤ k*u^2 := by nlinarith
  have hk2 : k ≤ k^2 := by nlinarith
  have hk3 : k^2 ≤ k^3 := by nlinarith [mul_le_mul_of_nonneg_right hk2 hp.le]
  have hau : k*u ≤ k^2*u^2 := by nlinarith [mul_le_mul_of_nonneg_left hua hp.le]
  have hku : 10*k^2*u^2 ≤ k^3 := by
    nlinarith [mul_le_mul_of_nonneg_left hk (sq_nonneg k)]
  have hbu : 10*k*u^2 ≤ k^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hk hp.le]
  have hbu' : k ≤ k*u^2 := by nlinarith [mul_le_mul_of_nonneg_left hs hp.le]
  have hak : k^2 ≤ k^2*u^2 := by nlinarith [mul_le_mul_of_nonneg_left hs (sq_nonneg k)]
  unfold A B
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_pos hp hu]
  · nlinarith
  · nlinarith
  · nlinarith

theorem positiveFamily {k u : ℤ} (hu : 0 < u) (hk : 10*(1+u^2) ≤ k) :
    7*k^6 ≤ 4*N k u ∧ 0 < N k u ∧ 0 < X k u ∧ 0 < Y k ∧ 0 < Z k u ∧
      (Y k)^3 = (X k u)^4 + (Z k u)^2 + N k u := by
  have hp : 0 < k := by nlinarith
  obtain ⟨ha, ha', hb, hb'⟩ := bounds hu hk
  have hA : (2*A k u)^2 ≤ (3*k^3)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ 3*k^3 + 2*A k u by positivity)]
  have hB : (B k u)^2 ≤ (2*k^3)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb'.le) (show 0 ≤ 2*k^3 + B k u by positivity)]
  have hN : 7*k^6 ≤ 4*N k u := by
    unfold N
    nlinarith
  have hZ : Z k u = B k u + 9*k^3+3*k := by unfold Z B; ring
  refine ⟨hN, ?_, ?_, ?_, ?_, identity k u⟩
  · nlinarith [show 0 < k^6 by positivity]
  · unfold X
    positivity
  · unfold Y
    positivity
  · rw [hZ]
    positivity

#print axioms positiveFamily

end A266004CubicExample

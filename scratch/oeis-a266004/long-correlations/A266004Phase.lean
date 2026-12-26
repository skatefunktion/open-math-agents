import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
The algebraic cancellation in the vector field and the finite row-sum
bound from the companion paper JointCorrelations. The stationary
phase estimates and summability inputs are separate analytic arguments.
-/
open Finset
namespace A266004Phase
noncomputable section

def response (k a v : ℝ) := v^3/(k-a*v^2)

def slope (k a v u : ℝ) :=
  (k*(v^2+v*u+u^2)-a*v^2*u^2)/((k-a*v^2)*(k-a*u^2))

theorem quotient (k a v u : ℝ) (hv : k-a*v^2 ≠ 0) (hu : k-a*u^2 ≠ 0) :
    response k a v - response k a u = slope k a v u * (v-u) := by
  unfold slope response
  rw [div_sub_div _ _ hv hu,div_mul_eq_mul_div]
  congr 1
  ring

/-- The two phase derivatives may coincide in the t coordinate. -/
theorem separate (k l a v u b : ℝ)
    (hv : k-a*v^2 ≠ 0) (hu : k-a*u^2 ≠ 0) (hl : l-a*u^2 ≠ 0) :
    (-b * response k a v - -b * response l a u) - b * slope k a v u * (-v - -u) =
      b * (k-l) * u^3/((k-a*u^2)*(l-a*u^2)) := by
  calc
    _ = -b*(response k a u - response l a u) := by
      rw [show response k a v = slope k a v u * (v-u) + response k a u from
        sub_eq_iff_eq_add.mp (quotient k a v u hv hu)]
      ring
    _ = _ := by
      unfold response
      rw [div_sub_div _ _ hu hl,← mul_div_assoc]
      congr 1
      ring

theorem schur {ι : Type*} (s : Finset ι) (w : ι → ι → ℝ) (c : ι → ℝ) (M : ℝ)
    (hw : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ w i j)
    (hrow : ∀ i ∈ s, ∑ j ∈ s, w i j ≤ M)
    (hcol : ∀ j ∈ s, ∑ i ∈ s, w i j ≤ M) :
    (∑ i ∈ s, ∑ j ∈ s, w i j * (c i * c j)) ≤ M * ∑ i ∈ s, (c i)^2 := by
  have row : (∑ i ∈ s, ∑ j ∈ s, w i j * (c i)^2) ≤ M * ∑ i ∈ s, (c i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i hi) (sq_nonneg _)
  have col : (∑ i ∈ s, ∑ j ∈ s, w i j * (c j)^2) ≤ M * ∑ j ∈ s, (c j)^2 := by
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)
  have h : 2 * (∑ i ∈ s, ∑ j ∈ s, w i j * (c i * c j)) ≤
      (∑ i ∈ s, ∑ j ∈ s, w i j * (c i)^2) + ∑ i ∈ s, ∑ j ∈ s, w i j * (c j)^2 := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    nlinarith only [mul_nonneg (hw i hi j hj) (sq_nonneg (c i - c j))]
  linarith

#print axioms separate
#print axioms schur
end
end A266004Phase

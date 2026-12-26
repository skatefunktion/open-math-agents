import A266004Sine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Real Finset
namespace A266004Sine
noncomputable section

/-- Sum of a cosine progression, including the possible zero frequency. -/
theorem progression (m : ℕ) (u t : ℝ) :
    2*sin (t/2)*(∑ j ∈ range m, cos (u+j*t)) =
    sin (u+m*t-t/2) - sin (u-t/2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    rw [show u+((m:ℝ)+1)*t-t/2=u+m*t+t/2 by ring]
    linear_combination (sin_sub (u+m*t) (t/2)) - (sin_add (u+m*t) (t/2))

def average (H : ℕ) (g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, b => g b
  | r+1, b => (∑ j ∈ range (2*H), average H g r (b+j)) / (2*(H:ℝ))

theorem avg_window (H : ℕ) (g h : ℕ → ℝ) (r b : ℕ)
    (he : ∀ i, b ≤ i → i ≤ b+r*(2*H-1) → g i = h i) :
    average H g r b = average H h r b := by
  induction r generalizing b with
  | zero => exact he b le_rfl (by omega)
  | succ r ih =>
    rw [average,average]
    congr 1
    refine sum_congr rfl fun j hj => ih _ (fun i hi hj' => he i (by omega) ?_)
    have := mem_range.mp hj
    rw [Nat.succ_mul]
    omega

theorem avg_sum {α : Type*} (s : Finset α) (g : α → ℕ → ℝ) (H r b : ℕ) :
    average H (fun i => ∑ p ∈ s, g p i) r b = ∑ p ∈ s, average H (g p) r b := by
  induction r generalizing b with
  | zero => rfl
  | succ r ih =>
    simp only [average,ih]
    rw [sum_comm]
    simp only [div_eq_mul_inv,sum_mul]


def slope (H : ℕ) (t : ℝ) := sin (H*t) / (2*H*sin (t/2))

theorem avg_cos (H : ℕ) (t : ℝ) (ht : 0 < sin (t/2)) (r b : ℕ) :
    average H (fun i => cos (i*t)) r b =
      slope H t ^ r * cos (b*t+r*(H*t-t/2)) := by
  induction r generalizing b with
  | zero => simp [average]
  | succ r ih =>
    let u := b*t+r*(H*t-t/2)
    have hp := progression (2*H) u t
    push_cast at hp
    rw [show u+2*(H:ℝ)*t-t/2=u+(H*t-t/2)+H*t by ring,
        show u-t/2=u+(H*t-t/2)-H*t by ring,sin_add,sin_sub] at hp
    have hq : (∑ j ∈ range (2*H), cos (u+j*t)) =
        cos (u+(H*t-t/2))*sin (H*t) / sin (t/2) := by
      apply (eq_div_iff ht.ne').mpr
      linear_combination hp/2
    rw [average]
    simp only [ih,Nat.cast_add,Nat.cast_succ]
    rw [← mul_sum]
    have hc : ∀ j : ℕ, ((b:ℝ)+j)*t+r*(H*t-t/2) = u+j*t :=
      fun j => by unfold u; ring
    simp_rw [hc]
    rw [hq, show b*t+((r:ℝ)+1)*(H*t-t/2)=u+(H*t-t/2) by unfold u; ring,pow_succ]
    unfold slope
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring


theorem slope_bound (H : ℕ) (hH : 2 ≤ H) (t : ℝ)
    (h : π/H < t) (ht : t ≤ π) : 0 < sin (t/2) ∧ |slope H t| ≤ 1/2 := by
  have hp : (0:ℝ) < H := by positivity
  have ha := (angle H hH).1.trans h
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < t/2 by linarith) (by linarith [pi_pos])
  refine ⟨hs,?_⟩
  have hm := mul_le_sin (show 0 ≤ t/2 by linarith) (by linarith)
  rw [div_mul_eq_mul_div] at hm
  have hx := (div_le_iff₀ pi_pos).mp hm
  have hy := (div_lt_iff₀ hp).mp h
  have hz : 1 < (H:ℝ)*sin (t/2) := by
    apply lt_of_mul_lt_mul_right _ pi_pos.le
    nlinarith only [hy,mul_le_mul_of_nonneg_right hx hp.le]
  unfold slope
  rw [abs_div,abs_of_pos (show 0 < 2*(H:ℝ)*sin (t/2) by positivity)]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith [abs_sin_le_one (H*t)]

theorem avg_one (H : ℕ) (hH : 2 ≤ H) (D : ℕ) (hd : D < H^2) (r b : ℕ) :
    |average H (fun i => cos (i*theta D)) r b - (if D.sqrt^2 = D then (1:ℝ) else 0)| ≤
      (1/2:ℝ)^r := by
  by_cases he : D.sqrt^2 = D
  · rw [if_pos he,zero_of_square _ he]
    have hA : average H (fun _ => 1) r b = 1 := by
      induction r generalizing b with
      | zero => rfl
      | succ r ih =>
        simp only [average,ih,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat]
        exact div_self (by positivity)
    simp only [mul_zero,cos_zero,hA,sub_self,abs_zero]
    positivity
  · have hg := gap H D hH (Nat.sqrt_lt.mpr (by simpa [sq] using hd)) he
    have hs := slope_bound H hH _ hg.1 hg.2
    rw [if_neg he,sub_zero,avg_cos H _ hs.1,abs_mul,abs_pow]
    exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
      (pow_le_pow_left₀ (abs_nonneg _) hs.2 r)

theorem avg_error {α : Type*} (s : Finset α) (D : α → ℕ)
    (H : ℕ) (hH : 2 ≤ H) (hs : ∀ p ∈ s, D p < H^2) (r b : ℕ) :
    |average H (fun i => ∑ p ∈ s, cos (i*theta (D p))) r b -
        ∑ p ∈ s, (if (D p).sqrt^2 = D p then (1:ℝ) else 0)| ≤
        s.card * (1/2:ℝ)^r := by
  rw [avg_sum s (fun p i => cos (i*theta (D p))), ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ s).trans
  simpa only [sum_const,nsmul_eq_mul] using
    (sum_le_sum (s := s) (fun p hp => avg_one H hH (D p) (hs p hp) r b))

#print axioms avg_error
#print axioms avg_window
end
end A266004Sine

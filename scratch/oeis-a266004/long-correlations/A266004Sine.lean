import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open Real Finset

/-!
For a collection of candidate square roots at one target, a positive
quadratic form in arbitrary separated frequencies certifies an exact
integer solution. This file does not assume equidistribution.
-/
namespace A266004Sine
noncomputable section

def wave (n : ℕ) (a t : ℝ) : ℝ :=
  ∑ j ∈ range n, sin (j * a) * cos (j * t)

theorem telescoping (n : ℕ) (a t : ℝ) :
    2*(cos t-cos a)*wave n a t =
      sin a + sin ((n:ℝ)*a-a)*cos (n*t) - sin (n*a)*cos ((n:ℝ)*t-t) := by
  induction n with
  | zero => simp [wave]
  | succ n ih =>
    rw [show wave (n+1) a t = wave n a t + sin (n*a)*cos (n*t) by
          unfold wave; rw [sum_range_succ],mul_add,ih]
    push_cast
    rw [show ((n:ℝ)+1)*a-a=n*a by ring,show ((n:ℝ)+1)*t-t=n*t by ring,
        show ((n:ℝ)+1)*a=n*a+a by ring,show ((n:ℝ)+1)*t=n*t+t by ring,
        sin_sub,cos_sub,sin_add,cos_add]
    ring

def kernel (H : ℕ) (t : ℝ) : ℝ := 4 * wave H (π/H) t / sin (π/H)

theorem angle (H : ℕ) (hH : 2≤H) :
    0 < π/(H:ℝ) ∧ π/(H:ℝ) < π ∧ 0 < sin (π/H) := by
  have h : (1:ℝ) < H := by exact_mod_cast (show 1<H by omega)
  have ha : 0 < π/(H:ℝ) := by positivity
  have hb := div_lt_self pi_pos h
  exact ⟨ha,hb,sin_pos_of_pos_of_lt_pi ha hb⟩

theorem identity (H : ℕ) (hH : 2≤H) (t : ℝ) :
    (cos (π/H)-cos t)*kernel H t = -2*(1+cos (H*t)) := by
  have hp : (H:ℝ) ≠ 0 := by positivity
  have he := telescoping H (π/H) t
  rw [show (H:ℝ)*(π/H)=π by field_simp, sin_pi, zero_mul,sub_zero,sin_pi_sub] at he
  unfold kernel
  rw [← mul_div_assoc]
  apply (div_eq_iff (angle H hH).2.2.ne').mpr
  linear_combination -2*he

theorem kernel_upper (H : ℕ) (hH : 2≤H) (t : ℝ)
    (h : π/H < t) (ht : t ≤ π) : kernel H t ≤ -(1+cos (H*t)) := by
  have hc := cos_lt_cos_of_nonneg_of_le_pi (angle H hH).1.le ht h
  have he := identity H hH t
  have hk : kernel H t ≤ 0 := by
    by_contra! hpos
    have hv := mul_pos (sub_pos.mpr hc) hpos
    linarith [neg_one_le_cos (H*t)]
  have hb : cos (π/H)-cos t ≤ 2 := by linarith [cos_le_one (π/H), neg_one_le_cos t]
  linarith [mul_le_mul_of_nonpos_right hb hk]

theorem kernel_at_zero (H : ℕ) (hH : 2≤H) : 0 < kernel H 0 := by
  have ha := angle H hH
  have hc := cos_lt_cos_of_nonneg_of_le_pi le_rfl ha.2.1.le ha.1
  have he := identity H hH 0
  rw [mul_zero,cos_zero] at he
  rw [cos_zero] at hc
  by_contra! h
  linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hc.le) h]

def score (H : ℕ) (t : ℝ) : ℝ := kernel H t + kernel (2*H) t + 7/8

theorem score_nonpos (H : ℕ) (hH : 2≤H) (t : ℝ) (h : π/H < t)
    (ht : t ≤ π) : score H t ≤ 0 := by
  have ha := kernel_upper H hH t h ht
  have hh : (H:ℝ) ≤ ↑(2*H) := by exact_mod_cast (show H ≤ 2*H by omega)
  have hb := kernel_upper (2*H) (by omega) t
    (lt_of_le_of_lt (div_le_div_of_nonneg_left pi_pos.le (by positivity) hh) h) ht
  rw [show (↑(2*H):ℝ)*t=2*((H:ℝ)*t) by push_cast; ring,cos_two_mul] at hb
  unfold score
  nlinarith [sq_nonneg (4*cos (H*t)+1)]

def delta (D : ℕ) : ℝ :=
  min (√(D:ℝ) - D.sqrt) ((D.sqrt:ℝ)+1 - √(D:ℝ))
def theta (D : ℕ) : ℝ := 2 * π * delta D

theorem gap (H D : ℕ) (hH : 2 ≤ H) (hh : D.sqrt < H) (hn : D.sqrt^2 ≠ D) :
    π/H < theta D ∧ theta D ≤ π := by
  let m : ℝ := D.sqrt
  let r : ℝ := √(D:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hr : 0 ≤ r := sqrt_nonneg _
  have he : r^2 = (D:ℝ) := sq_sqrt (by positivity)
  have h₁ : m^2 + 1 ≤ r^2 := by
    rw [he]
    unfold m
    exact_mod_cast (show D.sqrt^2+1 ≤ D from Nat.succ_le_of_lt (lt_of_le_of_ne (Nat.sqrt_le' D) hn))
  have h₂ : r^2 + 1 ≤ (m+1)^2 := by
    rw [he]
    unfold m
    exact_mod_cast (show D+1 ≤ (D.sqrt+1)^2 from Nat.lt_succ_sqrt' D)
  have h₃ : m+1 ≤ H := by unfold m; exact_mod_cast hh
  have ha : m < r := by nlinarith
  have hb : r < m+1 := by nlinarith
  have hgap : 1 < 2*(H:ℝ)*delta D := by
    change 1 < 2*(H:ℝ)*min (r-m) (m+1-r)
    rcases le_total (r-m) (m+1-r) with hx|hx
    · rw [min_eq_left hx]
      nlinarith only [h₁, mul_pos (show 0 < 2*(H:ℝ)-(r+m) by linarith) (sub_pos.mpr ha)]
    · rw [min_eq_right hx]
      nlinarith only [h₂, mul_pos (show 0 < 2*(H:ℝ)-(m+1+r) by linarith) (sub_pos.mpr hb)]
  have hd : delta D ≤ 1/2 := by
    change min (r-m) (m+1-r) ≤ 1/2
    linarith [min_le_left (r-m) (m+1-r), min_le_right (r-m) (m+1-r)]
  unfold theta
  constructor
  · apply (div_lt_iff₀ (by positivity : (0:ℝ) < H)).mpr
    nlinarith only [mul_lt_mul_of_pos_left hgap pi_pos]
  · nlinarith only [mul_le_mul_of_nonneg_left hd pi_pos.le]


theorem zero_of_square (D : ℕ) (he : D.sqrt^2 = D) : theta D = 0 := by
  have he' : (D.sqrt:ℝ)^2 = (D:ℝ) := by exact_mod_cast he
  have h : √(D:ℝ) = D.sqrt := by
    calc
      _ = √((D.sqrt:ℝ)^2) := congrArg Real.sqrt he'.symm
      _ = D.sqrt := Real.sqrt_sq (by positivity)
  simp [theta, delta, h]

theorem positive_iff_square (H D : ℕ) (hH : 2 ≤ H) (hh : D.sqrt < H) :
    0 < score H (theta D) ↔ D.sqrt^2 = D := by
  constructor
  · intro h
    by_contra hn
    have hg := gap H D hH hh hn
    exact (not_lt.mpr (score_nonpos H hH _ hg.1 hg.2)) h
  · intro he
    rw [zero_of_square D he]
    unfold score
    linarith [kernel_at_zero H hH,kernel_at_zero (2*H) (by omega)]

def amp (f : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ f, ∑ j ∈ f, a i * a j * cos (((i:ℝ)-j)*t)

theorem amp_eq (f : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    amp f a t = (∑ i ∈ f, a i * cos (i*t))^2 + (∑ i ∈ f, a i * sin (i*t))^2 := by
  unfold amp
  simp only [sq, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sub_mul,cos_sub]
  ring

def diff (n : ℕ) (p : ℕ × ℕ) := p.2^3 - (p.1^4 + n)

theorem witness (n : ℕ) (p : ℕ × ℕ) (hp : p.1^4 + n ≤ p.2^3)
    (he : (diff n p).sqrt^2 = diff n p) :
    p.2^3 = p.1^4 + (diff n p).sqrt^2 + n := by
  rw [he]
  unfold diff
  omega

theorem separated_test (H n : ℕ) (hH : 2 ≤ H) (s : Finset (ℕ × ℕ))
    (w : ℕ × ℕ → ℝ) (f : Finset ℕ) (a : ℕ → ℝ)
    (hs : ∀ p ∈ s, p.1^4+n ≤ p.2^3 ∧ (diff n p).sqrt < H ∧ 0 ≤ w p)
    (h : 0 < ∑ p ∈ s, w p * amp f a (theta (diff n p)) * score H (theta (diff n p))) :
    ∃ x y z : ℕ, y^3=x^4+z^2+n := by
  by_contra hn
  refine (not_lt.mpr (sum_nonpos fun p hp => ?_)) h
  obtain ⟨h₁,h₂,h₃⟩ := hs p hp
  have ha : 0 ≤ amp f a (theta (diff n p)) := by rw [amp_eq]; positivity
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg h₃ ha)
  apply le_of_not_gt
  intro hpos
  have he := (positive_iff_square H _ hH h₂).mp hpos
  exact hn ⟨p.1,p.2,_,witness n p h₁ he⟩

#print axioms separated_test
#print axioms positive_iff_square
end
end A266004Sine

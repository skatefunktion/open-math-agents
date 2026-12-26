import A266004Average
import Mathlib.Data.Finset.Prod
open Real Finset
namespace A266004Sine
noncomputable section

def box (n H : ℕ) : Finset (ℕ × ℕ) :=
  ((range H) ×ˢ (range H)).filter (fun p => p.1^4+n ≤ p.2^3 ∧ diff n p < H^2)

def signal (n H i : ℕ) : ℝ :=
  ∑ p ∈ box n H, cos (i*theta (diff n p))

theorem half_iff (n H r b : ℕ) (hH : 2 ≤ H)
    (hr : ((box n H).card:ℝ)*(1/2:ℝ)^r < 1/2) :
    1/2 < average H (signal n H) r b ↔
    ∃ p ∈ box n H, ∃ z : ℕ, p.2^3 = p.1^4 + z^2 + n := by
  let c (p : ℕ × ℕ) : ℝ := if (diff n p).sqrt^2 = diff n p then 1 else 0
  have hs : ∀ p ∈ box n H, diff n p < H^2 := fun p hp => (mem_filter.mp hp).2.2
  have ha : |average H (signal n H) r b - ∑ p ∈ box n H, c p| < 1/2 :=
    lt_of_le_of_lt (avg_error (box n H) (diff n) H hH hs r b) hr
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  constructor
  · intro h
    by_contra hno
    have hz : ∑ p ∈ box n H, c p = 0 := by
      refine sum_eq_zero fun p hp => ?_
      unfold c
      apply if_neg
      intro he
      exact hno ⟨p,hp,_,witness n p (mem_filter.mp hp).2.1 he⟩
    linarith
  · rintro ⟨p,hp,z,hz⟩
    have hd : diff n p = z^2 := by unfold diff; omega
    have he : (diff n p).sqrt^2 = diff n p := by
      rw [hd, show Nat.sqrt (z^2) = z from by rw [sq, Nat.sqrt_eq]]
    have hp' : c p = 1 := if_pos he
    have hc : c p ≤ ∑ j ∈ box n H, c j :=
      single_le_sum (f := c) (fun j _ => by unfold c; split <;> norm_num) hp
    linarith

/-- This equivalence leaves a single strict inequality to establish at some height.
The starting index b is arbitrary and can grow independently of the height. -/
theorem all_offsets (n : ℕ) :
    (∃ x y z : ℕ, y^3=x^4+z^2+n) ↔
      ∃ H r : ℕ, 2 ≤ H ∧ ((box n H).card:ℝ)*(1/2:ℝ)^r < 1/2 ∧
        ∀ b : ℕ, 1/2 < average H (signal n H) r b := by
  constructor
  · rintro ⟨x,y,z,h⟩
    let H := x+y+z+2
    have hH : 2 ≤ H := by unfold H; omega
    have hp : (x,y) ∈ box n H := by
      have hd : diff n (x,y) = z^2 := by simp only [diff]; omega
      have hz : z < H := by unfold H; omega
      rw [box,mem_filter,mem_product,mem_range,mem_range,hd]
      exact ⟨⟨by unfold H; omega,by unfold H; omega⟩,
             by dsimp; omega,Nat.pow_lt_pow_left hz (by decide)⟩
    obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (2*((box n H).card:ℝ)) (by norm_num : (1:ℝ) < 2)
    have hb : ((box n H).card:ℝ)*(1/2:ℝ)^r < 1/2 := by
      rw [div_pow,one_pow,← mul_div_assoc]
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    exact ⟨H,r,hH,hb,fun b => (half_iff n H r b hH hb).mpr ⟨(x,y),hp,z,h⟩⟩
  · rintro ⟨H,r,hH,hr,ha⟩
    obtain ⟨p,_,z,hz⟩ := (half_iff n H r 0 hH hr).mp (ha 0)
    exact ⟨p.1,p.2,z,hz⟩

#print axioms all_offsets
#print axioms half_iff
end
end A266004Sine

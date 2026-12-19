import A266004Million
import A266004Min50

namespace A266004Finite

/-- Characterizes all rational linear upper bounds for the least admissible
cube coordinate throughout the interval [1, 10^6]. -/
theorem optimal_linear_bound (p q : Nat) (_hq : 0 < q) :
    (∀ n : Nat, 0 < n → n ≤ 1000000 →
      ∃ x y z : Nat, y^3 = x^4 + z^2 + n ∧ q*y ≤ p*n) ↔
      1011*q ≤ 50*p := by
  constructor
  · intro h
    obtain ⟨x,y,z,e,b⟩ := h 50 (by decide) (by decide)
    rw [Nat.mul_comm 1011, Nat.mul_comm 50]
    exact Nat.le_trans (Nat.mul_le_mul_left q (A266004Min.min_50 e)) b
  · intro h n hn hm
    obtain ⟨x,y,z,e,_,b,_⟩ := bounded_through_one_million n hn hm
    refine ⟨x,y,z,e,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 50 by decide)
    calc
      50*(q*y) = q*(50*y) := by ac_rfl
      _ ≤ q*(1011*n) := Nat.mul_le_mul_left q b
      _ = (1011*q)*n := by ac_rfl
      _ ≤ (50*p)*n := Nat.mul_le_mul_right n h
      _ = 50*(p*n) := Nat.mul_assoc _ _ _

end A266004Finite
#print axioms A266004Finite.optimal_linear_bound

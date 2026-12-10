import Std.Tactic
namespace A266004Finite
abbrev Rep (n : Nat) := ∃ x y z : Nat, y^3 = x^4+z^2+n
def checkBlock : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, n, bits =>
    let x := bits % 65536
    let y := bits / 65536 % 2097152
    let z := bits / 137438953472 % 2147483648
    decide (y^3 = x^4+z^2+n) && checkBlock k (n+1) (bits / 295147905179352825856)
theorem sound (k n bits : Nat) (h : checkBlock k n bits = true) :
    ∀ m, n ≤ m → m < n+k → Rep m := by
  induction k generalizing n bits with
  | zero => omega
  | succ k ih =>
    simp only [checkBlock, Bool.and_eq_true, decide_eq_true_eq] at h
    intro m hn hm
    by_cases eqn : m = n
    · subst m; exact ⟨_,_,_,h.1⟩
    · exact ih _ _ h.2 m (by omega) (by omega)
end A266004Finite

namespace A266004Finite
abbrev Covers (lo hi : Nat) := ∀ n, lo ≤ n → n < hi → Rep n
theorem join {lo mid hi : Nat} (l : Covers lo mid) (r : Covers mid hi) : Covers lo hi := by
  intro n hn hm
  by_cases h : n < mid
  · exact l n hn h
  · exact r n (by omega) hm
end A266004Finite

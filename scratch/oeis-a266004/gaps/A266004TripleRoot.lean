import Std.Tactic

/-! Polynomial families at noncube targets from a triple root of one
of the cubic coordinates on a quadratic path. -/
namespace A266004TripleRoot

theorem identity (u t : Nat) :
    (t^4+12*u^2)^3 = (t^3)^4 + (6*u*t^4+36*u^3)^2 + 432*u^6 := by
  grind only

private theorem twice_cube (a b : Nat) (hb : 0<b) : a^3 ≠ 2*b^3 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    intro h
    have evenA : a % 2 = 0 := by
      have hmod : a^3%2=0 := by rw [h,Nat.mul_mod_right]
      rw [Nat.pow_mod] at hmod
      by_cases hh : a%2=1
      · rw [hh] at hmod
        contradiction
      omega
    have hA : a=2*(a/2) := by omega
    have hB : b^3=4*(a/2)^3 := by
      have he : a^3=8*(a/2)^3 :=
        calc
          _=(2*(a/2))^3 := congrArg (fun x : Nat => x^3) hA
          _=_ := by grind only
      omega
    have evenB : b%2=0 := by
      have hmod : b^3%2=0 := by omega
      rw [Nat.pow_mod] at hmod
      by_cases hh : b%2=1
      · rw [hh] at hmod
        contradiction
      omega
    have he : b^3=8*(b/2)^3 :=
      calc
        _=(2*(b/2))^3 := congrArg (fun x : Nat => x^3) (by omega)
        _=_ := by grind only
    exact ih (b/2) (by omega) (a/2) (by omega) (by omega)

theorem noncube (u : Nat) (hu : 0<u) (a : Nat) : a^3 ≠ 432*u^6 := by
  rw [show 432*u^6=2*(6*u^2)^3 by grind only]
  exact twice_cube _ _ (Nat.mul_pos (by decide) (Nat.pow_pos hu))

theorem unbounded (u bound : Nat) (hu : 0<u) :
    ∃ x y z : Nat, bound<x ∧ bound<y ∧ bound<z ∧ y^3=x^4+z^2+432*u^6 := by
  let t := bound+1
  have ht : bound<t := Nat.lt_succ_self _
  have h3 := Nat.le_self_pow (by decide : 3≠0) t
  have h4 := Nat.le_self_pow (by decide : 4≠0) t
  have hz := Nat.le_mul_of_pos_left (t^4) (Nat.mul_pos (by decide : 0<6) hu)
  exact ⟨t^3,t^4+12*u^2,6*u*t^4+36*u^3,by omega,by omega,by omega,identity u t⟩

end A266004TripleRoot
#print axioms A266004TripleRoot.noncube
#print axioms A266004TripleRoot.unbounded

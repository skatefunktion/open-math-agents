import Std.Tactic

/-! An exact example with gap two and multiplicity three at the minimum. -/
namespace A266004Example

private theorem table :
    ∀ i : Fin 3, ∀ x : Fin 8, ∀ z : Fin 56,
      (18+i.val)^3 = x.val^4 + z.val^2 + 4974 →
      18+i.val = 20 ∧ ((x.val,z.val)=(1,55) ∨
      (x.val,z.val)=(5,49) ∨ (x.val,z.val)=(7,25)) := by
  decide +kernel

theorem all_through_twenty (x y z : Nat) (hy : y ≤ 20) :
    y^3 = x^4+z^2+4974 ↔ y=20 ∧
      ((x,z)=(1,55) ∨ (x,z)=(5,49) ∨ (x,z)=(7,25)) := by
  constructor
  · intro he
    have h₀ : 18 ≤ y := by
      apply Classical.byContradiction
      intro h
      have := Nat.pow_le_pow_left (show y ≤ 17 by omega) 3
      omega
    have h₁ := Nat.pow_le_pow_left hy 3
    have hx : x < 8 := by
      apply Classical.byContradiction
      intro h
      have := Nat.pow_le_pow_left (show 8 ≤ x by omega) 4
      omega
    have hz : z < 56 := by
      apply Classical.byContradiction
      intro h
      have := Nat.pow_le_pow_left (show 56 ≤ z by omega) 2
      omega
    have hv := table ⟨y-18,by omega⟩ ⟨x,hx⟩ ⟨z,hz⟩
    dsimp only at hv
    simp only [show 18+(y-18)=y by omega] at hv
    exact hv he
  · rintro ⟨rfl,h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem gap : 17^3 < (4974 : Nat) ∧ 4974 < (18 : Nat)^3 ∧ 20 = (18 : Nat)+2 := by
  decide

end A266004Example
#print axioms A266004Example.all_through_twenty
#print axioms A266004Example.gap

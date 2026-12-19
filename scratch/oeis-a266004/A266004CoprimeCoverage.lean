import A266004CoprimeClass
import A266004MoreClasses

namespace A266004Coverage

def covered (n : Nat) : Bool :=
  decide (n%2=1 ∨ n%16=4 ∨ n%64=48 ∨ n%128=0)

theorem classes : ((List.range 128).filter covered).length = 75 := by decide +kernel

theorem periodic (n : Nat) : covered (n%128) = covered n := by
  simp only [covered,decide_eq_decide]
  omega

/-- These 75 residue classes have a *fixed* coprime multiplier d.
No claim is made that the other classes lack such a multiplier. -/
theorem coprime_orbit (n : Nat) (hn : 0 < n) (hc : covered n = true) :
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  simp only [covered,decide_eq_true_eq] at hc
  rcases hc with h|h|h|h
  · obtain ⟨d,hd,hg,hw⟩ := A266004CoprimeClass.square_class_infinite n hn
    have h2 : Nat.gcd n 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, h]
      decide
    refine ⟨d,hd,hg.trans ?_,hw⟩
    rw [show 16 = 2^4 by decide]
    exact Nat.gcd_pow_right_of_gcd_eq_one h2
  · obtain ⟨j,rfl⟩ : ∃ j, n=4*(4*j+1) := ⟨n/16,by omega⟩
    exact A266004MoreClasses.four_mod_sixteen j
  · by_cases hh : n%128=48
    · obtain ⟨j,rfl⟩ : ∃ j, n=16*(8*j+3) := ⟨n/128,by omega⟩
      exact A266004MoreClasses.forty_eight_mod_128 j
    · obtain ⟨m,hm,rfl⟩ : ∃ m, m%8=7 ∧ n=16*m := ⟨n/16,by omega,by omega⟩
      exact A266004MoreClasses.one_twelve_mod_128 m hm
  · obtain ⟨m,rfl⟩ : ∃ m, n=128*m := ⟨n/128,by omega⟩
    exact A266004MoreClasses.multiple_128 m (by omega)

end A266004Coverage
#print axioms A266004Coverage.classes
#print axioms A266004Coverage.periodic
#print axioms A266004Coverage.coprime_orbit

import Std.Tactic

/-!
# Necessary residue classes for an integral point from a quadratic Pell identity

After eliminating rational denominators, write v³=s²+N. The remaining
square condition m²+9v⁴=4s²(Y+2v) first forces v and m even. Dividing
these even variables by two lets a small mod 8 calculation recover
information mod 16. A further divisibility test gives the mod 64 cases.
A separate calculation excludes N congruent to 1 mod 7.
-/
namespace A266004Descent

private theorem seven (v s Y X m : Nat)
    (hs : 2*s*X^2+3*v^3=3*v^2*Y+2*s^2 ∨ 3*v^3=3*v^2*Y+2*s^2+2*s*X^2)
    (hm : m^2+9*v^4=4*s^2*(Y+2*v)) :
    v^3%7 ≠ (s^2+1)%7 := by
  have tab : ∀ i j : Fin 7, i.val^3%7=(j.val^2+1)%7 →
      ∀ y w : Fin 7, (w.val^2+9*i.val^4)%7=(4*j.val^2*(y.val+2*i.val))%7 →
      ∀ x : Fin 7,
        ((2*j.val*x.val^2+3*i.val^3)%7=(3*i.val^2*y.val+2*j.val^2)%7 ∨
          (3*i.val^3)%7=(3*i.val^2*y.val+2*j.val^2+2*j.val*x.val^2)%7) → False := by
    decide +kernel
  intro h
  apply tab ⟨v%7,by omega⟩ ⟨s%7,by omega⟩ _ ⟨Y%7,by omega⟩ ⟨m%7,by omega⟩ _
    ⟨X%7,by omega⟩
  · rcases hs with hs|hs
    · left
      have he := congrArg (fun t => t%7) hs
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at he ⊢
      exact he
    · right
      have he := congrArg (fun t => t%7) hs
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at he ⊢
      exact he
  · simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at h ⊢
    exact h
  · have he := congrArg (fun t => t%7) hm
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at he ⊢
    exact he

private theorem eight (h s Y X w : Nat)
    (hs : s*X^2+12*h^3=6*h^2*Y+s^2 ∨ 12*h^3=6*h^2*Y+s^2+s*X^2)
    (hw : w^2+36*h^4=s^2*(Y+4*h)) :
    (h%2=0 ∧ (s%8=1 ∨ s%8=7)) ∨
      (h%2=1 ∧ (s%8=2 ∨ s%8=3 ∨ s%8=5 ∨ s%8=6)) ∨ s%4=0 := by
  have tab : ∀ i j : Fin 8,
      (i.val%2=0 ∧ (j.val=1 ∨ j.val=7)) ∨
      (i.val%2=1 ∧ (j.val=2 ∨ j.val=3 ∨ j.val=5 ∨ j.val=6)) ∨ j.val%4=0 ∨
      ∀ y z : Fin 8, (z.val^2+36*i.val^4)%8=(j.val^2*(y.val+4*i.val))%8 →
      ∀ x : Fin 8,
        ((j.val*x.val^2+12*i.val^3)%8=(6*i.val^2*y.val+j.val^2)%8 ∨
          (12*i.val^3)%8=(6*i.val^2*y.val+j.val^2+j.val*x.val^2)%8) → False := by
    decide +kernel
  have ht := tab ⟨h%8,by omega⟩ ⟨s%8,by omega⟩
  rcases ht with he|he|he|he
  · left; simp at he; omega
  · right; left; simp at he; omega
  · right; right; simp at he; omega
  · exfalso
    apply he ⟨Y%8,by omega⟩ ⟨w%8,by omega⟩ _ ⟨X%8,by omega⟩
    · rcases hs with hs|hs
      · left
        have e := congrArg (fun t => t%8) hs
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at e ⊢
        exact e
      · right
        have e := congrArg (fun t => t%8) hs
        simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at e ⊢
        exact e
    · have e := congrArg (fun t => t%8) hw
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] at e ⊢
      exact e

private theorem square_four (z : Nat) : z^2%4=0 ∧ z%2=0 ∨ z^2%4=1 ∧ z%2=1 := by
  rw [Nat.pow_mod z]
  rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> omega

private theorem both_even (a b r : Nat) (h : a^2+9*b^4=4*r) : a%2=0 ∧ b%2=0 := by
  have ha := square_four a
  have hb := square_four (b^2)
  have hb' := square_four b
  rw [← Nat.pow_mul,show 2*2=4 by decide] at hb
  omega

private theorem four_dvd (h s w Y : Nat) (hw : w^2+36*h^4=s^2*(Y+4*h))
    (hs : s%4=0) : h%2=0 := by
  obtain ⟨k,hk⟩ : ∃ k, s=4*k := ⟨s/4,by omega⟩
  rw [hk] at hw
  have h₁ : w^2+4*(9*h^4)=16*(k^2*(Y+4*h)) := by grind only
  have hw' := square_four w
  have hw₂ : w=2*(w/2) := by omega
  rw [hw₂] at h₁
  have h₂ : (w/2)^2+9*h^4=4*(k^2*(Y+4*h)) := by grind only
  exact (both_even _ _ _ h₂).2

private theorem square_sixteen (s : Nat) :
    (s%8=1 ∨ s%8=7 → s^2%16=1) ∧
    (s%8=2 ∨ s%8=6 → s^2%16=4) ∧
    (s%8=3 ∨ s%8=5 → s^2%16=9) := by
  have tab : ∀ j : Fin 16,
      (j.val%8=1 ∨ j.val%8=7 → j.val^2%16=1) ∧
      (j.val%8=2 ∨ j.val%8=6 → j.val^2%16=4) ∧
      (j.val%8=3 ∨ j.val%8=5 → j.val^2%16=9) := by decide +kernel
  have he := tab ⟨s%16,by omega⟩
  simp only [Nat.mod_mod_of_dvd s (by decide : 8 ∣ 16), ← Nat.pow_mod s 2 16] at he
  exact he

private theorem sixty_four (h s N : Nat) (hn : 8*h^3=s^2+N)
    (hh : h%2=0) (hs : s%4=0) : N%64=0 ∨ N%64=48 := by
  obtain ⟨a,ha⟩ : ∃ a, h=2*a := ⟨h/2,by omega⟩
  obtain ⟨b,hb⟩ : ∃ b, s=4*b := ⟨s/4,by omega⟩
  rw [ha,hb] at hn
  have e : 64*a^3=16*b^2+N := by grind only
  have := square_four b
  omega

theorem pell_residues (v s Y N X m : Nat) (hv : v^3=s^2+N)
    (hs : 2*s*X^2+v^3+2*N=3*v^2*Y ∨ v^3+2*N=3*v^2*Y+2*s*X^2)
    (hm : m^2+9*v^4=4*s^2*(Y+2*v)) :
    (N%16=4 ∨ N%16=15 ∨ N%64=0 ∨ N%64=48) ∧ N%7≠1 := by
  have he : 2*s*X^2+3*v^3=3*v^2*Y+2*s^2 ∨ 3*v^3=3*v^2*Y+2*s^2+2*s*X^2 := by
    rcases hs with hs|hs
    · left; grind only
    · right; grind only
  constructor
  · have ho := both_even m v (s^2*(Y+2*v)) (by rw [hm,Nat.mul_assoc 4])
    obtain ⟨h,hv'⟩ : ∃ h, v=2*h := ⟨v/2,by omega⟩
    obtain ⟨w,hm'⟩ : ∃ w, m=2*w := ⟨m/2,by omega⟩
    rw [hv'] at hv he
    rw [hv',hm'] at hm
    have hn : 8*h^3=s^2+N := by grind only
    have he' : s*X^2+12*h^3=6*h^2*Y+s^2 ∨ 12*h^3=6*h^2*Y+s^2+s*X^2 := by
      rcases he with he|he
      · left; grind only
      · right; grind only
    have hw : w^2+36*h^4=s^2*(Y+4*h) := by grind only
    have hsq := square_sixteen s
    have hcube : h^3%2=h%2 := by
      rw [Nat.pow_mod]
      rcases (show h%2=0 ∨ h%2=1 by omega) with h₀|h₀ <;> rw [h₀] <;> decide
    rcases eight h s Y X w he' hw with h₁|h₂|h₃
    · omega
    · omega
    · exact Or.inr (Or.inr (sixty_four h s N hn (four_dvd h s w Y hw h₃) h₃))
  · intro h
    apply seven v s Y X m he hm
    rw [hv,Nat.add_mod,Nat.add_mod (s^2) 1,h]

end A266004Descent

#print axioms A266004Descent.pell_residues

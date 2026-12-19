import A266004Avoid

namespace A266004Avoid

/-- Any finite set of primes may be avoided even when requiring a
multiplier larger than an arbitrary prescribed bound. -/
theorem avoid_large (n M B : Nat) (hn : 0<n) (hM : 0<M) :
    ∃ d x y z : Nat, B<d ∧ Nat.gcd M d=1 ∧ 0<x ∧ 0<y ∧ 0<z ∧
      y^3=x^4+z^2+n*d^6 := by
  obtain ⟨d,x,y,z,hd,hg,hx,hy,hz,he⟩ := avoid n M hn hM
  let r := M*B+1
  have hr : B<r := by
    have := Nat.mul_le_mul_right B (show 1≤M by omega)
    dsimp [r]; omega
  have hc : M.Coprime r := by
    change Nat.gcd M (M*B+1) = 1
    rw [Nat.gcd_mul_left_add_right,Nat.gcd_one_right]
  have hp : 0<r := by omega
  refine ⟨d*r^2,x*r^3,y*r^4,z*r^6,?_,?_,Nat.mul_pos hx (Nat.pow_pos hp),
    Nat.mul_pos hy (Nat.pow_pos hp), Nat.mul_pos hz (Nat.pow_pos hp),?_⟩
  · have h₁ := Nat.mul_le_mul_right r (show 1≤r by omega)
    have h₂ := Nat.mul_le_mul_right (r^2) (show 1≤d by omega)
    rw [← Nat.pow_two] at h₁
    omega
  · exact Nat.Coprime.mul_right hg (hc.pow_right 2)
  · rw [Nat.mul_pow,he]
    grind only

/-- Each positive n is exactly the gcd of two distinct represented
multiples of n. Both multiples may be taken arbitrarily large. -/
theorem gcd_of_two (n B : Nat) (hn : 0<n) :
    ∃ d e : Nat, B<d ∧ d<e ∧ Nat.gcd (n*d^6) (n*e^6)=n ∧
      ∀ m, m=d ∨ m=e → ∃ x y z : Nat, 0<x ∧ 0<y ∧ 0<z ∧
        y^3=x^4+z^2+n*m^6 := by
  obtain ⟨d,x,y,z,hd,_,hx,hy,hz,he⟩ := avoid_large n n B hn hn
  obtain ⟨e,u,v,w,hf,hg,hu,hv,hw,he'⟩ := avoid_large n d d hn (by omega)
  refine ⟨d,e,hd,hf,?_,?_⟩
  · have hc : Nat.Coprime (d^6) (e^6) :=
      Nat.Coprime.pow_left 6 (Nat.Coprime.pow_right 6 hg)
    change Nat.gcd (d^6) (e^6)=1 at hc
    rw [Nat.gcd_mul_left,hc,Nat.mul_one]
  · intro m hm
    rcases hm with rfl|rfl
    · exact ⟨x,y,z,hx,hy,hz,he⟩
    · exact ⟨u,v,w,hu,hv,hw,he'⟩

end A266004Avoid
#print axioms A266004Avoid.avoid_large
#print axioms A266004Avoid.gcd_of_two

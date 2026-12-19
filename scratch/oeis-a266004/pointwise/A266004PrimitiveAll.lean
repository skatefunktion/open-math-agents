import Std.Tactic

/-!
# Primitive representations in every prescribed positive square class

Write D = 4n+1. For n,t > 0 the formulas are

    x = 8nt
    y = D²t²+n
    z = D³t³+n(1−12n)t
    m = (48n²−24n−1)t²−n.

For coprime n,t of opposite parity they give a primitive representation
of n m² with m coprime to x. In particular m may be chosen arbitrarily
large for each n. This does not establish a representation of n itself.
-/
namespace A266004PrimitiveAll

def X (n t : Nat) := 8*n*t
def Y (n t : Nat) := (4*n+1)^2*t^2+n
def Z (n t : Nat) := (4*n+1)^3*t^3+n*t-12*n^2*t
def M (n t : Nat) := 48*n^2*t^2-(24*n*t^2+t^2+n)

private theorem z_expansion (a b : Nat) :
    Z (a+1) (b+1) = (4*(a+1)+1)^3*(b^3+3*b^2+2*b)+
      (64*(a+1)^3+36*(a+1)^2+13*(a+1)+1)*(b+1) := by
  unfold Z
  apply Nat.sub_eq_of_eq_add
  grind only

private theorem m_expansion (a b : Nat) :
    M (a+1) (b+1) = (48*a^2+72*a+23)*(b^2+2*b)+48*a^2+71*a+22 := by
  unfold M
  apply Nat.sub_eq_of_eq_add
  grind only

theorem identity (n t : Nat) (hn : 0 < n) (ht : 0 < t) :
    Y n t ^ 3 = X n t ^ 4 + Z n t ^ 2 + n * M n t ^ 2 := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [z_expansion, m_expansion]
  unfold X Y
  grind only

theorem large (n t : Nat) (hn : 0 < n) (ht : 0 < t) :
    t ≤ X n t ∧ t ≤ Y n t ∧ t ≤ Z n t ∧ t ≤ M n t := by
  have hx := Nat.mul_le_mul_right t (show 1 ≤ 8*n by omega)
  have hy := Nat.mul_le_mul_right (t^2)
    (show 1 ≤ (4*n+1)^2 from Nat.pow_pos (by omega))
  have ht₂ : t ≤ t^2 := Nat.le_self_pow (by decide) t
  refine ⟨by unfold X; omega, by unfold Y; omega, ?_⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
  rw [z_expansion,m_expansion]
  have hz := Nat.mul_le_mul_right (b+1)
    (show 1 ≤ 64*(a+1)^3+36*(a+1)^2+13*(a+1)+1 by omega)
  have hm := Nat.mul_le_mul_right (b^2+2*b) (show 1 ≤ 48*a^2+72*a+23 by omega)
  omega

private theorem reverse_mod {a b c : Nat} (h : a.gcd c = 1) (hd : a ∣ b+c) :
    a.gcd b = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro g ha hb
  exact Nat.gcd_eq_one_iff.mp h g ha ((Nat.dvd_add_right hb).mp (Nat.dvd_trans ha hd))

private theorem combine {a b c : Nat} (hb : a.gcd b = 1) (hc : a.gcd c = 1) :
    a.gcd (b*c) = 1 := by
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one hb,hc]

private theorem odd_coprime (a : Nat) (ha : a%2=1) : a.gcd 2 = 1 := by
  rw [Nat.gcd_comm, Nat.gcd_rec, ha]
  decide

private theorem product (a n t : Nat) (hn : n.gcd a = 1) (ht : t.gcd a = 1)
    (ho : a%2=1) : (X n t).gcd a = 1 := by
  rw [Nat.gcd_comm] at hn ht ⊢
  have h₂ := odd_coprime a ho
  exact combine (combine (show a.gcd 8 = 1 from combine (combine h₂ h₂) h₂) hn) ht

theorem primitive (n t : Nat) (hn : 0 < n) (ht : 0 < t)
    (h : n.gcd t = 1) (ho : (n+t)%2 = 1) :
    (X n t).gcd (Y n t) = 1 ∧ (Y n t).gcd (Z n t) = 1 ∧
    (X n t).gcd (M n t) = 1 ∧ n.gcd (M n t) = 1 := by
  have hm : M n t + n + t^2 + 24*(n*t^2) = 48*(n^2*t^2) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    rw [m_expansion]; grind only
  have hz : Z n t + 16*n^2*t = Y n t * ((4*n+1)*t) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    rw [z_expansion]; unfold Y; grind only
  have ey : Y n t = (16*(n^2*t^2)+8*(n*t^2))+t^2+n := by unfold Y; grind only
  have ho₂ : t^2%2=t%2 := by
    rw [Nat.pow_mod]
    rcases (show t%2=0 ∨ t%2=1 by omega) with h₀ | h₀ <;> rw [h₀] <;> decide
  have hyo : Y n t % 2 = 1 := by omega
  have hmo : M n t % 2 = 1 := by omega
  have hy₁ : n.gcd (Y n t) = 1 := by
    rw [show Y n t=t^2+n*(16*n*t^2+8*t^2+1) by unfold Y; grind only,
      Nat.gcd_add_mul_left_right]
    simpa only [Nat.pow_two] using combine h h
  have hy₂ : t.gcd (Y n t) = 1 := by
    rw [show Y n t=n+t*((4*n+1)^2*t) by unfold Y; grind only,
      Nat.gcd_add_mul_left_right,Nat.gcd_comm,h]
  have hm₁ : n.gcd (M n t) = 1 := by
    apply reverse_mod (show n.gcd (t*t) = 1 from combine h h)
    have e : M n t + t*t + n*(1+24*t^2) = n*(48*n*t^2) := by grind only
    exact (Nat.dvd_add_left (Nat.dvd_mul_right n (1+24*t^2))).mp
      ⟨48*n*t^2,e⟩
  have hm₂ : t.gcd (M n t) = 1 := by
    apply reverse_mod (show t.gcd n = 1 by rw [Nat.gcd_comm,h])
    have e : M n t+n+t*(t+24*n*t) = t*(48*n^2*t) := by grind only
    exact (Nat.dvd_add_left (Nat.dvd_mul_right t (t+24*n*t))).mp
      ⟨48*n^2*t,e⟩
  refine ⟨product _ _ _ hy₁ hy₂ hyo, ?_, product _ _ _ hm₁ hm₂ hmo, hm₁⟩
  have h₂ := odd_coprime (Y n t) hyo
  rw [Nat.gcd_comm] at hy₁ hy₂
  have h₄ := combine h₂ h₂
  have h₁₆ : (Y n t).gcd 16 = 1 := combine h₄ h₄
  have hsq : (Y n t).gcd (n^2) = 1 := by rw [Nat.pow_two]; exact combine hy₁ hy₁
  exact reverse_mod (combine (combine h₁₆ hsq) hy₂) ⟨(4*n+1)*t,hz⟩

/-- Each fixed positive n has arbitrarily large positive primitive witnesses for
    targets n*m², with m itself arbitrarily large and coprime to n and x. -/
theorem every_square_class (n bound : Nat) (hn : 0 < n) :
    ∃ t : Nat, bound < t ∧
      (let x := X n t
       let y := Y n t
       let z := Z n t
       let m := M n t
       bound < x ∧ bound < y ∧ bound < z ∧ bound < m ∧
         y^3=x^4+z^2+n*m^2 ∧ x.gcd y=1 ∧ y.gcd z=1 ∧ x.gcd m=1 ∧ n.gcd m=1) := by
  let t := 1+n*(2*bound+1)
  have ht : bound < t := by
    have := Nat.mul_le_mul_right (2*bound+1) hn
    dsimp [t]; omega
  have he : t+n=1+2*(n*bound+n) := by dsimp [t]; grind only
  have hp : (n+t)%2=1 := by omega
  have hg : n.gcd t = 1 := by dsimp [t]; rw [Nat.gcd_add_mul_left_right,Nat.gcd_one_right]
  obtain ⟨hx,hy,hz,hm⟩ := large n t hn (by omega)
  exact ⟨t,ht,by omega,by omega,by omega,by omega,
    identity n t hn (by omega),primitive n t hn (by omega) hg hp⟩

end A266004PrimitiveAll

#print axioms A266004PrimitiveAll.primitive
#print axioms A266004PrimitiveAll.every_square_class

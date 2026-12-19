import Std.Tactic

/-!
# Every positive square class has unbounded pairwise coprime representations

For an even base N>0 and b>0 coprime to N+1, write a=N b⁴, D=4a+1.
Set x=8N b³, y=D²+N, z=D³+N−12Na, m=48a²−24a−1−N.
Then y³−x⁴−z²=N m². The proof uses natural numbers throughout,
including bounds that justify every subtraction. The three coordinates
are pairwise coprime, and m is coprime both to x and to N.

For the prescribed n we use N=n when n is even and N=4n when n is odd.
The resulting multiplier of n is m² or (2m)², respectively. Taking
b=1+(N+1)k gives all four numbers at least b>k. This theorem concerns
multiples of n and does not prove solubility at n itself.
-/
namespace A266004PairwiseAll

def A (N b : Nat) := N*b^4
def D (N b : Nat) := 4*A N b + 1
def X (N b : Nat) := 8*N*b^3
def Y (N b : Nat) := D N b ^ 2 + N
def Z (N b : Nat) := D N b ^ 3 + N - 12*(N*A N b)
def M (N b : Nat) := 48*A N b ^ 2 - (24*A N b + 1 + N)

private theorem auxiliary (N b : Nat) (hN : 0 < N) (hb : 0 < b) :
    b ≤ X N b ∧ b ≤ Y N b ∧ b ≤ Z N b ∧ b ≤ M N b ∧
    Z N b + 12*(N*A N b) = D N b ^ 3 + N ∧
    M N b + (24*A N b + 1 + N) = 48*A N b ^ 2 := by
  have hb₃ : b ≤ b^3 := Nat.le_self_pow (by decide) b
  have hb₄ : b ≤ b^4 := Nat.le_self_pow (by decide) b
  have hx := Nat.mul_le_mul_right (b^3) (show 1 ≤ 8*N by omega)
  have hA₀ := Nat.mul_le_mul_right (b^4) hN
  have hA₁ := Nat.mul_le_mul_left N (show 1 ≤ b^4 by omega)
  have hbA : b ≤ A N b := by unfold A; omega
  have hNA : N ≤ A N b := by unfold A; omega
  have hA₂ : A N b ≤ (A N b)^2 := Nat.le_self_pow (by decide) _
  have hAN : N*A N b ≤ (A N b)^2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hNA
  have hD₂ : (D N b)^2 = 16*(A N b)^2 + 8*A N b + 1 := by unfold D; grind only
  have hD₃ : (D N b)^3 = 64*(A N b)^3 + 48*(A N b)^2 + 12*A N b + 1 := by
    unfold D; grind only
  unfold X Y Z M
  omega

private theorem polynomial (a N z m : Nat)
    (hz : z + 12*(N*a) = (4*a+1)^3 + N)
    (hm : m + (24*a+1+N) = 48*a^2) :
    ((4*a+1)^2+N)^3 = 4096*N*a^3 + z^2 + N*m^2 := by
  grind only

private theorem coprime_congr {a c r : Nat} (h : a.gcd c = 1) (s t : Nat)
    (h₁ : r + a*s = c + a*t) : a.gcd r = 1 := by
  rw [← Nat.gcd_add_mul_left_right a r s, h₁, Nat.gcd_add_mul_left_right, h]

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

private theorem coprime_X (c N b : Nat) (hN : N.gcd c = 1) (hb : b.gcd c = 1)
    (ho : c%2=1) : (X N b).gcd c = 1 := by
  have hb₃ : (b^3).gcd c = 1 := Nat.gcd_pow_left_of_gcd_eq_one hb
  rw [Nat.gcd_comm] at hN hb₃ ⊢
  have h₂ := odd_coprime c ho
  exact combine (combine (show c.gcd 8 = 1 from combine (combine h₂ h₂) h₂) hN) hb₃

/-- Bounds, polynomial identity and coprimality conclusions for each admissible input. -/
theorem even_parameter (N b : Nat) (hN : 0 < N) (he : N%2=0) (hb : 0 < b)
    (hc : b.gcd (N+1) = 1) :
    let x := X N b
    let y := Y N b
    let z := Z N b
    let m := M N b
    b ≤ x ∧ b ≤ y ∧ b ≤ z ∧ b ≤ m ∧
    y^3=x^4+z^2+N*m^2 ∧ x.gcd y=1 ∧ y.gcd z=1 ∧ x.gcd z=1 ∧ x.gcd m=1 ∧ N.gcd m=1 := by
  obtain ⟨hx,hy,hz,hm,hz',hm'⟩ := auxiliary N b hN hb
  have main : Y N b ^ 3 = X N b ^ 4 + Z N b ^ 2 + N * M N b ^ 2 := by
    have e := polynomial (A N b) N (Z N b) (M N b) hz' hm'
    rw [show X N b ^ 4=4096*N*(A N b)^3 by unfold X A; grind only]
    exact e
  have hy' : Y N b = 16*(A N b)^2+8*A N b+1+N := by unfold Y D; grind only
  have hz'' : Z N b + 12*(N*A N b) = 64*(A N b)^3+48*(A N b)^2+12*A N b+1+N := by
    rw [hz']; unfold D; grind only
  have hyo : Y N b % 2 = 1 := by omega
  have hzo : Z N b % 2 = 1 := by omega
  have hmo : M N b % 2 = 1 := by omega
  have hyN : N.gcd (Y N b) = 1 := by
    apply coprime_congr (Nat.gcd_one_right N) 0 (16*N*b^8 + 8*b^4 + 1)
    rw [hy']; unfold A; grind only
  have hyb : b.gcd (Y N b) = 1 := by
    apply coprime_congr hc 0 (16*N^2*b^7 + 8*N*b^3)
    rw [hy']; unfold A; grind only
  have hzN : N.gcd (Z N b) = 1 := by
    apply coprime_congr (Nat.gcd_one_right N) (12*A N b)
      (64*N^2*b^12+48*N*b^8+12*b^4+1)
    unfold A at hz'' ⊢
    grind only
  have hzb : b.gcd (Z N b) = 1 := by
    apply coprime_congr hc (12*N^2*b^3) (64*N^3*b^11+48*N^2*b^7+12*N*b^3)
    unfold A at hz''
    grind only
  have hmN : N.gcd (M N b) = 1 := by
    apply reverse_mod (Nat.gcd_one_right N)
    apply (Nat.dvd_add_left (Nat.dvd_mul_right N (24*b^4+1))).mp
    refine ⟨48*N*b^8,?_⟩
    unfold A at hm'
    grind only
  have hmb : b.gcd (M N b) = 1 := by
    apply reverse_mod hc
    apply (Nat.dvd_add_left (Nat.dvd_mul_right b (24*N*b^3))).mp
    refine ⟨48*N^2*b^7,?_⟩
    unfold A at hm'
    grind only
  refine ⟨hx,hy,hz,hm,main,coprime_X _ _ _ hyN hyb hyo,?_,
    coprime_X _ _ _ hzN hzb hzo,coprime_X _ _ _ hmN hmb hmo,hmN⟩
  have h₂ := odd_coprime (Y N b) hyo
  have h₄ := combine h₂ h₂
  have h₁₆ : (Y N b).gcd 16 = 1 := combine h₄ h₄
  have hn₂ : (N^2).gcd (Y N b) = 1 := Nat.gcd_pow_left_of_gcd_eq_one hyN
  have hb₄ : (b^4).gcd (Y N b) = 1 := Nat.gcd_pow_left_of_gcd_eq_one hyb
  rw [Nat.gcd_comm] at hn₂ hb₄
  apply reverse_mod (combine (combine h₁₆ hn₂) hb₄)
  refine ⟨D N b,?_⟩
  unfold A at hz''
  unfold Y D A
  grind only

/-- Each even n has the given formula with all four values above a chosen bound. -/
theorem even_unbounded (n k : Nat) (hn : 0 < n) (he : n%2=0) :
    let b := 1+(n+1)*k
    let x := X n b
    let y := Y n b
    let z := Z n b
    let m := M n b
    k < x ∧ k < y ∧ k < z ∧ k < m ∧
    y^3=x^4+z^2+n*m^2 ∧ x.gcd y=1 ∧ y.gcd z=1 ∧ x.gcd z=1 ∧ x.gcd m=1 ∧ n.gcd m=1 := by
  let b := 1+(n+1)*k
  have hb : k < b := by
    have := Nat.mul_le_mul_right k (show 1 ≤ n+1 by omega)
    dsimp [b]; omega
  have hc : b.gcd (n+1)=1 := by
    dsimp [b]; rw [Nat.gcd_add_mul_left_left, Nat.gcd_one_left]
  obtain ⟨hx,hy,hz,hm,hrest⟩ := even_parameter n b hn he (by omega) hc
  exact ⟨Nat.lt_of_lt_of_le hb hx,Nat.lt_of_lt_of_le hb hy,
    Nat.lt_of_lt_of_le hb hz,Nat.lt_of_lt_of_le hb hm,hrest⟩

/-- Every prescribed positive square class has arbitrarily large pairwise coprime
    witnesses. The multiplier m is coprime to n, and its gcd with x is exact. -/
theorem pairwise_every_class (n k : Nat) (hn : 0 < n) :
    ∃ x y z m : Nat, k < x ∧ k < y ∧ k < z ∧ k < m ∧
      y^3=x^4+z^2+n*m^2 ∧ x.gcd y=1 ∧ y.gcd z=1 ∧ x.gcd z=1 ∧
      x.gcd m=(if n%2=0 then 1 else 2) ∧ n.gcd m=1 := by
  by_cases he : n%2=0
  · rw [if_pos he]
    exact ⟨_,_,_,_,even_unbounded n k hn he⟩
  · rw [if_neg he]
    let b := 1+(4*n+1)*k
    let x := X (4*n) b
    let y := Y (4*n) b
    let z := Z (4*n) b
    let m := M (4*n) b
    obtain ⟨hx,hy,hz,hm,hmain,hxy,hyz,hxz,hxm,hnm⟩ :=
      even_unbounded (4*n) k (by omega) (by omega)
    change k < m at hm
    have hn₁ : n.gcd m=1 := by
      apply Nat.gcd_eq_one_iff.mpr
      intro g hgn hgm
      apply Nat.gcd_eq_one_iff.mp hnm g _ hgm
      exact Nat.dvd_mul_left_of_dvd hgn 4
    have hx₂ : x.gcd 2 = 2 := by
      apply Nat.gcd_eq_right_iff_dvd.mpr
      exact ⟨4*(4*n)*b^3,by dsimp [x,X]; grind only⟩
    refine ⟨x,y,z,2*m,hx,hy,hz,by omega,?_,hxy,hyz,hxz,?_,?_⟩
    · change y^3=x^4+z^2+4*n*m^2 at hmain
      rw [hmain]; grind only
    · exact (Nat.gcd_mul_left_right_of_gcd_eq_one hxm).trans hx₂
    · exact combine (odd_coprime n (by omega)) hn₁

end A266004PairwiseAll

#print axioms A266004PairwiseAll.pairwise_every_class

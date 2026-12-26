import A266004Lift

/-!
For all integer choices of T in the positive lifted family (including
T outside the final progression), the multiplier cannot have absolute
value one. The last theorem treats an independent, exact infinite family.
-/
namespace A266004Separation
open A266004Lift

private theorem lower {N a T : ℤ} (hN : 0<N) (ha : N≤a) (ht : 1≤T) :
    52*a^3*T^2 ≤ Z a N T := by
  have h1 : 1≤a := by omega
  have h2 : 1≤a^2 := one_le_pow₀ h1
  have h3 : N*a ≤ a^3 := by
    calc
      _ ≤ a*a := mul_le_mul_of_nonneg_right ha (by omega)
      _ ≤ a^3 := by nlinarith only [le_mul_of_one_le_right (sq_nonneg a) h1]
  have hd : 64*a^3 ≤ D a^3 := by
    unfold D
    linarith only [h1,h2]
  have ht2 : T ≤ T^2 := by nlinarith only [ht]
  have ht3 : T^2 ≤ T^3 := by nlinarith only [le_mul_of_one_le_right (sq_nonneg T) ht]
  have e1 := mul_le_mul_of_nonneg_right hd (show 0 ≤ T^3 by positivity)
  have e2 := mul_le_mul_of_nonneg_left ht3 (show 0 ≤ a^3 by positivity)
  have e3 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ T by omega)
  have e4 := mul_le_mul_of_nonneg_left ht2 (show 0 ≤ a^3 by positivity)
  unfold Z
  linarith only [e1,e2,e3,e4,show 0≤N*T by positivity]

private theorem upper {N a w C T : ℤ} (hN : 0<N) (ha : N≤a) (ht : 1≤T)
    (hc : 0<C) (hw : 0<w) (hcw : C*w≤a) :
    0 ≤ C*W a N w T ∧ C*W a N w T ≤ 48*a^3*T^2 := by
  have hl : N ≤ L a := by unfold L; nlinarith only [hN,ha]
  have ht2 : 1≤T^2 := one_le_pow₀ ht
  constructor
  · exact mul_nonneg hc.le (mul_nonneg hw.le (sub_nonneg.mpr
      (hl.trans (le_mul_of_one_le_right (by omega : 0≤L a) ht2))))
  · have hu : L a*T^2-N ≤ 48*a^2*T^2 := by
      unfold L
      linarith only [hN,ha,ht2,show 0 ≤ a*T^2 by exact mul_nonneg (by omega) (sq_nonneg T)]
    have h1 := mul_le_mul_of_nonneg_left hu (show 0≤C*w by positivity)
    have h2 := mul_le_mul_of_nonneg_right hcw (show 0≤48*a^2*T^2 by positivity)
    unfold W
    linarith only [h1,h2]

theorem no_unit {n h w b T m : ℤ} (hn : 0<n) (hh : 2≤h) (hw : 2≤w)
    (hb : 1+n*h^2 ≤ b)
    (hm : (1+n*h^2)*m =
      2*h*Z (n*w^2*b^4) (n*w^2) T+(n*h^2-1)*W (n*w^2*b^4) (n*w^2) w T) :
    m ≠ 1 ∧ m ≠ -1 := by
  let H := 1+n*h^2
  let C := n*h^2-1
  let N := n*w^2
  let a := N*b^4
  have hC : 3≤C := by
    have : h^2 ≤ n*h^2 := le_mul_of_one_le_left (sq_nonneg h) (by omega)
    unfold C
    nlinarith only [hh,this]
  have hH : H=C+2 := by unfold H C; ring
  have hN : w ≤ N := by
    have : w^2 ≤ n*w^2 := le_mul_of_one_le_left (sq_nonneg w) (by omega)
    unfold N
    nlinarith only [hw,this]
  change H ≤ b at hb
  have hb4 : C ≤ b^4 := by
    have h2 : b≤b^2 := by nlinarith only [hb,hC,hH]
    have : b^2≤b^4 := by nlinarith only [h2,hb,hC,hH]
    omega
  have ha : N ≤ a := le_mul_of_one_le_right (by omega) (by omega : 1 ≤ b^4)
  have hcw : C*w ≤ a := by
    unfold a
    rw [mul_comm N]
    exact mul_le_mul hb4 hN (by omega) (by omega)
  have hHa : H ≤ a := by
    have : 2*C ≤ C*w := by nlinarith only [hC,hw]
    omega
  change H*m = 2*h*Z a N T+C*W a N w T at hm
  suffices H*m < -H ∨ H < H*m by
    constructor <;> intro e <;> rw [e] at this <;> simp only [mul_neg,mul_one] at this <;> omega
  have sep (t : ℤ) (ht : 1 ≤ t) : H+C*W a N w t < 2*h*Z a N t ∧ 0≤C*W a N w t := by
    obtain ⟨hpos,hup⟩ := upper (by omega : 0<N) ha ht (by omega : 0<C) (by omega) hcw
    have hlow := lower (by omega : 0<N) ha ht
    have h1 : a ≤ a^3 := by
      nlinarith only [le_mul_of_one_le_right (by omega : 0≤a)
        (one_le_pow₀ (by omega : 1≤a) : 1≤a^2)]
    have hh1 := le_mul_of_one_le_right (show 0≤a^3 by positivity)
      (one_le_pow₀ ht : 1≤t^2)
    have h2 := le_mul_of_one_le_left (show 0≤Z a N t by linarith only [hlow,hH,hC,hHa,h1,hh1]) (by omega : 1≤2*h)
    exact ⟨by linarith only [h2,hup,hlow,hH,hC,hHa,h1,hh1],hpos⟩
  rcases lt_trichotomy T 0 with ht|ht|ht
  · obtain ⟨hl,_⟩ := sep (-T) (by omega)
    rw [show Z a N (-T) = -Z a N T by unfold Z; ring,
        show W a N w (-T) = W a N w T by unfold W; ring,mul_neg] at hl
    exact Or.inl (by omega)
  · subst T
    simp only [Z,W,zero_pow (by decide : 3≠0),zero_pow (by decide : 2≠0),
      mul_zero,zero_add,zero_sub,mul_neg] at hm
    have h2 : 2*C ≤ C*(w*N) := by
      have : 2 ≤ w*N := by nlinarith only [hw,hN]
      nlinarith only [this,hC]
    exact Or.inl (by omega)
  · obtain ⟨hl,hpos⟩ := sep T (by omega)
    exact Or.inr (by omega)

/-- Exact solutions at the unscaled input 3u². -/
theorem exact_three (u : ℕ) :
    (4*u^2+1)^3 = 1^4+(8*u^3+3*u)^2+3*u^2 := by ring

end A266004Separation
#print axioms A266004Separation.no_unit
#print axioms A266004Separation.exact_three

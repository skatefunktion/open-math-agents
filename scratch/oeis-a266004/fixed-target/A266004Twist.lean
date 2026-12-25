import A266004Prescribed

/-! For a prescribed x supported on 5, 7 and 11, the auxiliary
coefficient d can have any signed residue modulo 385^k. Its absolute
value and the cube base can be required to exceed any bound. -/
namespace A266004Fixed

private theorem far (B : ℕ) (u w : ℤ) (k : ℕ) :
    let A : ℕ := B+u.natAbs+2
    let z : ℤ := A + 385^(A+1)*w
    (B : ℤ) < u+385^k*z ∨ u+385^k*z < -(B : ℤ) := by
  have exp (m : ℕ) : 2*(m:ℤ) ≤ (385:ℤ)^(m+1) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      rw [pow_succ]
      have H : (0:ℤ) < 385^(m+1) := by positivity
      push_cast
      omega
  intro A z
  have he := exp A
  have hm : (0:ℤ) < 385^k := by positivity
  have ha : (B:ℤ) + u.natAbs + 2 = (A:ℤ) := by simp [A]
  have hpos : (0:ℤ) < A := by omega
  by_cases hw : 0 ≤ w
  · have H : (A:ℤ) ≤ z := le_add_of_nonneg_right (mul_nonneg (by omega) hw)
    have h : z ≤ 385^k*z := by nlinarith [mul_nonneg (show (0:ℤ) ≤ 385^k-1 by omega) (show 0 ≤ z by omega)]
    left
    omega
  · have H : z ≤ -(A:ℤ) := by
      dsimp [z]
      have h := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 385^(A+1) by omega) (show w+1 ≤ 0 by omega)
      linarith
    have h : 385^k*z ≤ z := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ 385^k-1 by omega) (show z ≤ 0 by omega)]
    right
    omega

theorem twisted (n x b : ℕ) (hn : 0 < n) (hx : 0 < x) (h : x ∣ 385^b)
    (u : ℤ) (k B : ℕ) :
    ∃ y z : ℕ, ∃ d : ℤ, B < y ∧ B < d.natAbs ∧ d ≡ u [ZMOD (385:ℤ)^k] ∧
      (y:ℤ)^3=(x:ℤ)^4*d^2+(z:ℤ)^2+n := by
  let C := B^2+B
  let A : ℕ := C+u.natAbs+2
  let r : ℤ := u+385^k*A
  have hp : (x:ℤ) ∣ (385:ℤ)^b := by exact_mod_cast h
  obtain ⟨s,hs⟩ := hp
  obtain ⟨Y,f,g,e,ef⟩ := prescribe n ((x:ℤ)^2*r) (b*2+k+(A+1))
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp ef.symm
  rw [pow_add,pow_add,pow_mul,hs] at hw
  let d : ℤ := u+385^k*((A:ℤ)+385^(A+1)*(s^2*w))
  have hf : f = (x:ℤ)^2*d := by
    dsimp [r] at hw
    dsimp [d]
    linear_combination hw
  rw [hf,mul_pow,← pow_mul] at e
  have ed : (C:ℤ) < d ∨ d < -(C:ℤ) := far C u (s^2*w) k
  have hpos : (0:ℤ) < Y := by
    by_contra! hy
    have hnon := mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg Y)
    have hnn : (0:ℤ) < n := by omega
    nlinarith [sq_nonneg g,mul_nonneg (show (0:ℤ) ≤ (x:ℤ)^(2*2) by positivity) (sq_nonneg d)]
  have hB : (B:ℤ) < Y := by
    have h₁ : (B:ℤ)^2+B < d.natAbs := by
      have hh : (C:ℤ) < d.natAbs := by omega
      simpa [C] using hh
    have h₂ : (B:ℤ)^2+B < d ∨ d < -((B:ℤ)^2+B) := by omega
    have h₃ : (B:ℤ)^4 < d^2 := by
      rcases h₂ with h₂ | h₂
      · nlinarith [sq_nonneg (B:ℤ),mul_self_lt_mul_self (sq_nonneg (B:ℤ)) (show (B:ℤ)^2 < d by linarith)]
      · nlinarith [sq_nonneg (B:ℤ),mul_self_lt_mul_self (sq_nonneg (B:ℤ)) (show (B:ℤ)^2 < -d by linarith)]
    have h₄ : (1:ℤ) ≤ (x:ℤ)^(2*2) := by
      have : (0:ℤ) < (x:ℤ)^(2*2) := by positivity
      omega
    have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg d)
    by_contra! hle
    have hy := pow_le_pow_left₀ (by omega : (0:ℤ) ≤ Y) hle 3
    have hb : (B:ℤ)^3 ≤ (B:ℤ)^4 := by
      by_cases hz : B=0
      · simp [hz]
      · exact pow_le_pow_right₀ (by omega) (by decide)
    linarith [sq_nonneg g,show (0:ℤ) ≤ n by omega]
  refine ⟨Y.natAbs,g.natAbs,d,by omega,?_,?_,?_⟩
  · have : B ≤ C := Nat.le_add_left _ _
    omega
  · exact Int.modEq_iff_dvd.mpr ⟨-((A:ℤ)+385^(A+1)*(s^2*w)),by dsimp [d];ring⟩
  · rw [Int.ofNat_natAbs_of_nonneg hpos.le,Int.natCast_natAbs,sq_abs]
    exact e
end A266004Fixed
#print axioms A266004Fixed.twisted

import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A sextic polynomial identity and unbounded integral solutions for
an explicit family of fixed targets. The leading coordinate grows by
multiplication by a unit in the real quadratic order. -/
namespace A266004Sextic

def Y (H s : ℕ) := 4*H^2*(9*s^6+12*s^4+10*s^2+2)
def Z (H s : ℕ) := 4*H^3*s*(54*s^8+108*s^6+126*s^4+70*s^2+21)

theorem identity (H s : ℕ) :
    (Y H s)^3 = (H^3*(24*s^2+13))^2 + (Z H s)^2 + 343*H^6 := by
  unfold Y Z
  ring

private theorem nonsquare {H : ℕ} (ho : Odd H) : ¬IsSquare (24*H) := by
  obtain ⟨t,rfl⟩ := ho
  rintro ⟨a,ha⟩
  have hn : (a*a)%16 = 8 := by omega
  have hk : ∀ i : Fin 16, (i.val*i.val)%16 ≠ 8 := by decide
  exact hk ⟨a%16,Nat.mod_lt _ (by decide)⟩ (by rw [Nat.mul_mod] at hn; exact hn)

private theorem unit {D : ℕ} (hD : 0<D) (hn : ¬IsSquare D) :
    ∃ A B : ℕ, 1<A ∧ 0<B ∧ A^2=1+D*B^2 := by
  obtain ⟨a,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare
    (show 0 < (D : ℤ) by positivity) (fun h => hn (Int.isSquare_natCast_iff.mp h))
  refine ⟨a.x.toNat,a.y.toNat,by omega,by omega,?_⟩
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Int.toNat_of_nonneg (show 0 ≤ a.x by omega),Int.toNat_of_nonneg hy.le]
  exact a.prop_x

private theorem next {D N W s A B : ℕ} (hw : W^2=D*s^2+N) (hu : A^2=1+D*B^2) :
    (A*W+D*B*s)^2 = D*(B*W+A*s)^2+N := by
  rw [add_sq, add_sq (B*W) (A*s), mul_pow A W, mul_pow (D*B) s,
    mul_pow B W, mul_pow A s, hw, hu]
  ring

private theorem grow (D N w r bound : ℕ) (hD : 0<D) (hn : ¬IsSquare D)
    (hw : 0<w) (he : w^2=D*r^2+N) :
    ∃ W s : ℕ, bound<W ∧ bound≤s ∧ W^2=D*s^2+N := by
  induction bound with
  | zero => exact ⟨w,r,hw,Nat.zero_le _,he⟩
  | succ b ih =>
    obtain ⟨A,B,hA,hB,hu⟩ := unit hD hn
    obtain ⟨W,s,hW,hs,h⟩ := ih
    refine ⟨A*W+D*B*s,B*W+A*s,?_,?_,next h hu⟩
    · have hh := Nat.mul_le_mul_right W (show 2≤A by omega)
      omega
    · have hh := Nat.le_mul_of_pos_left W hB
      omega

/-- If H times a square equals 24 r² + 13, then the fixed target
343 H⁶ has positive witnesses with all three coordinates arbitrarily large. -/
theorem unbounded_of_seed (H u r bound : ℕ) (h : H*u^2=24*r^2+13) :
    ∃ x y z : ℕ, bound<x ∧ bound<y ∧ bound<z ∧ y^3=x^4+z^2+343*H^6 := by
  have ho : Odd H := (Nat.odd_mul.mp (show Odd (H*u^2) by
    rw [h]; exact ⟨12*r^2+6, by ring⟩)).1
  have hH : 0<H := by
    by_contra hh
    rw [show H=0 by omega,Nat.zero_mul] at h
    omega
  have hu : 0<u := by
    by_contra hh
    rw [show u=0 by omega] at h
    simp at h
  have he : (H*u)^2=24*H*r^2+13*H := by
    calc
      _ = H*(H*u^2) := by ring
      _ = _ := by rw [h]; ring
  obtain ⟨W,s,hW,hs,hp⟩ := grow (24*H) (13*H) (H*u) r (bound+1) (by positivity)
    (nonsquare ho) (by positivity) he
  have hs' : 0<s := by omega
  refine ⟨H*W,Y H s,Z H s,?_,?_,?_,?_⟩
  · exact lt_of_lt_of_le (by omega : bound<W) (Nat.le_mul_of_pos_left W hH)
  · apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_left _ (by positivity : 0<4*H^2))
    have hss := Nat.le_self_pow (by decide : 2 ≠ 0) s
    omega
  · apply lt_of_lt_of_le _ (Nat.le_mul_of_pos_right _ (by positivity :
      0<54*s^8+108*s^6+126*s^4+70*s^2+21))
    exact lt_of_lt_of_le (by omega : bound<s)
      (Nat.le_mul_of_pos_left s (by positivity : 0<4*H^3))
  · have hx : (H*W)^2=H^3*(24*s^2+13) := by rw [mul_pow,hp]; ring
    rw [identity,← hx,← pow_mul]

theorem unbounded (r bound : ℕ) :
    ∃ x y z : ℕ, bound<x ∧ bound<y ∧ bound<z ∧
      y^3=x^4+z^2+343*(24*r^2+13)^6 :=
  unbounded_of_seed (24*r^2+13) 1 r bound (by simp)

end A266004Sextic
#print axioms A266004Sextic.unbounded_of_seed
#print axioms A266004Sextic.unbounded

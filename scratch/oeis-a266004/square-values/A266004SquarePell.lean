import Mathlib.NumberTheory.Pell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.ModEq

/-! Exact square multipliers for a fixed input to OEIS A266004.
The seed is a sufficient condition, not an assumption that every input has a seed. -/
namespace A266004SquarePell

set_option maxHeartbeats 1200000

private theorem nonsquare {c q : ℕ} (hc : ¬IsSquare c) (hq : 0 < q) :
    ¬IsSquare (c*q^2) := by
  rintro ⟨v,hv⟩
  rw [← sq] at hv
  have hd : q ∣ v := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (by rw [← hv]; exact dvd_mul_left _ _)
  obtain ⟨w,rfl⟩ := hd
  apply hc
  refine ⟨w,Nat.mul_right_cancel (show 0 < q^2 by positivity) ?_⟩
  rw [hv]
  ring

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

private theorem unitOne (c q M L : ℕ) (hc : 0<c) (hq : 0<q)
    (hn : ¬IsSquare c) (hd : M ∣ q) :
    ∃ A b : ℕ, L<A ∧ L<b ∧ A^2=1+c*q^2*b^2 ∧ A ≡ 1 [MOD M] := by
  let D := c*q^2
  have hD : 0<D := by unfold D; positivity
  obtain ⟨V,w,hV,hw,he⟩ := grow D 1 1 0 (L+1) hD (nonsquare hn hq)
    (by decide) (by simp)
  have he' : V^2 = 1+D*w^2 := by omega
  refine ⟨1+2*D*w^2,2*V*w,?_,?_,?_,?_⟩
  · have := Nat.le_self_pow (by decide : 2 ≠ 0) V
    rw [he'] at this
    have hh : 2*D*w^2=2*(D*w^2) := by ring
    omega
  · have := Nat.le_mul_of_pos_left w (show 0<2*V by omega)
    omega
  · change (1+2*D*w^2)^2=1+D*(2*V*w)^2
    rw [mul_pow, mul_pow 2 V, he']
    ring
  · have hm : M ∣ 2*D*w^2 := by
      obtain ⟨r,hr⟩ := hd
      refine ⟨2*c*M*r^2*w^2,?_⟩
      unfold D
      rw [hr]; ring
    simpa using (Nat.ModEq.refl 1 (n := M)).add (Nat.modEq_zero_iff_dvd.mpr hm)

private theorem transport (c h t u M A b : ℤ)
    (he : t^2+c^2+6*h^2=c*u^2+6*c*h)
    (hp : A^2=1+c*(M*u)^2*b^2) :
    (A*t+c*M*u^2*b)^2+c^2+6*h^2=c*(u*(A+M*b*t))^2+6*c*h := by
  linear_combination he + (t^2-c*u^2)*hp

private theorem identity (c h T U Y V n : ℤ)
    (he : T^2+c^2+6*h^2=c*U^2+6*c*h)
    (hy : Y+4*c*h=T^2+c^2) (hv : V+6*c*h=T^2+c^2)
    (hn : n=4*c^2*h^3*(2*c-9*h)) :
    Y^3=(c*U)^4+(T*V)^2+n := by
  have hx : (c*U)^2=c*(T^2+c^2-6*c*h+6*h^2) := by linear_combination -c*he
  rw [show (c*U)^4=((c*U)^2)^2 by ring, hx,
    show Y=T^2+c^2-4*c*h by linear_combination hy,
    show V=T^2+c^2-6*c*h by linear_combination hv, hn]
  ring

/-- Choose x = c*u before the modulus and the bound. Both s and d = s²
are 1 modulo M, and the unscaled input n is preserved. -/
theorem square_fixed (n c h t u : ℕ)
    (hn : n=4*c^2*h^3*(2*c-9*h)) (hpos : 0<n)
    (hc : 0<c) (hu : 0<u) (hns : ¬IsSquare c)
    (he : t^2+c^2+6*h^2=c*u^2+6*c*h)
    (M B : ℕ) (hM : 0<M) :
    ∃ s y z : ℕ, B<s ∧ B<y ∧ B<z ∧ s ≡ 1 [MOD M] ∧
      s^2 ≡ 1 [MOD M] ∧ y^3=(c*u)^4*(s^2)^2+z^2+n := by
  have hdiff : 9*h ≤ 2*c := by
    by_contra hh
    rw [Nat.sub_eq_zero_of_le (by omega),mul_zero] at hn
    omega
  obtain ⟨A,b,hA,hb,hp,ha⟩ := unitOne c (M*u) M (B+6*c*h+1)
    hc (by positivity) hns (dvd_mul_right M u)
  let s := A+M*b*t
  let T := A*t+c*M*u^2*b
  have ht : B+6*c*h+1<T := by
    have := Nat.le_mul_of_pos_left b (by positivity : 0<c*M*u^2)
    unfold T; omega
  have hs : B<s := by unfold s; omega
  have hm : s ≡ 1 [MOD M] := by
    have h0 : M*b*t ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr ⟨b*t,by ring⟩
    simpa [s] using ha.add h0
  have hr : T^2+c^2+6*h^2=c*(u*s)^2+6*c*h := by
    unfold s T
    exact_mod_cast transport c h t u M A b (by exact_mod_cast he) (by exact_mod_cast hp)
  let Y := T^2+c^2-4*c*h
  let V := T^2+c^2-6*c*h
  have hT := Nat.le_self_pow (by decide : 2 ≠ 0) T
  have h4 : 4*c*h=4*(c*h) := by ring
  have h6 : 6*c*h=6*(c*h) := by ring
  have hy : Y+4*c*h=T^2+c^2 := by unfold Y; omega
  have hv : V+6*c*h=T^2+c^2 := by unfold V; omega
  refine ⟨s,Y,T*V,hs,by omega,?_,hm,by simpa using hm.pow 2,?_⟩
  · have := Nat.le_mul_of_pos_left V (show 0<T by omega)
    omega
  · have hn' : (n:ℤ)=4*c^2*h^3*(2*c-9*h) := by
      rw [hn,Nat.cast_mul,Nat.cast_sub hdiff]; push_cast; rfl
    have hf : Y^3=(c*(u*s))^4+(T*V)^2+n := by
      exact_mod_cast identity c h T (↑(u*s)) Y V n (by exact_mod_cast hr)
        (by exact_mod_cast hy) (by exact_mod_cast hv) hn'
    rw [hf]
    ring

theorem unbounded (n c h t u : ℕ)
    (hn : n=4*c^2*h^3*(2*c-9*h)) (hpos : 0<n)
    (hc : 0<c) (hu : 0<u) (hns : ¬IsSquare c)
    (he : t^2+c^2+6*h^2=c*u^2+6*c*h) (B : ℕ) :
    ∃ x y z : ℕ, B<x ∧ B<y ∧ B<z ∧ y^3=x^4+z^2+n := by
  obtain ⟨s,y,z,hs,hy,hz,_,_,hf⟩ := square_fixed n c h t u hn hpos hc hu hns he 1 B (by decide)
  exact ⟨c*u*s,y,z,lt_of_lt_of_le hs (Nat.le_mul_of_pos_left _ (by positivity)),
    hy,hz,by rw [hf]; ring⟩

#print axioms square_fixed
#print axioms unbounded
end A266004SquarePell

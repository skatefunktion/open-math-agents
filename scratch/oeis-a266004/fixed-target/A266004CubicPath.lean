import Std.Tactic

/-!
Integral cubic paths through the auxiliary surface at a fixed target.

A seed satisfies a² + b² = r³ - n. The primitive perpendicular direction
to (a,b) parametrizes the solutions of 2(av + bw) = 3r². Along that line
Y is quadratic, while the two coordinates in the sum of squares have
degree at most three. This does not say that either coordinate is a square.
-/
namespace A266004CubicPath

private theorem bezoutNat (m n : Nat) :
    ∃ u v : Int, (m:Int)*u + (n:Int)*v = (m.gcd n:Int) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => exact ⟨0, 1, by simp⟩
  | H1 m n _ ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨v-(n/m:Nat)*u, u, ?_⟩
    have hn := congrArg (fun x : Nat => (x:Int)) (Nat.mod_add_div n m)
    change ((n%m + m*(n/m):Nat):Int) = (n:Int) at hn
    rw [Int.natCast_add, Int.natCast_mul] at hn
    rw [Nat.gcd_rec, ← h]
    grind only

theorem bezout (a b : Int) :
    ∃ u v : Int, a*u+b*v=(a.gcd b:Int) := by
  obtain ⟨u,v,h⟩ := bezoutNat a.natAbs b.natAbs
  refine ⟨a.sign*u,b.sign*v,?_⟩
  rw [← Int.mul_assoc, ← Int.mul_assoc b, Int.mul_sign_self, Int.mul_sign_self,
      Int.gcd_eq_natAbs_gcd_natAbs]
  exact h

def Y (r v w : Int) : Int := v^2+w^2-2*r

def P (r a v w : Int) : Int := a+(Y r v w-r)*v

def Z (r b v w : Int) : Int := b+(Y r v w-r)*w

/-- Exact remainder before imposing either the seed or the linear condition. -/
theorem remainder (n r a b v w : Int) :
    Y r v w ^ 3 - P r a v w ^ 2 - Z r b v w ^ 2 - n =
    (r^3-a^2-b^2-n) + (Y r v w-r)*(3*r^2-2*(a*v+b*w)) := by
  unfold P Z Y
  grind only

theorem identity {n r a b v w : Int} (seed : a^2+b^2=r^3-n)
    (line : 2*(a*v+b*w)=3*r^2) :
    Y r v w ^ 3 = P r a v w ^ 2 + Z r b v w ^ 2 + n := by
  have h := remainder n r a b v w
  rw [line, Int.sub_self, Int.mul_zero] at h
  omega

theorem exists_line {r a b : Int}
    (div : 2*(a.gcd b:Int) ∣ 3*r^2) :
    ∃ v w : Int, 2*(a*v+b*w)=3*r^2 := by
  obtain ⟨u,v,h⟩ := bezout a b
  obtain ⟨k,hk⟩ := div
  refine ⟨u*k,v*k,?_⟩
  rw [hk, ← h]
  grind only

def stepV (a b v t : Int) : Int := v-t*(b/(a.gcd b:Int))

def stepW (a b w t : Int) : Int := w+t*(a/(a.gcd b:Int))

theorem shift {r a b v w : Int}
    (pos : 0<a.gcd b) (line : 2*(a*v+b*w)=3*r^2) (t : Int) :
    2*(a*stepV a b v t+b*stepW a b w t)=3*r^2 := by
  have ha := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hn := Int.natCast_ne_zero.mpr (Nat.ne_of_gt pos)
  apply Int.eq_of_mul_eq_mul_left hn
  unfold stepV stepW
  rw [← line]
  grind only

theorem shifted_identity {n r a b v w : Int} (seed : a^2+b^2=r^3-n)
    (pos : 0<a.gcd b) (line : 2*(a*v+b*w)=3*r^2) (t : Int) :
    let V := stepV a b v t
    let W := stepW a b w t
    Y r V W ^ 3 = P r a V W ^ 2 + Z r b V W ^ 2 + n :=
  identity seed (shift pos line t)

theorem cubic_path {n r a b : Int} (seed : a^2+b^2=r^3-n)
    (pos : 0<a.gcd b) (div : 2*(a.gcd b:Int) ∣ 3*r^2) :
    ∃ v w : Int, 2*(a*v+b*w)=3*r^2 ∧ ∀ t : Int,
      let V := stepV a b v t
      let W := stepW a b w t
      Y r V W ^ 3 = P r a V W ^ 2 + Z r b V W ^ 2 + n := by
  obtain ⟨v,w,line⟩ := exists_line div
  exact ⟨v,w,line,shifted_identity seed pos line⟩

/-- The primitive shifts account for all integral solutions of the line equation. -/
theorem line_complete {r a b v w V W : Int} (pos : 0<a.gcd b)
    (start : 2*(a*v+b*w)=3*r^2) (target : 2*(a*V+b*W)=3*r^2) :
    ∃ t : Int, V=stepV a b v t ∧ W=stepW a b w t := by
  obtain ⟨u,z,bez⟩ := bezout a b
  have ha := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hn := Int.natCast_ne_zero.mpr (Nat.ne_of_gt pos)
  have perp : a*(V-v)+b*(W-w)=0 := by
    rw [Int.mul_sub,Int.mul_sub]
    omega
  refine ⟨u*(W-w)-z*(V-v),?_,?_⟩
  · apply Int.eq_of_mul_eq_mul_left hn
    unfold stepV
    grind only
  · apply Int.eq_of_mul_eq_mul_left hn
    unfold stepW
    grind only

/-- Distinct parameters never give the same pair of line coordinates. -/
theorem line_injective {a b v w t s : Int} (pos : 0<a.gcd b)
    (hv : stepV a b v t = stepV a b v s)
    (hw : stepW a b w t = stepW a b w s) : t=s := by
  obtain ⟨u,z,bez⟩ := bezout a b
  have ha := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hn := Int.natCast_ne_zero.mpr (Nat.ne_of_gt pos)
  unfold stepV at hv
  unfold stepW at hw
  have h1 : t*a=s*a := by grind only
  have h2 : t*b=s*b := by grind only
  apply Int.eq_of_mul_eq_mul_left hn
  rw [← bez]
  grind only

/-- A quadratic lower bound for the larger of opposite parameter values. -/
theorem opposite {a b : Int} (pos : 0<a.gcd b) (r v w t : Int) :
    t^2 - 2*r ≤ Y r (stepV a b v t) (stepW a b w t) ∨
    t^2 - 2*r ≤ Y r (stepV a b v (-t)) (stepW a b w (-t)) := by
  let A := a / (a.gcd b:Int)
  let B := b / (a.gcd b:Int)
  have h : 1 ≤ A^2+B^2 := by
    have aa := Int.sq_nonneg A
    have bb := Int.sq_nonneg B
    have hn : ¬(A=0 ∧ B=0) := by
      intro h0
      have ht : (0:Int) = 1 := line_injective (v:=0) (w:=0) pos
        (by change 0-0*B=0-1*B; rw [h0.2]; decide)
        (by change 0+0*A=0+1*A; rw [h0.1]; decide)
      omega
    have ha : A^2=0 → A=0 := by
      intro e
      by_cases h0 : A=0
      · exact h0
      · exact False.elim (Int.pow_ne_zero h0 e)
    have hb : B^2=0 → B=0 := by
      intro e
      by_cases h0 : B=0
      · exact h0
      · exact False.elim (Int.pow_ne_zero h0 e)
    omega
  have bound := Int.mul_le_mul_of_nonneg_left h (Int.sq_nonneg t)
  have sum :
      Y r (stepV a b v t) (stepW a b w t) +
      Y r (stepV a b v (-t)) (stepW a b w (-t)) =
      2*(v^2+w^2-2*r+t^2*(A^2+B^2)) := by
    unfold Y stepV stepW A B
    grind only
  have hv := Int.sq_nonneg v
  have hw := Int.sq_nonneg w
  rw [Int.mul_one] at bound
  omega

/-- The path contains auxiliary representations with arbitrarily large cube base. -/
theorem unbounded {n r a b : Int} (seed : a^2+b^2=r^3-n)
    (pos : 0<a.gcd b) (div : 2*(a.gcd b:Int) ∣ 3*r^2) (bound : Int) :
    ∃ y f z : Int, bound<y ∧ y^3=f^2+z^2+n := by
  obtain ⟨v,w,line⟩ := exists_line div
  let t : Int := (bound+2*r)^2+1
  have big : bound < t^2-2*r := by
    have h := Int.sq_nonneg (bound+2*r-1)
    have k := Int.sq_nonneg (t-1)
    have s : (bound+2*r-1)^2=t-2*(bound+2*r) := by unfold t; grind only
    have q : (t-1)^2=t^2-2*t+1 := by grind only
    have ht : 1≤t := by have := Int.sq_nonneg (bound+2*r); unfold t; omega
    omega
  obtain ⟨u,hu⟩ : ∃ u : Int, bound<Y r (stepV a b v u) (stepW a b w u) := by
    rcases opposite pos r v w t with h|h
    · exact ⟨t,Int.lt_of_lt_of_le big h⟩
    · exact ⟨-t,Int.lt_of_lt_of_le big h⟩
  exact ⟨_,_,_,hu,shifted_identity seed pos line u⟩

end A266004CubicPath
#print axioms A266004CubicPath.cubic_path
#print axioms A266004CubicPath.line_complete
#print axioms A266004CubicPath.line_injective
#print axioms A266004CubicPath.unbounded

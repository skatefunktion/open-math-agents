import A266004Descent
/-!
# Rigidity of the quadratic Pell construction for A266004

Write P for the auxiliary coordinate which has to be a square, and Z for
the ordinary square coordinate. We allow a general quadratic P and monic
cubic Z after centering Y. The coefficients in the identity and the
parameter w have been made integral by the weights (2,3,3).
The integer target is N before multiplication by d^6.
-/
namespace A266004Rigidity

def Identity (A B C D c e f N : Int) : Prop :=
  ∀ w : Int, (w^2 + A)^3 = (w^3+B*w^2+C*w+D)^2 + (c*w^2+e*w+f)^2 + N

set_option maxHeartbeats 1000000 in
theorem coefficients {A B C D c e f N : Int} (h : Identity A B C D c e f N) :
    B = 0 ∧ 3*A = 2*C+c^2 ∧ D + c*e = 0 ∧ 3*A^2 = C^2+2*c*f+e^2 ∧
    C*D + e*f = 0 ∧ A^3=D^2+f^2+N := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h (-1)
  have h5 := h (-2)
  grind only

private theorem square_three (a : Nat) (h : a^2%3=0) : a%3=0 := by
  rw [Nat.pow_two, Nat.mul_mod] at h
  have hn := Nat.mod_lt a (by decide : 0 < 3)
  rcases (show a%3=0 ∨ a%3=1 ∨ a%3=2 by omega) with h'|h'|h'
  · exact h'
  · rw [h'] at h; contradiction
  · rw [h'] at h; contradiction

private theorem three_irrational (a b : Nat) (h : a^2=3*b^2) : a=0 := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases hz : a = 0
    · exact hz
    have ha := square_three a (by omega)
    obtain ⟨r,hr⟩ : ∃ r, a=3*r := ⟨a/3,by omega⟩
    have h₁ : b^2 = 3*r^2 := by grind only
    have hb := square_three b (by omega)
    obtain ⟨s,hs⟩ : ∃ s, b=3*s := ⟨b/3,by omega⟩
    have h₂ : r^2=3*s^2 := by grind only
    have := ih r (by omega) s h₂
    omega

private theorem no_linear {A C D c e f : Int}
    (h₁ : 3*A=2*C+c^2) (h₂ : D+c*e=0) (h₃ : 3*A^2=C^2+2*c*f+e^2)
    (h₄ : C*D+e*f=0) : e=0 := by
  have hf : e*(f-c*C) = 0 := by grind only
  rcases Int.mul_eq_zero.mp hf with h|h
  · exact h
  · have he : e^2=3*(A-C)^2 := by grind only
    have ha := congrArg Int.natAbs he
    rw [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_pow] at ha
    have := three_irrational e.natAbs (A-C).natAbs ha
    omega

theorem normal_form {A B C D c e f N : Int} (h : Identity A B C D c e f N) :
    B=0 ∧ D=0 ∧ e=0 ∧
    A+2*(A-C)=c^2 ∧ 2*c*(f-c*C)=3*(A-C)^2 ∧
    (A-C)^3=(f-c*C)^2+N := by
  obtain ⟨hb,h₁,h₂,h₃,h₄,h₅⟩ := coefficients h
  have he := no_linear h₁ h₂ h₃ h₄
  grind only

private theorem derive (S V c x y N : Int) (hv : V^3=S^2+N)
    (hc : 2*c*S = 3*V^2) (hp : x=c*(y-V)+S) :
    2*S*x + V^3 + 2*N = 3*V^2*y := by
  have h₁ := congrArg (fun a => a*(y-V)) hc
  rw [hp]
  grind only

private theorem flip_sign (s v X d N Y : Int)
    (h : 2*(-s)*X^2*d^3 + v^3 + 2*N*d^6 = 3*v^2*Y*d^2) :
    v^3+2*N*d^6=3*v^2*Y*d^2+2*s*X^2*d^3 := by grind only

/-- Clearing any rational denominators and finding the two integer
coordinates X and Y forces the original target to be a cube minus a square.
Even the integrality of the ordinary square coordinate is unnecessary. -/
theorem descent_data {A B C D c e f w : Int} {N d X Y : Nat} (hd : 0<d)
    (h : Identity A B C D c e f ((N:Int)*d^6))
    (hx : c*w^2+e*w+f = (d:Int)^3*X^2)
    (hy : w^2+A = (d:Int)^2*Y) :
    ∃ v s : Nat, A-C=(d:Int)^2*v ∧ (f-c*C).natAbs=d^3*s ∧ v^3=s^2+N ∧
      (2*s*X^2+v^3+2*N=3*v^2*Y ∨ v^3+2*N=3*v^2*Y+2*s*X^2) := by
  let V := A-C
  let S := f-c*C
  obtain ⟨_,_,he,_,hc,hv⟩ := normal_form h
  have hh : 2*S*(X:Int)^2*d^3 + V^3 + 2*N*d^6 = 3*V^2*Y*d^2 := by
    have hp : (X:Int)^2*d^3=c*((Y:Int)*d^2-V)+S := by
      rw [Int.mul_comm _ ((d:Int)^3), ← hx, he, Int.mul_comm _ ((d:Int)^2), ← hy]
      dsimp [V,S]
      grind only
    have main := derive S V c _ _ _ hv hc hp
    rw [Int.mul_assoc (2*S), Int.mul_assoc 2 (N:Int), Int.mul_assoc (3*V^2)]
    exact main
  have hp : 0 ≤ V := by
    change V^3=S^2+(N:Int)*d^6 at hv
    have hs : 0 ≤ S^2 := Int.sq_nonneg S
    have hn := Int.mul_nonneg (show 0 ≤ (N:Int) by omega)
      (Int.pow_nonneg (m:=6) (show 0 ≤ (d:Int) by omega))
    by_cases hV : V<0
    · have hu := Int.mul_neg_of_pos_of_neg (Int.mul_pos_of_neg_of_neg hV hV) hV
      rw [← show V^2=V*V by grind only, ← Int.pow_succ] at hu
      change V^3 < 0 at hu
      rw [hv] at hu
      omega
    · omega
  have hu := Int.natAbs_of_nonneg hp
  have hn : V.natAbs^3 = S.natAbs^2 + N*d^6 := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul,hu]
    change V^3=S^2+(N:Int)*d^6 at hv
    rw [← Int.natCast_pow, Nat.pow_two, Int.natAbs_mul_self, ← show S^2=S*S by grind only]
    exact hv
  have hs : 2*S.natAbs*X^2*d^3 + V.natAbs^3 + 2*N*d^6 = 3*V.natAbs^2*Y*d^2 ∨
      V.natAbs^3 + 2*N*d^6 = 3*V.natAbs^2*Y*d^2 + 2*S.natAbs*X^2*d^3 := by
    rcases Int.natAbs_eq S with hp|hp
    · left
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,hu]
      grind only
    · right
      apply Int.ofNat_inj.mp
      simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,hu]
      rw [hp] at hh
      exact flip_sign _ _ _ _ _ _ hh
  obtain ⟨_,_,v,s,ha,hb,hvs⟩ := A266004Descent.integral_obstruction _ _ _ _ _ _ hd hn hs
  have hd6 := Nat.pow_pos (n:=6) hd
  rw [ha,hb] at hs
  refine ⟨v,s,?_,hb,hvs,?_⟩
  · rw [ha,Int.natCast_mul,Int.natCast_pow] at hu
    exact hu.symm
  · rcases hs with hs|hs
    · left
      apply Nat.eq_of_mul_eq_mul_left hd6
      grind only
    · right
      apply Nat.eq_of_mul_eq_mul_left hd6
      grind only

private theorem cancel_c (c d S v s : Int) (hd : 0<d)
    (hh : 2*c*S=3*(d^2*v)^2) (hs : S=d^3*s ∨ S= -(d^3*s)) :
    4*s^2*c^2=9*d^2*v^4 := by
  have hp := Int.pow_pos (m:=6) hd
  have hh' := congrArg (fun u => u^2) hh
  apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hp)
  rcases hs with hs|hs <;> rw [hs] at hh' <;> grind only

private theorem drop_d (a d v s Y : Nat) (hd : 0<d)
    (h : a^2+d^2*(9*v^4)=d^2*(4*s^2*(Y+2*v))) :
    ∃ m : Nat, m^2+9*v^4=4*s^2*(Y+2*v) := by
  have hq : d ∣ a := by
    apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    apply (Nat.dvd_add_left (Nat.dvd_mul_right (d^2) (9*v^4))).mp
    rw [h]
    exact Nat.dvd_mul_right _ _
  obtain ⟨m,hm⟩ := hq
  exact ⟨m, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=2) hd) (by rw [hm] at h; grind only)⟩

theorem descent {A B C D c e f w : Int} {N d X Y : Nat} (hd : 0<d)
    (h : Identity A B C D c e f ((N:Int)*d^6))
    (hx : c*w^2+e*w+f = (d:Int)^3*X^2)
    (hy : w^2+A = (d:Int)^2*Y) :
    ∃ v s m : Nat, v^3=s^2+N ∧
      (2*s*X^2+v^3+2*N=3*v^2*Y ∨ v^3+2*N=3*v^2*Y+2*s*X^2) ∧
      m^2+9*v^4=4*s^2*(Y+2*v) := by
  obtain ⟨v,s,hv,hs,hm,hr⟩ := descent_data hd h hx hy
  obtain ⟨_,_,_,hY,hc,_⟩ := normal_form h
  rw [hv] at hc hY
  have hsign := Int.natAbs_eq_iff.mp hs
  simp only [Int.natCast_mul, Int.natCast_pow] at hsign
  have hu := cancel_c c d (f-c*C) v s (by omega) hc hsign
  have hw : w^2+c^2=(d:Int)^2*(Y+2*(v:Int)) := by grind only
  have he : (2*(s:Int)*w).natAbs^2+d^2*(9*v^4)=d^2*(4*s^2*(Y+2*v)) := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_pow, Int.natCast_mul, Int.natCast_add]
    rw [← Int.natCast_pow, Nat.pow_two, Int.natAbs_mul_self]
    have hu' := congrArg (fun t => 4*(s:Int)^2*t) hw
    grind only
  obtain ⟨m,hm'⟩ := drop_d _ _ _ _ _ hd he
  exact ⟨v,s,m,hm,hr,hm'⟩

end A266004Rigidity
#print axioms A266004Rigidity.normal_form
#print axioms A266004Rigidity.descent

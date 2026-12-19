import Std.Tactic

/-!
# Unboundedly many exact witnesses for an explicit family of positive targets

For each integer parameter s ≥ 0 set v=5s+7 and m=(v²+1)/5.
The Pell equation has discriminant D=m(m+1), unit (2m+1)+2√D,
and initial point (mD,mv). The target 4m⁶(m+1)²(2m−7) is fixed
during the entire orbit. Given any finite collection of earlier positive targets, take L to be their
product. The theorem `fresh_square_class` finds a new square class of targets
with infinitely many solutions. The construction uses no analytic assumptions.
-/

namespace A266004NewPell

def param (s : Nat) : Nat := 5*s^2 + 14*s + 10

def target (s : Nat) : Nat :=
  let m := param s
  4*m^6*(m+1)^2*(10*s^2+28*s+13)

def orbit (m v : Nat) : Nat → Nat × Nat
  | 0 => (m*(m*(m+1)), m*v)
  | k+1 =>
    let (x,t) := orbit m v k
    ((2*m+1)*x+2*(m*(m+1))*t, 2*x+(2*m+1)*t)

private theorem norm_step (m x t : Nat) :
    ((2*m+1)*x+2*(m*(m+1))*t)^2 + m*(m+1)*t^2 =
      x^2 + m*(m+1)*(2*x+(2*m+1)*t)^2 := by grind only

private theorem norm (m v : Nat) (hv : v^2+1 = 5*m) (k : Nat) :
    (orbit m v k).1^2 + 6*m*(m*(m+1))^2 =
      m*(m+1)*(orbit m v k).2^2 + (m*(m+1))^3 + 6*m^2*(m*(m+1)) := by
  induction k with
  | zero =>
    simp only [orbit]
    have := congrArg (fun w => m^3*(m+1)*w) hv
    grind only
  | succ k ih =>
    simp only [orbit]
    have := norm_step m (orbit m v k).1 (orbit m v k).2
    omega

private theorem big_x (m v : Nat) (hm : 0 < m) (k : Nat) : k+1 ≤ (orbit m v k).1 := by
  induction k with
  | zero => exact Nat.mul_pos hm (Nat.mul_pos hm (Nat.succ_pos _))
  | succ k ih =>
    simp only [orbit]
    have := Nat.mul_le_mul_right (orbit m v k).1 (by omega : 2 ≤ 2*m+1)
    omega

private theorem power_identity (D m x t A B N : Nat)
    (h : x^2 + 6*m*D^2 = D*t^2+D^3+6*m^2*D)
    (ha : A + 4*m*D = D^2) (hb : B + 6*m*D = D^2)
    (hn : N + 36*m^4*D^2 = 8*m^3*D^3) :
    (t^2+A)^3 = x^4+(t^3+B*t)^2+N := by
  have e : (t^2+A)^3+(6*m*D^2)^2+
      2*(6*m*D^2)*(D*t^2+D^3+6*m^2*D) =
      (D*t^2+D^3+6*m^2*D)^2+(t^3+B*t)^2+N+2*(6*m*D^2)^2 := by
    grind
  grind

theorem infinitely_many (s bound : Nat) :
    0 < target s ∧ ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧ y^3=x^4+z^2+target s := by
  let v := 5*s+7
  let m := param s
  let D := m*(m+1)
  let x := (orbit m v bound).1
  let t := (orbit m v bound).2
  let A := m*D*(5*s^2+14*s+7)
  let B := m*D*(5*s^2+14*s+5)
  have hm : 0 < m := by dsimp [m,param]; omega
  have hv : v^2 + 1 = 5*m := by dsimp [v,m,param]; grind only
  have hD := Nat.mul_pos hm (Nat.succ_pos m)
  have hA : 0 < A := Nat.mul_pos (Nat.mul_pos hm hD) (by omega)
  have ht (j : Nat) : 0 < (orbit m v j).2 := by
    induction j with
    | zero => exact Nat.mul_pos hm (by dsimp [v]; omega)
    | succ j ih =>
      simp only [orbit]
      have := Nat.mul_pos (show 0 < 2*m+1 by omega) ih
      omega
  have ht3 : 0 < t^3 := Nat.pow_pos (ht bound)
  have hN : 0 < target s :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm))
      (Nat.pow_pos (Nat.succ_pos m))) (by omega)
  refine ⟨hN,x,t^2+A,t^3+B*t,big_x m v hm bound,by omega,by omega,?_⟩
  apply power_identity D m x t A B (target s) (norm m v hv bound)
  · dsimp [A,D,m,param]; grind only
  · dsimp [B,D,m,param]; grind only
  · have hlin : 10*s^2+28*s+13+7=2*m := by dsimp [m,param]; omega
    change 4*m^6*(m+1)^2*(10*s^2+28*s+13) + 36*m^4*D^2 = 8*m^3*D^3
    have := congrArg (fun w => 4*m^6*(m+1)^2*w) hlin
    dsimp [D]
    grind only


private def R (a : Nat) := 130*a^2+28*a+1

private theorem next_not_square (a w : Nat) (ha : 0 < a) (hw : R a = w^2) :
    ∀ b : Nat, R (2*a) ≠ b^2 := by
  have hwlow : 11*a+1 ≤ w := by
    apply Classical.byContradiction; intro h
    have := Nat.pow_le_pow_left (show w ≤ 11*a by omega) 2
    dsimp [R] at hw
    grind
  have hwhigh : w ≤ 12*a+1 := by
    apply Classical.byContradiction; intro h
    have := Nat.pow_le_pow_left (show 12*a+2 ≤ w by omega) 2
    dsimp [R] at hw
    grind
  obtain ⟨v, hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
  have mid : (2*v)^2 < R (2*a) ∧ R (2*a) < (2*v+1)^2 := by
    have e : R (2*a) + 56*a + 3 = 4*R a := by dsimp [R]; grind only
    have lo : (2*v)^2 + 8*v + 4 = 4*w^2 := by rw [hv]; grind only
    have hi : (2*v+1)^2 + 4*v + 3 = 4*w^2 := by rw [hv]; grind only
    omega
  intro b heq
  by_cases h : b ≤ 2*v
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show 2*v+1 ≤ b by omega) 2
    omega

private theorem coprime_square {r d a b : Nat} (hc : Nat.Coprime r d)
    (ha : 0 < a) (heq : r*a^2=d*b^2) : ∃ w : Nat, r=w^2 := by
  let g := Nat.gcd a b
  let u := a/g
  let v := b/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b ha
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have hu : g*u = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a b)
  have hv : g*v = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
  have hred : r*u^2=d*v^2 := by
    apply Nat.mul_left_cancel (n := g^2) (Nat.pow_pos hg)
    calc
      g^2*(r*u^2) = r*(g*u)^2 := by grind
      _ = d*(g*v)^2 := by rw [hu,hv,heq]
      _ = g^2*(d*v^2) := by grind
  have hr : r ∣ v^2 := hc.dvd_of_dvd_mul_left (hred ▸ Nat.dvd_mul_right r (u^2))
  have hvr : v^2 ∣ r :=
    ((hcop.symm.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
      (hred.symm ▸ Nat.dvd_mul_left (v^2) d)
  exact ⟨v, Nat.dvd_antisymm hr hvr⟩

private theorem coprime_R {a d : Nat} (hd : d ∣ a) : Nat.Coprime (R a) d := by
  obtain ⟨j,rfl⟩ := hd
  have e : R (d*j) = d*(130*d*j^2+28*j)+1 := by dsimp [R]; grind only
  apply Nat.Coprime.symm
  rw [Nat.coprime_iff_gcd_eq_one, e, Nat.gcd_mul_left_add_right, Nat.gcd_one_right]

/-- Given any finite list of earlier positive targets, take L to be their product.
One of the two displayed indices yields unboundedly many witnesses at a new
target, inequivalent to *every* divisor of L up to a rational square factor. -/
theorem fresh_square_class (L : Nat) (hL : 0 < L) :
    ∃ s : Nat, (s = 169*L ∨ s = 338*L) ∧ 0 < target s ∧
      (∀ bound : Nat, ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧
        y^3 = x^4+z^2+target s) ∧
      (∀ d : Nat, d ∣ L → ∀ i j : Nat, 0 < i → target s*i^2 ≠ d*j^2) := by
  have pick : ∃ a : Nat, (a=13*L ∨ a=2*(13*L)) ∧ ∀ b : Nat, R a ≠ b^2 := by
    by_cases h : ∃ w : Nat, R (13*L) = w^2
    · obtain ⟨w,hw⟩ := h
      exact ⟨_,Or.inr rfl,next_not_square (13*L) w (by omega) hw⟩
    · exact ⟨_,Or.inl rfl,fun b he => h ⟨b,he⟩⟩
  obtain ⟨a,ha,hnot⟩ := pick
  let s := 13*a
  have hweak := infinitely_many s
  refine ⟨s, by dsimp [s]; omega, (hweak 0).1, fun b => (hweak b).2, ?_⟩
  intro d hd i j hi heq
  have hs : 13*d ∣ a := by
    have h := Nat.mul_dvd_mul_left 13 hd
    rcases ha with he | he
    · exact he.symm ▸ h
    · rw [he]; exact Nat.dvd_mul_left_of_dvd h 2
  let m := param s
  let c := 2*m^3*(m+1)
  have hm : 0 < m := by dsimp [m,param]; omega
  have hc : 0 < c := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) (Nat.succ_pos _)
  have hfactor : target s = c^2*(13*R a) := by
    change 4*m^6*(m+1)^2*(10*(13*a)^2+28*(13*a)+13) = c^2*(13*R a)
    dsimp [c,R]
    grind only
  have hnew : R a * (13*c*i)^2 = 13*d*j^2 := by
    rw [hfactor] at heq
    have := congrArg (fun w => 13*w) heq
    grind only
  obtain ⟨w,hw⟩ := coprime_square (coprime_R hs)
    (Nat.mul_pos (Nat.mul_pos (by decide) hc) hi) hnew
  exact hnot w hw

end A266004NewPell
#print axioms A266004NewPell.fresh_square_class

import Std.Tactic

/-!
# Exact integral representations for OEIS A266004

Target: for each positive integer n find natural x,y,z with y³=x⁴+z²+n.
This file records partial infinite-family and multiplicity theorems.
The separate A266004Million proof covers every n from 1 through 1,000,000.
All results compile with Lean 4.33.1 and its standard library.

* A266004Translate.polynomial_orbit gives infinitely many witnesses at each 432r⁶.
* A266004Pell.infinitely_many_for_100 constructs an unbounded Pell orbit for one fixed n.
* A266004PellFamily.infinitely_many_for_family additionally requires z to be a cube.
* A266004Three.geometric_multiplicity constructs multiple witnesses of prescribed 3m².
* A266004.sixth_power_multiple_controlled treats a sixth-power multiple of every n,
  with gcd(n,d)=gcd(n,4). A266004.even_coprime_sixth strengthens the 2 mod 4 case.
* A266004CommonCube.common_cube gives repeated representations at a fixed offset from cubes.

The underlying three-times-a-square identity appeared in the 2015 discussion
https://math.stackexchange.com/questions/1318373/ . For the two-square-and-cube
identities used in the sixth-power construction see
https://math.stackexchange.com/questions/1039106/ and the Elkies–Kaplansky
problem (American Mathematical Monthly 102 (1995), 70) with Adler's solution
(American Mathematical Monthly 104 (1997), 574).
-/
namespace A266004Translate

/-- Completing the square in (u+12r²)³−u³. -/
theorem translation (u r : Nat) :
    (u+12*r^2)^3 = (6*r*u+36*r^3)^2 + u^3 + 432*r^6 := by grind

/-- Every member of the explicit family has polynomially parametrized witnesses, with x a cube. -/
theorem polynomial_orbit (r t : Nat) :
    (t^4+12*r^2)^3 = (t^3)^4 + (6*r*t^4+36*r^3)^2 + 432*r^6 := by
  have := translation (t^4) r
  grind

theorem infinite_on_sixth_powers (r bound : Nat) (hr : 0 < r) :
    ∃ x y z : Nat, bound < x ∧ 0 < z ∧ y^3 = x^4 + z^2 + 432*r^6 := by
  let t := bound+1
  have ht : bound < t^3 := by dsimp [t]; grind
  have hz : 0 < 36*r^3 := Nat.mul_pos (by decide) (Nat.pow_pos hr)
  exact ⟨t^3,t^4+12*r^2,6*r*t^4+36*r^3,ht, by omega, polynomial_orbit r t⟩

end A266004Translate
#print axioms A266004Translate.infinite_on_sixth_powers

/-!
For a fixed target, a Pell orbit gives an unbounded sequence of integral
representations. The recurrence multiplies x+t√5 by 9+4√5.
-/
namespace A266004Pell

def orbit : Nat → Nat × Nat
  | 0 => (5, 2)
  | k+1 => let (x,t) := orbit k; (9*x+20*t, 4*x+9*t)

theorem invariant (k : Nat) : (orbit k).1^2 = 5*(orbit k).2^2+5 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [orbit]
    grind

theorem grows (k : Nat) : k + 1 ≤ (orbit k).1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [orbit]
    omega

/-- A solution of x²=5t²+5 produces an exact representation of 100. -/
theorem fixed_target {x t : Nat} (h : x^2 = 5*t^2+5) :
    (t^2+5)^3 = x^4 + ((t:Int)^3-5*t).natAbs^2 + 100 := by
  have hs (a : Int) : ((a.natAbs^2 : Nat) : Int) = a^2 := by
    cases a <;> simp [Int.negSucc_eq, Int.natAbs] <;> grind
  have hc : (x:Int)^2 = 5*(t:Int)^2+5 := by exact_mod_cast h
  have h4 : (x:Int)^4 = (5*(t:Int)^2+5)^2 := by rw [← hc]; grind
  have he : ((t:Int)^2+5)^3 = (x:Int)^4 + ((((t:Int)^3-5*t).natAbs^2 : Nat) : Int) + 100 := by
    rw [hs, h4]
    grind
  exact_mod_cast he

/-- The same fixed target has representations with arbitrarily large x. -/
theorem infinitely_many_for_100 (bound : Nat) :
    ∃ x y z : Nat, bound < x ∧ y^3 = x^4 + z^2 + 100 :=
  ⟨(orbit bound).1, (orbit bound).2^2+5,
    (((orbit bound).2:Int)^3-5*(orbit bound).2).natAbs, grows bound,
    fixed_target (invariant bound)⟩

end A266004Pell
#print axioms A266004Pell.infinitely_many_for_100

namespace A266004PellFamily

/-- Multiplication by a+b√D starting at a prescribed point. -/
def orbit (D a b x₀ t₀ : Nat) : Nat → Nat × Nat
  | 0 => (x₀,t₀)
  | i+1 =>
    let (x,t) := orbit D a b x₀ t₀ i
    (a*x+D*b*t, b*x+a*t)

private theorem norm_step (D a b L x t : Nat)
    (hu : a^2 = D*b^2+1) (hp : x^2 = D*t^2+L) :
    (a*x+D*b*t)^2 = D*(b*x+a*t)^2+L := by
  have h₁ := congrArg (fun e => e*x^2) hu
  have h₂ := congrArg (fun e => D*t^2*e) hu
  have h₃ := congrArg (fun e => D*b^2*e) hp
  grind

private theorem norm_orbit (D a b L x₀ t₀ : Nat) (hu : a^2 = D*b^2+1)
    (hp : x₀^2 = D*t₀^2+L) (i : Nat) :
    (orbit D a b x₀ t₀ i).1^2 = D*(orbit D a b x₀ t₀ i).2^2+L := by
  induction i with
  | zero => exact hp
  | succ i ih => exact norm_step _ _ _ _ _ _ hu ih

private theorem orbit_grows (D a b x₀ t₀ : Nat) (ha : 2 ≤ a) (hx : 0 < x₀) (i : Nat) :
    i+1 ≤ (orbit D a b x₀ t₀ i).1 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    simp only [orbit]
    have h := Nat.mul_le_mul_right (orbit D a b x₀ t₀ i).1 ha
    omega

/-- The target 432 h⁶ admits a representation whenever the Pell equation below is solved.
The final square in the original problem is itself a sixth power. -/
theorem sixth_witness (h x t : Nat) (hp : x^2 = 6*h*t^2+36*h^3) :
    (t^2+12*h^2)^3 = x^4+(t^3)^2+432*h^6 := by
  have h4 : x^4 = (6*h*t^2+36*h^3)^2 := by rw [← hp]; grind
  rw [h4]
  grind

/-- For each s ≥ 1 the *fixed* target 432(1+6s²)⁶ has unboundedly many integral
representations by y³−x⁴−t⁶. The cube witness z of the original problem is t³. -/
theorem infinitely_many_for_family (s : Nat) (hs : 0 < s) (bound : Nat) :
    ∃ x y t : Nat, bound < x ∧ 0 < t ∧
      y^3 = x^4 + (t^3)^2 + 432*(1+6*s^2)^6 := by
  let h := 1+6*s^2
  let D := 6*h
  let a := 1+12*s^2
  let b := 2*s
  let x₀ := 6*h^2
  let t₀ := 6*h*s
  have hh : 0 < h := by dsimp [h]; omega
  have ha : 2 ≤ a := by dsimp [a]; have := Nat.pow_pos (n := 2) hs; omega
  have hx : 0 < x₀ := Nat.mul_pos (by decide) (Nat.pow_pos hh)
  have ht : 0 < t₀ := Nat.mul_pos (Nat.mul_pos (by decide) hh) hs
  have hu : a^2 = D*b^2+1 := by dsimp [a,D,h,b]; grind
  have hp : x₀^2 = D*t₀^2+36*h^3 := by dsimp [x₀,t₀,D,h]; grind
  let p := orbit D a b x₀ t₀ bound
  have hpos (i : Nat) : 0 < (orbit D a b x₀ t₀ i).2 := by
    induction i with
    | zero => exact ht
    | succ i ih =>
      simp only [orbit]
      have hmul := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0<2) ha) ih
      omega
  exact ⟨p.1, p.2^2+12*h^2, p.2, orbit_grows _ _ _ _ _ ha hx _, hpos bound,
    sixth_witness h _ _ (norm_orbit _ _ _ _ _ _ hu hp bound)⟩

end A266004PellFamily
#print axioms A266004PellFamily.infinitely_many_for_family

/-!
# Exact representations of three times a square

The identity below gives a witness with `x = 1` for every `3m²`. More
generally each fourth-power divisor `s⁴` of `m` gives a witness with
`x = s³`. In particular `3 · 2^(8k)` has `k+1` distinct positive witnesses.
-/
namespace A266004Three

theorem identity (s t : Nat) :
    (4 * t ^ 2 + s ^ 4) ^ 3 = (s ^ 3) ^ 4 + (8 * t ^ 3 + 3 * s ^ 4 * t) ^ 2 +
      3 * (s ^ 4 * t) ^ 2 := by
  grind only

/-- Canonical witness for each number three times a square. -/
theorem all_three_squares (m : Nat) :
    (4 * m ^ 2 + 1) ^ 3 = 1 ^ 4 + (8 * m ^ 3 + 3 * m) ^ 2 + 3 * m ^ 2 := by
  simpa using identity 1 m

/-- A prescribed fourth-power divisor gives a prescribed first coordinate. -/
theorem fourth_power_divisor {m s : Nat} (h : s ^ 4 ∣ m) :
    ∃ y z : Nat, y ^ 3 = (s ^ 3) ^ 4 + z ^ 2 + 3 * m ^ 2 := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨_, _, identity s t⟩

/-- Every positive divisor of `m` provides its own first coordinate at `3 m⁸`. -/
theorem divisor_family {m s : Nat} (h : s ∣ m) :
    ∃ y z : Nat, y ^ 3 = (s ^ 3) ^ 4 + z ^ 2 + 3 * m ^ 8 := by
  obtain ⟨v, rfl⟩ := h
  have heq : (s ^ 4 * v ^ 4) ^ 2 = (s * v) ^ 8 := by
    rw [← Nat.mul_pow, ← Nat.pow_mul]
  exact ⟨_, _, by rw [← heq]; exact identity s (v ^ 4)⟩

/-- At least `k+1` distinct positive first coordinates at the prescribed target `3 · 2^(8k)`. -/
theorem geometric_multiplicity (k : Nat) :
    ∃ x : Fin (k + 1) → Nat, (∀ i j, x i = x j → i = j) ∧
      ∀ j, 0 < x j ∧ ∃ y z : Nat, 0 < y ∧ 0 < z ∧
        y ^ 3 = (x j) ^ 4 + z ^ 2 + 3 * 2 ^ (8 * k) := by
  refine ⟨fun j => (2 ^ j.val) ^ 3, ?_, ?_⟩
  · intro i j h
    apply Fin.ext
    exact (Nat.pow_right_inj (by decide : 1 < 2)).mp ((Nat.pow_left_inj (by decide : 3 ≠ 0)).mp h)
  · intro j
    let s := 2 ^ j.val
    let t := 2 ^ ((k - j.val) * 4)
    have hs : 0 < s := Nat.pow_pos (by decide : 0 < 2)
    have ht : 0 < t := Nat.pow_pos (by decide : 0 < 2)
    have hj := j.isLt
    have hm : s ^ 4 * t = 2 ^ (k * 4) := by
      dsimp [s,t]
      rw [← Nat.pow_mul, ← Nat.pow_add]
      congr 1
      omega
    have hm₂ : (2 ^ (k * 4)) ^ 2 = 2 ^ (8 * k) := by
      rw [← Nat.pow_mul]
      congr 1
      omega
    refine ⟨Nat.pow_pos hs, 4 * t ^ 2 + s ^ 4, 8 * t ^ 3 + 3 * s ^ 4 * t, ?_, ?_, ?_⟩
    · have := Nat.pow_pos (n := 4) hs
      omega
    · have := Nat.pow_pos (n := 3) ht
      omega
    · simpa only [hm,hm₂] using identity s t

#print axioms all_three_squares
#print axioms divisor_family
#print axioms geometric_multiplicity
end A266004Three

namespace A266004

/-- An explicit representative of every positive integer class modulo scaling by sixth powers.
The auxiliary identity for C, B and D comes from the odd-input mixed two-square
and cube identity, substituting −(n+1)/2 for its parameter and clearing denominators.
See the displayed odd-input identity in Steve Kass,
https://math.stackexchange.com/questions/1039106 (2014), and the related Elkies–Kaplansky
problem 10426, American Mathematical Monthly 102 (1995), p. 70. -/
theorem sixth_power_multiple_controlled (n : Nat) (hn : 0 < n) :
    ∃ d x y z : Nat, 0 < d ∧ Nat.gcd n d = Nat.gcd n 4 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      y ^ 3 = x ^ 4 + z ^ 2 + n * d ^ 6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let D := 2 * (k^2 + 6*k + 4)
  let B := k^3 + 12*k^2 + 40*k + 40
  let C := k^2 + 8*k + 12
  have h : C^3 = B^2 + D^2 + 64*(k+1) := by
    dsimp [C, B, D]
    grind
  have hD : 0 < D := by dsimp [D]; omega
  have hB : 0 < B := by dsimp [B]; omega
  have hC : 0 < C := by dsimp [C]; omega
  have hd : 2*D + 4 = 4*(k + 5) * (k+1) := by dsimp [D]; grind
  have hg : Nat.gcd (k+1) (2*D) = Nat.gcd (k+1) 4 := by
    have h : 2*D = 4*(k+5)*(k+1) - 4 := by omega
    rw [h, Nat.gcd_mul_right_sub_right (by omega)]
  refine ⟨2*D, D^2, D^2*C, D^3*B, Nat.mul_pos (by decide) hD, hg, Nat.pow_pos hD,
    Nat.mul_pos (Nat.pow_pos hD) hC, Nat.mul_pos (Nat.pow_pos hD) hB, ?_⟩
  rw [Nat.mul_pow, h]
  grind

/-- Every sixth-power class of positive integers contains a represented value. -/
theorem sixth_power_multiple (n : Nat) (hn : 0 < n) :
    ∃ d x y z : Nat, 0 < d ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      y ^ 3 = x ^ 4 + z ^ 2 + n * d ^ 6 := by
  obtain ⟨d,x,y,z,hd,_,hx,hy,hz,h⟩ := sixth_power_multiple_controlled n hn
  exact ⟨d,x,y,z,hd,hx,hy,hz,h⟩

#print axioms sixth_power_multiple_controlled
#print axioms sixth_power_multiple
end A266004

namespace A266004

private theorem gcd_one_near_double {n d k : Nat} (hd : d % 2 = 1)
    (h : 8*d = n*k + 2 ∨ n*k = 8*d + 2) : Nat.gcd n d = 1 := by
  let g := Nat.gcd n d
  have hgd : g ∣ d := Nat.gcd_dvd_right _ _
  have h₁ : g ∣ 8*d := Nat.dvd_mul_left_of_dvd hgd _
  have h₂ : g ∣ n*k := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
  have h2 : g ∣ 2 := by
    rcases h with h | h
    · exact (Nat.dvd_add_iff_right h₂).mpr (h ▸ h₁)
    · exact (Nat.dvd_add_iff_right h₁).mpr (h ▸ h₂)
  have hle := Nat.le_of_dvd (by decide : 0 < 2) h2
  have hne : g ≠ 2 := by intro he; rw [he] at hgd; omega
  have h0 : g ≠ 0 := by intro he; rw [he] at h2; omega
  change g = 1
  omega

/-- For every n = 2 mod 4, the sixth-power multiplier may be chosen coprime to n. -/
theorem even_coprime_sixth (r : Nat) :
    ∃ d x y z : Nat, 0 < d ∧ Nat.gcd (4*r+2) d = 1 ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      y^3 = x^4 + z^2 + (4*r+2)*d^6 := by
  let A := 2*r^3+8*r^2+9*r+3
  let B := 2*r^3+10*r^2+13*r+4
  let C := 2*r^2+6*r+3
  have ha : 0 < A := by dsimp [A]; omega
  have hb : 0 < B := by dsimp [B]; omega
  have hc : 0 < C := by dsimp [C]; omega
  have h : C^3 = A^2 + B^2 + (4*r+2) := by dsimp [A,B,C]; grind
  by_cases hr : r % 2 = 0
  · have hg : Nat.gcd (4*r+2) A = 1 := by
      apply gcd_one_near_double (k := 4*r^2+14*r+11) (by dsimp [A]; omega)
      left
      dsimp [A]
      grind
    refine ⟨A, A^2, A^2*C, A^3*B, ha, hg, Nat.pow_pos ha,
      Nat.mul_pos (Nat.pow_pos ha) hc, Nat.mul_pos (Nat.pow_pos ha) hb, ?_⟩
    rw [Nat.mul_pow, h]
    grind
  · have hg : Nat.gcd (4*r+2) B = 1 := by
      apply gcd_one_near_double (k := 4*r^2+18*r+17) (by dsimp [B]; omega)
      right
      dsimp [B]
      grind
    refine ⟨B, B^2, B^2*C, B^3*A, hb, hg, Nat.pow_pos hb,
      Nat.mul_pos (Nat.pow_pos hb) hc, Nat.mul_pos (Nat.pow_pos hb) ha, ?_⟩
    rw [Nat.mul_pow, h]
    grind
#print axioms even_coprime_sixth
end A266004

/-! Equal sums of a fourth power and a square with arbitrarily large multiplicity.
The polynomial identity comes from multiplication by five on the quartic
`v² = 53 − u⁴`. Its verification below uses only polynomial arithmetic.
-/
namespace A266004CommonCube

private def F (s t : Int) : Int :=
  (5*s^2-2*s*t+t^2)*(s^4-12*s^3*t-26*s^2*t^2+52*s*t^3+t^4)
private def G (s t : Int) : Int :=
  (s^2-2*s*t+5*t^2)*(s^4+52*s^3*t-26*s^2*t^2-12*s*t^3+t^4)
private def H (s t : Int) : Int :=
  (s^4+4*s^3*t+70*s^2*t^2+4*s*t^3+t^4)*
  (s^8-216*s^7*t+860*s^6*t^2-744*s^5*t^3+454*s^4*t^4-
    744*s^3*t^5+860*s^2*t^6-216*s*t^7+t^8)

private theorem quintuple (s t : Int) :
    t*(F s t)^4 + (s-t)*(H s t)^2 = s*(G s t)^4 := by
  unfold F G H
  grind only

private abbrev M (a b : Int) : Prop := a % 5 = b % 5
private theorem addM {a b c d : Int} (h : M a b) (k : M c d) : M (a+c) (b+d) := by
  unfold M at *; rw [Int.add_emod, Int.add_emod b, h, k]
private theorem subM {a b c d : Int} (h : M a b) (k : M c d) : M (a-c) (b-d) := by
  unfold M at *; rw [Int.sub_emod, Int.sub_emod b, h, k]
private theorem mulM {a b c d : Int} (h : M a b) (k : M c d) : M (a*c) (b*d) := by
  unfold M at *; rw [Int.mul_emod, Int.mul_emod b, h, k]
private theorem powM {a b : Int} (h : M a b) (n : Nat) : M (a^n) (b^n) := by
  induction n with
  | zero => simp [M]
  | succ n ih => rw [Int.pow_succ, Int.pow_succ]; exact mulM ih h

private theorem natural_pair {a b c : Int} (eq : a^4+c^2=53*b^4) :
    a.natAbs^4+c.natAbs^2=53*b.natAbs^4 := by
  have nonneg : 0 ≤ a^4 := by
    rw [show a^4=(a^2)^2 by rw [← Int.pow_mul]]
    exact Int.sq_nonneg _
  have h := congrArg Int.natAbs eq
  rw [Int.natAbs_add_of_nonneg nonneg (Int.sq_nonneg c), Int.natAbs_mul,
    Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_pow] at h
  exact h

private theorem transform {a b c : Int} (eq : a^4+c^2=53*b^4)
    (ha : M a 1) (hb : M b 0) (hc : M c 2) :
    ∃ A B C g : Int, A^4+C^2=53*B^4 ∧ B=b*g ∧ M A 1 ∧ M B 0 ∧ M C 2 ∧ M g 0 ∧ g ≠ 0 := by
  let s := 53*b^4
  let t := a^4
  have hs : M s 0 := by exact mulM (a:=53) (b:=53) rfl (powM hb 4)
  have ht : M t 1 := by exact powM ha 4
  let f := F s t
  let g := G s t
  let h := H s t
  have hf : M f 1 := by
    change M (F s t) (F 0 1)
    unfold F
    repeat first | apply addM | apply subM | apply mulM | apply powM | assumption | rfl
  have hg : M g 0 := by
    change M (G s t) (G 0 1)
    unfold G
    repeat first | apply addM | apply subM | apply mulM | apply powM | assumption | rfl
  have hh : M h 1 := by
    change M (H s t) (H 0 1)
    unfold H
    repeat first | apply addM | apply subM | apply mulM | apply powM | assumption | rfl
  have c2 : c^2 = s-t := by dsimp [s,t]; omega
  have eq' : (a*f)^4+(c*h)^2=53*(b*g)^4 := by
    rw [Int.mul_pow, Int.mul_pow, Int.mul_pow, c2]
    have hring := quintuple s t
    change t*f^4 + (s-t)*h^2 = s*g^4 at hring
    dsimp [s,t] at hring ⊢
    grind only
  have ha' : M (a*f) 1 := mulM ha hf
  have hc' : M (c*h) 2 := mulM hc hh
  refine ⟨a*f,b*g,c*h,g,eq',rfl,ha',mulM hb hg,hc',hg,?_⟩
  intro hz
  rw [hz] at eq'
  simp at eq'
  have ha0 : a*f ≠ 0 := by intro he; rw [he] at ha'; exact (by decide : ¬ M 0 1) ha'
  have hN := natural_pair (b:=0) (a:=a*f) (c:=c*h) (by simpa using eq')
  have hpos := Nat.pow_pos (n := 4) (Int.natAbs_pos.mpr ha0)
  simp at hN
  omega

private theorem many_pairs (k : Nat) : ∃ a b c : Int, a^4+c^2=53*b^4 ∧ M a 1 ∧ M b 0 ∧ M c 2 ∧
    ∃ u v : Fin k → Nat, (∀ i j, u i = u j → i = j) ∧
      ∀ i, 0 < u i ∧ 0 < v i ∧ (u i)^4+(v i)^2=53*b.natAbs^4 := by
  induction k with
  | zero =>
    exact ⟨1,5,182,by decide,by decide,by decide,by decide, Fin.elim0, Fin.elim0,
      fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨a,b,c,eq,ha,hb,hc,u,v,inj,old⟩ := ih
    obtain ⟨A,B,C,g,newEq,hB,hA,hmB,hC,hg,hg0⟩ := transform eq ha hb hc
    let u' (i : Fin (k+1)) : Nat := Fin.cases A.natAbs (fun j => u j * g.natAbs) i
    let v' (i : Fin (k+1)) : Nat := Fin.cases C.natAbs (fun j => v j * g.natAbs^2) i
    have ng : 0 < g.natAbs := Int.natAbs_pos.mpr hg0
    have na : 0 < A.natAbs := Int.natAbs_pos.mpr (fun hz => by
      rw [hz] at hA; exact (by decide : ¬ M 0 1) hA)
    have nc : 0 < C.natAbs := Int.natAbs_pos.mpr (fun hz => by
      rw [hz] at hC; exact (by decide : ¬ M 0 2) hC)
    have g5 : 5 ∣ g.natAbs := Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr hg)
    have a5 : ¬ 5 ∣ A.natAbs := by
      intro hh
      have hh' := Int.dvd_iff_emod_eq_zero.mp ((Int.natAbs_dvd_natAbs (a:=5) (b:=A)).mp hh)
      unfold M at hA
      omega
    have different (j : Fin k) : A.natAbs ≠ u j*g.natAbs := by
      intro hh
      exact a5 (hh ▸ Nat.dvd_trans g5 (Nat.dvd_mul_left _ _))
    refine ⟨A,B,C,newEq,hA,hmB,hC,u',v',?_,?_⟩
    · intro i j
      refine Fin.cases ?_ (fun l => ?_) i <;> refine Fin.cases ?_ (fun m => ?_) j
      · intro _; rfl
      · intro h; exact False.elim (different _ h)
      · intro h; exact False.elim (different _ h.symm)
      · intro h; exact congrArg Fin.succ (inj _ _ (Nat.eq_of_mul_eq_mul_right ng h))
    · intro i
      refine Fin.cases ⟨na,nc,natural_pair newEq⟩ (fun j => ?_) i
      obtain ⟨hu,hv,heq⟩ := old j
      refine ⟨Nat.mul_pos hu ng,Nat.mul_pos hv (Nat.pow_pos ng),?_⟩
      change (u j*g.natAbs)^4+(v j*g.natAbs^2)^2=53*B.natAbs^4
      rw [hB, Int.natAbs_mul, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul]
      change (u j)^4*g.natAbs^4+(v j)^2*g.natAbs^4=53*(b.natAbs^4*g.natAbs^4)
      rw [← Nat.add_mul, heq, Nat.mul_assoc]

/-- For each multiplicity `k` one positive shift suffices for every large cube.
The fourth-power coordinates are distinct and all coordinates are positive. -/
theorem common_cube (k : Nat) : ∃ d : Nat, 0 < d ∧ ∃ u v : Fin k → Nat,
    (∀ i j, u i = u j → i = j) ∧ ∀ i, 0 < u i ∧ 0 < v i ∧
      ∀ y : Nat, d < y^3 → y^3 = (y^3-d) + (u i)^4 + (v i)^2 := by
  obtain ⟨a,b,c,eq,ha,_,_,u,v,inj,h⟩ := many_pairs k
  refine ⟨53*b.natAbs^4, ?_,u,v,inj,?_⟩
  · have ha0 : a ≠ 0 := by intro he; rw [he] at ha; exact (by decide : ¬ M 0 1) ha
    have hp := Nat.pow_pos (n:=4) (Int.natAbs_pos.mpr ha0)
    have := natural_pair eq
    omega
  · intro i
    obtain ⟨hu,hv,he⟩ := h i
    exact ⟨hu,hv,fun y hy => by omega⟩

#print axioms common_cube
end A266004CommonCube

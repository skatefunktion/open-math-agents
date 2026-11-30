import A266004
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# How many integers are exactly represented in A266004?

Fix a positive modulus q. In each residue class modulo q and every sufficiently
large interval [X, 2X], at least c(q, ε) X^(1−ε) distinct natural numbers n
satisfy y³ = n + z² + x⁴, for every ε > 0. The same positive constant works
for every residue modulo q. The witnesses counted here satisfy 255*y³ ≤ 256*n.
See `A266004.progression_density` at the end and `A266004.progressionCount`
for the finite set that it counts.

The coordinate box has x < t³, 8t⁴ ≤ y < 9t⁴ and z < t⁶. First combine the
shifted cubes y³−x⁴. Then subtract squares. At each stage, Cauchy–Schwarz
bounds the union size in terms of pairwise intersections. A positive gap in
the arguments of two squares (or cubes) divides the difference between the
shifts and determines both arguments. The resulting divisor bound loses less
than any prescribed fixed power. A congruence subgrid uses the local existence
theorem in the companion file A266004.lean.

This is a partial result for https://oeis.org/A266004. The question of an
exact representation for every prescribed positive integer remains open here.
Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

open scoped BigOperators
namespace A266004

/-- Cauchy-Schwarz on the number of sets incident to each element of a finite union. -/
theorem union_energy {ι α : Type*} [DecidableEq α]
    (s : Finset ι) (B : ι → Finset α) (m H : ℕ)
    (hm : ∀ i ∈ s, (B i).card = m)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (B i ∩ B j).card ≤ H) :
    (s.card * m)^2 ≤ (s.biUnion B).card * (s.card * m + s.card^2 * H) := by
  classical
  let U := s.biUnion B
  let e (i : ι) (a : α) : ℕ := if a ∈ B i then 1 else 0
  let r (a : α) := ∑ i ∈ s, e i a
  have subsetU (i : ι) (hi : i ∈ s) : B i ⊆ U :=
    fun a ha => Finset.mem_biUnion.mpr ⟨i, hi, ha⟩
  have inc (i : ι) (hi : i ∈ s) : ∑ a ∈ U, e i a = m := by
    simp only [e, Finset.sum_boole, Nat.cast_id]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (subsetU i hi), hm i hi]
  have total : ∑ a ∈ U, r a = s.card * m := by
    dsimp only [r]
    rw [Finset.sum_comm]
    simp [Finset.sum_congr rfl inc]
  have two (i j : ι) (hi : i ∈ s) :
      ∑ a ∈ U, e i a * e j a = (B i ∩ B j).card := by
    have h (a : α) :
        e i a * e j a = if a ∈ B i ∩ B j then (1:ℕ) else 0 := by
      by_cases h₁ : a ∈ B i <;> by_cases h₂ : a ∈ B j <;> simp [e, h₁, h₂]
    simp_rw [h]
    simp only [Finset.sum_boole, Nat.cast_id]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr
      (Finset.Subset.trans Finset.inter_subset_left (subsetU i hi))]
  have second : ∑ a ∈ U, (r a)^2 =
      ∑ i ∈ s, ∑ j ∈ s, (B i ∩ B j).card := by
    calc
      _ = ∑ a ∈ U, ∑ i ∈ s, ∑ j ∈ s, e i a * e j a := by
        apply Finset.sum_congr rfl
        intro a _
        simp only [r, pow_two, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ i ∈ s, ∑ a ∈ U, ∑ j ∈ s, e i a * e j a := Finset.sum_comm
      _ = ∑ i ∈ s, ∑ j ∈ s, (B i ∩ B j).card := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => two i j hi)
  have row (i : ι) (hi : i ∈ s) :
      ∑ j ∈ s, (B i ∩ B j).card ≤ m + s.card * H := by
    calc
      _ ≤ ∑ j ∈ s, ((if j = i then m else 0) + H) := by
        apply Finset.sum_le_sum
        intro j hj
        by_cases he : j = i
        · subst j
          simp [hm i hi]
        · simpa [he] using hpair i hi j hj (Ne.symm he)
      _ = _ := by simp [Finset.sum_add_distrib, hi]
  have upper : ∑ a ∈ U, (r a)^2 ≤ s.card * m + s.card^2 * H := by
    rw [second]
    calc
      _ ≤ ∑ _i ∈ s, (m + s.card * H) := Finset.sum_le_sum row
      _ = _ := by simp; ring
  have cs := Finset.sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℕ)) r
  simp [total] at cs
  exact cs.trans (Nat.mul_le_mul_left _ upper)


/-- Combine the two collision estimates for the box of sides t³, t⁴, t⁶. -/
theorem two_stage_energy {t H u M : ℕ} (ht : 2 ≤ t) (hH : 1 ≤ H)
    (h₁ : (t^3 * t^4)^2 ≤ u * (t^3 * t^4 + (t^3)^2 * H))
    (h₂ : (u * t^6)^2 ≤ M * (u * t^6 + u^2 * H)) :
    t^12 ≤ 2 * H * M := by
  have htpos : 0 < t := by omega
  have h₃ : t^8 ≤ u * (t + H) := by
    apply Nat.le_of_mul_le_mul_right (c := t^6) ?_ (Nat.pow_pos htpos)
    calc
      _ = (t^3 * t^4)^2 := by ring
      _ ≤ u * (t^3 * t^4 + (t^3)^2 * H) := h₁
      _ = _ := by ring
  have hsum : t + H ≤ t^2 * H := by
    have ha : t ≤ t * H := by simpa using Nat.mul_le_mul_left t hH
    have hb : H ≤ t * H := by simpa using Nat.mul_le_mul_right H (show 1 ≤ t by omega)
    calc
      t + H ≤ t * H + t * H := Nat.add_le_add ha hb
      _ = 2 * (t * H) := by ring
      _ ≤ t * (t * H) := Nat.mul_le_mul_right _ ht
      _ = _ := by ring
  have enough : t^6 ≤ u * H := by
    apply Nat.le_of_mul_le_mul_right (c := t^2) ?_ (Nat.pow_pos htpos)
    calc
      _ = t^8 := by ring
      _ ≤ u * (t + H) := h₃
      _ ≤ u * (t^2 * H) := Nat.mul_le_mul_left _ hsum
      _ = _ := by ring
  have hu : 0 < u := by
    by_contra! hn
    have hz : u = 0 := by omega
    simp [hz] at enough
    omega
  apply Nat.le_of_mul_le_mul_right (c := u^2) ?_ (Nat.pow_pos hu)
  calc
    _ = (u * t^6)^2 := by ring
    _ ≤ M * (u * t^6 + u^2 * H) := h₂
    _ ≤ M * (u * (u * H) + u^2 * H) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left u enough) _)
    _ = _ := by ring

end A266004

/-! Divisor bounds for intersections of shifted squares and shifted cubes. -/

namespace A266004

/-- A common value determines a positive gap of arguments. The gap divides the shift,
and strict growth of each finite difference recovers both arguments from the gap. -/
private theorem card_inter_of_differences (s : Finset ℕ) (f g p : ℕ → ℤ) (D : ℤ)
    (hD : 0 < D) (hp : StrictMono p)
    (rel : ∀ x y, f x = g y → p x - p y = D)
    (dvd : ∀ y d : ℕ, (d : ℤ) ∣ p (y+d) - p y)
    (rigid : ∀ d : ℕ, 0 < d → StrictMono (fun y => p (y+d) - p y)) :
    ((s.image f) ∩ (s.image g)).card ≤ D.natAbs.divisors.card := by
  classical
  let W := s.image f ∩ s.image g
  have witnesses (w : W) : ∃ x y : ℕ, f x = w.val ∧ g y = w.val := by
    obtain ⟨hx, hy⟩ := Finset.mem_inter.mp w.property
    obtain ⟨x, _, ex⟩ := Finset.mem_image.mp hx
    obtain ⟨y, _, ey⟩ := Finset.mem_image.mp hy
    exact ⟨x, y, ex, ey⟩
  choose X Y eX eY using witnesses
  have diff (w : W) : p (X w) - p (Y w) = D := rel _ _ ((eX w).trans (eY w).symm)
  have lt (w : W) : Y w < X w := hp.lt_iff_lt.mp (by linarith [diff w])
  let gap (w : W) := X w - Y w
  have add_gap (w : W) : Y w + gap w = X w := by
    dsimp [gap]
    have := lt w
    omega
  have mem (w : W) : gap w ∈ D.natAbs.divisors := by
    apply Nat.mem_divisors.mpr
    refine ⟨?_, Int.natAbs_ne_zero.mpr (ne_of_gt hD)⟩
    have h := dvd (Y w) (gap w)
    rw [add_gap w, diff w] at h
    simpa using Int.natAbs_dvd_natAbs.mpr h
  let j (w : W) : D.natAbs.divisors := ⟨gap w, mem w⟩
  apply Finset.card_le_card_of_injective (f := j)
  intro w v eq
  have h : gap w = gap v := congrArg Subtype.val eq
  have hd : 0 < gap w := Nat.sub_pos_of_lt (lt w)
  have he : p (Y w + gap w) - p (Y w) = p (Y v + gap w) - p (Y v) := by
    rw [add_gap w, h, add_gap v, diff w, diff v]
  have same := (rigid _ hd).injective he
  exact Subtype.ext ((eY w).symm.trans ((congrArg g same).trans (eY v)))

private theorem abs_swap (a b : ℤ) : (a-b).natAbs = (b-a).natAbs := by
  rw [← Int.natAbs_neg (a-b), neg_sub]

private theorem square_inter_ordered (s : Finset ℕ) (a b : ℤ) (hab : b < a) :
    ((s.image (fun n : ℕ => a - (n : ℤ)^2)) ∩ (s.image (fun n : ℕ => b - (n : ℤ)^2))).card ≤
      (a-b).natAbs.divisors.card := by
  apply card_inter_of_differences s _ _ (fun n : ℕ => (n : ℤ)^2) _ (sub_pos.mpr hab)
  · intro x y h
    exact pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by decide)
  · intro x y eq
    linarith
  · intro y d
    refine ⟨2*(y : ℤ)+d, ?_⟩
    push_cast
    ring
  · intro d hd x y hxy
    dsimp
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hxy' : (0 : ℤ) < (y : ℤ)-x := by omega
    nlinarith only [mul_pos hd' hxy']

/-- Two distinct translates of the negative squares intersect in at most as many
values as there are positive divisors of the difference of the translates. -/
theorem square_inter_le (s : Finset ℕ) (a b : ℤ) (hab : a ≠ b) :
    ((s.image (fun n : ℕ => a - (n : ℤ)^2)) ∩ (s.image (fun n : ℕ => b - (n : ℤ)^2))).card ≤
      (a-b).natAbs.divisors.card := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [Finset.inter_comm, abs_swap a b]
    exact square_inter_ordered s b a h
  · exact square_inter_ordered s a b h

private theorem cube_inter_ordered (s : Finset ℕ) (a b : ℤ) (hab : a < b) :
    ((s.image (fun n : ℕ => (n : ℤ)^3 + a)) ∩ (s.image (fun n : ℕ => (n : ℤ)^3 + b))).card ≤
      (b-a).natAbs.divisors.card := by
  apply card_inter_of_differences s _ _ (fun n : ℕ => (n : ℤ)^3) _ (sub_pos.mpr hab)
  · intro x y h
    exact pow_lt_pow_left₀ (by exact_mod_cast h) (by positivity) (by decide)
  · intro x y eq
    linarith
  · intro y d
    refine ⟨3*(y : ℤ)^2+3*y*d+d^2, ?_⟩
    push_cast
    ring
  · intro d hd x y hxy
    dsimp
    have hd' : (0 : ℤ) < d := by exact_mod_cast hd
    have hxy' : (0 : ℤ) < (y : ℤ)-x := by omega
    have hsum : (0 : ℤ) < (y : ℤ) + x + d := by omega
    nlinarith only [mul_pos (mul_pos hd' hxy') hsum]

/-- Two distinct translates of the cubes intersect in at most as many values as
there are positive divisors of the difference of the translates. -/
theorem cube_inter_le (s : Finset ℕ) (a b : ℤ) (hab : a ≠ b) :
    ((s.image (fun n : ℕ => (n : ℤ)^3 + a)) ∩ (s.image (fun n : ℕ => (n : ℤ)^3 + b))).card ≤
      (a-b).natAbs.divisors.card := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [abs_swap a b]
    exact cube_inter_ordered s a b h
  · rw [Finset.inter_comm]
    exact cube_inter_ordered s b a h

end A266004

/-!
# A subpower bound for the number of positive divisors

The integer parameter `k` gives exponent `1/k` without real powers. For
primes below `2^k` the proof charges a constant once per prime. For larger
primes the whole contribution of each divisor count is absorbed by `n`.
-/

namespace A266004
open Finset

private lemma primePower_divisor_bound (p a k : ℕ) (hp : 2 ≤ p) (hk : 0 < k) :
    (a + 1) ^ k ≤ (if p < 2 ^ k then k ^ k else 1) * p ^ a := by
  by_cases h : p < 2 ^ k
  · rw [if_pos h]
    have hq : a + 1 ≤ k * (a / k + 1) := by
      have hmod := Nat.mod_lt a hk
      have hdiv := Nat.mod_add_div a k
      rw [Nat.mul_add_one]
      omega
    calc
      (a + 1) ^ k ≤ (k * (a / k + 1)) ^ k := Nat.pow_le_pow_left hq _
      _ ≤ (k * 2 ^ (a / k)) ^ k :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (a / k).lt_two_pow_self) _
      _ = k ^ k * 2 ^ (a / k * k) := by rw [mul_pow, pow_mul]
      _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self a k))
      _ ≤ k ^ k * p ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
  · rw [if_neg h, one_mul]
    calc
      (a + 1) ^ k ≤ (2 ^ a) ^ k := Nat.pow_le_pow_left a.lt_two_pow_self k
      _ = (2 ^ k) ^ a := by rw [← pow_mul, Nat.mul_comm, pow_mul]
      _ ≤ p ^ a := Nat.pow_le_pow_left (Nat.le_of_not_lt h) _

/-- A uniform divisor bound with explicit constant, stated entirely in `ℕ`. -/
theorem divisors_card_pow_le (k n : ℕ) (hk : 0 < k) (hn : n ≠ 0) :
    n.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * n := by
  let small := n.primeFactors.filter (· < 2 ^ k)
  have hc : small.card ≤ 2 ^ k := by
    calc
      small.card ≤ (range (2 ^ k)).card := card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
      _ = 2 ^ k := card_range _
  have hc' : (∏ p ∈ n.primeFactors, if p < 2 ^ k then k ^ k else 1) ≤ (k ^ k) ^ (2 ^ k) := by
    rw [← Finset.prod_filter, prod_const]
    exact Nat.pow_le_pow_right (Nat.pow_pos hk) hc
  calc
    n.divisors.card ^ k = ∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ k := by
      rw [Nat.card_divisors hn, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors, (if p < 2 ^ k then k ^ k else 1) * p ^ n.factorization p := by
      exact Finset.prod_le_prod' fun p hp => primePower_divisor_bound p _ k (Nat.prime_of_mem_primeFactors hp).two_le hk
    _ = (∏ p ∈ n.primeFactors, if p < 2 ^ k then k ^ k else 1) * n := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
    _ ≤ (k ^ k) ^ (2 ^ k) * n := Nat.mul_le_mul_right _ hc'

end A266004

/-!
# From the finite box estimate to all sufficiently large dyadic intervals

The natural-number formulation of the exponent avoids division and real
powers. For each `k ≥ 1` the implied constant is independent of `X`.
-/
namespace A266004

/-- A single box fits inside a dyadic interval of arbitrary sufficiently large scale. -/
theorem dyadic_box_scale {X : ℕ} (hX : 400 * 100 ^ 12 ≤ X) :
    ∃ t : ℕ, 100 ≤ t ∧ X ≤ 510 * t ^ 12 ∧ 729 * t ^ 12 ≤ 2 * X := by
  obtain ⟨t, ht, hlo, hhi⟩ : ∃ t : ℕ, 100 ≤ t ∧ 400 * t ^ 12 ≤ X ∧ X < 400 * (t + 1) ^ 12 := by
    let t := Nat.findGreatest (fun u => 400 * u ^ 12 ≤ X) (X + 1)
    have h100 : 100 ≤ X + 1 := by norm_num at hX; omega
    have ht : 100 ≤ t := Nat.le_findGreatest h100 hX
    have hlo : 400 * t ^ 12 ≤ X := Nat.findGreatest_spec (P := fun u => 400 * u ^ 12 ≤ X) h100 hX
    have htp : t ≤ t ^ 12 := Nat.le_self_pow (by decide) _
    have hhi : X < 400 * (t + 1) ^ 12 := by
      have hcap : t + 1 ≤ X + 1 := by omega
      exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun u => 400 * u ^ 12 ≤ X) (n := X + 1) (k := t + 1) (Nat.lt_succ_self t) hcap)
    exact ⟨t, ht, hlo, hhi⟩
  have hj : 100 * (t + 1) ≤ 101 * t := by omega
  have hjp := Nat.pow_le_pow_left hj 12
  rw [mul_pow, mul_pow] at hjp
  have hc : 400 * 101 ^ 12 ≤ 510 * (100 : ℕ) ^ 12 := by decide
  have hfit : 400 * (t + 1) ^ 12 ≤ 510 * t ^ 12 := by
    apply Nat.le_of_mul_le_mul_left (c := 100 ^ 12) _ (by decide)
    calc
      100 ^ 12 * (400 * (t + 1) ^ 12) = 400 * (100 ^ 12 * (t + 1) ^ 12) := by ac_rfl
      _ ≤ 400 * (101 ^ 12 * t ^ 12) := Nat.mul_le_mul_left _ hjp
      _ = (400 * 101 ^ 12) * t ^ 12 := by ac_rfl
      _ ≤ (510 * 100 ^ 12) * t ^ 12 := Nat.mul_le_mul_right _ hc
      _ = 100 ^ 12 * (510 * t ^ 12) := by ac_rfl
  exact ⟨t, ht, hhi.le.trans hfit, by omega⟩

/-- A maximum divisor count up to `B`, with its subpower bound. -/
theorem exists_divisor_bound (B k : ℕ) (hB : 0 < B) (hk : 0 < k) :
    ∃ H : ℕ, 1 ≤ H ∧ (∀ n ≤ B, n.divisors.card ≤ H) ∧ H ^ k ≤ (k ^ k) ^ (2 ^ k) * B := by
  let s := Finset.range (B + 1)
  have h1 : 1 ∈ s := Finset.mem_range.mpr (by omega)
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun n => n.divisors.card) ⟨1, h1⟩
  have hpos : 1 ≤ m.divisors.card := by simpa using hmax 1 h1
  have hm0 : m ≠ 0 := by
    intro heq
    simp [heq] at hpos
  have hmB : m ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  exact ⟨m.divisors.card, hpos, fun n hn => hmax n (Finset.mem_range.mpr (by omega)),
    (divisors_card_pow_le k m hk hm0).trans (Nat.mul_le_mul_left _ hmB)⟩

/-- A positive integer power form of a lower bound with exponent `1 - 1/k`
for the number of represented integers in every sufficiently large dyadic interval. -/
theorem dyadic_power_bound_general (N : ℕ → ℕ → ℕ)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → N b c ≤ N a d)
    (b P : ℕ) (hP : 0 < P)
    (hbox : ∀ t H : ℕ, b ≤ t → 1 ≤ H → (∀ n ≤ 729 * t ^ 12, n.divisors.card ≤ H) →
      t ^ 12 ≤ P * H * N (510 * t ^ 12) (729 * t ^ 12))
    (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ X ≥ max (400 * 100 ^ 12) (510 * b ^ 12 + 1), X ^ (k - 1) ≤ C * (N X (2 * X)) ^ k := by
  cases k with
  | zero => omega
  | succ j =>
    let K := j + 1
    let A := (K ^ K) ^ (2 ^ K)
    have hK : 0 < K := Nat.succ_pos _
    have hA : 0 < A := Nat.pow_pos (Nat.pow_pos hK)
    refine ⟨510 ^ j * (P ^ K * (A * 729)), by positivity, ?_⟩
    intro X hX
    obtain ⟨t, ht, hlow, hhigh⟩ := dyadic_box_scale ((le_max_left _ _).trans hX)
    have hb : b ≤ t := by
      by_contra! h
      have hb12 := Nat.pow_le_pow_left h.le 12
      have hbX := (le_max_right _ _).trans hX
      omega
    let T := t ^ 12
    let D := N X (2 * X)
    have hT : 0 < T := Nat.pow_pos (by omega)
    obtain ⟨H, hH, hdiv, hHk⟩ := exists_divisor_bound (729 * T) K (by positivity) hK
    have hN : N (510 * T) (729 * T) ≤ D := hmono _ _ _ _ hlow hhigh
    have hTD : T ≤ P * H * D := (hbox t H hb hH hdiv).trans (Nat.mul_le_mul_left _ hN)
    change H ^ K ≤ A * (729 * T) at hHk
    have hcancel : T ^ j ≤ P ^ K * (A * 729) * D ^ K := by
      apply Nat.le_of_mul_le_mul_right (c := T) _ hT
      calc
        T ^ j * T = T ^ K := (pow_succ T j).symm
        _ ≤ (P * H * D) ^ K := Nat.pow_le_pow_left hTD _
        _ = (P ^ K * D ^ K) * H ^ K := by rw [mul_pow, mul_pow]; ac_rfl
        _ ≤ (P ^ K * D ^ K) * (A * (729 * T)) := Nat.mul_le_mul_left _ hHk
        _ = P ^ K * (A * 729) * D ^ K * T := by ac_rfl
    change X ^ j ≤ 510 ^ j * (P ^ K * (A * 729)) * D ^ K
    calc
      X ^ j ≤ (510 * T) ^ j := Nat.pow_le_pow_left hlow _
      _ = 510 ^ j * T ^ j := mul_pow _ _ _
      _ ≤ 510 ^ j * (P ^ K * (A * 729) * D ^ K) := Nat.mul_le_mul_left _ hcancel
      _ = _ := by ac_rfl

/-- Specialization for the unrestricted box. -/
theorem dyadic_power_bound (N : ℕ → ℕ → ℕ)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → N b c ≤ N a d)
    (hbox : ∀ t H : ℕ, 2 ≤ t → 1 ≤ H → (∀ n ≤ 729 * t ^ 12, n.divisors.card ≤ H) →
      t ^ 12 ≤ 2 * H * N (510 * t ^ 12) (729 * t ^ 12))
    (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ X ≥ 400 * 100 ^ 12, X ^ (k - 1) ≤ C * (N X (2 * X)) ^ k := by
  exact dyadic_power_bound_general N hmono 2 2 (by decide) hbox k hk

end A266004

namespace A266004

/-- Passing from a sampled coordinate grid to the ambient box costs a constant
in the scale, depending only on its step. -/
theorem residue_box_scale {q t : ℕ} (hq : 0 < q) (ht : 2 * q ≤ t) :
    t ^ 12 ≤ (2 * q) ^ 12 * (t / q) ^ 12 := by
  have hm := Nat.mod_lt t hq
  have hd := Nat.mod_add_div t q
  have hs : 1 ≤ t / q := (Nat.le_div_iff_mul_le hq).2 (by omega)
  have hc : q ≤ q * (t / q) := by simpa using Nat.mul_le_mul_left q hs
  have h : t ≤ 2 * q * (t / q) := calc
    t ≤ q * (t / q) + q * (t / q) := by omega
    _ = _ := by ring
  simpa only [mul_pow] using Nat.pow_le_pow_left h 12


/-- Nearly full power-law growth persists when the coordinate grid is sampled
in one prescribed residue class modulo a fixed positive integer. -/
theorem dyadic_progression_power_bound (N : ℕ → ℕ → ℕ)
    (hmono : ∀ a b c d, a ≤ b → c ≤ d → N b c ≤ N a d)
    (q : ℕ) (hq : 0 < q)
    (hbox : ∀ t H : ℕ, 2*q ≤ t → 1 ≤ H →
      (∀ n ≤ 729*t^12, n.divisors.card ≤ H) →
      (t/q)^12 ≤ 2*H*N (510*t^12) (729*t^12))
    (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ X ≥ max (400*100^12) (510*(2*q)^12 + 1),
      X^(k-1) ≤ C*(N X (2*X))^k := by
  apply dyadic_power_bound_general N hmono (2*q) (2*(2*q)^12) (by positivity) _ k hk
  intro t H ht hH hd
  calc
    t^12 ≤ (2*q)^12 * (t/q)^12 := residue_box_scale hq ht
    _ ≤ (2*q)^12 * (2*H*N (510*t^12) (729*t^12)) :=
      Nat.mul_le_mul_left _ (hbox t H ht hH hd)
    _ = _ := by ring

end A266004

/-! Finite boxes with prescribed congruence classes for the signed (2,3,4) form. -/
namespace A266004

/-- In any interval of length at least `q*N`, the class `r` supplies `N` distinct values. -/
private theorem grid_in_interval (q N L W r : ℕ) (hq : 0 < q) (hW : q*N ≤ W) :
    ∃ G : Finset ℕ, G.card = N ∧ ∀ x ∈ G, L ≤ x ∧ x < L+W ∧ x ≡ r [MOD q] := by
  let d := (r + (q - L % q)) % q
  have hd : d < q := Nat.mod_lt _ hq
  have hL : L % q < q := Nat.mod_lt _ hq
  have align : L+d ≡ r [MOD q] := calc
    L+d ≡ L%q + (r + (q - L%q)) [MOD q] :=
      (Nat.mod_modEq L q).symm.add (Nat.mod_modEq _ _)
    _ = r+q := by omega
    _ ≡ r [MOD q] := by simp [Nat.ModEq]
  let f (i : ℕ) := L+d+q*i
  refine ⟨(Finset.range N).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (by
      intro i j eq
      apply Nat.eq_of_mul_eq_mul_left hq
      exact Nat.add_left_cancel eq), Finset.card_range]
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi' : i + 1 ≤ N := Finset.mem_range.mp hi
    have m := (Nat.mul_le_mul_left q hi').trans hW
    rw [Nat.mul_add, Nat.mul_one] at m
    refine ⟨by dsimp [f]; omega, by dsimp [f]; omega, ?_⟩
    exact ((Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl (L+d))).symm).trans align

private theorem grid_fits (t q e : ℕ) (he : e ≠ 0) : q*(t/q)^e ≤ t^e := calc
  _ ≤ q^e*(t/q)^e := Nat.mul_le_mul_right _ (Nat.le_self_pow he _)
  _ = (q*(t/q))^e := (mul_pow _ _ _).symm
  _ ≤ _ := Nat.pow_le_pow_left (by rw [mul_comm]; exact Nat.div_mul_le_self t q) e

/-- A subgrid of the counting box whose every triple gives the requested residue. -/
theorem residue_subgrid (q t a : ℕ) (hq : 0 < q) (_ht : 2*q ≤ t) :
    ∃ X Y Z : Finset ℕ, X.card=(t/q)^3 ∧ Y.card=(t/q)^4 ∧ Z.card=(t/q)^6 ∧
      (∀ x∈X, x<t^3) ∧ (∀ y∈Y, 8*t^4≤y ∧ y<9*t^4) ∧ (∀ z∈Z,z<t^6) ∧
      (∀ x∈X, ∀ y∈Y, ∀ z∈Z, (y^3 : ℕ) ≡ a+z^2+x^4 [MOD q]) := by
  obtain ⟨x₀,y₀,z₀,h⟩ := local_all a q hq
  obtain ⟨X,cX,hX⟩ := grid_in_interval q ((t/q)^3) 0 (t^3) x₀ hq (grid_fits _ _ _ (by decide))
  obtain ⟨Y,cY,hY⟩ := grid_in_interval q ((t/q)^4) (8*t^4) (t^4) y₀ hq (grid_fits _ _ _ (by decide))
  obtain ⟨Z,cZ,hZ⟩ := grid_in_interval q ((t/q)^6) 0 (t^6) z₀ hq (grid_fits _ _ _ (by decide))
  refine ⟨X,Y,Z,cX,cY,cZ,fun x hx => by simpa using (hX x hx).2.1,
    fun y hy => ⟨(hY y hy).1, by have := (hY y hy).2.1; omega⟩,
    fun z hz => by simpa using (hZ z hz).2.1, ?_⟩
  intro x hx y hy z hz
  exact ((hY y hy).2.2.pow 3).trans
    (h.trans ((((hZ z hz).2.2.pow 2).add_left a).add ((hX x hx).2.2.pow 4)).symm)

end A266004

/-! A finite counting bound for positive values of the signed (2,3,4) form. -/
namespace A266004
open Finset

/-- Distinct integers admitting a representation whose cube exceeds the target by at most 1/255 of the target. -/
noncomputable def representedWindow (P : ℕ → Prop) (L R : ℕ) : Finset ℕ := by
  classical
  exact (Icc L R).filter (fun n => P n ∧ ∃ x y z : ℕ, y^3 = n + z^2 + x^4 ∧ 255*y^3 ≤ 256*n)

theorem representedWindow_mono (P : ℕ → Prop) (a b c d : ℕ) (hab : a ≤ b) (hcd : c ≤ d) :
    (representedWindow P b c).card ≤ (representedWindow P a d).card := by
  classical
  apply card_le_card
  intro n hn
  simp only [representedWindow, mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hab.trans hn.1.1, hn.1.2.trans hcd⟩, hn.2⟩

private theorem abs_le_nat {v : ℤ} {B : ℕ} (hlo : -(B : ℤ) ≤ v) (hhi : v ≤ B) :
    v.natAbs ≤ B := by
  rcases le_total 0 v with h | h
  · have := Int.natAbs_of_nonneg h
    omega
  · have hn := Int.natAbs_of_nonneg (neg_nonneg.mpr h)
    rw [Int.natAbs_neg] at hn
    omega

private theorem pow_cast_inj (e : ℕ) (he : e ≠ 0) {a b : ℕ}
    (h : (a : ℤ)^e = (b : ℤ)^e) : a = b := by
  apply (Nat.pow_left_inj he).mp
  exact_mod_cast h

/-- Count exact values in one box in terms of a uniform divisor bound. -/
theorem represented_subgrid (P : ℕ → Prop) (s t H : ℕ) (hs : 2 ≤ s) (hH : 1 ≤ H)
    (hτ : ∀ n ≤ 729*t^12, n.divisors.card ≤ H)
    (X Y Z : Finset ℕ) (cx : X.card = s^3) (cy : Y.card = s^4) (cz : Z.card = s^6)
    (hbX : ∀ x ∈ X, x < t^3)
    (hbY : ∀ y ∈ Y, 8*t^4 ≤ y ∧ y < 9*t^4)
    (hbZ : ∀ z ∈ Z, z < t^6)
    (prop : ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, ∀ n : ℕ, y^3 = n + z^2 + x^4 → P n) :
    s^12 ≤ 2*H*(representedWindow P (510*t^12) (729*t^12)).card := by
  classical
  let C (x : ℕ) := Y.image (fun y : ℕ => (y : ℤ)^3 + (-(x : ℤ)^4))
  let U := X.biUnion C
  let S (u : ℤ) := Z.image (fun z : ℕ => u - (z : ℤ)^2)
  let V := U.biUnion S
  have bx {x : ℕ} (hx : x ∈ X) : (x : ℤ)^4 ≤ (t : ℤ)^12 := by
    have h : x ≤ t^3 := (hbX _ hx).le
    have h' : x^4 ≤ t^12 := calc
      _ ≤ (t^3)^4 := Nat.pow_le_pow_left h _
      _ = _ := by ring
    exact_mod_cast h'
  have by₃ {y : ℕ} (hy : y ∈ Y) :
      512*(t : ℤ)^12 ≤ (y : ℤ)^3 ∧ (y : ℤ)^3 ≤ 729*(t : ℤ)^12 := by
    obtain ⟨h, h'⟩ := hbY _ hy
    have lo := Nat.pow_le_pow_left h 3
    have hi := Nat.pow_le_pow_left h'.le 3
    change (8*t^4)^3 ≤ y^3 at lo
    change y^3 ≤ (9*t^4)^3 at hi
    have low : 512*t^12 ≤ y^3 := by convert lo using 1; ring
    have high : y^3 ≤ 729*t^12 := by convert hi using 1; ring
    exact ⟨by exact_mod_cast low, by exact_mod_cast high⟩
  have bz {z : ℕ} (hz : z ∈ Z) : (z : ℤ)^2 ≤ (t : ℤ)^12 := by
    have h : z ≤ t^6 := (hbZ _ hz).le
    have h' : z^2 ≤ t^12 := calc
      _ ≤ (t^6)^2 := Nat.pow_le_pow_left h _
      _ = _ := by ring
    exact_mod_cast h'
  have cu (x : ℕ) : (C x).card = s^4 := by
    rw [show (C x).card = Y.card from card_image_of_injective _ (by
      intro a b h
      exact pow_cast_inj 3 (by decide) (add_right_cancel h)), cy]
  have cs (u : ℤ) : (S u).card = s^6 := by
    rw [show (S u).card = Z.card from card_image_of_injective _ (by
      intro a b h
      exact pow_cast_inj 2 (by decide) (sub_right_inj.mp h)), cz]
  have bu {u : ℤ} (hu : u ∈ U) :
      511*(t : ℤ)^12 ≤ u ∧ u ≤ 729*(t : ℤ)^12 := by
    obtain ⟨x,hx,h⟩ := mem_biUnion.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have ⟨ly,ry⟩ := by₃ hy
    have hx' := bx hx
    have hx0 : 0 ≤ (x : ℤ)^4 := by positivity
    constructor <;> linarith
  have e₁ := union_energy X C (s^4) H (fun x _ => cu x) (by
    intro x hx x' hx' hne
    have hne' : -(x : ℤ)^4 ≠ -(x' : ℤ)^4 :=
      fun hh => hne (pow_cast_inj 4 (by decide) (neg_inj.mp hh))
    apply (cube_inter_le Y _ _ hne').trans
    apply hτ
    apply abs_le_nat <;> push_cast <;>
      linarith [bx hx, bx hx', show 0 ≤ (x : ℤ)^4 by positivity,
        show 0 ≤ (x' : ℤ)^4 by positivity, show 0 ≤ (t : ℤ)^12 by positivity])
  have e₂ := union_energy U S (s^6) H (fun u _ => cs u) (by
    intro u hu v hv hne
    apply (square_inter_le Z _ _ hne).trans
    apply hτ
    apply abs_le_nat <;> push_cast <;>
      linarith [(bu hu).1, (bu hu).2, (bu hv).1, (bu hv).2,
        show 0 ≤ (t : ℤ)^12 by positivity])
  rw [cx] at e₁
  have count : s^12 ≤ 2*H*V.card := two_stage_energy hs hH e₁ e₂
  have incl {v : ℤ} (hv : v ∈ V) :
      0 ≤ v ∧ v.toNat ∈ representedWindow P (510*t^12) (729*t^12) := by
    obtain ⟨u,hu,h⟩ := mem_biUnion.mp hv
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    have ⟨lu,ru⟩ := bu hu
    have l : 510*(t : ℤ)^12 ≤ u-(z : ℤ)^2 := by linarith [bz hz]
    have r : u-(z : ℤ)^2 ≤ 729*(t : ℤ)^12 := by linarith [sq_nonneg (z : ℤ)]
    have pos : 0 ≤ u-(z : ℤ)^2 := by linarith [show 0 ≤ (t : ℤ)^12 by positivity]
    refine ⟨pos, ?_⟩
    have back := Int.toNat_of_nonneg pos
    simp only [representedWindow, mem_filter, mem_Icc]
    constructor
    · rw [← back] at l r
      exact ⟨by exact_mod_cast l, by exact_mod_cast r⟩
    · obtain ⟨x,hx,h⟩ := mem_biUnion.mp hu
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      have eqn : y^3 = ((y : ℤ)^3 + (-(x : ℤ)^4) - (z : ℤ)^2).toNat + z^2 + x^4 := by
        exact_mod_cast (by linarith : (y : ℤ)^3 =
        (((y : ℤ)^3 + (-(x : ℤ)^4) - (z : ℤ)^2).toNat : ℤ) + (z : ℤ)^2 + (x : ℤ)^4)
      have hx' : x^4 ≤ t^12 := by exact_mod_cast bx hx
      have hz' : z^2 ≤ t^12 := by exact_mod_cast bz hz
      rw [← back] at l
      have hn : 510*t^12 ≤ ((y : ℤ)^3 + (-(x : ℤ)^4) - (z : ℤ)^2).toNat := by exact_mod_cast l
      exact ⟨prop _ hx _ hy _ hz _ eqn, x, y, z, eqn, by omega⟩
  apply count.trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn Int.toNat (fun v hv => (incl hv).2)
  intro v hv w hw heq
  have h₁ := Int.toNat_of_nonneg (incl hv).1
  have h₂ := Int.toNat_of_nonneg (incl hw).1
  omega

end A266004

/-!
# Real exponents for the A266004 counting bound

A lower bound in integer powers for each positive integer `k` yields a
lower bound with exponent `1 - ε` for each positive real `ε`.
-/
namespace A266004

/-- Convert uniform integer power inequalities into a real-power lower bound. -/
theorem real_power_lower_bound (F : ℕ → ℕ) (X₀ : ℕ) (hX₀ : 0 < X₀)
    (hp : ∀ k : ℕ, 0 < k → ∃ C : ℕ, 0 < C ∧ ∀ X ≥ X₀,
      X ^ (k - 1) ≤ C * (F X) ^ k) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ X ≥ X₀, c * (X : ℝ) ^ (1 - ε) ≤ (F X : ℝ) := by
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC, hc⟩ := hp (j + 1) (Nat.succ_pos _)
  have hCr : (0 : ℝ) < C := by exact_mod_cast hC
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hCr, ?_⟩
  intro X hX
  have hXr : (1 : ℝ) ≤ X := by exact_mod_cast (hX₀.trans_le hX)
  have hnat : X ^ j ≤ (C * F X) ^ (j + 1) := by
    calc
      X ^ j ≤ C * (F X) ^ (j + 1) := hc X hX
      _ ≤ C ^ (j + 1) * (F X) ^ (j + 1) := Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.succ_ne_zero _) C)
      _ = (C * F X) ^ (j + 1) := (mul_pow _ _ _).symm
  have hexp : (1 - ε) * ((j + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < j + 1)).mp hj
    push_cast
    linarith
  have hr : (X : ℝ) ^ (1 - ε) ≤ (C : ℝ) * (F X : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := j + 1) (Nat.succ_ne_zero _) (by positivity)
    calc
      ((X : ℝ) ^ (1 - ε)) ^ (j + 1) = (X : ℝ) ^ ((1 - ε) * ((j + 1 : ℕ) : ℝ)) :=
        (Real.rpow_mul_natCast (by positivity) _ _).symm
      _ ≤ (X : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le hXr hexp
      _ = (X : ℝ) ^ j := Real.rpow_natCast _ _
      _ ≤ ((C : ℝ) * (F X : ℝ)) ^ (j + 1) := by exact_mod_cast hnat
  calc
    (C : ℝ)⁻¹ * (X : ℝ) ^ (1 - ε) = (X : ℝ) ^ (1 - ε) / C := by rw [div_eq_inv_mul]
    _ ≤ (F X : ℝ) := (div_le_iff₀ hCr).mpr (by simpa [mul_comm] using hr)

end A266004

namespace A266004

/-- Count distinct integers in a prescribed residue class with a witness satisfying 255*y³ ≤ 256*n. -/
noncomputable def progressionCount (q a L R : ℕ) : ℕ :=
  (representedWindow (fun n => n ≡ a [MOD q]) L R).card

theorem progression_box (q a t H : ℕ) (hq : 0 < q) (ht : 2*q ≤ t)
    (hH : 1 ≤ H) (hτ : ∀ n ≤ 729*t^12, n.divisors.card ≤ H) :
    (t/q)^12 ≤ 2*H*progressionCount q a (510*t^12) (729*t^12) := by
  obtain ⟨X,Y,Z,cx,cy,cz,hx,hy,hz,hres⟩ := residue_subgrid q t a hq ht
  apply represented_subgrid _ (t/q) t H ((Nat.le_div_iff_mul_le hq).mpr ht) hH hτ
    X Y Z cx cy cz hx hy hz
  intro x hx y hy z hz n eqn
  have h := hres x hx y hy z hz
  rw [eqn] at h
  exact Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ h)

/-- Integer-power form of the near-linear lower bound at every sufficiently large scale. -/
theorem progression_density_power (q a k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ X ≥ max (400*100^12) (510*(2*q)^12 + 1),
      X^(k-1) ≤ C*(progressionCount q a X (2*X))^k :=
  dyadic_progression_power_bound (progressionCount q a) (representedWindow_mono _)
    q hq (fun t H => progression_box q a t H hq) k hk

/-- For fixed modulus and exponent, the constant works for all its residue classes. -/
theorem uniform_progression_density_power (q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ a < q, ∀ X ≥ max (400*100^12) (510*(2*q)^12 + 1),
      X^(k-1) ≤ C*(progressionCount q a X (2*X))^k := by
  classical
  choose c hc h using fun a => progression_density_power q a k hq hk
  let C := (Finset.range q).sup c
  have hcC {a : ℕ} (ha : a < q) : c a ≤ C := Finset.le_sup (Finset.mem_range.mpr ha)
  exact ⟨C, (hc 0).trans_le (hcC hq), fun a ha X hX =>
    (h a X hX).trans (Nat.mul_le_mul_right _ (hcC ha))⟩

/-- For each positive modulus and ε, a single positive constant works for every residue.
Only exact bounded-witness representations are counted, once per represented integer. -/
theorem progression_density (q : ℕ) (hq : 0 < q) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ a < q, ∀ X : ℕ, max (400*100^12) (510*(2*q)^12 + 1) ≤ X →
      c * (X : ℝ)^(1-ε) ≤ (progressionCount q a X (2*X) : ℝ) := by
  classical
  let B : ℕ := max (400*100^12) (510*(2*q)^12 + 1)
  have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < (400*100^12 : ℕ)) (le_max_left _ _)
  choose c hc h using fun a : ℕ =>
    real_power_lower_bound (fun X => progressionCount q a X (2*X)) B hB
      (fun k hk => progression_density_power q a k hq hk) ε hε
  have hr : (Finset.range q).Nonempty := Finset.nonempty_range_iff.mpr hq.ne'
  refine ⟨(Finset.range q).inf' hr c, (Finset.lt_inf'_iff hr).mpr (fun i _ => hc i), ?_⟩
  intro a ha X hX
  exact (mul_le_mul_of_nonneg_right (Finset.inf'_le c (Finset.mem_range.mpr ha))
    (Real.rpow_nonneg (Nat.cast_nonneg X) _)).trans (h a X hX)

end A266004

#print axioms A266004.progression_density

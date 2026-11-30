import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-!
# OEIS A266004: local solutions and gaps in each residue class

The target set consists of the natural numbers M with y³ = M + z² + x⁴
for some natural x, y, z. The three audited results at the end concern a
forward gap, solvability modulo every positive integer, and a forward gap
with a prescribed residue. The conjecture of representation for every
positive integer remains open in this file.

Reference: https://oeis.org/A266004
Local background: Keith Conrad, https://mathoverflow.net/a/134388 (2013).
Checked with Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
-/

namespace A266004

/-- A last value at or below a threshold before the first strict crossing.
Monotonicity of the function is unnecessary. -/
private theorem crossing (f : ℕ → ℕ) {m B : ℕ} (hzero : f 0 ≤ m) (hB : m < f B) :
    ∃ a < B, f a ≤ m ∧ m < f (a + 1) := by
  classical
  have hex : ∃ k, m < f k := ⟨B, hB⟩
  let k := Nat.find hex
  have hk : m < f k := Nat.find_spec hex
  have hle : k ≤ B := Nat.find_min' hex hB
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz] at hk
    omega
  let a := k - 1
  have hnext : a + 1 = k := by dsimp [a]; omega
  have ha : a < Nat.find hex := by change a < k; omega
  have hlow := Nat.find_min hex ha
  exact ⟨a, by omega, by omega, by simpa only [hnext] using hk⟩

/-- Every interval [n, n + 32 t³) with 0 ≤ n ≤ t¹² and 0 < t
contains a natural number y³ − z² − x⁴. The additive statement
avoids truncated subtraction. -/
theorem gap {n t : ℕ} (ht : 0 < t) (hn : n ≤ t ^ 12) :
    ∃ y z x e : ℕ, y ^ 3 = n + z ^ 2 + x ^ 4 + e ∧ e < 32 * t ^ 3 := by
  by_cases hzero : n = 0
  · subst n
    exact ⟨0, 0, 0, 0, by decide, Nat.mul_pos (by decide) (Nat.pow_pos ht)⟩
  have hcube : n - 1 < (t ^ 4) ^ 3 := by
    rw [← pow_mul]
    change n - 1 < t ^ 12
    omega
  obtain ⟨a, ha, hbelow, habove⟩ := crossing (fun k => k ^ 3) (m := n - 1) (B := t ^ 4) (by simp) hcube
  change a ^ 3 ≤ n - 1 at hbelow
  change n - 1 < (a + 1) ^ 3 at habove
  have halow : a ^ 3 < n := by omega
  let d := (a + 1) ^ 3 - n
  have hd : n + d = (a + 1) ^ 3 := by dsimp [d]; omega
  have ha2 : (a + 1) ^ 2 ≤ (t ^ 4) ^ 2 := by
    exact Nat.pow_le_pow_left (by omega) _
  have hdsmall : d < 3 * (a + 1) ^ 2 := by
    nlinarith only [hd, halow, Nat.zero_le a]
  have hsquare : d < (2 * t ^ 4) ^ 2 := by
    nlinarith only [hdsmall, ha2, Nat.zero_le ((t ^ 4) ^ 2)]
  obtain ⟨z, hz, hzlow, hzhigh⟩ := crossing (fun k => k ^ 2) (m := d) (B := 2 * t ^ 4) (by simp) hsquare
  change z ^ 2 ≤ d at hzlow
  change d < (z + 1) ^ 2 at hzhigh
  let r := d - z ^ 2
  have hr : z ^ 2 + r = d := by dsimp [r]; omega
  have hrsmall : r < 4 * t ^ 4 := by
    have hlinear : r < 2 * z + 1 := by nlinarith only [hr, hzhigh]
    omega
  have hfourth : r < (2 * t) ^ 4 := by
    nlinarith only [hrsmall, Nat.zero_le (t ^ 4)]
  obtain ⟨x, hx, hxlow, hxhigh⟩ := crossing (fun k => k ^ 4) (m := r) (B := 2 * t) (by simp) hfourth
  change x ^ 4 ≤ r at hxlow
  change r < (x + 1) ^ 4 at hxhigh
  let e := r - x ^ 4
  have he : x ^ 4 + e = r := by dsimp [e]; omega
  have hx3 : (x + 1) ^ 3 ≤ (2 * t) ^ 3 := by
    exact Nat.pow_le_pow_left (by omega) _
  have he' : e < 4 * (x + 1) ^ 3 := by
    nlinarith only [he, hxhigh, Nat.zero_le x, Nat.zero_le (x ^ 2)]
  exact ⟨a + 1, z, x, e, by omega, by nlinarith only [he', hx3]⟩

end A266004

open Finset
open scoped Pointwise

namespace A266004Local

private def powers (p d : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.image (fun x : ZMod p => x ^ d)

private theorem zero_in_powers {p d : ℕ} [Fact p.Prime] (hd : 0 < d) :
    (0 : ZMod p) ∈ powers p d := by
  exact mem_image.mpr ⟨0, mem_univ _, zero_pow hd.ne'⟩

/-- Bound each nonzero fiber by the degree of the power map. -/
private theorem power_bound {p d : ℕ} [Fact p.Prime] (hd : 0 < d) :
    p - 1 ≤ d * ((powers p d).card - 1) := by
  classical
  let D : Finset (ZMod p) := univ.erase 0
  let V := (powers p d).erase 0
  have maps : ∀ x ∈ D, x ^ d ∈ V := by
    intro x hx
    exact mem_erase.mpr ⟨pow_ne_zero _ (mem_erase.mp hx).1, mem_image.mpr ⟨x, mem_univ _, rfl⟩⟩
  have bound : ∀ a ∈ V, (D.filter (fun x => x ^ d = a)).card ≤ d := by
    intro a _
    have incl : D.filter (fun x => x ^ d = a) ⊆ (Polynomial.nthRoots d a).toFinset := by
      intro x hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hd).mpr (mem_filter.mp hx).2)
    exact (card_le_card incl).trans <| (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hb := card_le_mul_card_image_of_maps_to maps d bound
  simpa [D, V, card_erase_of_mem (zero_in_powers hd), ZMod.card] using hb

/-- Each residue modulo a prime is a cube minus a fourth power and a square. -/
theorem prime_seed {p : ℕ} (hp : p.Prime) (t : ZMod p) :
    ∃ x y z : ZMod p, y ^ 3 = x ^ 4 + z ^ 2 + t := by
  let : Fact p.Prime := ⟨hp⟩
  let A := powers p 4
  let B := powers p 2
  let C := powers p 3
  have hA : A.Nonempty := ⟨0, zero_in_powers (by decide)⟩
  have hB : B.Nonempty := ⟨0, zero_in_powers (by decide)⟩
  have hC : C.Nonempty := ⟨0, zero_in_powers (by decide)⟩
  have hneg : (-C).Nonempty := ⟨-0, Finset.neg_mem_neg (zero_in_powers (by decide : 0 < 3))⟩
  have b4 : p - 1 ≤ 4 * (A.card - 1) := power_bound (by decide)
  have b2 : p - 1 ≤ 2 * (B.card - 1) := power_bound (by decide)
  have b3 : p - 1 ≤ 3 * (C.card - 1) := power_bound (by decide)
  have cd1 := ZMod.cauchy_davenport hp hA hB
  have cd2 := ZMod.cauchy_davenport hp (hA.add hB) hneg
  rw [Finset.card_neg] at cd2
  have hposA := hA.card_pos
  have hposB := hB.card_pos
  have hposC := hC.card_pos
  have hc : (A+B+(-C)).card = Fintype.card (ZMod p) := by
    have up := card_le_univ (A+B+(-C))
    rw [ZMod.card] at up ⊢
    have := hp.two_le
    omega
  have hm : -t ∈ A+B+(-C) := (Finset.eq_univ_of_card _ hc).symm ▸ mem_univ _
  obtain ⟨s,hs,v,hv,e⟩ := mem_add.mp hm
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hs
  obtain ⟨c,hc',rfl⟩ := Finset.mem_neg.mp hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨z,_,rfl⟩ := mem_image.mp hb
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc'
  exact ⟨x,y,z,by linear_combination -e⟩

/-- One derivative is nonzero, so one coordinate can be lifted at every prime. -/
theorem nonsingular_seed {p : ℕ} (hp : p.Prime) (t : ZMod p) :
    ∃ x y z : ZMod p, y^3 = x^4 + z^2 + t ∧
      (4*x^3 ≠ 0 ∨ 3*y^2 ≠ 0 ∨ 2*z ≠ 0) := by
  by_cases h2 : p = 2
  · subst p
    exact (by decide : ∀ t : ZMod 2, ∃ x y z : ZMod 2,
      y^3 = x^4 + z^2 + t ∧ (4*x^3 ≠ 0 ∨ 3*y^2 ≠ 0 ∨ 2*z ≠ 0)) t
  by_cases h3 : p = 3
  · subst p
    exact (by decide : ∀ t : ZMod 3, ∃ x y z : ZMod 3,
      y^3 = x^4 + z^2 + t ∧ (4*x^3 ≠ 0 ∨ 3*y^2 ≠ 0 ∨ 2*z ≠ 0)) t
  let : Fact p.Prime := ⟨hp⟩
  have pge : 4 < p := by
    have h := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have nz (k : ℕ) (hk : 0 < k) (hlt : k < p) : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk hlt
  have n2 : (2 : ZMod p) ≠ 0 := nz 2 (by decide) (by omega)
  have n3 : (3 : ZMod p) ≠ 0 := nz 3 (by decide) (by omega)
  have n4 : (4 : ZMod p) ≠ 0 := nz 4 (by decide) pge
  by_cases ht : t = 0
  · subst t
    exact ⟨0, 1, 1, by simp, Or.inr (Or.inr (by simpa using n2))⟩
  obtain ⟨x,y,z,e⟩ := prime_seed hp t
  refine ⟨x,y,z,e,?_⟩
  by_contra! bad
  have hx : x = 0 := by simpa [n4] using bad.1
  have hy : y = 0 := by simpa [n3] using bad.2.1
  have hz : z = 0 := by simpa [n2] using bad.2.2
  exact ht (by simpa [hx,hy,hz] using e.symm)

end A266004Local

namespace A266004

private def residual (a x y z : ℤ) := y^3 - x^4 - z^2 - a
private def slope (x y z i j k : ℤ) := 3*y^2*j - 4*x^3*i - 2*z*k

private theorem taylor (a x y z i j k h : ℤ) :
    ∃ u : ℤ, residual a (x+h*i) (y+h*j) (z+h*k) =
      residual a x y z + h * slope x y z i j k + h^2*u := by
  refine ⟨3*y*j^2 + h*j^3 - 6*x^2*i^2 - 4*h*x*i^3 - h^2*i^4 - k^2, ?_⟩
  unfold residual slope
  ring

private theorem lift_step {p : ℕ} [Fact p.Prime] (a x y z i j k d : ℤ)
    (hp : (p : ℤ) ∣ d) (h : d ∣ residual a x y z)
    (hs : (slope x y z i j k : ZMod p) ≠ 0) :
    ∃ X Y Z : ℤ, d * p ∣ residual a X Y Z ∧ (slope X Y Z i j k : ZMod p) ≠ 0 := by
  obtain ⟨b, hb⟩ := h
  let D := slope x y z i j k
  let c : ℤ := ((-(b : ZMod p) / (D : ZMod p)).val : ℕ)
  have hc : (c : ZMod p) = -(b : ZMod p) / (D : ZMod p) := by
    simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hzero : ((b + c*D : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hc, div_mul_cancel₀ _ hs, add_neg_cancel]
  obtain ⟨w, hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  obtain ⟨s, hds⟩ := hp
  obtain ⟨u, hu⟩ := taylor a x y z i j k (d*c)
  refine ⟨x+d*c*i, y+d*c*j, z+d*c*k, ?_, ?_⟩
  · refine ⟨w + s*c^2*u, ?_⟩
    rw [hu, hb]
    change d*b + d*c*D + (d*c)^2*u = _
    calc
      _ = d*(b+c*D) + d*d*c^2*u := by ring
      _ = _ := by rw [hw, hds]; ring
  · have hdp := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr (Dvd.intro s hds.symm)
    simpa [slope, hdp] using hs

theorem prime_powers_from_seed {p : ℕ} (hp : p.Prime) (a : ℕ)
    (seed : ∃ x y z : ZMod p, y^3 = x^4 + z^2 + a ∧
      (4*x^3 ≠ 0 ∨ 3*y^2 ≠ 0 ∨ 2*z ≠ 0)) (k : ℕ) :
    ∃ x y z : ℕ, y^3 ≡ a + z^2 + x^4 [MOD p^k] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,z,heq,hn⟩ := seed
  have hinit : (p : ℤ) ∣ residual a x.val y.val z.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [residual, heq]
    ring
  have hdir : ∃ i j l : ℤ, (slope x.val y.val z.val i j l : ZMod p) ≠ 0 := by
    rcases hn with hx | hy | hz
    · exact ⟨1,0,0,by simpa [slope] using hx⟩
    · exact ⟨0,1,0,by simpa [slope] using hy⟩
    · exact ⟨0,0,1,by simpa [slope] using hz⟩
  obtain ⟨i,j,l,hdir⟩ := hdir
  have allPow (k : ℕ) : ∃ X Y Z : ℤ, (p:ℤ)^(k+1) ∣ residual a X Y Z ∧
      (slope X Y Z i j l : ZMod p) ≠ 0 := by
    induction k with
    | zero => exact ⟨x.val,y.val,z.val,by simpa using hinit,hdir⟩
    | succ k ih =>
      obtain ⟨X,Y,Z,hv,hd⟩ := ih
      simpa only [← pow_succ] using lift_step a X Y Z i j l ((p:ℤ)^(k+1))
        (dvd_pow_self _ (by omega)) hv hd
  cases k with
  | zero => exact ⟨0,0,0,by simp [Nat.ModEq]; omega⟩
  | succ k =>
    let m := p^(k+1)
    have : NeZero m := ⟨pow_ne_zero _ hp.ne_zero⟩
    obtain ⟨X,Y,Z,hv,_⟩ := allPow k
    have hv' : (m:ℤ) ∣ residual a X Y Z := by simpa [m] using hv
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr hv'
    simp [residual] at h0
    refine ⟨(X : ZMod m).val, (Y : ZMod m).val, (Z : ZMod m).val, ?_⟩
    apply (ZMod.natCast_eq_natCast_iff _ _ m).mp
    push_cast
    simp only [ZMod.natCast_zmod_val]
    rw [← sub_eq_zero]
    convert h0 using 1
    ring

end A266004

namespace A266004

private theorem combineCoordinates {m a b x y z x' y' z' : ℕ}
    (hx : x ≡ x' [MOD m]) (hy : y ≡ y' [MOD m]) (hz : z ≡ z' [MOD m])
    (h : y' ^ 3 ≡ a + z' ^ 2 + b * x' ^ 4 [MOD m]) :
    y ^ 3 ≡ a + z ^ 2 + b * x ^ 4 [MOD m] :=
  (hy.pow 3).trans (h.trans (((hz.pow 2).add_left a).add ((hx.pow 4).mul_left b)).symm)

private theorem fromPrimePowers (a b : ℕ)
    (localSol : ∀ p k : ℕ, p.Prime →
      ∃ x y z : ℕ, y ^ 3 ≡ a + z ^ 2 + b * x ^ 4 [MOD p ^ k]) :
    ∀ q : ℕ, 0 < q → ∃ x y z : ℕ, y ^ 3 ≡ a + z ^ 2 + b * x ^ 4 [MOD q] := by
  refine Nat.recOnPrimeCoprime (motive := fun q => 0 < q →
    ∃ x y z : ℕ, y ^ 3 ≡ a + z ^ 2 + b * x ^ 4 [MOD q]) ?_ ?_ ?_
  · intro h
    exact (Nat.lt_irrefl 0 h).elim
  · intro p k hp _
    exact localSol p k hp
  · intro m n hm hn hcop hmSol hnSol _
    obtain ⟨xm, ym, zm, hM⟩ := hmSol (by omega)
    obtain ⟨xn, yn, zn, hN⟩ := hnSol (by omega)
    obtain ⟨x, hxm, hxn⟩ := Nat.chineseRemainder hcop xm xn
    obtain ⟨y, hym, hyn⟩ := Nat.chineseRemainder hcop ym yn
    obtain ⟨z, hzm, hzn⟩ := Nat.chineseRemainder hcop zm zn
    exact ⟨x, y, z, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
      ⟨combineCoordinates hxm hym hzm hM, combineCoordinates hxn hyn hzn hN⟩⟩

theorem crt_three (a : ℕ)
    (localSol : ∀ p k : ℕ, p.Prime →
      ∃ x y z : ℕ, y ^ 3 ≡ a + z ^ 2 + x ^ 4 [MOD p ^ k]) :
    ∀ q : ℕ, 0 < q → ∃ x y z : ℕ, y ^ 3 ≡ a + z ^ 2 + x ^ 4 [MOD q] := by
  simpa only [one_mul] using fromPrimePowers a 1 (by simpa only [one_mul] using localSol)

theorem crt_two (a : ℕ)
    (localSol : ∀ p k : ℕ, p.Prime →
      ∃ y z : ℕ, y ^ 3 ≡ a + z ^ 2 [MOD p ^ k]) :
    ∀ q : ℕ, 0 < q → ∃ y z : ℕ, y ^ 3 ≡ a + z ^ 2 [MOD q] := by
  intro q hq
  obtain ⟨_, y, z, h⟩ := fromPrimePowers a 0 (fun p k hp => by
    obtain ⟨y, z, h⟩ := localSol p k hp
    exact ⟨0, y, z, by simpa only [zero_mul, add_zero] using h⟩) q hq
  exact ⟨y, z, by simpa only [zero_mul, add_zero] using h⟩

end A266004

namespace A266004Progression

private theorem crossing (f : ℕ → ℕ) {m B : ℕ} (hzero : f 0 ≤ m) (hB : m < f B) :
    ∃ j < B, f j ≤ m ∧ m < f (j + 1) := by
  classical
  have hex : ∃ k, m < f k := ⟨B, hB⟩
  let k := Nat.find hex
  have hk : m < f k := Nat.find_spec hex
  have hle : k ≤ B := Nat.find_min' hex hB
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz] at hk
    omega
  let j := k - 1
  have hnext : j + 1 = k := by dsimp [j]; omega
  have hj : j < Nat.find hex := by change j < k; omega
  have hlow := Nat.find_min hex hj
  exact ⟨j, by omega, by omega, by simpa only [hnext] using hk⟩

private theorem upperCube {q t n y₀ z₀ : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hn : n ≤ t^12) (hy₀ : y₀ < q) (hz₀ : z₀ < q) :
    ∃ j, n + z₀^2 ≤ (y₀ + q*j)^3 ∧
      (y₀ + q*j)^3 ≤ n + z₀^2 + 3*q*(3*q*t^4)^2 := by
  let f := fun j : ℕ => (y₀ + q*j)^3
  have ht4 : 1 ≤ t^4 := pow_pos ht _
  have hq1 : 1 ≤ q := hq
  have hq4 : t^4 ≤ q*t^4 := by simpa using Nat.mul_le_mul_right (t^4) hq1
  have hq5 : q ≤ q*t^4 := by simpa using Nat.mul_le_mul_left q ht4
  have hz2 : z₀^2 ≤ q^2 := Nat.pow_le_pow_left hz₀.le 2
  have hfinish : n + z₀^2 ≤ f (t^4+1) := by
    have h1 : t^4 + q ≤ y₀ + q*(t^4+1) := by rw [Nat.mul_add]; omega
    have h2 := Nat.pow_le_pow_left h1 3
    have h3 : q^2 ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
    dsimp [f]
    nlinarith only [hn, hz2, h2, h3, Nat.zero_le (t^8*q), Nat.zero_le (t^4*q^2)]
  classical
  have hex : ∃ j, n + z₀^2 ≤ f j := ⟨_, hfinish⟩
  obtain ⟨j,hj,hjmin⟩ : ∃ j, n + z₀^2 ≤ f j ∧ ∀ i < j, ¬ n + z₀^2 ≤ f i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hi => Nat.find_min hex hi⟩
  have hjle : j ≤ t^4+1 := by
    by_contra! h
    exact hjmin _ h hfinish
  have hybound : y₀ + q*j ≤ 3*q*t^4 := by
    have hmul := Nat.mul_le_mul_left q hjle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    nlinarith only [hmul, hq5, hy₀]
  refine ⟨j, hj, ?_⟩
  have hb := Nat.pow_le_pow_left hybound 2
  have hb' := Nat.mul_le_mul_left (3*q) hb
  cases j with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero] at *
    have h := Nat.mul_le_mul_right (y₀^2) hy₀.le
    nlinarith only [h, hb', Nat.zero_le (q*y₀^2), Nat.zero_le n, Nat.zero_le (z₀^2)]
  | succ j =>
    have hprev := hjmin j (Nat.lt_succ_self j)
    change ¬ n + z₀^2 ≤ (y₀ + q*j)^3 at hprev
    have hstep : (y₀ + q*j.succ)^3 ≤ (y₀+q*j)^3 + 3*q*(y₀+q*j.succ)^2 := by
      rw [Nat.mul_succ]
      nlinarith only [Nat.zero_le (q^3), Nat.zero_le (q^2*(y₀+q*j))]
    simp only [Nat.succ_eq_add_one] at hstep
    omega

private theorem cube_square_approx {q t n y₀ z₀ : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hn : n ≤ t^12) (hy₀ : y₀ < q) (hz₀ : z₀ < q) :
    ∃ y z r : ℕ, y^3 = n + z^2 + r ∧ r < (q*(2*t))^4 ∧
      y ≡ y₀ [MOD q] ∧ z ≡ z₀ [MOD q] := by
  obtain ⟨j, hlo, hhi⟩ := upperCube hq ht hn hy₀ hz₀
  let y := y₀ + q*j
  let d := y^3 - n
  have hd : y^3 = n + d := by dsimp [d,y]; omega
  have hzstart : z₀^2 ≤ d := by dsimp [d,y]; omega
  have hq1 : 1 ≤ q := hq
  have ht4 : 1 ≤ t^4 := pow_pos ht _
  have ht8 : 1 ≤ t^8 := pow_pos ht _
  have hz2 := Nat.pow_le_pow_left hz₀.le 2
  have hq2 : q^2 ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
  have hq3 : q^3 ≤ q^4 := Nat.pow_le_pow_right hq (by decide)
  have hqt := Nat.mul_le_mul_left (q^2) ht8
  have hqt' := Nat.mul_le_mul_right (t^8) hq3
  have hqt'' := Nat.mul_le_mul_right (t^8) hq2
  have hdsmall : d < (6*q^2*t^4)^2 := by
    change y^3 ≤ n + z₀^2 + 3*q*(3*q*t^4)^2 at hhi
    nlinarith only [hd, hhi, hz2, hqt, hqt', hqt'', (show 0 < q^4*t^8 by positivity)]
  have hzbig : d < (z₀ + q*(6*q*t^4))^2 := by
    apply lt_of_lt_of_le hdsmall
    apply Nat.pow_le_pow_left
    nlinarith only [Nat.zero_le z₀]
  obtain ⟨l, hl, hzlo, hzhi⟩ := crossing (fun l => (z₀+q*l)^2) (by simpa using hzstart) hzbig
  let z := z₀ + q*l
  change z^2 ≤ d at hzlo
  have hnext : z₀ + q*(l+1) = z+q := by dsimp [z]; ring
  change d < (z₀+q*(l+1))^2 at hzhi
  rw [hnext] at hzhi
  have hzbound : z < 6*q^2*t^4 := by
    by_contra! h
    exact hdsmall.not_ge ((Nat.pow_le_pow_left h 2).trans hzlo)
  let r := d - z^2
  have hr : d = z^2 + r := by dsimp [r]; omega
  have hqt4 := Nat.mul_le_mul_left (q^2) ht4
  have hqt4' := Nat.mul_le_mul_right (t^4) hq2
  have hqt4'' := Nat.mul_le_mul_right (t^4) hq3
  have hrsmall : r < (q*(2*t))^4 := by
    have hzprod := Nat.mul_le_mul_left (2*q) hzbound.le
    nlinarith only [hr, hzhi, hzprod, hqt4, hqt4', hqt4'', (show 0 < q^4*t^4 by positivity)]
  exact ⟨y, z, r, by omega, hrsmall, by simp [Nat.ModEq, y, Nat.add_mod],
    by simp [Nat.ModEq, z, Nat.add_mod]⟩

/-- Preserve all three specified variable residues. -/
theorem progression_gap_seeded {q t n a x₀ y₀ z₀ : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hn : n + x₀^4 ≤ t^12) (hx₀ : x₀ < q) (hy₀ : y₀ < q) (hz₀ : z₀ < q)
    (hseed : y₀^3 ≡ a + z₀^2 + x₀^4 [MOD q]) :
    ∃ M x y z : ℕ, n ≤ M ∧ M < n + 256*q^4*t^3 ∧ M ≡ a [MOD q] ∧
      y^3 = M + z^2 + x^4 ∧ x ≡ x₀ [MOD q] ∧ y ≡ y₀ [MOD q] ∧ z ≡ z₀ [MOD q] := by
  obtain ⟨y,z,r,hyc,hr,hy,hz⟩ := cube_square_approx hq ht hn hy₀ hz₀
  have ht4 : 1 ≤ t^4 := pow_pos ht _
  have hqt := Nat.mul_le_mul_left (q^4) ht4
  have hx4 := Nat.pow_le_pow_left hx₀.le 4
  have hlimit : (r + x₀^4) < (x₀ + q*(3*t))^4 := by
    have h := Nat.pow_le_pow_left (show q*(3*t) ≤ x₀+q*(3*t) by omega) 4
    nlinarith only [hr, hx4, hqt, h, (show 0 < q^4*t^4 by positivity)]
  obtain ⟨k, hk, hxlo, hxhi⟩ := crossing (fun k => (x₀+q*k)^4) (m := r+x₀^4)
    (by simp) hlimit
  let x := x₀ + q*k
  let e := r + x₀^4 - x^4
  change x^4 ≤ r+x₀^4 at hxlo
  have he : r+x₀^4 = x^4 + e := by dsimp [e]; omega
  have hdelta : (x+q)^4 ≤ x^4 + 4*q*(x+q)^3 := by
    nlinarith only [Nat.zero_le (q^2*x^2), Nat.zero_le (q^3*x), Nat.zero_le (q^4)]
  have hxnext : x₀+q*(k+1) = x+q := by dsimp [x]; ring
  change r+x₀^4 < (x₀+q*(k+1))^4 at hxhi
  rw [hxnext] at hxhi
  have hstep : x+q ≤ 4*q*t := by
    rw [← hxnext]
    have h1 := Nat.mul_le_mul_left q hk
    have h2 : q ≤ q*t := by simpa using Nat.mul_le_mul_left q ht
    nlinarith only [hx₀, h1, h2]
  have hstep' := Nat.mul_le_mul_left (4*q) (Nat.pow_le_pow_left hstep 3)
  have heb : e < 256*q^4*t^3 := by nlinarith only [he, hxhi, hdelta, hstep']
  have hsum : y^3 = (n+e) + z^2 + x^4 := by omega
  have hx : x ≡ x₀ [MOD q] := by simp [Nat.ModEq, x, Nat.add_mod]
  have htot : (n+e) + z^2 + x^4 ≡ a + z^2 + x^4 [MOD q] := calc
    (n+e) + z^2 + x^4 = y^3 := hsum.symm
    _ ≡ y₀^3 [MOD q] := hy.pow 3
    _ ≡ a + z₀^2 + x₀^4 [MOD q] := hseed
    _ ≡ a + z^2 + x^4 [MOD q] := ((Nat.ModEq.refl a).add (hz.pow 2).symm).add (hx.pow 4).symm
  exact ⟨n+e, x, y, z, by omega, by omega,
    Nat.ModEq.add_right_cancel' _ (Nat.ModEq.add_right_cancel' _ htot), hsum, hx, hy, hz⟩

/-- Coarser uniform bound requiring only that n ≤ t¹². -/
theorem progression_gap_all {q t n a x₀ y₀ z₀ : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hn : n ≤ t^12) (hx₀ : x₀ < q) (hy₀ : y₀ < q) (hz₀ : z₀ < q)
    (hseed : y₀^3 ≡ a + z₀^2 + x₀^4 [MOD q]) :
    ∃ M x y z : ℕ, n ≤ M ∧ M < n + 2048*q^7*t^3 ∧ M ≡ a [MOD q] ∧
      y^3 = M + z^2 + x^4 ∧ x ≡ x₀ [MOD q] ∧ y ≡ y₀ [MOD q] ∧ z ≡ z₀ [MOD q] := by
  let T := q*t
  have hT : 0 < T := Nat.mul_pos hq ht
  have h1 : t ≤ T := by dsimp [T]; simpa using Nat.mul_le_mul_right t hq
  have h2 : x₀ ≤ T := by
    have h : q ≤ T := by dsimp [T]; simpa using Nat.mul_le_mul_left q ht
    omega
  have h3 := Nat.pow_le_pow_left h1 12
  have h4 := Nat.pow_le_pow_left h2 4
  have h5 : T^4 ≤ T^12 := Nat.pow_le_pow_right hT (by decide)
  have hbound : n+x₀^4 ≤ (2*T)^12 := by nlinarith only [hn, h3, h4, h5, Nat.zero_le (T^12)]
  obtain ⟨M,x,y,z,hlo,hhi,hm,he,hx,hy,hz⟩ := progression_gap_seeded hq (show 0 < 2*T by positivity)
    hbound hx₀ hy₀ hz₀ hseed
  exact ⟨M,x,y,z,hlo, by dsimp [T] at hhi; nlinarith only [hhi],hm,he,hx,hy,hz⟩

/-- A represented value in the chosen residue class occurs within 32 q⁴ t³ above n. -/
theorem progression_gap {q t n a y₀ z₀ : ℕ} (hq : 0 < q) (ht : 0 < t)
    (hn : n ≤ t^12) (hy₀ : y₀ < q) (hz₀ : z₀ < q)
    (hseed : y₀^3 ≡ a + z₀^2 [MOD q]) :
    ∃ M x y z : ℕ, n ≤ M ∧ M < n + 32*q^4*t^3 ∧ M ≡ a [MOD q] ∧
      y^3 = M + z^2 + x^4 := by
  obtain ⟨y,z,r,hyc,hrsmall,hy,hz⟩ := cube_square_approx hq ht hn hy₀ hz₀
  obtain ⟨k, hk, hxlo, hxhi⟩ := crossing (fun k => (q*k)^4) (m := r) (by simp) hrsmall
  let x := q*k
  let e := r - x^4
  change x^4 ≤ r at hxlo
  have he : r = x^4 + e := by dsimp [e]; omega
  have hdelta : (x+q)^4 ≤ x^4 + 4*q*(x+q)^3 := by
    nlinarith only [Nat.zero_le (q^2*x^2), Nat.zero_le (q^3*x), Nat.zero_le (q^4)]
  have hxnext : q*(k+1) = x+q := by dsimp [x]; ring
  change r < (q*(k+1))^4 at hxhi
  rw [hxnext] at hxhi
  have hstep : x+q ≤ q*(2*t) := by
    rw [← hxnext]
    exact Nat.mul_le_mul_left q hk
  have hstep' := Nat.mul_le_mul_left (4*q) (Nat.pow_le_pow_left hstep 3)
  have heb : e < 32*q^4*t^3 := by nlinarith only [he, hxhi, hdelta, hstep']
  have hsum : y^3 = (n+e) + z^2 + x^4 := by omega
  have hx : x ≡ 0 [MOD q] := by simp [Nat.ModEq,x]
  have htot : (n+e) + z^2 ≡ a + z^2 [MOD q] := calc
    (n+e) + z^2 ≡ (n+e) + z^2 + x^4 [MOD q] := by
      simpa using (Nat.ModEq.refl ((n+e) + z^2)).add (hx.pow 4).symm
    _ = y^3 := hsum.symm
    _ ≡ y₀^3 [MOD q] := hy.pow 3
    _ ≡ a + z₀^2 [MOD q] := hseed
    _ ≡ a + z^2 [MOD q] := (Nat.ModEq.refl a).add (hz.pow 2).symm
  exact ⟨n+e, x, y, z, by omega, by omega, Nat.ModEq.add_right_cancel' _ htot, hsum⟩

end A266004Progression

namespace A266004

/-- Every target residue has a representation modulo every positive modulus. -/
theorem local_all (a q : ℕ) (hq : 0 < q) :
    ∃ x y z : ℕ, y^3 ≡ a + z^2 + x^4 [MOD q] := by
  apply crt_three a _ q hq
  intro p k hp
  exact prime_powers_from_seed hp a (A266004Local.nonsingular_seed hp a) k

/-- Within this forward interval there is a represented integer in the chosen
residue class. For fixed q the interval length is O_q(n^(1/4)) by taking
t to be the least positive integer with n ≤ t^12. -/
theorem progression_gap_unconditional {q t n : ℕ} (a : ℕ) (hq : 0 < q)
    (ht : 0 < t) (hn : n ≤ t^12) :
    ∃ M x y z : ℕ, n ≤ M ∧ M < n + 2048*q^7*t^3 ∧ M ≡ a [MOD q] ∧
      y^3 = M + z^2 + x^4 := by
  obtain ⟨x,y,z,he⟩ := local_all a q hq
  have hx : x % q ≡ x [MOD q] := Nat.mod_modEq _ _
  have hy : y % q ≡ y [MOD q] := Nat.mod_modEq _ _
  have hz : z % q ≡ z [MOD q] := Nat.mod_modEq _ _
  have hseed := (hy.pow 3).trans (he.trans (((hz.pow 2).add_left a).add (hx.pow 4)).symm)
  obtain ⟨M,X,Y,Z,hlo,hhi,hm,heq,_,_,_⟩ := A266004Progression.progression_gap_all
    hq ht hn (Nat.mod_lt x hq) (Nat.mod_lt y hq) (Nat.mod_lt z hq) hseed
  exact ⟨M,X,Y,Z,hlo,hhi,hm,heq⟩

end A266004

#print axioms A266004.gap
#print axioms A266004.local_all
#print axioms A266004.progression_gap_unconditional

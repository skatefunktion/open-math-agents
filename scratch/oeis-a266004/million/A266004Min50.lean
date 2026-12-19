import Std.Tactic

/-!
# The least admissible cube coordinate for 50

The exhaustive lower bound uses only inequalities between consecutive squares.
A test failure is justified with a pair of strict inequalities, so the proof
does not require a correctness theorem for the square-root implementation.
-/
namespace A266004Min

def reject (x y : Nat) : Bool :=
  let d := x^4 + 50
  let m := y^3
  let z := Nat.sqrt (m - d)
  decide (m < d ∨ d + z^2 < m ∧ m < d + (z+1)^2)

private theorem reject_sound {x y : Nat} (h : reject x y = true) :
    ∀ z : Nat, y^3 ≠ x^4+z^2+50 := by
  simp only [reject, decide_eq_true_eq] at h
  intro z e
  let r := Nat.sqrt (y^3 - (x^4 + 50))
  change y^3 < x^4+50 ∨ x^4+50+r^2 < y^3 ∧ y^3 < x^4+50+(r+1)^2 at h
  by_cases hz : z ≤ r
  · have := Nat.pow_le_pow_left hz 2
    omega
  · have := Nat.pow_le_pow_left (show r+1 ≤ z by omega) 2
    omega

def checkLess (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k+1 => p k && checkLess p k

private theorem all_lt {p : Nat → Bool} {k : Nat} (h : checkLess p k = true) :
    ∀ i, i < k → p i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [checkLess, Bool.and_eq_true] at h
    intro i hi
    by_cases he : i = k
    · exact he.symm ▸ h.1
    · exact ih h.2 i (by omega)

def checkSlice (lo len : Nat) :=
  checkLess (fun i => checkLess (fun x => reject x (lo+i)) 180) len

private theorem slice {lo len : Nat} (h : checkSlice lo len = true) {y : Nat}
    (hy : lo ≤ y) (hy' : y < lo+len) {x : Nat} (hx : x < 180) :
    ∀ z : Nat, y^3 ≠ x^4 + z^2 + 50 := by
  have ht := all_lt h (y-lo) (by omega)
  simp only [Nat.add_sub_of_le hy] at ht
  exact reject_sound (all_lt ht x hx)

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private def Exclude (lo hi : Nat) : Prop :=
  ∀ y, lo ≤ y → y < hi → ∀ x, x < 180 → ∀ z, y^3 ≠ x^4 + z^2 + 50

private theorem combine {a b c : Nat} (l : Exclude a b) (r : Exclude b c) :
    Exclude a c := by
  intro y ha hc
  by_cases h : y < b
  · exact l y ha h
  · exact r y (by omega) hc

private theorem block0 : Exclude 0 32 := by
  intro y h h' x hx
  exact slice (lo := 0) (len := 32) (by decide +kernel) h h' hx

private theorem block32 : Exclude 32 64 := by
  intro y h h' x hx
  exact slice (lo := 32) (len := 32) (by decide +kernel) h h' hx

private theorem block64 : Exclude 64 96 := by
  intro y h h' x hx
  exact slice (lo := 64) (len := 32) (by decide +kernel) h h' hx

private theorem block96 : Exclude 96 128 := by
  intro y h h' x hx
  exact slice (lo := 96) (len := 32) (by decide +kernel) h h' hx

private theorem block128 : Exclude 128 160 := by
  intro y h h' x hx
  exact slice (lo := 128) (len := 32) (by decide +kernel) h h' hx

private theorem block160 : Exclude 160 192 := by
  intro y h h' x hx
  exact slice (lo := 160) (len := 32) (by decide +kernel) h h' hx

private theorem block192 : Exclude 192 224 := by
  intro y h h' x hx
  exact slice (lo := 192) (len := 32) (by decide +kernel) h h' hx

private theorem block224 : Exclude 224 256 := by
  intro y h h' x hx
  exact slice (lo := 224) (len := 32) (by decide +kernel) h h' hx

private theorem block256 : Exclude 256 288 := by
  intro y h h' x hx
  exact slice (lo := 256) (len := 32) (by decide +kernel) h h' hx

private theorem block288 : Exclude 288 320 := by
  intro y h h' x hx
  exact slice (lo := 288) (len := 32) (by decide +kernel) h h' hx

private theorem block320 : Exclude 320 352 := by
  intro y h h' x hx
  exact slice (lo := 320) (len := 32) (by decide +kernel) h h' hx

private theorem block352 : Exclude 352 384 := by
  intro y h h' x hx
  exact slice (lo := 352) (len := 32) (by decide +kernel) h h' hx

private theorem block384 : Exclude 384 416 := by
  intro y h h' x hx
  exact slice (lo := 384) (len := 32) (by decide +kernel) h h' hx

private theorem block416 : Exclude 416 448 := by
  intro y h h' x hx
  exact slice (lo := 416) (len := 32) (by decide +kernel) h h' hx

private theorem block448 : Exclude 448 480 := by
  intro y h h' x hx
  exact slice (lo := 448) (len := 32) (by decide +kernel) h h' hx

private theorem block480 : Exclude 480 512 := by
  intro y h h' x hx
  exact slice (lo := 480) (len := 32) (by decide +kernel) h h' hx

private theorem block512 : Exclude 512 544 := by
  intro y h h' x hx
  exact slice (lo := 512) (len := 32) (by decide +kernel) h h' hx

private theorem block544 : Exclude 544 576 := by
  intro y h h' x hx
  exact slice (lo := 544) (len := 32) (by decide +kernel) h h' hx

private theorem block576 : Exclude 576 608 := by
  intro y h h' x hx
  exact slice (lo := 576) (len := 32) (by decide +kernel) h h' hx

private theorem block608 : Exclude 608 640 := by
  intro y h h' x hx
  exact slice (lo := 608) (len := 32) (by decide +kernel) h h' hx

private theorem block640 : Exclude 640 672 := by
  intro y h h' x hx
  exact slice (lo := 640) (len := 32) (by decide +kernel) h h' hx

private theorem block672 : Exclude 672 704 := by
  intro y h h' x hx
  exact slice (lo := 672) (len := 32) (by decide +kernel) h h' hx

private theorem block704 : Exclude 704 736 := by
  intro y h h' x hx
  exact slice (lo := 704) (len := 32) (by decide +kernel) h h' hx

private theorem block736 : Exclude 736 768 := by
  intro y h h' x hx
  exact slice (lo := 736) (len := 32) (by decide +kernel) h h' hx

private theorem block768 : Exclude 768 800 := by
  intro y h h' x hx
  exact slice (lo := 768) (len := 32) (by decide +kernel) h h' hx

private theorem block800 : Exclude 800 832 := by
  intro y h h' x hx
  exact slice (lo := 800) (len := 32) (by decide +kernel) h h' hx

private theorem block832 : Exclude 832 864 := by
  intro y h h' x hx
  exact slice (lo := 832) (len := 32) (by decide +kernel) h h' hx

private theorem block864 : Exclude 864 896 := by
  intro y h h' x hx
  exact slice (lo := 864) (len := 32) (by decide +kernel) h h' hx

private theorem block896 : Exclude 896 928 := by
  intro y h h' x hx
  exact slice (lo := 896) (len := 32) (by decide +kernel) h h' hx

private theorem block928 : Exclude 928 960 := by
  intro y h h' x hx
  exact slice (lo := 928) (len := 32) (by decide +kernel) h h' hx

private theorem block960 : Exclude 960 992 := by
  intro y h h' x hx
  exact slice (lo := 960) (len := 32) (by decide +kernel) h h' hx

private theorem block992 : Exclude 992 1011 := by
  intro y h h' x hx
  exact slice (lo := 992) (len := 19) (by decide +kernel) h h' hx

private theorem all_blocks : Exclude 0 1011 :=
  (combine (combine (combine (combine (combine block0 block32) (combine block64 block96)) (combine (combine block128 block160) (combine block192 block224))) (combine (combine (combine block256 block288) (combine block320 block352)) (combine (combine block384 block416) (combine block448 block480)))) (combine (combine (combine (combine block512 block544) (combine block576 block608)) (combine (combine block640 block672) (combine block704 block736))) (combine (combine (combine block768 block800) (combine block832 block864)) (combine (combine block896 block928) (combine block960 block992)))))

/-- Every representation of 50 has y at least 1011. -/
theorem min_50 {x y z : Nat} (he : y^3 = x^4 + z^2 + 50) : 1011 ≤ y := by
  apply Classical.byContradiction
  intro hy
  have hu := Nat.pow_le_pow_left (show y ≤ 1010 by omega) 3
  have hx : x < 180 := by
    apply Classical.byContradiction
    intro h
    have := Nat.pow_le_pow_left (show 180 ≤ x by omega) 4
    omega
  exact all_blocks y (Nat.zero_le y) (by omega) x hx z he

/-- In particular the factor 1011/50 in the uniform finite estimate is optimal. -/
theorem sharp_50 :
    1011^3 = (78:Nat)^4 + 31565^2 + 50 ∧
    ∀ x y z : Nat, y^3 = x^4 + z^2 + 50 → 1011 ≤ y :=
  ⟨by decide, fun _ _ _ h => min_50 h⟩

end A266004Min
#print axioms A266004Min.sharp_50

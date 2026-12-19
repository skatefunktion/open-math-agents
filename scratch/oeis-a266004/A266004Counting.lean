import Std.Tactic

/-!
# Counting how often the least cube can be very close

For arbitrary integer height and gap cutoffs, the possible triples fit in
a box. Each triple yields at most one target. At scale n ≍ t⁹ there are
at most 2 t⁹ targets below 7 t⁹ with y³ − n < t⁸. On all the other
targets any witness must have y − ⌊∛n⌋ at least t² / 12.
-/

namespace A266004Counting

private def candidates (Y X : Nat) : List Nat :=
  (List.range Y).flatMap fun y =>
    (List.range X).flatMap fun x =>
      (List.range (X^2)).map fun z => y^3 - (x^4+z^2)

private theorem sum_const (n a : Nat) : (List.replicate n a).sum = n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem size (Y X : Nat) : (candidates Y X).length = Y * X^3 := by
  simp only [candidates, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', sum_const]
  grind

private theorem inside {Y X n x y z : Nat} (he : y^3 = x^4+z^2+n)
    (hy : y < Y) (hsmall : y^3 < n+X^4) : n ∈ candidates Y X := by
  have hx : x < X := by
    by_cases h : X ≤ x
    · have := Nat.pow_le_pow_left h 4
      omega
    · omega
  have hz : z < X^2 := by
    by_cases h : X^2 ≤ z
    · have hh := Nat.pow_le_pow_left h 2
      rw [← Nat.pow_mul, show 2*2 = 4 by decide] at hh
      omega
    · omega
  simp only [candidates, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨y,hy,x,hx,z,hz,by omega⟩

/-- A uniform bound valid for any finite set of distinct targets.
The proof allows all zero coordinates and makes no existence assumption. -/
theorem box_count (Y X : Nat) (ns : List Nat) (distinct : ns.Nodup)
    (reps : ∀ n ∈ ns, ∃ x y z : Nat, y^3 = x^4+z^2+n ∧
      y < Y ∧ y^3 < n+X^4) :
    ns.length ≤ Y * X^3 := by
  rw [← size]
  apply distinct.length_le_of_subset
  intro n hn
  obtain ⟨x,y,z,he,hy,hsmall⟩ := reps n hn
  exact inside he hy hsmall

private theorem ninth (t : Nat) (ht : 0 < t) : t^8 ≤ t^9 := by
  have h := Nat.mul_le_mul_left (t^8) (show 1 ≤ t from ht)
  rw [Nat.mul_one, ← Nat.pow_succ] at h
  exact h

theorem small_gap_count (t : Nat) (ht : 0 < t) (ns : List Nat) (distinct : ns.Nodup)
    (reps : ∀ n ∈ ns, n < 7*t^9 ∧
      ∃ x y z : Nat, y^3 = x^4+z^2+n ∧ y^3 < n+t^8) :
    ns.length ≤ 2*t^9 := by
  rw [show 2*t^9 = (2*t^3)*(t^2)^3 by grind]
  apply box_count _ _ ns distinct
  intro n hn
  obtain ⟨hn',x,y,z,he,hsmall⟩ := reps n hn
  refine ⟨x,y,z,he,?_,by rw [← Nat.pow_mul]; exact hsmall⟩
  by_cases h : 2*t^3 ≤ y
  · have hh := Nat.pow_le_pow_left h 3
    rw [Nat.mul_pow, ← Nat.pow_mul, show 3*3 = 9 by decide] at hh
    have := ninth t ht
    omega
  · omega

private theorem displacement {t u m : Nat} (ht : 0 < t) (hu : u ≤ m) (hm : m ≤ 2*t^3)
    (hg : u^3+t^8 ≤ m^3) : t^2 ≤ 12*(m-u) := by
  have h₁ := Nat.mul_le_mul hu hu
  have h₂ := Nat.mul_le_mul_left m hu
  have h₃ := Nat.mul_le_mul hm hm
  have hsum : m*m + m*u + u*u ≤ 12*t^6 := by
    rw [show 12*t^6 = 3*((2*t^3)*(2*t^3)) by grind]
    omega
  have hbound := Nat.mul_le_mul_left (m-u) hsum
  have hd : m^3 = u^3 + (m-u)*(m*m+m*u+u*u) := by
    have he : m-u+u=m := Nat.sub_add_cancel hu
    grind
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=6) ht)
  rw [show t^6*t^2=t^8 by grind, show t^6*(12*(m-u)) = (m-u)*(12*t^6) by grind]
  omega

/-- At least 4 t⁹ different targets in [t⁹,7 t⁹) have no witness with a
smaller additive displacement. A target with no solution also satisfies
the universal implication. -/
theorem many_large_gaps (t : Nat) (ht : 0 < t) :
    ∃ ns : List Nat, ns.Nodup ∧ 4*t^9 ≤ ns.length ∧
      ∀ n ∈ ns, t^9 ≤ n ∧ n < 7*t^9 ∧
        ∀ x y z u : Nat, y^3 = x^4+z^2+n → u^3 ≤ n → t^2 ≤ 12*(y-u) := by
  let a := List.range' (t^9) (6*t^9)
  let p := fun n => (candidates (2*t^3) (t^2)).contains n
  have hnod : a.Nodup := List.nodup_range'
  have hle : (a.filter p).length ≤ 2*t^9 := by
    rw [show 2*t^9 = (2*t^3)*(t^2)^3 by grind, ← size]
    apply (List.filter_sublist.nodup hnod).length_le_of_subset
    intro n hn
    simpa [p] using (List.mem_filter.mp hn).2
  have htotal : (a.filter p).length + (a.filter (fun n => !(p n))).length = a.length := by
    suffices ∀ l : List Nat, (l.filter p).length + (l.filter (fun n => !(p n))).length =
        l.length from this a
    intro l
    induction l with
    | nil => rfl
    | cons b l ih => cases h : p b <;> simp [h] <;> omega
  have hlen : a.length = 6*t^9 := List.length_range'
  refine ⟨a.filter (fun n => !(p n)),List.filter_sublist.nodup hnod,?_,?_⟩
  · exact (show 4*t^9 ≤ (a.filter (fun n => !(p n))).length by omega)
  · intro n hn
    obtain ⟨hn,hp⟩ := List.mem_filter.mp hn
    obtain ⟨i,hi,he⟩ := List.mem_range'.mp hn
    simp only [Nat.one_mul] at he
    have hmax : n < 7*t^9 := by omega
    refine ⟨by omega,hmax,?_⟩
    intro x y z u e hu
    have hgap : n+t^8 ≤ y^3 := by
      by_cases hg : n+t^8 ≤ y^3
      · exact hg
      · have hy : y < 2*t^3 := by
          by_cases hh : 2*t^3 ≤ y
          · have h := Nat.pow_le_pow_left hh 3
            rw [Nat.mul_pow, ← Nat.pow_mul, show 3*3 = 9 by decide] at h
            have := ninth t ht
            omega
          · omega
        have hmem : n ∈ candidates (2*t^3) (t^2) :=
          inside e hy (by rw [← Nat.pow_mul, show 2*4 = 8 by decide]; omega)
        simp [p,hmem] at hp
    let m := min y (2*t^3)
    have hm : u^3+t^8 ≤ m^3 := by
      have h : (2*t^3)^3 = 8*t^9 := by grind
      have := ninth t ht
      dsimp [m]
      rcases Nat.le_total y (2*t^3) with hy|hy
      · rw [Nat.min_eq_left hy]; omega
      · rw [Nat.min_eq_right hy]; omega
    have hum : u ≤ m := by
      by_cases h : m < u
      · have := Nat.pow_lt_pow_left h (by decide : 3 ≠ 0)
        omega
      · omega
    have := displacement ht hum (show m ≤ 2*t^3 from Nat.min_le_right _ _) hm
    have hy : m ≤ y := Nat.min_le_left _ _
    omega

end A266004Counting
#print axioms A266004Counting.box_count
#print axioms A266004Counting.many_large_gaps

import A266004Sine

/-!
Exact recovery from a block of consecutive frequencies whose
starting point may be arbitrarily large. All filters are determined
by the height or a finite list of potential nonsquares.
-/
open Real Finset
namespace A266004Sine
noncomputable section

def transfer (d : ℕ) (t : ℝ) := (cos t - cos (theta d)) / (1 - cos (theta d))

def recover : List ℕ → (ℕ → ℝ) → ℕ → ℝ
  | [], g, b => g b
  | d :: ds, g, b =>
    (recover ds g (b+2) - 2*cos (theta d)*recover ds g (b+1) + recover ds g b) /
       (2*(1 - cos (theta d)))

theorem only_window (ds : List ℕ) (g h : ℕ → ℝ) (b : ℕ)
    (he : ∀ i, b ≤ i → i ≤ b+2*ds.length → g i = h i) :
    recover ds g b = recover ds h b := by
  induction ds generalizing b with
  | nil => exact he b le_rfl (by omega)
  | cons d ds ih =>
    rw [recover,recover]
    simp only [List.length_cons] at he
    rw [ih (b+2) (fun i hi hj => he i (by omega) (by omega)),
        ih (b+1) (fun i hi hj => he i (by omega) (by omega)),
        ih b (fun i hi hj => he i hi (by omega))]

theorem recover_cos (ds : List ℕ) (a t : ℝ) (b : ℕ) :
    recover ds (fun i => a * cos (i*t)) b =
    a * (ds.map (fun d => transfer d t)).prod * cos (((b:ℝ)+ds.length)*t) := by
  induction ds generalizing b with
  | nil => simp [recover]
  | cons d ds ih =>
    rw [recover,ih,ih,ih,List.map_cons,List.prod_cons,List.length_cons]
    push_cast
    let r := ((b:ℝ)+(ds.length+1))*t
    rw [show ((b:ℝ)+2+ds.length)*t=r+t by unfold r; ring,
        show ((b:ℝ)+1+ds.length)*t=r by unfold r; ring,
        show ((b:ℝ)+ds.length)*t=r-t by unfold r; ring,
        cos_add,cos_sub]
    unfold transfer r
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

theorem recover_sum {α : Type*} (s : Finset α) (g : α → ℕ → ℝ) (ds : List ℕ) (b : ℕ) :
    recover ds (fun i => ∑ p ∈ s, g p i) b = ∑ p ∈ s, recover ds (g p) b := by
  induction ds generalizing b with
  | nil => rfl
  | cons d ds ih =>
    simp only [recover,ih,mul_sum,← sum_sub_distrib,← sum_add_distrib,div_eq_mul_inv,sum_mul]


theorem cos_gap (d : ℕ) (h : d.sqrt^2 ≠ d) : cos (theta d) < 1 := by
  have ha := angle (d.sqrt+2) (by omega)
  have hg := gap (d.sqrt+2) d (by omega) (by omega) h
  simpa using cos_lt_cos_of_nonneg_of_le_pi (x := 0) le_rfl hg.2 (ha.1.trans hg.1)

theorem at_origin (ds : List ℕ) (hs : ∀ d ∈ ds, d.sqrt^2 ≠ d) :
    (ds.map (fun d => transfer d 0)).prod = 1 := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.prod_cons,ih (fun k hk => hs k (List.mem_cons_of_mem _ hk)),mul_one]
    unfold transfer
    rw [cos_zero]
    exact div_self (sub_pos.mpr (cos_gap d (hs d (by simp)))).ne'

theorem away_from_origin (ds : List ℕ) (d : ℕ) (hd : d ∈ ds) :
    (ds.map (fun k => transfer k (theta d))).prod = 0 := by
  induction ds with
  | nil => simp at hd
  | cons k ks ih =>
    rw [List.map_cons,List.prod_cons]
    rcases List.mem_cons.mp hd with h|h
    · subst k
      simp [transfer]
    · rw [ih h,mul_zero]

def band (H : ℕ) := (List.range (H^2)).filter (fun d => decide (d.sqrt^2 ≠ d))

theorem recover_exact {α : Type*} (s : Finset α) (D : α → ℕ) (w : α → ℝ)
    (H b : ℕ) (hs : ∀ p ∈ s, D p < H^2) :
    recover (band H) (fun i => ∑ p ∈ s, w p * cos (i * theta (D p))) b =
      ∑ p ∈ s, if (D p).sqrt^2 = D p then w p else 0 := by
  rw [recover_sum s (fun p i => w p * cos (i * theta (D p)))]
  apply sum_congr rfl
  intro p hp
  rw [recover_cos]
  by_cases h : (D p).sqrt^2 = D p
  · have ha : ∀ d ∈ band H, d.sqrt^2 ≠ d := by simp [band]
    rw [if_pos h,zero_of_square _ h,at_origin _ ha,mul_zero,cos_zero,mul_one,mul_one]
  · have hd : D p ∈ band H := by simp [band,h,hs p hp]
    rw [if_neg h,away_from_origin _ _ hd,mul_zero,zero_mul]

theorem distant_solution_iff (s : Finset (ℕ × ℕ)) (n H b : ℕ)
    (hs : ∀ p ∈ s, p.1^4+n ≤ p.2^3 ∧ diff n p < H^2) :
    0 < recover (band H) (fun i => ∑ p ∈ s, (1:ℝ)*cos (i*theta (diff n p))) b ↔
    ∃ p ∈ s, ∃ z : ℕ, p.2^3 = p.1^4 + z^2 + n := by
  rw [recover_exact s (diff n) (fun _ => 1) H b (fun p hp => (hs p hp).2)]
  constructor
  · intro h
    by_contra hn
    refine (not_lt.mpr (sum_nonpos fun p hp => ?_)) h
    split
    · next he => exact False.elim (hn ⟨p,hp,_,witness n p (hs p hp).1 he⟩)
    · exact le_rfl
  · rintro ⟨p,hp,z,hz⟩
    have hd : diff n p = z^2 := by unfold diff; omega
    have he : (diff n p).sqrt^2 = diff n p := by rw [hd, show Nat.sqrt (z^2) = z from by rw [sq, Nat.sqrt_eq]]
    apply sum_pos' (fun i _ => by split <;> norm_num)
    exact ⟨p,hp,by simp [he]⟩

#print axioms only_window
#print axioms recover_exact
#print axioms distant_solution_iff
end
end A266004Sine

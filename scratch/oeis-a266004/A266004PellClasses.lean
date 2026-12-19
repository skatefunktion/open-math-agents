import A266004Pell

/-!
The targets with parameters between 2k and 3k have pairwise distinct
square classes. The key identity traps W(s)W(t) strictly between squares.
-/
namespace A266004NewPell

private theorem remove_square {n a b : Nat} (ha : 0 < a) (he : n*a^2 = b^2) :
    ∃ w : Nat, n=w^2 := by
  have h : a^2 ∣ b^2 := he ▸ Nat.dvd_mul_left (a^2) n
  obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h
  rw [Nat.mul_pow, Nat.mul_comm n] at he
  exact ⟨w, Nat.mul_left_cancel (Nat.pow_pos ha) he⟩

private def W (s : Nat) := 10*s^2+28*s+13

private theorem class_gap (s t : Nat) (hlt : s < t) (hne : 2*t ≤ 3*s) :
    ∀ w : Nat, W s * W t ≠ w^2 := by
  obtain ⟨d,rd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
  subst t
  have hd : 0 < d := by omega
  have hs : 2*d ≤ s := by omega
  let M := 10*(s*(s+d))+14*(s+(s+d))+12
  have e : W s * W (s+d) + 66*d^2 = (M+1)^2 := by
    dsimp [W,M]
    grind only
  have e' : (M+1)^2=M^2+2*M+1 := by grind only
  have sq : 4*d^2 ≤ s*(s+d) := by
    have h := Nat.mul_le_mul hs (by omega : 2*d ≤ s+d)
    have h' : 4*d^2=(2*d)*(2*d) := by grind only
    omega
  have small : 66*d^2 < 2*M+1 := by dsimp [M]; omega
  have pos : 0 < d^2 := Nat.pow_pos hd
  intro w hw
  by_cases h : w ≤ M
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show M+1 ≤ w by omega) 2
    omega

private theorem target_factor (s : Nat) :
    ∃ c : Nat, 0 < c ∧ target s = W s*c^2 := by
  let m := param s
  have hm : 0 < m := by dsimp [m,param]; omega
  refine ⟨2*m^3*(m+1),
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hm)) (Nat.succ_pos _),?_⟩
  change 4*m^6*(m+1)^2*W s = W s*(2*m^3*(m+1))^2
  grind only

private theorem target_mono {s t : Nat} (h : s ≤ t) : target s ≤ target t := by
  have hsq := Nat.pow_le_pow_left h 2
  have hp : param s ≤ param t := by dsimp [param]; omega
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp 6))
      (Nat.pow_le_pow_left (Nat.succ_le_succ hp) 2)) (by omega)

/-- Each k gives k+1 targets in mutually distinct rational square classes,
all bounded by the degree-18 polynomial target(3k). Every one of these
fixed targets has positive witnesses with unbounded fourth-power base. -/
theorem many_square_classes (k : Nat) :
    (∀ i : Nat, i ≤ k → 0 < target (2*k+i) ∧ target (2*k+i) ≤ target (3*k) ∧
      ∀ bound : Nat, ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧
        y^3=x^4+z^2+target (2*k+i)) ∧
    (∀ i j : Nat, i < j → j ≤ k → ∀ a b : Nat, 0 < a →
      target (2*k+i)*a^2 ≠ target (2*k+j)*b^2) := by
  constructor
  · intro i hi
    exact ⟨(infinitely_many (2*k+i) 0).1, target_mono (by omega),
      fun bound => (infinitely_many (2*k+i) bound).2⟩
  · intro i j hij hj a b ha he
    let s := 2*k+i
    let t := 2*k+j
    change target s*a^2 = target t*b^2 at he
    obtain ⟨c,hc,ef⟩ := target_factor s
    obtain ⟨d,_,eg⟩ := target_factor t
    rw [ef,eg] at he
    have hp : W s*W t * (c*a)^2 = (W t*d*b)^2 := by
      have := congrArg (fun z => W t*z) he
      grind only
    obtain ⟨w,hw⟩ := remove_square (Nat.mul_pos hc ha) hp
    exact class_gap s t (by dsimp [s,t]; omega) (by dsimp [s,t]; omega) w hw

end A266004NewPell
#print axioms A266004NewPell.many_square_classes

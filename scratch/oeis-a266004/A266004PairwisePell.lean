import Std.Tactic

/-!
# Two Pell equations for a fixed target with pairwise coprime representations

Let t²=2h²+2 with h≥3 and K=h²+4. There are arbitrarily large such h.
For each one, the integer N=4K²(2K−9) is fixed. A second Pell equation
generates unboundedly many representations y³=x⁴+z²+N. The three
coordinates are pairwise coprime. To preserve this property, we return
to the initial residues modulo 6h(h²+1)(h⁴+2h²−2).
-/
namespace A266004PairwisePell

/-- Multiply t+h√2 by 3+2√2. -/
theorem large_parameters (bound : Nat) :
    ∃ h t : Nat, bound < h ∧ h % 2 = 1 ∧ 0 < t ∧ t^2=2*h^2+2 := by
  induction bound with
  | zero => exact ⟨1,2,by decide,by decide,by decide,by decide⟩
  | succ bound ih =>
    obtain ⟨h,t,hh,ho,ht,he⟩ := ih
    exact ⟨3*h+2*t,4*h+3*t,by omega,by omega,by omega,by grind⟩

/-- Cube (h+√K)/2 to clear denominators. Its norm is −1. -/
private theorem neg_unit (h : Nat) (ho : h%2=1) :
    ∃ p l : Nat, 0 < p ∧ p^2+1=(h^2+4)*l^2 := by
  obtain ⟨j,rfl⟩ : ∃ j, h=2*j+1 := ⟨h/2,by omega⟩
  exact ⟨4*j^3+6*j^2+6*j+2,2*j^2+2*j+1,by omega,by grind only⟩


/-- A bounded sequence repeats a value at arbitrarily large gaps. -/

private theorem collision (b m : Nat) (f : Nat → Nat) (hf : ∀ i, f i < m) :
    ∃ i j, i+b < j ∧ f i = f j := by
  induction m generalizing f with
  | zero => exact False.elim (Nat.not_lt_zero _ (hf 0))
  | succ m ih =>
    by_cases he : ∃ i, f i = m
    · obtain ⟨i,hi⟩ := he
      by_cases ht : ∃ j, i+b < j ∧ f j = m
      · obtain ⟨j,hj,heq⟩ := ht
        exact ⟨i,j,hj,hi.trans heq.symm⟩
      · have ht' : ∀ k, f (i+b+1+k) < m := by
          intro k
          have := hf (i+b+1+k)
          apply Classical.byContradiction; intro h
          exact ht ⟨i+b+1+k,by omega,by omega⟩
        obtain ⟨k,l,hl,heq⟩ := ih (fun k => f (i+b+1+k)) ht'
        exact ⟨i+b+1+k,i+b+1+l,by omega,heq⟩
    · apply ih f
      intro i
      have := hf i
      apply Classical.byContradiction; intro h
      exact he ⟨i,by omega⟩

private theorem transfer {x y u v p q a b M : Nat}
    (hu : u%M=v%M) (hp : p%M=q%M)
    (hx : x+b*p=a*u) (hy : y+b*q=a*v) : x%M=y%M := by
  obtain ⟨i,j,hi⟩ := Nat.mod_eq_mod_iff.mp hu
  obtain ⟨k,l,hk⟩ := Nat.mod_eq_mod_iff.mp hp
  apply Nat.mod_eq_mod_iff.mpr
  refine ⟨a*i+b*l,a*j+b*k,?_⟩
  have hau := congrArg (fun t => a*t) hi
  have hbp := congrArg (fun t => b*t) hk
  grind

private def orbit (a b K q w : Nat) : Nat → Nat × Nat
  | 0 => (q,w)
  | n+1 =>
    let p := orbit a b K q w n
    (a*p.1+b*p.2,b*K*p.1+a*p.2)

/-- The matrix has determinant 1, so a repeated residue pair yields a
return to the initial pair by cancellation of the common prefix. -/
private theorem periodic (a b K q w M B : Nat) (hu : a^2=K*b^2+1) (hm : 0<M) :
    let f := orbit a b K q w
    ∃ j, B < j ∧ (f j).1%M=q%M ∧ (f j).2%M=w%M := by
  let f := orbit a b K q w
  let code := fun i => (f i).1%M+M*((f i).2%M)
  have hcode : ∀ i, code i < M*M := by
    intro i
    have h₁ := Nat.mod_lt (f i).1 hm
    have h₂ := Nat.mul_le_mul_left M (Nat.mod_lt (f i).2 hm)
    rw [Nat.mul_succ] at h₂
    dsimp [code]
    omega
  obtain ⟨i,j,hij,he⟩ := collision B (M*M) code hcode
  have eq₁ : (f i).1%M=(f j).1%M := by
    have hh := congrArg (fun v => v%M) he
    simp only [code,Nat.add_mul_mod_self_left,Nat.mod_mod] at hh
    exact hh
  have eq₂ : (f i).2%M=(f j).2%M := by
    apply Nat.mul_left_cancel hm
    dsimp [code] at he
    omega
  have inv₁ (r : Nat) : (f r).1 + b*(f (r+1)).2 = a*(f (r+1)).1 := by
    have hr := congrArg (fun v => v*(f r).1) hu
    change (f r).1+b*(b*K*(f r).1+a*(f r).2) = a*(a*(f r).1+b*(f r).2)
    grind
  have inv₂ (r : Nat) : (f r).2 + b*K*(f (r+1)).1 = a*(f (r+1)).2 := by
    have hr := congrArg (fun v => v*(f r).2) hu
    change (f r).2+b*K*(a*(f r).1+b*(f r).2) = a*(b*K*(f r).1+a*(f r).2)
    grind
  clear he
  induction i generalizing j with
  | zero => exact ⟨j,by omega,eq₁.symm,eq₂.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      exact ih j (by omega) (transfer eq₁ eq₂ (inv₁ i) (inv₁ j))
        (transfer eq₂ eq₁ (inv₂ i) (inv₂ j))

private theorem valid (a b K h t : Nat) (hu : a^2=K*b^2+1) (ha : 2≤a)
    (hh : 0<h) (ht : 0<t) (he : t^2+K^2+6=K*h^2+6*K) (j : Nat) :
    let p := orbit a b K h t j
    j < p.1 ∧ 0 < p.2 ∧ p.2^2+K^2+6=K*p.1^2+6*K := by
  induction j with
  | zero => exact ⟨hh,ht,he⟩
  | succ j ih =>
    let q := (orbit a b K h t j).1
    let w := (orbit a b K h t j).2
    obtain ⟨hq,hw,hn⟩ := ih
    change j < q at hq
    change 0 < w at hw
    change w^2+K^2+6=K*q^2+6*K at hn
    refine ⟨?_,?_,?_⟩
    · change j+1 < a*q+b*w
      have := Nat.mul_le_mul_right q ha
      omega
    · change 0 < b*K*q+a*w
      have := Nat.mul_pos (show 0<a by omega) hw
      omega
    · change (b*K*q+a*w)^2+K^2+6=K*(a*q+b*w)^2+6*K
      have h₁ := congrArg (fun e => e*w^2) hu
      have h₂ := congrArg (fun e => K*q^2*e) hu
      grind

private theorem gcd_move {m n x y : Nat} (he : x%m=y%m) (hm : n ∣ m)
    (hg : Nat.gcd n y = 1) : Nat.gcd n x = 1 := by
  rw [Nat.gcd_rec, ← Nat.mod_mod_of_dvd x hm, he, Nat.mod_mod_of_dvd y hm, ← Nat.gcd_rec]
  exact hg

private theorem gcd_prod {m n a : Nat} (hn : Nat.gcd m n = 1) (ha : Nat.gcd m a = 1) :
    Nat.gcd m (n*a) = 1 := by
  rw [Nat.gcd_mul_right_right_of_gcd_eq_one hn, ha]

private theorem gcd_sym {m n : Nat} (h : Nat.gcd m n = 1) : Nat.gcd n m = 1 := by
  rw [Nat.gcd_comm, h]

private theorem gcd_of_sq {m n : Nat} (h : Nat.gcd m (n^2) = 1) : Nat.gcd m n = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro g hm hn
  apply Nat.gcd_eq_one_iff.mp h g hm
  rw [Nat.pow_two]
  exact Nat.dvd_mul_right_of_dvd hn n

private theorem gcd_dif {m n a b : Nat} (he : n+a=m*b) (h : Nat.gcd m a = 1) :
    Nat.gcd m n = 1 := by
  rw [show n=m*b-a by omega, Nat.gcd_mul_left_sub_right (by omega), h]

private theorem gcd_six (n : Nat) (ho : n%2=1) (ht : n%3≠0) : Nat.gcd n 6 = 1 := by
  have h₂ : Nat.gcd n 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, ho, Nat.gcd_one_left]
  have h₃ : Nat.gcd n 3 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec]
    rcases (show n%3=1 ∨ n%3=2 by omega) with h | h <;> rw [h] <;> decide
  exact gcd_prod h₂ h₃

private theorem h_coprime (h t : Nat) (ho : h%2=1) (ht : t^2=2*h^2+2) :
    Nat.gcd h 6 = 1 := by
  apply gcd_six _ ho
  intro hh
  have h3 := congrArg (fun x => x%3) ht
  change t^2%3=(2*h^2+2)%3 at h3
  rw [Nat.pow_two, Nat.mul_mod, Nat.add_mod, Nat.mul_mod 2, Nat.pow_two, Nat.mul_mod h, hh] at h3
  rcases (show t%3=0 ∨ t%3=1 ∨ t%3=2 by omega) with he | he | he <;>
    rw [he] at h3 <;> contradiction

private theorem K_coprime (h : Nat) (ho : h%2=1) : Nat.gcd (h^2+4) 6 = 1 := by
  apply gcd_six
  · rw [Nat.add_mod, Nat.pow_two, Nat.mul_mod, ho]
  · rw [Nat.add_mod, Nat.pow_two, Nat.mul_mod]
    rcases (show h%3=0 ∨ h%3=1 ∨ h%3=2 by omega) with he | he | he <;> rw [he] <;> decide

private theorem pairwise (h t K F q w y Z : Nat) (hh : 3 ≤ h) (ho : h%2=1)
    (he : t^2=2*h^2+2) (hK : K=h^2+4) (hF : F+2=h^2*(h^2+2))
    (hw : w^2+F=K*q^2) (hy : y=w^2+K*h^2) (hz : Z+6=K*q^2)
    (eq : q%(6*(h^2+1)*F*h)=h%(6*(h^2+1)*F*h))
    (et : w%(6*(h^2+1)*F*h)=t%(6*(h^2+1)*F*h)) :
    Nat.gcd (K*q) y = 1 ∧ Nat.gcd (K*q) (w*Z) = 1 ∧ Nat.gcd y (w*Z) = 1 := by
  have h₆ := h_coprime h t ho he
  have h₂ : Nat.gcd h 2 = 1 := by rw [Nat.gcd_comm, Nat.gcd_rec, ho, Nat.gcd_one_left]
  have K₆ : Nat.gcd K 6 = 1 := by rw [hK]; exact K_coprime h ho
  have K₂ : Nat.gcd K 2 = 1 := by rw [Nat.gcd_comm, hK, Nat.gcd_rec,
    Nat.add_mod, Nat.pow_two, Nat.mul_mod, ho]; decide
  have hF' : Nat.gcd h F = 1 := by
    apply gcd_dif (b:=h*(h^2+2)) _ h₂
    rw [hF, Nat.pow_two h, Nat.mul_assoc]
  have h₁ : Nat.gcd h (h^2+1) = 1 := by
    rw [Nat.pow_two, Nat.gcd_mul_left_add_right, Nat.gcd_one_right]
  have q₆ : Nat.gcd q 6 = 1 := by
    apply gcd_sym (gcd_move eq _ (gcd_sym h₆))
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right 6 _) _) _
  have q₂ : Nat.gcd q 2 = 1 := by
    apply gcd_sym (gcd_move eq _ (gcd_sym h₂))
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd
      (Nat.dvd_mul_right_of_dvd (by decide : 2 ∣ 6) _) _) _
  have q₁ : Nat.gcd q (h^2+1) = 1 := by
    apply gcd_sym (gcd_move eq _ (gcd_sym h₁))
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _) _
  have qF : Nat.gcd q F = 1 := by
    apply gcd_sym (gcd_move eq _ (gcd_sym hF'))
    exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_left _ _) _
  have wH : Nat.gcd w h = 1 := by
    apply gcd_sym (gcd_move et (Nat.dvd_mul_left _ _) _)
    apply gcd_of_sq
    rw [he,show 2*h^2=h*(2*h) by grind only, Nat.gcd_mul_left_add_right,h₂]
  have KF : Nat.gcd K F = 1 := by
    rw [show F=K*(K-6)+6 by
      have hm : K-6+6=K := by
        have h3 := Nat.pow_le_pow_left hh 2
        omega
      grind, Nat.gcd_mul_left_add_right, K₆]
  have Kw : Nat.gcd K w = 1 := gcd_of_sq (gcd_dif hw KF)
  have qw : Nat.gcd q w = 1 := gcd_of_sq (gcd_dif
    (show w^2+F=q*(K*q) by rw [hw]; grind only) qF)
  have KZ : Nat.gcd K Z = 1 := gcd_dif hz K₆
  have qZ : Nat.gcd q Z = 1 := gcd_dif
    (show Z+6=q*(K*q) by rw [hz]; grind only) q₆
  have Ky : Nat.gcd K y = 1 := by
    rw [hy, Nat.gcd_add_mul_left_right]
    exact Nat.gcd_pow_right_of_gcd_eq_one Kw
  have qy : Nat.gcd q y = 1 := by
    rw [show y=q*(K*q)+2*(h^2+1) by grind, Nat.gcd_mul_left_add_right]
    exact gcd_prod q₂ q₁
  have wy : Nat.gcd w y = 1 := by
    rw [hy, Nat.pow_two, Nat.gcd_mul_left_add_right]
    exact gcd_prod (gcd_sym Kw) (Nat.gcd_pow_right_of_gcd_eq_one wH)
  have y₂ : Nat.gcd y 2 = 1 := by
    have g : Nat.gcd 2 (K*q^2) = 1 := gcd_prod (gcd_sym K₂)
      (Nat.gcd_pow_right_of_gcd_eq_one (gcd_sym q₂))
    rw [Nat.gcd_comm, show y=K*q^2+2*(h^2+1) by grind, Nat.gcd_add_mul_left_right, g]
  have yZ : Nat.gcd y Z = 1 :=
    gcd_dif (show Z+2*K=y*1 by grind) (gcd_prod y₂ (gcd_sym Ky))
  exact ⟨gcd_sym (gcd_prod (gcd_sym Ky) (gcd_sym qy)),
    gcd_sym (gcd_prod (gcd_sym (gcd_prod Kw KZ)) (gcd_sym (gcd_prod qw qZ))),
    gcd_prod (gcd_sym wy) yZ⟩

private theorem poly (m w : Nat) :
    (w^2+(m+6)*(m+2))^3 =
      ((m+6)*(w^2+m^2+6*m+6))^2+(w*(w^2+(m+6)*m))^2+
        4*(m+6)^2*(2*m+3) := by grind only

private theorem identity_of_seed (K q w : Nat) (hk : 10 ≤ K)
    (hn : w^2+K^2+6=K*q^2+6*K) :
    (w^2+K*(K-4))^3 = (K*q)^4 + (w*(w^2+K*(K-6)))^2+4*K^2*(2*K-9) := by
  obtain ⟨m,hm⟩ : ∃ m, K = m+6 := ⟨K-6,by omega⟩
  subst K
  have he : w^2+m^2+6*m+6=(m+6)*q^2 := by grind only
  have hp := poly m w
  rw [he] at hp
  rw [show m+6-4=m+2 by omega, show m+6-6=m by omega, show 2*(m+6)-9=2*m+3 by omega]
  rw [hp]
  grind only


/-- Infinitely many pairwise coprime positive representations for each
fixed N=4(h²+4)²(2h²−1) in this unbounded family. -/
theorem pairwise_orbit (h t : Nat) (hh : 3 ≤ h) (ho : h%2=1) (ht : 0<t)
    (he : t^2=2*h^2+2) (bound : Nat) :
    ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧
      y^3=x^4+z^2+4*(h^2+4)^2*(2*h^2-1) ∧
      Nat.gcd x y = 1 ∧ Nat.gcd x z = 1 ∧ Nat.gcd y z = 1 := by
  let K := h^2+4
  have hk : 10 ≤ K := by
    have : 3^2 ≤ h^2 := Nat.pow_le_pow_left hh 2
    dsimp [K]; omega
  let F := K*(K-6)+6
  have hf : F+2=h^2*(h^2+2) := by
    have hm : K-6+6=K := by omega
    dsimp [F]
    grind
  have hf₀ : 0<F := by dsimp [F]; omega
  let M := 6*(h^2+1)*F*h
  have hm : 0<M := Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (by decide) (Nat.succ_pos _)) hf₀) (by omega)
  obtain ⟨p,l,hp,hpl⟩ := neg_unit h ho
  change p^2+1=K*l^2 at hpl
  let a := 2*p^2+1
  let b := 2*p*l
  have hu : a^2=K*b^2+1 := by
    have hmul := congrArg (fun e => 4*p^2*e) hpl
    dsimp [a,b]
    grind
  have ha : 2 ≤ a := by
    have := Nat.pow_pos (n:=2) hp
    dsimp [a]; omega
  obtain ⟨j,hj,eq,et⟩ := periodic a b K h t M bound hu hm
  let q := (orbit a b K h t j).1
  let w := (orbit a b K h t j).2
  obtain ⟨hq,hw,hn⟩ := valid a b K h t hu ha (by omega) ht (by grind) j
  change w^2+K^2+6=K*q^2+6*K at hn
  change 0 < w at hw
  change j < q at hq
  let y := w^2+K*(K-4)
  let Z := w^2+K*(K-6)
  have hx : bound < K*q := by
    have := Nat.mul_le_mul_right q (show 1 ≤ K by omega)
    omega
  refine ⟨K*q,y,w*Z,hx,Nat.add_pos_left (Nat.pow_pos hw) _,
    Nat.mul_pos hw (Nat.add_pos_left (Nat.pow_pos hw) _),?_,?_⟩
  · rw [show 2*h^2-1=2*K-9 by dsimp [K]; omega]
    exact identity_of_seed K q w hk hn
  · have hm : K-6+6=K := by omega
    have hw' : w^2+F=K*q^2 := by dsimp [F]; grind
    exact pairwise h t K F q w y Z hh ho he rfl hf hw'
      (by dsimp [y]; rw [show K-4=h^2 by dsimp [K]; omega])
      (by dsimp [Z]; dsimp [F] at hw'; grind) eq et

end A266004PairwisePell
#print axioms A266004PairwisePell.large_parameters
#print axioms A266004PairwisePell.pairwise_orbit

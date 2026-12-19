import Std.Tactic

/-!
# Further even classes admitting a coprime multiplier

The input classes are 4 mod 16, 48 mod 64, and 0 mod 128.
A fixed d coprime to n gives unbounded x at the one target n·d².
Use Y=w²+K(9K−4r), Z=w³+K(9K−6r)w and P=K(3w²+3(3K−r)²−r²),
so Y³=P²+Z²+4K²r³(2K−r). The cases (K,r)=(k,1),(k,2),
(2k,1),(8k,1/2) respectively produce the four families below.
The last case uses a further coprime odd square multiplier.
-/
namespace A266004MoreClasses

/-- Cubing (3s²−2+s√D)/2 removes the denominators.
Here 3s²−2=2q+3, with s odd and D=9s²−12. -/
private theorem unit_from_half (q D s : Nat) (hs : 0 < s)
    (h : (2*q+3)^2 = D*s^2+4) :
    ∃ a b : Nat, 2 ≤ a ∧ 0 < b ∧ a^2 = D*b^2+1 := by
  let U := 2*q^2+6*q+3
  refine ⟨(2*q+3)*U, s*(U+1), ?_, Nat.mul_pos hs (Nat.succ_pos _), ?_⟩
  · have hmin := Nat.mul_le_mul (show 3 ≤ 2*q+3 by omega) (show 3 ≤ U by dsimp [U]; omega)
    omega
  · rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc]
    have h' : D*s^2 = 4*q^2 + 12*q + 5 := by grind
    rw [h']
    dsimp [U]
    grind

private theorem large_unit (D a b : Nat) (ha : 2 ≤ a) (hb : 0 < b)
    (hu : a^2 = D*b^2+1) (bound : Nat) :
    ∃ u v : Nat, bound < u ∧ 0 < v ∧ u^2 = D*v^2+1 := by
  induction bound with
  | zero => exact ⟨a,b,by omega,hb,hu⟩
  | succ bound ih =>
    obtain ⟨u,v,hx,ht,hp⟩ := ih
    refine ⟨a*u+D*b*v, b*u+a*v, ?_, ?_, ?_⟩
    · have := Nat.mul_le_mul_right u ha
      omega
    · have := Nat.mul_pos hb (by omega : 0 < u)
      omega
    · have h₁ := congrArg (fun e => e*u^2) hu
      have h₂ := congrArg (fun e => D*v^2*e) hu
      grind

private theorem orbit (k F b c n X H : Nat) (hk : 0 < k) (hF : 0 < F) (hX : 0 < X)
    (hc : Nat.gcd n k = 1) (hf : Nat.gcd n F = 1)
    (unit : ∃ a t : Nat, 2 ≤ a ∧ 0 < t ∧ a^2 = (H*F)*t^2+1)
    (poly : ∀ w : Nat, (w^2+k*b)^3 =
      (k*(H*w^2+X^2*F))^2+(w^3+k*c*w)^2+n*k^2) :
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  let L := k*F
  have hL := Nat.mul_pos hk hF
  have co : Nat.gcd n L = 1 := by
    dsimp [L]
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one hc, hf]
  refine ⟨k*L^3, Nat.mul_pos hk (Nat.pow_pos hL), ?_, ?_⟩
  · rw [Nat.gcd_mul_right_right_of_gcd_eq_one hc]
    exact Nat.gcd_pow_right_of_gcd_eq_one co
  intro bound
  obtain ⟨a,t,ha,ht,hu⟩ := unit
  obtain ⟨u,v,hx,hv,hp⟩ := large_unit (H*F) a t ha ht hu bound
  let w := X*F*v
  have hw : 0 < w := Nat.mul_pos (Nat.mul_pos hX hF) hv
  refine ⟨(X*L^2)*u,L^2*(w^2+k*b),L^3*(w^3+k*c*w), ?_, ?_, ?_, ?_⟩
  · have := Nat.mul_le_mul_right u (show 1 ≤ X*L^2 from Nat.mul_pos hX (Nat.pow_pos hL))
    omega
  · exact Nat.mul_pos (Nat.pow_pos hL) (Nat.add_pos_left (Nat.pow_pos hw) _)
  · exact Nat.mul_pos (Nat.pow_pos hL) (Nat.add_pos_left (Nat.pow_pos hw) _)
  · have h : k*(H*w^2+X^2*F) = X^2*L*u^2 := by
      dsimp [L,w]
      rw [hp]
      grind
    rw [Nat.mul_pow, poly, h]
    grind

private theorem coprime_two (v : Nat) (hv : v%2=1) : Nat.gcd 2 v = 1 := by
  rw [Nat.gcd_rec, hv, Nat.gcd_one_left]

/-- Every n congruent to 4 mod 16 admits a fixed coprime multiplier. -/
theorem four_mod_sixteen (j : Nat) :
    let n := 4*(4*j+1)
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  let k := 2*j+1
  let F := 108*j^2+72*j+11
  have hk : Nat.gcd 2 k = 1 := coprime_two k (by dsimp [k]; omega)
  have hF : Nat.gcd 2 F = 1 := coprime_two F (by dsimp [F]; omega)
  have hm : Nat.gcd (4*j+1) 2 = 1 := by
    rw [Nat.gcd_comm]; apply coprime_two; omega
  apply orbit k F (18*j+5) (18*j+3) _ 1 3 (by dsimp [k]; omega) (by dsimp [F]; omega) (by decide)
  · rw [show 4 = 2^2 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hk)]
    rw [show 4*j+1=2*k-1 by dsimp [k]; omega, Nat.gcd_mul_right_sub_left
      (by dsimp [k]; omega), Nat.gcd_one_left]
  · have g : Nat.gcd (4*j+1) (4*F) = 1 := by
      have h : 4*F+1=(108*j+45)*(4*j+1) := by dsimp [F]; grind only
      rw [show 4*F=(108*j+45)*(4*j+1)-1 by omega, Nat.gcd_mul_right_sub_right
        (by omega), Nat.gcd_one_right]
    rw [show 4 = 2^2 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hF)]
    rw [show 4 = 2^2 by decide, Nat.gcd_mul_right_right_of_gcd_eq_one
      (Nat.gcd_pow_right_of_gcd_eq_one hm)] at g
    exact g
  · refine ⟨216*j^2+144*j+23,12*j+4,by omega,by omega,?_⟩
    dsimp [F]
    grind only
  · intro w
    dsimp [k,F]
    grind only

/-- Every positive multiple of 128 admits a fixed coprime multiplier. -/
theorem multiple_128 (m : Nat) (hm : 0 < m) :
    let n := 128*m
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  let k := 2*(j+1)+1
  let F := 108*j^2+252*j+143
  have hk : Nat.gcd 2 k = 1 := coprime_two k (by dsimp [k]; omega)
  have hF : Nat.gcd 2 F = 1 := coprime_two F (by dsimp [F]; omega)
  apply orbit k F (18*j+19) (18*j+15) _ 1 3 (by dsimp [k]; omega) (by dsimp [F]; omega) (by decide)
  · rw [show 128 = 2^7 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hk)]
    dsimp [k]
    rw [Nat.gcd_mul_right_add_right, Nat.gcd_one_right]
  · have h : F+1=(108*j+144)*(j+1) := by dsimp [F]; grind only
    rw [show 128 = 2^7 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hF)]
    rw [show F=(108*j+144)*(j+1)-1 by omega, Nat.gcd_mul_right_sub_right
      (show 1 ≤ (108*j+144)*(j+1) by omega), Nat.gcd_one_right]
  · apply unit_from_half (54*j^2+126*j+71) _ (6*j+7) (by omega)
    dsimp [F]
    grind only
  · intro w
    dsimp [k,F]
    grind only


/-- Every n congruent to 48 mod 128 admits a fixed coprime multiplier. -/
theorem forty_eight_mod_128 (j : Nat) :
    let n := 16*(8*j+3)
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  let k := 2*j+1
  let F := 216*j^2+180*j+37
  have hk : Nat.gcd 2 k = 1 := coprime_two k (by dsimp [k]; omega)
  have hF : Nat.gcd 2 F = 1 := coprime_two F (by dsimp [F]; omega)
  have hm : Nat.gcd (8*j+3) 2 = 1 := by
    rw [Nat.gcd_comm]; apply coprime_two; omega
  apply orbit k F (72*j+28) (72*j+24) _ 2 6 (by dsimp [k]; omega)
    (by dsimp [F]; omega) (by decide)
  · rw [show 16 = 2^4 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hk)]
    rw [show 8*j+3=4*k-1 by dsimp [k]; omega, Nat.gcd_mul_right_sub_left
      (by dsimp [k]; omega), Nat.gcd_one_left]
  · have g : Nat.gcd (8*j+3) (8*F) = 1 := by
      have h : 8*F+1=(216*j+99)*(8*j+3) := by dsimp [F]; grind only
      rw [show 8*F=(216*j+99)*(8*j+3)-1 by omega, Nat.gcd_mul_right_sub_right
        (by omega), Nat.gcd_one_right]
    rw [show 16 = 2^4 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hF)]
    rw [show 8 = 2^3 by decide, Nat.gcd_mul_right_right_of_gcd_eq_one
      (Nat.gcd_pow_right_of_gcd_eq_one hm)] at g
    exact g
  · refine ⟨864*j^2+720*j+149,24*j+10,by omega,by omega,?_⟩
    dsimp [F]
    grind only
  · intro w
    dsimp [k,F]
    grind only


private theorem scaled_case (k : Nat) (ho : k%2=1) :
    let n := 16*(32*k-1)
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  obtain ⟨j,rfl⟩ : ∃ j, k=2*j+1 := ⟨k/2,by omega⟩
  let k := 2*j+1
  let F := 13824*j^2+13536*j+3313
  let m := 64*j+31
  have hk : Nat.gcd 2 k = 1 := coprime_two k (by dsimp [k]; omega)
  have hF : Nat.gcd 2 F = 1 := coprime_two F (by dsimp [F]; omega)
  have hm : Nat.gcd m 2 = 1 := by
    rw [Nat.gcd_comm]; apply coprime_two; dsimp [m]; omega
  rw [show 32*(2*j+1)-1=m by dsimp [m]; omega]
  apply orbit k F (1152*j+560) (1152*j+552) _ 2 24 (by dsimp [k]; omega)
    (by dsimp [F]; omega) (by decide)
  · rw [show 16 = 2^4 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hk)]
    rw [show m=32*k-1 by dsimp [k,m]; omega, Nat.gcd_mul_right_sub_left
      (by dsimp [k]; omega), Nat.gcd_one_left]
  · have g : Nat.gcd m (8*F) = 1 := by
      have h : 8*F+1=(27*m+18)*m := by dsimp [F,m]; grind only
      rw [show 8*F=(27*m+18)*m-1 by rw [← h, Nat.add_sub_cancel], Nat.gcd_mul_right_sub_right
        (show 1 ≤ (27*m+18)*m by rw [← h]; exact Nat.succ_pos _), Nat.gcd_one_right]
    rw [show 16 = 2^4 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one hF)]
    rw [show 8 = 2^3 by decide, Nat.gcd_mul_right_right_of_gcd_eq_one
      (Nat.gcd_pow_right_of_gcd_eq_one hm)] at g
    exact g
  · refine ⟨55296*j^2+54144*j+13253,96*j+47,by omega,by omega,?_⟩
    dsimp [F]
    grind only
  · intro w
    dsimp [k,F,m]
    grind only

private theorem adjust_square (m : Nat) (hm : m%8=7) :
    ∃ r : Nat, 0 < r ∧ Nat.gcd (16*m) r = 1 ∧ (m*r^2)%64=31 := by
  have tab : ∀ t : Fin 64, t.val%8=7 → ∃ i : Fin 16,
      (t.val*((2*i.val)*t.val+1)^2)%64=31 := by decide +kernel
  obtain ⟨i,hi⟩ := tab ⟨m%64,by omega⟩ (by simp; omega)
  let r := (2*i.val)*m+1
  have hr : r=2*(i.val*m)+1 := by dsimp [r]; grind only
  refine ⟨r,by omega,?_,?_⟩
  · have h := coprime_two r (by omega)
    rw [show 16=2^4 by decide, Nat.gcd_mul_right_left_of_gcd_eq_one
      (Nat.gcd_pow_left_of_gcd_eq_one h)]
    dsimp [r]
    rw [Nat.gcd_mul_right_add_right, Nat.gcd_one_right]
  · change (m%64*((2*i.val)*(m%64)+1)^2)%64=31 at hi
    dsimp [r]
    simp only [Nat.pow_two, Nat.mul_mod, Nat.add_mod, Nat.mod_mod] at hi ⊢
    exact hi

/-- Odd factors congruent to 7 mod 8 can be adjusted by a coprime square. -/
theorem one_twelve_mod_128 (m : Nat) (hm : m%8=7) :
    let n := 16*m
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = 1 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  obtain ⟨r,hr,hg,ha⟩ := adjust_square m hm
  let k := 2*(m*r^2/64)+1
  have hk : k%2=1 := by dsimp [k]; omega
  have he : 32*k-1=m*r^2 := by dsimp [k]; omega
  have result := scaled_case k hk
  rw [he] at result
  obtain ⟨d,hd,hc,rep⟩ := result
  refine ⟨r*d,Nat.mul_pos hr hd,?_,?_⟩
  · rw [Nat.gcd_mul_right_right_of_gcd_eq_one hg]
    apply Nat.gcd_eq_one_iff.mpr
    intro g gm gd
    have gm' := Nat.dvd_mul_right_of_dvd gm (r^2)
    rw [Nat.mul_assoc] at gm'
    exact Nat.gcd_eq_one_iff.mp hc g gm' gd
  intro bound
  obtain ⟨x,y,z,hx,hy,hz,hp⟩ := rep bound
  exact ⟨x,y,z,hx,hy,hz,by grind only⟩

end A266004MoreClasses
#print axioms A266004MoreClasses.four_mod_sixteen
#print axioms A266004MoreClasses.multiple_128
#print axioms A266004MoreClasses.forty_eight_mod_128
#print axioms A266004MoreClasses.one_twelve_mod_128

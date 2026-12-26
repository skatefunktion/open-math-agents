import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Prime.Basic


/-! A binary lattice of determinant y in the form a²+3b². -/
namespace A266004Lattice

def N (a b : ℤ) := a^2+3*b^2

private theorem norm_pos {a b : ℤ} (h : ¬(a=0 ∧ b=0)) : 0 < N a b := by
  unfold N
  by_cases ha : a=0
  · have hb : b≠0 := fun e => h ⟨ha,e⟩
    nlinarith [sq_pos_of_ne_zero hb]
  · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg b]

private theorem shortest (y r : ℤ) (hy : 0 < y) :
    ∃ a b k : ℤ, a=y*k+r*b ∧ 0 < N a b ∧
      ∀ c d : ℤ, 0 < N (y*c+r*d) d → N a b ≤ N (y*c+r*d) d := by
  classical
  let good : ℕ → Prop := fun n => ∃ b k : ℤ, 0 < N (y*k+r*b) b ∧ N (y*k+r*b) b=n
  have h : ∃ n, good n := by
    have hg : 0 < N (y*1+r*0) 0 := by simp [N]; positivity
    exact ⟨_,0,1,hg,(Int.toNat_of_nonneg hg.le).symm⟩
  obtain ⟨b,k,hb,hk⟩ := Nat.find_spec h
  refine ⟨_,b,k,rfl,hb,?_⟩
  intro c d he
  have hh : good (N (y*c+r*d) d).toNat :=
    ⟨d,c,he,(Int.toNat_of_nonneg he.le).symm⟩
  have hi := Nat.find_min' h hh
  omega

private theorem basis {a b k y r : ℤ} (ha : a=y*k+r*b) (h : 0 < N a b)
    (hmin : ∀ c d : ℤ, 0 < N (y*c+r*d) d → N a b ≤ N (y*c+r*d) d) :
    ∃ c d : ℤ, k*d-b*c=1 := by
  let g : ℤ := (Int.gcd k b : ℤ)
  obtain ⟨u,hu⟩ : g ∣ k := Int.gcd_dvd_left k b
  obtain ⟨v,hv⟩ : g ∣ b := Int.gcd_dvd_right k b
  have eq : N a b=g^2*N (y*u+r*v) v := by
    rw [ha,hu,hv]; unfold N; ring
  have gp : 0 < g := by
    have : 0 ≤ g := by unfold g; positivity
    by_contra! hg
    rw [show g=0 by omega] at eq
    simp at eq
    omega
  have nh : 0 < N (y*u+r*v) v := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg g) hn
    omega
  have one : g=1 := by
    have hm := hmin u v nh
    by_contra hg
    have : (1:ℤ) < g^2 := by nlinarith [show 2 ≤ g by omega]
    nlinarith [mul_lt_mul_of_pos_right this nh]
  refine ⟨-(k.gcdB b),k.gcdA b,?_⟩
  change (Int.gcd k b : ℤ)=1 at one
  rw [Int.gcd_eq_gcd_ab] at one
  linear_combination one

private theorem reduce_dot (M x : ℤ) (hM : 0 < M) :
    ∃ q : ℤ, (2*(x-q*M))^2 ≤ M^2 := by
  let q := (2*x+M)/(2*M)
  have e : (2*x+M)%(2*M)+2*M*q=2*x+M := Int.emod_add_mul_ediv _ _
  have hlo := Int.emod_nonneg (2*x+M) (by omega : 2*M≠0)
  have hhi := Int.emod_lt_of_pos (2*x+M) (by omega : 0<2*M)
  rw [show 2*M*q=2*(q*M) by ring] at e
  refine ⟨q,?_⟩
  nlinarith [mul_nonneg (show 0 ≤ M-2*(x-q*M) by omega)
    (show 0 ≤ M+2*(x-q*M) by omega)]

private theorem upper_bound {a b k y r : ℤ} (ha : a=y*k+r*b) (h : 0 < N a b)
    (hmin : ∀ c d : ℤ, 0 < N (y*c+r*d) d → N a b ≤ N (y*c+r*d) d)
    (hy : 0 < y) : N a b ≤ 2*y := by
  obtain ⟨c,d,hd⟩ := basis ha h hmin
  obtain ⟨q,hq⟩ := reduce_dot _ (a*(y*c+r*d)+3*b*d) h
  let s := y*(c-q*k)+r*(d-q*b)
  let t := d-q*b
  have det : a*t-b*s=y := by
    dsimp [t,s]
    rw [ha]
    linear_combination y*hd
  have pos : 0 < N s t := by
    apply norm_pos
    rintro ⟨eq,eq'⟩
    rw [eq,eq'] at det
    simp at det
    omega
  have hst : N a b ≤ N s t := hmin _ _ pos
  have dot : a*(y*c+r*d)+3*b*d-q*N a b = a*s+3*b*t := by
    dsimp [s,t,N]; rw [ha]; ring
  rw [dot] at hq
  have id : N a b*N s t=(a*s+3*b*t)^2+3*y^2 := by
    rw [← det]; unfold N; ring
  nlinarith [mul_le_mul_of_nonneg_left hst h.le]

private theorem mod_four (a : ℤ) : ∃ u : ℤ, a^2=4*u ∨ a^2=4*u+1 := by
  rcases (show a=2*(a/2) ∨ a=2*(a/2)+1 by omega) with e|e
  · exact ⟨(a/2)^2,Or.inl (by linear_combination (a+2*(a/2))*e)⟩
  · exact ⟨(a/2)^2+a/2,Or.inr (by linear_combination (a+2*(a/2)+1)*e)⟩

theorem norm_rep (y r : ℤ) (hy : 0<y) (ho : y%2=1) (hr : y ∣ r^2+3) :
    ∃ a b k : ℤ, a=y*k+r*b ∧ a^2+3*b^2=y := by
  obtain ⟨a,b,k,ha,h,hm⟩ := shortest y r hy
  have e := upper_bound ha h hm hy
  obtain ⟨u,hu⟩ := hr
  have hdiv : y ∣ N a b := by
    refine ⟨y*k^2+2*k*r*b+u*b^2,?_⟩
    unfold N; rw [ha]
    linear_combination b^2*hu
  have hneq : N a b ≠ 2*y := by
    obtain ⟨i,hi⟩ := mod_four a
    obtain ⟨j,hj⟩ := mod_four b
    unfold N
    omega
  have hp : y ≤ N a b := Int.le_of_dvd h hdiv
  have hp' : y ∣ N a b-y := dvd_sub hdiv (dvd_refl _)
  by_cases he : 0 < N a b-y
  · have := Int.le_of_dvd he hp'
    omega
  exact ⟨a,b,k,ha,show N a b=y by omega⟩
end A266004Lattice
#print axioms A266004Lattice.norm_rep


/-! Primitive cube representations by a²+3b² with odd norm force 3 ∣ b. -/
namespace A266004Lattice
private theorem inverse {u y : ℕ} (h : u.Coprime y) :
    ∃ d e : ℤ, d*(u:ℤ)+e*(y:ℤ)=1 := by
  refine ⟨u.gcdA y,u.gcdB y,?_⟩
  rw [mul_comm, mul_comm (u.gcdB y), ← Nat.gcd_eq_gcd_ab,h.gcd_eq_one]
  rfl

private theorem aligned {y z u : ℕ} (hy : 0 < y) (ho : y%2=1)
    (hc : u.Coprime y) (h : y^3=z^2+3*u^2) :
    ∃ a b k : ℤ, a^2+3*b^2=y ∧ a*u-b*z=(y:ℤ)*k := by
  have hn : (y:ℤ)^3=(z:ℤ)^2+3*(u:ℤ)^2 := by exact_mod_cast h
  obtain ⟨d,e,he⟩ := inverse hc
  let r := d*z
  have hroot : (y:ℤ) ∣ r^2+3 := by
    refine ⟨d^2*(y:ℤ)^2+3*e*(1+d*u),?_⟩
    dsimp [r]
    linear_combination -(d^2)*hn - 3*(1+d*u)*he
  obtain ⟨a,b,k,hk,ha⟩ := norm_rep y r (by omega) (by omega) hroot
  refine ⟨a,b,k*u-b*z*e,ha,?_⟩
  rw [hk]
  dsimp [r]
  linear_combination b*z*he

private theorem cube_dvd {a b y z u k : ℤ} (hn : y^3=z^2+3*u^2) (hk : a*u-b*z=y*k) :
    y^3 ∣ ((a^3-9*a*b^2)*u-3*b*(a^2-b^2)*z)*u^2 := by
  refine ⟨k^3+b^3*z-3*a*b^2*u,?_⟩
  have h := congrArg (fun t : ℤ => t^3) hk
  linear_combination h - (b^3*z-3*a*b^2*u)*hn

private theorem norm_cancel {S T y z u : ℤ} (hy : 0 < y)
    (he : S^2+3*T^2=y^3) (hn : y^3=z^2+3*u^2) (hd : y^3 ∣ S*u-T*z) :
    u=T ∨ u= -T := by
  have hid : (S*z+3*T*u)^2+3*(S*u-T*z)^2=(y^3)^2 := by
    calc
      _ = (S^2+3*T^2)*(z^2+3*u^2) := by ring
      _ = _ := by rw [he,← hn,sq (y^3)]
  obtain ⟨j,hj⟩ := hd
  have hzero : S*u-T*z=0 := by
    by_cases e : j=0
    · rw [hj,e,mul_zero]
    have hj' : 1 ≤ j^2 := by nlinarith [sq_pos_of_ne_zero e]
    have hlow := mul_le_mul_of_nonneg_left hj' (sq_nonneg (y^3))
    rw [hj,mul_pow] at hid
    nlinarith [sq_nonneg (S*z+3*T*u), show 0 < (y^3)^2 by positivity]
  rw [hzero] at hid
  have hsq : (S*z+3*T*u)^2=(y^3)^2 := by simpa using hid
  have hmul : u*y^3=T*(S*z+3*T*u) := by linear_combination -u*he + S*hzero
  have hp : (y^3)≠0 := by positivity
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h'|h'
  · left
    rw [h'] at hmul
    exact mul_right_cancel₀ hp hmul
  · right
    rw [h',mul_neg,← neg_mul] at hmul
    exact mul_right_cancel₀ hp hmul

theorem primitive {y z u : ℕ} (hy : 0 < y) (ho : y%2=1)
    (hc : u.Coprime y) (h : y^3=z^2+3*u^2) : 3 ∣ u := by
  obtain ⟨a,b,k,ha,hk⟩ := aligned hy ho hc h
  let S := a^3-9*a*b^2
  let T := 3*b*(a^2-b^2)
  have he : S^2+3*T^2=(y:ℤ)^3 := by
    dsimp [S,T]
    rw [← ha]
    ring
  have hn : (y:ℤ)^3=(z:ℤ)^2+3*(u:ℤ)^2 := by exact_mod_cast h
  have hd : (y:ℤ)^3 ∣ S*u-T*z := by
    obtain ⟨d,e,ef⟩ := inverse ((hc.pow_left 2).pow_right 3)
    push_cast at ef
    change d*(u:ℤ)^2+e*(y:ℤ)^3=1 at ef
    obtain ⟨w,hw⟩ := cube_dvd hn hk
    change (S*u-T*z)*(u:ℤ)^2=(y:ℤ)^3*w at hw
    refine ⟨d*w+e*(S*u-T*z),?_⟩
    linear_combination d*hw - (S*u-T*z)*ef
  have hu : (3:ℤ) ∣ (u:ℤ) := by
    rcases norm_cancel (by omega) he hn hd with e|e
    · exact ⟨b*(a^2-b^2),by rw [e]; dsimp [T]; ring⟩
    · exact ⟨-(b*(a^2-b^2)),by rw [e]; dsimp [T]; ring⟩
  exact_mod_cast hu
end A266004Lattice
#print axioms A266004Lattice.primitive


/-! An odd prime congruent to two modulo three divides a²+3b² only when
it divides both a and b. Cubing is injective over this finite field. -/
namespace A266004Lattice
private theorem cube_inj {p : ℕ} [Fact p.Prime] (hp : p%3=2)
    (x y : ZMod p) (he : x^3=y^3) : x=y := by
  have inv (a : ZMod p) : (a^3)^((2*p-1)/3)=a := by
    rw [← pow_mul, show 3*((2*p-1)/3)=2*p-1 by omega]
    by_cases h : a=0
    · rw [h,zero_pow (show 2*p-1≠0 by omega)]
    apply mul_right_cancel₀ h
    rw [← pow_succ,show 2*p-1+1=p*2 by omega,pow_mul,ZMod.pow_card,sq]
  rw [← inv x, he, inv]

theorem inert {p z u : ℕ} (hp : p.Prime) (h2 : p≠2) (hr : p%3=2)
    (he : p ∣ z^2+3*u^2) : p ∣ u := by
  let : Fact p.Prime := ⟨hp⟩
  have h : (z:ZMod p)^2+3*(u:ZMod p)^2=0 := by
    have h' : ((z^2+3*u^2:ℕ):ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ p).mpr he
    push_cast at h'
    exact h'
  have eq : (z:ZMod p)-u=2*u := by
    apply cube_inj hr
    calc
      _ = ((z:ZMod p)-3*u)*(z^2+3*u^2)+(2*u)^3 := by ring
      _ = _ := by rw [h,mul_zero,zero_add]
  have ez : (z:ZMod p)=3*u := by
    rw [← sub_add_cancel (z:ZMod p) u,eq]
    ring
  have zu : (12:ZMod p)*(u:ZMod p)^2=0 := by
    rw [ez] at h
    convert h using 1
    ring
  have h12 : (12:ZMod p)≠0 := by
    have hd : ¬ p ∣ 12 := by
      intro hd
      have hh := Nat.le_of_dvd (show 0<12 by decide) hd
      have : 2 ≤ p := hp.two_le
      have hj : p=5 ∨ p=8 ∨ p=11 := by omega
      rcases hj with rfl|rfl|rfl <;> revert hd <;> decide
    simpa using (mt (ZMod.natCast_eq_zero_iff 12 p).mp hd)
  exact (ZMod.natCast_eq_zero_iff _ p).mp
    (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp zu).resolve_left h12))

end A266004Lattice
#print axioms A266004Lattice.inert

/-! A least positive fourth-power base for a fixed three-times-square target. -/
namespace A266004Lattice

private theorem odd_cube {y z u : ℕ} (ho : u%2=1)
    (he : y^3=z^2+3*u^2) : y%2=1 := by
  have hz : z^2%8=0 ∨ z^2%8=1 ∨ z^2%8=4 := by
    have h : ∀ n : Fin 8, n.val^2%8=0 ∨ n.val^2%8=1 ∨ n.val^2%8=4 := by decide +kernel
    rw [Nat.pow_mod]
    exact h ⟨z%8,by omega⟩
  have hu : u^2%8=1 := by
    have h : ∀ n : Fin 8, n.val%2=1 → n.val^2%8=1 := by decide +kernel
    rw [Nat.pow_mod]
    exact h ⟨u%8,by omega⟩ (show u%8%2=1 by omega)
  by_contra hy
  have hd : 2 ∣ y := by omega
  obtain ⟨k,hk⟩ := hd
  have eq : y^3%8=0 := by
    rw [hk,mul_pow]
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right 8 _)
  rw [he,Nat.add_mod,Nat.mul_mod 3,hu] at eq
  omega

private theorem norm_div {p z u : ℕ} (hp : p.Prime) (h2 : p≠2)
    (hd : p ∣ z^2+3*u^2) (hg : p ∣ u ∨ p%3=2) :
    ∃ Z U, z=p*Z ∧ u=p*U := by
  have hv : p ∣ u := hg.elim id (fun h => inert hp h2 h hd)
  have hz : p ∣ z^2 :=
    (Nat.dvd_add_left (Nat.dvd_mul_left_of_dvd
      (dvd_pow hv (show 2≠0 by decide)) 3)).mp hd
  obtain ⟨U,hU⟩ := hv
  obtain ⟨Z,hZ⟩ := hp.dvd_of_dvd_pow hz
  exact ⟨Z,U,hZ,hU⟩

private theorem peel {p y z u : ℕ} (hp : p.Prime) (h2 : p≠2)
    (he : y^3=z^2+3*u^2) (hy : p∣y) (hu : p∣u)
    (hg : p^3 ∣ u ∨ p%3=2) :
    ∃ y' z' u', u=p^3*u' ∧ y'^3=z'^2+3*u'^2 := by
  have hd : p ∣ z^2+3*u^2 := he ▸ dvd_pow hy (by decide)
  obtain ⟨Z,U,hZ,hU⟩ := norm_div hp h2 hd (Or.inl hu)
  obtain ⟨Y,hY⟩ := hy
  rw [hZ,hU,hY] at he
  have h : p*Y^3=Z^2+3*U^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
    linear_combination he
  have hU' : p^2 ∣ U ∨ p%3=2 := by
    refine hg.imp_left ?_
    rintro ⟨v,hv⟩
    refine ⟨v,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    rw [← hU,hv]; ring
  obtain ⟨A,B,hA,hB⟩ := norm_div hp h2 (show p ∣ Z^2+3*U^2 from ⟨_,h.symm⟩)
    (hU'.imp_left (fun hu => (dvd_pow_self p (by decide : 2≠0)).trans hu))
  rw [hA,hB] at h
  have h1 : Y^3=p*(A^2+3*B^2) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination h
  obtain ⟨y',hy'⟩ := hp.dvd_of_dvd_pow (show p ∣ Y^3 from ⟨_,h1⟩)
  rw [hy'] at h1
  have h2' : p^2*y'^3=A^2+3*B^2 := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    linear_combination h1
  have hB' : p ∣ B ∨ p%3=2 := by
    refine hU'.imp_left ?_
    rintro ⟨v,hv⟩
    refine ⟨v,Nat.eq_of_mul_eq_mul_left hp.pos ?_⟩
    rw [← hB,hv]; ring
  obtain ⟨z',u',hz',hu'⟩ := norm_div hp h2 (show p ∣ A^2+3*B^2 by
    rw [← h2',sq,mul_assoc]; exact Nat.dvd_mul_right _ _) hB'
  rw [hz',hu'] at h2'
  refine ⟨y',z',u',by rw [hU,hB,hu']; ring,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2)
  linear_combination h2'

theorem noMordell {u a b y z : ℕ}
    (ho : u%2=1) (h3 : ¬3 ∣ u) (hab : u=a^3*b)
    (hb : ∀ p : ℕ, p.Prime → p∣b → p%3=2) (he : y^3=z^2+3*u^2) : False := by
  induction u using Nat.strongRecOn generalizing a b y z with
  | ind u ih =>
    have huo : 0<u := by omega
    have hyo := odd_cube ho he
    by_cases hc : u.Coprime y
    · exact h3 (primitive (by omega) hyo hc he)
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd u y≠1 from hc)
    have pu := hd.trans (Nat.gcd_dvd_left u y)
    have py := hd.trans (Nat.gcd_dvd_right u y)
    have h2 : p≠2 := by intro h; rw [h] at pu; omega
    have hp' : p^3∣u ∨ p%3=2 := by
      rw [hab] at pu
      rcases hp.dvd_mul.mp pu with ha|h
      · left
        rw [hab]
        exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow ha) 3) _
      · exact Or.inr (hb _ hp h)
    obtain ⟨y',z',u',hu',he'⟩ := peel hp h2 he py pu hp'
    have ult : u'<u := by
      have hv : 0<u' := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hu'; omega)
      have hw : 1<p^3 := one_lt_pow₀ hp.one_lt (by decide)
      nlinarith [mul_lt_mul_of_pos_right hw hv]
    have hdiv : u'∣u := ⟨p^3,by rw [hu',mul_comm]⟩
    have ho' : u'%2=1 := by
      have : ¬2 ∣ u' := fun h => (show ¬2 ∣ u by omega) (h.trans hdiv)
      omega
    have h3' : ¬3 ∣ u' := fun h => h3 (h.trans hdiv)
    by_cases ha : p∣a
    · obtain ⟨v,hv⟩ := ha
      have hv' : u'=v^3*b := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
        rw [← hu',hab,hv]; ring
      exact ih _ ult ho' h3' hv' hb he'
    · have pb : p^3 ∣ b := by
        apply (((hp.coprime_iff_not_dvd.mpr ha).pow_left 3).pow_right 3).dvd_of_dvd_mul_left
        exact ⟨u',hab.symm.trans hu'⟩
      obtain ⟨v,hv⟩ := pb
      have hv' : u'=a^3*v := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3)
        rw [← hu',hab,hv]; ring
      exact ih _ ult ho' h3' hv'
        (fun q hq h => hb q hq (h.trans (by rw [hv]; exact dvd_mul_left _ _))) he'

theorem least_one {u a b : ℕ}
    (ho : u%2=1) (h3 : ¬3 ∣ u) (hab : u=a^3*b)
    (hb : ∀ p : ℕ, p.Prime → p∣b → p%3=2) :
    IsLeast {x : ℕ | ∃ y z : ℕ, y^3=x^4+z^2+3*u^2} 1 := by
  refine ⟨⟨4*u^2+1,8*u^3+3*u,by ring⟩,?_⟩
  rintro x ⟨y,z,he⟩
  by_contra h
  rw [show x=0 by omega] at he
  simp only [zero_pow (show 4≠0 by decide),zero_add] at he
  exact noMordell ho h3 hab hb he

end A266004Lattice
#print axioms A266004Lattice.least_one

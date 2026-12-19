import Std.Tactic

/-!
# Sixth-power multiples avoiding any prescribed finite set of primes

For each positive n and positive modulus M we construct d coprime to M
with x⁴+z²+n d⁶=y³, all coordinates positive. This includes M=n.

First construct a rational solution of the simpler two-square equation.
Take H=(f,g), W=(u/d,v/d), J(a,b)=(-b,a). Solve the two linear conditions

  2 H·W = 3r²−e²,
  2e H·JW = r³−3re²−‖H‖²−n.

Then y₀=‖W‖²−2r and (p₀,q₀)=W(y₀−r)+e JW+H satisfy y₀³=p₀²+q₀²+n.
Clearing denominators gives y³=p²+q²+d⁶ n.

Choose r,e,f,g by the Chinese remainder theorem. At odd primes, two
specializations have first coordinates whose integer linear combination
is 8. A common divisor argument splits the odd part of M into blocks on
which one of the two choices works. A finite calculation modulo 1024
handles the prime 2. After clearing the odd denominator, |p|=s² R
with s equal to 1 or 2 and R odd and coprime to M. Multiplying by R⁶
replaces the first square by (s R²)⁴. The final multiplier R|d|
is still coprime to M.
-/

namespace A266004Avoid

private def D (e f g : Int) := 2*e*(f^2+g^2)
private def A (r e : Int) := e*(3*r^2-e^2)
private def B (n r e f g : Int) := r^3-3*r*e^2-(f^2+g^2)-n
private def U (n r e f g : Int) := f*A r e+g*B n r e f g
private def V (n r e f g : Int) := g*A r e-f*B n r e f g
private def Y (r d u v : Int) := u^2+v^2-2*r*d^2
private def P (r e f d u v : Int) := u*(Y r d u v-r*d^2)-e*v*d^2+f*d^3
private def Q (r e g d u v : Int) := v*(Y r d u v-r*d^2)+e*u*d^2+g*d^3
private def F (n r e f g : Int) := P r e f (D e f g) (U n r e f g) (V n r e f g)
private def G (n r e f g : Int) := Q r e g (D e f g) (U n r e f g) (V n r e f g)

private theorem norm_identity (n r e f g d u v : Int) (_hd : d≠0)
    (hc : 2*(f*u+g*v)=d*(3*r^2-e^2))
    (hs : 2*e*(g*u-f*v)=d*(r^3-3*r*e^2-(f^2+g^2)-n)) :
    (Y r d u v)^3=(P r e f d u v)^2+(Q r e g d u v)^2+d^6*n := by
  have h₁ := congrArg (fun z => z*d^3*(u^2+v^2-3*r*d^2)) hc
  have h₂ := congrArg (fun z => z*d^5) hs
  dsimp [P,Q,Y]
  grind only

private theorem scaled_identity (n r e f g h d u v : Int) (hh : h≠0) (hd : d≠0)
    (hD : D e f g=h*d) (hU : U n r e f g=h*u) (hV : V n r e f g=h*v) :
    (Y r d u v)^3=(P r e f d u v)^2+(Q r e g d u v)^2+d^6*n ∧
    F n r e f g=h^3*P r e f d u v ∧ G n r e f g=h^3*Q r e g d u v := by
  have hc : 2*e*(f*U n r e f g+g*V n r e f g)=D e f g*A r e := by
    dsimp [U,V,D]; grind only
  have hs : 2*e*(g*U n r e f g-f*V n r e f g)=D e f g*B n r e f g := by
    dsimp [U,V,D]; grind only
  have he : e≠0 := by
    intro he
    have hne := Int.mul_ne_zero hh hd
    dsimp [D] at hD
    grind only
  rw [hU,hV,hD] at hc hs
  refine ⟨norm_identity _ _ _ _ _ _ _ _ hd ?_ ?_,?_,?_⟩
  · apply Int.eq_of_mul_eq_mul_left (Int.mul_ne_zero hh he)
    dsimp [A] at hc
    grind only
  · apply Int.eq_of_mul_eq_mul_left hh
    dsimp [B] at hs
    grind only
  · unfold F
    rw [hU,hV,hD]
    dsimp [P,Y]; grind only
  · unfold G
    rw [hU,hV,hD]
    dsimp [Q,Y]; grind only

private def a (n : Int) := 2-6*n-n^2
private def b (n : Int) := 2-4*n-3*n^2-n^3

private theorem values (n : Int) :
    F n 0 1 1 0=a n ∧ G n 0 1 1 0= -(b n) ∧
    F n 0 1 0 1=b n ∧ G n 0 1 0 1=a n := by
  dsimp [F,G,D,U,V,A,B,P,Q,Y,a,b]
  grind only

private theorem ab_eight (n : Int) :
    (-3*n^2-10*n-15)*a n+(3*n+19)*b n=8 := by dsimp [a,b]; grind only

private theorem down {a b c : Nat} (hd : a ∣ b) (h : b.Coprime c) : a.Coprime c := by
  exact Nat.gcd_eq_one_iff.mpr (fun i h₁ h₂ =>
    Nat.gcd_eq_one_iff.mp h i (Nat.dvd_trans h₁ hd) h₂)

private theorem factor_odd (M : Nat) (hM : 0<M) :
    ∃ k m : Nat, M=2^k*m ∧ m%2=1 := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    by_cases h : M%2=1
    · exact ⟨0,M,by simp,h⟩
    obtain ⟨t,ht⟩ : ∃ t, M=2*t := ⟨M/2,by omega⟩
    obtain ⟨k,m,hk,ho⟩ := ih t (by omega) (by omega)
    exact ⟨k+1,m,by rw [ht,hk,Nat.pow_succ]; ac_rfl,ho⟩

private theorem odd_two {m : Nat} (h : m%2=1) : m.Coprime 2 := by
  change Nat.gcd m 2 = 1
  rw [Nat.gcd_comm,Nat.gcd_rec,h,Nat.gcd_one_left]

private theorem split_aux (X Z m : Nat) (hm : 0<m)
    (hc : m.Coprime (Nat.gcd X Z)) :
    ∃ p q : Nat, m=p*q ∧ p.Coprime q ∧ p.Coprime X ∧ q.Coprime Z := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    let g := Nat.gcd m X
    by_cases hg : g=1
    · exact ⟨m,1,by omega,Nat.gcd_one_right _,hg,Nat.gcd_one_left _⟩
    have hg₀ : 0 < g := Nat.gcd_pos_of_pos_left X hm
    obtain ⟨k,hk⟩ : g ∣ m := Nat.gcd_dvd_left m X
    have hk₀ : 0<k := by
      by_cases h : k=0
      · rw [h,Nat.mul_zero] at hk; omega
      · omega
    have hk₁ : k<m := by
      have := Nat.mul_le_mul_right k (show 2≤g by omega)
      omega
    have hkm : k ∣ m := ⟨g,by rw [hk,Nat.mul_comm]⟩
    obtain ⟨p,q,hpq,hco,hp,hq⟩ := ih k hk₁ hk₀ (down hkm hc)
    have hpg : p.Coprime g := (down (Nat.gcd_dvd_right m X) hp.symm).symm
    have hgz : g.Coprime Z := by
      change Nat.gcd (Nat.gcd m X) Z = 1
      rw [Nat.gcd_assoc]; exact hc
    exact ⟨p,q*g,by rw [hk,hpq]; ac_rfl,hco.mul_right hpg,hp,hq.mul_left hgz⟩

private theorem ab_split (m : Nat) (ho : m%2=1) (n : Int) :
    ∃ p q : Nat, m=p*q ∧ p.Coprime q ∧ p.Coprime (a n).natAbs ∧
      q.Coprime (b n).natAbs := by
  apply split_aux _ _ m (by omega)
  have h₈ : m.Coprime 8 := (odd_two ho).pow_right 3
  apply Nat.gcd_eq_one_iff.mpr
  intro i hi hd
  have ha := Nat.dvd_trans hd (Nat.gcd_dvd_left _ _)
  have hb := Nat.dvd_trans hd (Nat.gcd_dvd_right _ _)
  have hai : (i:Int) ∣ a n := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr ha)
  have hbi : (i:Int) ∣ b n := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hb)
  have hi₈ : (i:Int) ∣ 8 := by
    rw [← ab_eight n]
    exact Int.dvd_add (Int.dvd_trans hai (Int.dvd_mul_left _ _))
      (Int.dvd_trans hbi (Int.dvd_mul_left _ _))
  exact Nat.gcd_eq_one_iff.mp h₈ i hi (Int.ofNat_dvd.mp hi₈)

/-- Piecewise choices for the residue modulo 1024. -/
private def row (n : Nat) : Int × Int × Int × Int :=
  if n%2=1 then (-1,1,-1,0) else
  if n%8=6 then (-1,1,-1,-1) else
  if n%32=18 then (-1,1,-1,-1) else
  if n%4=2 then (-1,1,-1,1) else
  if n%16=4 then (-2,2,0,-2) else
  if n%32=12 then (-2,2,0,-2) else
  if n%32=0 then (0,2,-2,-2) else
  if n%128=112 then (0,2,-2,-2) else
  if n%8=4 then (0,2,-2,0) else
  if n%16=0 then (0,2,-2,2) else
  if n%64=40 then (-2,2,-2,-2) else
  if n%32=8 then (-2,2,-2,2) else
  if n%128=88 then (0,4,-2,-2) else
  if n%64=24 then (0,4,-2,2) else
  if n%256=184 then (0,8,-2,-2) else
  if n%128=56 then (0,8,-2,2) else
  if n%256=120 then (-4,8,-2,-2) else
  (-4,8,-2,2)

private abbrev local_row (n r e f g : Int) : Prop :=
  let h := D e f g
  let u := U n r e f g
  let v := V n r e f g
  let p := P r e f 1 (u/h) (v/h)
  0<h ∧ h ∣ 128 ∧ h ∣ u ∧ h ∣ v ∧ (p%2=1 ∨ p%8=4)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
private theorem even_rows (i : Fin 1024) :
    ∃ r e f g, local_row i.val r e f g := by
  have tab : ∀ j : Fin 1024, let w := row j.val
    local_row j.val w.1 w.2.1 w.2.2.1 w.2.2.2 := by decide +kernel
  exact ⟨_,_,_,_,tab i⟩

private theorem bezout (p q : Nat) (h : p.Coprime q) :
    ∃ i j : Int, i*p+j*q=1 := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    by_cases hz : p=0
    · subst p
      change Nat.gcd 0 q=1 at h
      rw [Nat.gcd_zero_left] at h
      exact ⟨0,1,by omega⟩
    change Nat.gcd p q=1 at h
    rw [Nat.gcd_rec] at h
    obtain ⟨i,j,hi⟩ := ih (q%p) (Nat.mod_lt q (by omega)) p h
    have he := congrArg (fun x : Nat => i*(x:Int)) (Nat.mod_add_div q p)
    simp only [Int.natCast_add,Int.natCast_mul] at he
    exact ⟨j-i*(q/p : Nat),i,by grind only⟩

private theorem rem_iff (x y m : Int) : x%m=y%m ↔ m ∣ x-y := by
  rw [Int.dvd_iff_emod_eq_zero, Int.emod_eq_emod_iff_emod_sub_eq_zero]

private theorem crt (p q : Nat) (hc : p.Coprime q) (a b : Int) :
    ∃ x : Int, x%p=a%p ∧ x%q=b%q := by
  obtain ⟨i,j,h⟩ := bezout p q hc
  refine ⟨a*j*q+b*i*p,?_,?_⟩
  · rw [rem_iff]
    have h' := congrArg (fun t => a*t) h
    exact ⟨(b-a)*i, by grind only⟩
  · rw [rem_iff]
    have h' := congrArg (fun t => b*t) h
    exact ⟨(a-b)*j, by grind only⟩

private theorem rem_down {p q : Nat} {x y : Int} (hd : p ∣ q)
    (he : x%q=y%q) : x%p=y%p := by
  rw [← Int.emod_emod_of_dvd x (Int.ofNat_dvd.mpr hd),
    ← Int.emod_emod_of_dvd y (Int.ofNat_dvd.mpr hd),he]

private theorem crt3 (p q : Nat) (hc : p.Coprime q) (ho : (p*q)%2=1) (a b c : Int) :
    ∃ x : Int, x%p=a%p ∧ x%q=b%q ∧ x%1024=c%1024 := by
  have h₂ : (p*q).Coprime 1024 := (odd_two ho).pow_right 10
  obtain ⟨y,hp,hq⟩ := crt p q hc a b
  obtain ⟨x,hx,he⟩ := crt (p*q) 1024 h₂ y c
  exact ⟨x,(rem_down (Nat.dvd_mul_right p q) hx).trans hp,
    (rem_down (Nat.dvd_mul_left q p) hx).trans hq,he⟩

private theorem base_rem {m n r e f g n' r' e' f' g' : Int}
    (hn : n%m=n'%m) (hr : r%m=r'%m) (he : e%m=e'%m) (hf : f%m=f'%m) (hg : g%m=g'%m) :
    (D e f g)%m=(D e' f' g')%m ∧
    (U n r e f g)%m=(U n' r' e' f' g')%m ∧
    (V n r e f g)%m=(V n' r' e' f' g')%m := by
  simp only [D,U,V,A,B,Int.pow_succ,Int.pow_zero,Int.one_mul,
    Int.mul_emod,Int.add_emod,Int.sub_emod,Int.emod_emod,hn,hr,he,hf,hg,and_self]

private theorem pq_rem {m r e f g d u v r' e' f' g' d' u' v' : Int}
    (hr : r%m=r'%m) (he : e%m=e'%m) (hf : f%m=f'%m) (hg : g%m=g'%m)
    (hd : d%m=d'%m) (hu : u%m=u'%m) (hv : v%m=v'%m) :
    (P r e f d u v)%m=(P r' e' f' d' u' v')%m ∧
    (Q r e g d u v)%m=(Q r' e' g' d' u' v')%m := by
  simp only [P,Q,Y,Int.pow_succ,Int.pow_zero,Int.one_mul,
    Int.mul_emod,Int.add_emod,Int.sub_emod,Int.emod_emod,hr,he,hf,hg,hd,hu,hv,and_self]

private theorem full_rem (n : Int) {m r e f g r' e' f' g' : Int}
    (hr : r%m=r'%m) (he : e%m=e'%m) (hf : f%m=f'%m) (hg : g%m=g'%m) :
    (D e f g)%m=(D e' f' g')%m ∧
    (F n r e f g)%m=(F n r' e' f' g')%m ∧
    (G n r e f g)%m=(G n r' e' f' g')%m := by
  obtain ⟨hD,hU,hV⟩ := base_rem (n:=n) rfl hr he hf hg
  exact ⟨hD,pq_rem hr he hf hg hD hU hV⟩

private theorem eight_rem {x y : Int} (h : x%1024=y%1024) : x%8=y%8 := by omega

private theorem divide_rem (h x y : Int) (hh : h ∣ 128) (hr : x%1024=y%1024)
    (hy : h ∣ y) : ∃ u : Int, x=h*u ∧ u%8=(y/h)%8 := by
  rw [rem_iff] at hr
  obtain ⟨k,hk⟩ := hh
  obtain ⟨t,ht⟩ := hr
  refine ⟨y/h+8*k*t,?_,?_⟩
  · have h₁ := Int.mul_ediv_cancel' hy
    have h₂ := congrArg (fun z => 8*z*t) hk
    grind only
  · rw [rem_iff]
    exact ⟨k*t,by grind only⟩

private theorem at_two {n r e f g n' r' e' f' g' : Int}
    (hn : n%1024=n'%1024) (hr : r%1024=r'%1024) (he : e%1024=e'%1024)
    (hf : f%1024=f'%1024) (hg : g%1024=g'%1024)
    (h : local_row n' r' e' f' g') :
    ∃ h d u v : Int, h≠0 ∧ d%2=1 ∧
      D e f g=h*d ∧ U n r e f g=h*u ∧ V n r e f g=h*v ∧
      ((P r e f d u v)%2=1 ∨ (P r e f d u v)%8=4) := by
  obtain ⟨hd,hu,hv⟩ := base_rem hn hr he hf hg
  let k := D e' f' g'
  obtain ⟨hk,h₁,h₂,h₃,h₄⟩ := h
  change 0 < k at hk
  obtain ⟨d,hd',hd₈⟩ := divide_rem k _ _ h₁ hd (Int.dvd_refl k)
  obtain ⟨u,hu',hu₈⟩ := divide_rem k _ _ h₁ hu h₂
  obtain ⟨v,hv',hv₈⟩ := divide_rem k _ _ h₁ hv h₃
  have hd₁ : d%8=1%8 := by
    rw [hd₈,Int.ediv_self (by omega : k≠0)]
  have hp := (pq_rem (eight_rem hr) (eight_rem he) (eight_rem hf) (eight_rem hg)
    hd₁ hu₈ hv₈).1
  refine ⟨k,d,u,v,by omega,by omega,hd',hu',hv',?_⟩
  change (P r' e' f' 1 (U n' r' e' f' g'/k) (V n' r' e' f' g'/k))%2=1 ∨
    (P r' e' f' 1 (U n' r' e' f' g'/k) (V n' r' e' f' g'/k))%8=4 at h₄
  omega

private theorem rem_coprime {m : Nat} {x y : Int}
    (hr : x%m=y%m) (hy : m.Coprime y.natAbs) : m.Coprime x.natAbs := by
  apply Nat.gcd_eq_one_iff.mpr
  intro i hi hx
  apply Nat.gcd_eq_one_iff.mp hy i hi
  rw [← Int.ofNat_dvd,Int.dvd_natAbs,Int.dvd_iff_emod_eq_zero,← rem_down hi hr,
    ← Int.dvd_iff_emod_eq_zero,← Int.dvd_natAbs,Int.ofNat_dvd]
  exact hx

private theorem nonzero (n : Nat) (hn : 0<n) :
    0 < (a n).natAbs*(b n).natAbs := by
  have hp : 0 < (n:Int)^3 := Int.pow_pos (by omega)
  have hq := Int.sq_nonneg (n:Int)
  apply Nat.mul_pos <;> rw [Int.natAbs_pos]
  · unfold a; omega
  · unfold b; omega

/-- Enlarging the odd modulus beyond |ab| also rules out q₀=0. -/
private theorem large_modulus (n m : Nat) (ho : m%2=1) :
    ∃ p q : Nat, m ∣ p*q ∧ (p*q)%2=1 ∧ (a n).natAbs*(b n).natAbs < p*q ∧
      p.Coprime q ∧ p.Coprime (a n).natAbs ∧ q.Coprime (b n).natAbs := by
  let w := (a n).natAbs*(b n).natAbs
  let M := m*(2*w+1)
  have hM : M%2=1 := by dsimp [M]; rw [Nat.mul_mod, ho]; omega
  obtain ⟨p,q,hpq,hco,hp,hq⟩ := ab_split M hM n
  have hs : w<M := by
    have := Nat.mul_le_mul_right (2*w+1) (show 1 ≤ m by omega)
    dsimp [M]; omega
  refine ⟨p,q,?_,?_,?_,hco,hp,hq⟩
  · rw [← hpq]; exact Nat.dvd_mul_right _ _
  · rw [← hpq]; exact hM
  · rw [← hpq]; exact hs

private theorem at_odd (n m p q : Nat) (r e f g : Int)
    (hn : 0<n) (hm : m ∣ p*q)
    (hb : (a n).natAbs*(b n).natAbs < p*q)
    (hp : p.Coprime (a n).natAbs) (hq : q.Coprime (b n).natAbs)
    (hrp : r%p=0%p) (hep : e%p=1%p) (hfp : f%p=1%p) (hgp : g%p=0%p)
    (hrq : r%q=0%q) (heq : e%q=1%q) (hfq : f%q=0%q) (hgq : g%q=1%q)
    (ho' : (p*q)%2=1) :
    m.Coprime (D e f g).natAbs ∧ m.Coprime (F n r e f g).natAbs ∧
      G n r e f g≠0 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := values n
  obtain ⟨hdp,hap,hbp⟩ := full_rem n hrp hep hfp hgp
  obtain ⟨hdq,haq,hbq⟩ := full_rem n hrq heq hfq hgq
  rw [h₁] at hap
  rw [h₂] at hbp
  rw [h₃] at haq
  rw [h₄] at hbq
  have h₂p := down (Nat.dvd_mul_right p q) (odd_two ho')
  have h₂q := down (Nat.dvd_mul_left q p) (odd_two ho')
  refine ⟨down hm ?_,down hm ((rem_coprime hap hp).mul_left (rem_coprime haq hq)),?_⟩
  · exact (rem_coprime hdp h₂p).mul_left (rem_coprime hdq h₂q)
  · intro hz
    rw [hz,Int.zero_emod] at hbp hbq
    have h₅ : p ∣ (b n).natAbs := by
      rw [← Int.ofNat_dvd,Int.dvd_natAbs,← Int.dvd_neg,Int.dvd_iff_emod_eq_zero]
      exact hbp.symm
    have h₆ : q ∣ (a n).natAbs := by
      rw [← Int.ofNat_dvd,Int.dvd_natAbs,Int.dvd_iff_emod_eq_zero]
      exact hbq.symm
    have hd := Nat.mul_dvd_mul h₅ h₆
    rw [Nat.mul_comm (b n).natAbs] at hd
    exact Nat.not_le_of_gt hb (Nat.le_of_dvd (nonzero n hn) hd)

private theorem obtain_data (n m : Nat) (hn : 0<n) (ho : m%2=1) :
    ∃ d y p q : Int, d%2=1 ∧ (p%2=1 ∨ p%8=4) ∧ m.Coprime d.natAbs ∧
      m.Coprime p.natAbs ∧ q≠0 ∧ y^3=p^2+q^2+d^6*n := by
  obtain ⟨p,q,hm,ho',hb,hco,hp,hq⟩ := large_modulus n m ho
  obtain ⟨r₀,e₀,f₀,g₀,h₀⟩ := even_rows ⟨n%1024,by omega⟩
  obtain ⟨r,hrp,hrq,hr⟩ := crt3 p q hco ho' 0 0 r₀
  obtain ⟨e,hep,heq,he⟩ := crt3 p q hco ho' 1 1 e₀
  obtain ⟨f,hfp,hfq,hf⟩ := crt3 p q hco ho' 1 0 f₀
  obtain ⟨g,hgp,hgq,hg⟩ := crt3 p q hco ho' 0 1 g₀
  obtain ⟨h,d,u,v,hh,hd,hD,hU,hV,hP⟩ :=
    at_two (n:=n) (n':=(n%1024 : Nat)) (by omega) hr he hf hg h₀
  obtain ⟨hy,hF,hG⟩ := scaled_identity _ _ _ _ _ _ _ _ _ hh (by omega) hD hU hV
  obtain ⟨cd,cf,ng⟩ :=
    at_odd n m p q r e f g hn hm hb hp hq hrp hep hfp hgp hrq heq hfq hgq ho'
  rw [hD,Int.natAbs_mul] at cd
  rw [hF,Int.natAbs_mul] at cf
  rw [hG] at ng
  exact ⟨d,Y r d u v,P r e f d u v,Q r e g d u v,hd,hP,
    (down (Nat.dvd_mul_left _ _) cd.symm).symm,
    (down (Nat.dvd_mul_left _ _) cf.symm).symm,
    fun hq => ng (by rw [hq,Int.mul_zero]),hy⟩

private theorem clear_signs (n : Nat) (d y p q : Int)
    (he : y^3=p^2+q^2+d^6*n) :
    y.natAbs^3=p.natAbs^2+q.natAbs^2+d.natAbs^6*n := by
  have sq (z : Int) : (z.natAbs:Int)^2=z^2 := by
    rcases Int.natAbs_eq z with h|h
    · rw [← h]
    · have hh := congrArg (fun t => t^2) h
      grind only
  have h₆ : (d.natAbs:Int)^6=d^6 := by
    have hh := congrArg (fun t => t^3) (sq d)
    grind only
  have h : y^3=((p.natAbs^2+q.natAbs^2+d.natAbs^6*n:Nat):Int) := by
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,h₆,sq]
    exact he
  have h₁ := congrArg Int.natAbs h
  rw [Int.natAbs_pow,Int.natAbs_natCast] at h₁
  exact h₁

private theorem square_odd (p : Int) (hp : p%2=1 ∨ p%8=4) :
    ∃ s r : Nat, 0<s ∧ r%2=1 ∧ p.natAbs=s^2*r := by
  have he : p.natAbs%2=1 ∨ p.natAbs%8=4 := by
    rcases Int.natAbs_eq p with h|h <;> omega
  rcases he with h|h
  · exact ⟨1,p.natAbs,by decide,h,by simp⟩
  · exact ⟨2,p.natAbs/4,by decide,by omega,by omega⟩

/-- Every positive input n admits a represented sixth-power multiple
whose multiplier is coprime to any prescribed positive modulus M.
All three coordinates are strictly positive. -/
theorem avoid (n M : Nat) (hn : 0<n) (hM : 0<M) :
    ∃ d x y z : Nat, 0<d ∧ Nat.gcd M d=1 ∧ 0<x ∧ 0<y ∧ 0<z ∧
      y^3=x^4+z^2+n*d^6 := by
  obtain ⟨k,m,hk,ho⟩ := factor_odd M hM
  obtain ⟨d,y,p,q,hd,hp,cd,cp,hq,he⟩ := obtain_data n m hn ho
  obtain ⟨s,r,hs,hr,hpr⟩ := square_odd p hp
  have cr : m.Coprime r := (down
    (show r ∣ p.natAbs from ⟨s^2, by rw [hpr,Nat.mul_comm]⟩) cp.symm).symm
  have hd' : d.natAbs%2=1 := by rcases Int.natAbs_eq d with h|h <;> omega
  have co : M.Coprime (r*d.natAbs) := by
    rw [hk]
    exact ((odd_two hr).symm.mul_right (odd_two hd').symm).pow_left k |>.mul_left
      (cr.mul_right cd)
  have hr' : 0<r := by omega
  have hd₀ : 0<d.natAbs := by omega
  have hq₀ := Int.natAbs_pos.mpr hq
  have h := clear_signs n d y p q he
  have hy : 0<y.natAbs := by
    by_cases hz : y.natAbs=0
    · rw [hz] at h
      have h₁ := Nat.pow_pos (n:=2) hq₀
      omega
    · omega
  refine ⟨r*d.natAbs,s*r^2,r^2*y.natAbs,r^3*q.natAbs,
    Nat.mul_pos hr' hd₀,co,Nat.mul_pos hs (Nat.pow_pos hr'),
    Nat.mul_pos (Nat.pow_pos hr') hy,Nat.mul_pos (Nat.pow_pos hr') hq₀,?_⟩
  rw [Nat.mul_pow,h,hpr]
  grind only

theorem coprime_to_input (n : Nat) (hn : 0<n) :
    ∃ d x y z : Nat, 0<d ∧ Nat.gcd n d=1 ∧ 0<x ∧ 0<y ∧ 0<z ∧
      y^3=x^4+z^2+n*d^6 := avoid n n hn hn

end A266004Avoid
#print axioms A266004Avoid.avoid
#print axioms A266004Avoid.coprime_to_input

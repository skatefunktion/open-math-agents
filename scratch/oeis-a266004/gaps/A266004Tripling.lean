import Std.Tactic

/-!
# Many representations with a common offset in prescribed congruence classes

For m,z > 0, a single d congruent to z² modulo m admits arbitrarily
prescribed finite multiplicity as x⁴+w². The proof iterates tripling
on L*a⁴+c²=(1+L)*b⁴ with L=z²*(3m)⁴. Denominators b are 1 modulo 9m.
At stage k the reduced x numerators are 3^i times a unit modulo 3,
for 0 ≤ i ≤ k. This distinguishes the witnesses after clearing
denominators. Only integer polynomial identities are needed.
-/
namespace A266004Tripling

private def F (s t : Int) := 3*s^2-6*s*t-t^2
private def G (s t : Int) := s^2+6*s*t-3*t^2
private def H (s t : Int) := s^4-28*s^3*t+6*s^2*t^2-28*s*t^3+t^4

private theorem triple (s t : Int) :
    t*(F s t)^4 + (s-t)*(H s t)^2 = s*(G s t)^4 := by
  unfold F G H
  grind only

private abbrev R (m a b : Int) := a%m=b%m
private theorem plus {m a b c d : Int} (h : R m a b) (k : R m c d) :
    R m (a+c) (b+d) := by
  unfold R at *; rw [Int.add_emod,Int.add_emod b,h,k]
private theorem minus {m a b c d : Int} (h : R m a b) (k : R m c d) :
    R m (a-c) (b-d) := by
  unfold R at *; rw [Int.sub_emod,Int.sub_emod b,h,k]
private theorem times {m a b c d : Int} (h : R m a b) (k : R m c d) :
    R m (a*c) (b*d) := by
  unfold R at *; rw [Int.mul_emod,Int.mul_emod b,h,k]
private theorem power {m a b : Int} (h : R m a b) (n : Nat) : R m (a^n) (b^n) := by
  induction n with
  | zero => simp [R]
  | succ n ih => rw [Int.pow_succ, Int.pow_succ]; exact times ih h

private theorem smaller {m n a b : Int} (d : n ∣ m) (h : R m a b) :
    R n a b := by
  unfold R at *
  rw [← Int.emod_emod_of_dvd a d,← Int.emod_emod_of_dvd b d,h]

private theorem prod {m a b : Int} (ha : R m a 1) (hb : R m b 1) :
    R m (a*b) 1 := by simpa only [Int.mul_one] using times ha hb

private def Pair (L b : Int) (i : Nat) (q c : Int) :=
  R 3 q 1 ∧ R 3 c 1 ∧ L*((3:Int)^i*q)^4+c^2=(1+L)*b^4

private theorem rescale {L b g : Int} (hg : R 3 g 1) {i : Nat} {q c : Int}
    (h : Pair L b i q c) : Pair L (b*g) i (q*g) (c*g^2) := by
  obtain ⟨hq,hc,he⟩ := h
  have hg2 : R 3 (g^2) 1 := power hg 2
  refine ⟨prod hq hg,prod hc hg2,?_⟩
  rw [← Int.mul_assoc, Int.mul_pow, @Int.mul_pow c _ 2, ← @Int.pow_mul g 2 2, @Int.mul_pow b _ 4]
  change L*(((3:Int)^i*q)^4*g^4)+c^2*g^4=(1+L)*(b^4*g^4)
  rw [← Int.mul_assoc, ← Int.add_mul, he, Int.mul_assoc]

private theorem step {L b m : Int} (hl : R (9*m) L 0) (hb : R (9*m) b 1)
    {i : Nat} {q c : Int} (h : Pair L b i q c) :
    ∃ g q' c' : Int, R (9*m) g 1 ∧ Pair L (b*g) (i+1) q' c' := by
  obtain ⟨hq,hc,he⟩ := h
  let s := (1+L)*b^4
  let t := L*((3:Int)^i*q)^4
  have hs : R (9*m) s 1 := times (plus (a:=1) (b:=1) rfl hl) (power hb 4)
  have ht : R (9*m) t 0 := by
    simpa only [Int.zero_mul] using times hl
      (show R (9*m) (((3:Int)^i*q)^4) (((3:Int)^i*q)^4) from rfl)
  have hf : R (9*m) (F s t) 3 := by
    change R (9*m) (F s t) (F 1 0)
    unfold F
    repeat first | apply plus | apply minus | apply times | apply power | assumption | rfl
  have hg : R (9*m) (G s t) 1 := by
    change R (9*m) (G s t) (G 1 0)
    unfold G
    repeat first | apply plus | apply minus | apply times | apply power | assumption | rfl
  have hh : R (9*m) (H s t) 1 := by
    change R (9*m) (H s t) (H 1 0)
    unfold H
    repeat first | apply plus | apply minus | apply times | apply power | assumption | rfl
  have hd : (3:Int) ∣ 9*m := ⟨3*m,by grind only⟩
  obtain ⟨u,hu⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hf)
  let f := 1+3*(m*u)
  have hf3 : R 3 f 1 := by unfold R f; omega
  have hf' : F s t=3*f := by dsimp [f]; grind only
  refine ⟨G s t,q*f,c*H s t,hg,prod hq hf3,prod hc (smaller hd hh),?_⟩
  have eq : c^2=s-t := by dsimp [s,t]; omega
  have ha : (3:Int)^(i+1)*(q*f)=((3:Int)^i*q)*(F s t) := by
    rw [hf',Int.pow_succ]; grind only
  rw [ha, Int.mul_pow, @Int.mul_pow c _ 2, @Int.mul_pow b _ 4,eq,← Int.mul_assoc,← Int.mul_assoc (1+L)]
  exact triple s t

private theorem all (m L : Int) (hl : R (9*m) L 0) (k : Nat) :
    ∃ b : Int, R (9*m) b 1 ∧ ∀ i : Nat, i ≤ k → ∃ q c : Int, Pair L b i q c := by
  induction k with
  | zero =>
    refine ⟨1,rfl,?_⟩
    intro i hi
    have : i=0 := by omega
    subst i
    exact ⟨1,1,rfl,rfl,by grind only⟩
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨q,c,hc⟩ := h k (Nat.le_refl _)
    obtain ⟨g,q',c',hg,hh⟩ := step hl hb hc
    refine ⟨b*g,prod hb hg,?_⟩
    intro i hi
    by_cases hi' : i ≤ k
    · obtain ⟨r,w,hw⟩ := h i hi'
      have hd : (3:Int) ∣ 9*m := ⟨3*m,by grind only⟩
      exact ⟨r*g,w*g^2,rescale (smaller hd hg) hw⟩
    · have : i=k+1 := by omega
      subst i
      exact ⟨q',c',hh⟩

private theorem strict {a : Int} (h : R 3 a 1) : 0 < a.natAbs ∧ ¬3 ∣ a.natAbs := by
  have hh : ¬3 ∣ a.natAbs := by
    intro hd
    have : (3:Int) ∣ a := Int.natAbs_dvd_natAbs.mp hd
    have := Int.dvd_iff_emod_eq_zero.mp this
    unfold R at h
    omega
  exact ⟨Nat.pos_of_ne_zero (fun hz => hh (by rw [hz]; exact Nat.dvd_zero _)),hh⟩

private theorem compare {a b i j : Nat} (ha : ¬3 ∣ a) (h : 3^i*a=3^j*b) : j ≤ i := by
  by_cases h' : j ≤ i
  · exact h'
  obtain ⟨r,hr⟩ : ∃ r, j=i+(1+r) := ⟨j-i-1,by omega⟩
  rw [hr,Nat.pow_add,Nat.mul_assoc] at h
  have e := Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0<3)) h
  rw [Nat.pow_add,Nat.pow_one,Nat.mul_assoc] at e
  exact False.elim (ha ⟨_,e⟩)

private theorem pair_as_nat {L : Nat} {b : Int} {i : Nat} {q c : Int}
    (h : Pair L b i q c) :
    L*(3^i*q.natAbs)^4+c.natAbs^2=(1+L)*b.natAbs^4 := by
  obtain ⟨_,_,he⟩ := h
  have h₁ : 0 ≤ ((3:Int)^i*q)^4 := by
    rw [show (4:Nat)=2*2 by decide, Int.pow_mul]; exact Int.sq_nonneg _
  have e := congrArg Int.natAbs he
  rw [Int.natAbs_add_of_nonneg (Int.mul_nonneg (Int.natCast_nonneg L) h₁)
       (Int.sq_nonneg c),Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_pow,
       Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow c,Int.natAbs_mul,
       Int.natAbs_add_of_nonneg (by decide) (Int.natCast_nonneg L),
       Int.natAbs_natCast,Int.natAbs_pow] at e
  exact e

private theorem fourth_mod {m : Nat} {b : Int} (hb : R (9*m) b 1) :
    b.natAbs^4%m=1%m := by
  have hd : (m:Int) ∣ 9*m := ⟨9, Int.mul_comm _ _⟩
  have h : R m (b^4) 1 := power (smaller hd hb) 4
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, ← Int.natAbs_pow]
  have h₁ : 0 ≤ b^4 := by
    rw [show (4:Nat)=2*2 by decide, Int.pow_mul]; exact Int.sq_nonneg _
  rw [Int.natAbs_of_nonneg h₁]
  exact h

private theorem normalize (m z p c : Nat) :
    (3*m*z*p)^4+(z*c)^2=z^2*(z^2*(3*m)^4*p^4+c^2) := by grind only

/-- A shift in any square residue class with any specified finite
multiplicity. The fourth-power bases are all divisible by m. -/
theorem common_shift (m z k : Nat) (hm : 0<m) (hz : 0<z) :
    ∃ d : Nat, 0<d ∧ d%m=z^2%m ∧ ∃ x w : Fin (k+1) → Nat,
      (∀ i j, x i = x j → i=j) ∧
      ∀ i, 0<x i ∧ 0<w i ∧ m ∣ x i ∧ (x i)^4+(w i)^2=d := by
  let L := z^2*(3*m)^4
  have h₉ : 9*m ∣ L := ⟨9*z^2*m^3,by unfold L; grind only⟩
  have hl : R (9*(m:Int)) L 0 := by
    have hd := Int.natCast_dvd_natCast.mpr h₉
    rw [Int.natCast_mul] at hd
    unfold R
    rw [Int.zero_emod]
    exact Int.dvd_iff_emod_eq_zero.mp hd
  obtain ⟨b,hb,h⟩ := all m L hl k
  have hs (i : Fin (k+1)) : ∃ q c : Int, Pair L b i.val q c := h i.val (by omega)
  obtain ⟨q,hq⟩ := Classical.axiomOfChoice hs
  obtain ⟨c,hc⟩ := Classical.axiomOfChoice hq
  let x := fun i : Fin (k+1) => 3*m*z*(3^i.val*(q i).natAbs)
  let w := fun i : Fin (k+1) => z*(c i).natAbs
  have hp : 0<3*m*z := Nat.mul_pos (Nat.mul_pos (by decide) hm) hz
  have hb3 : R 3 b 1 := smaller (m:=9*(m:Int)) ⟨3*m,by grind only⟩ hb
  refine ⟨z^2*((1+L)*b.natAbs^4),Nat.mul_pos (Nat.pow_pos hz)
    (Nat.mul_pos (by omega) (Nat.pow_pos (strict hb3).1)),?_,x,w,?_,?_⟩
  · have hd : m ∣ L := Nat.dvd_trans (Nat.dvd_mul_left _ 9) h₉
    have hL := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mul_mod, Nat.mul_mod (1+L), fourth_mod hb, ← Nat.mul_mod (1+L) 1,
        Nat.mul_one, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one,
        Nat.add_mod, Nat.mul_mod (z^2) L, hL, Nat.mul_zero, Nat.zero_mod,
        Nat.add_zero, Nat.mod_mod]
  · intro i j he
    have e := Nat.eq_of_mul_eq_mul_left hp he
    exact Fin.ext (Nat.le_antisymm (compare (strict (hc j).1).2 e.symm)
      (compare (strict (hc i).1).2 e))
  · intro i
    refine ⟨Nat.mul_pos hp (Nat.mul_pos (Nat.pow_pos (by decide)) (strict (hc i).1).1),
      Nat.mul_pos hz (strict (hc i).2.1).1,
      ⟨3*z*(3^i.val*(q i).natAbs), by dsimp [x]; grind only⟩,?_⟩
    rw [← pair_as_nat (hc i)]
    exact normalize m z (3^i.val*(q i).natAbs) (c i).natAbs

#print axioms common_shift

private theorem mod_cancel {a n s m : Nat} (h : (n+s)%m=(a+s)%m) :
    n%m=a%m := by
  have hi := congrArg (fun t : Nat => (t:Int)) h
  simp only [Int.natCast_emod, Int.natCast_add] at hi
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod]
  have hh := minus (m:=(m:Int)) hi (show R (m:Int) s s from rfl)
  simpa only [Int.add_sub_cancel] using hh

private theorem scale_mod {a m z y d Y t N : Nat}
    (hs : y^3%m=(a+z^2)%m) (hd : d%m=z^2%m) (hy : Y%m=y%m)
    (ht : t%m=1%m) (hne : N+d*t^4=Y^3) : N%m=a%m := by
  have eq : d*t^4%m=z^2%m := by
    rw [Nat.mul_mod, hd, Nat.pow_mod t, ht, ← Nat.pow_mod, Nat.one_pow,
      ← Nat.mul_mod,Nat.mul_one]
  apply mod_cancel (s:=z^2)
  rw [← Nat.add_mod_eq_add_mod_left N eq,hne,Nat.pow_mod Y,hy,← Nat.pow_mod y,hs]

private theorem minimal {d t Y : Nat} (_hd : 0<d) (ht : d*t^2<Y) :
    d*t^4<Y^3 ∧ ∀ v : Nat, v<Y → v^3<Y^3-d*t^4 := by
  have he : d*t^4<Y^2 := by
    have hh := Nat.pow_lt_pow_left ht (by decide : 2 ≠ 0)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hh
    have hs := Nat.mul_le_mul_right (t^4) (Nat.le_self_pow (by decide : 2 ≠ 0) d)
    exact Nat.lt_of_le_of_lt hs hh
  have hy : 0<Y := by omega
  have hl := Nat.pow_le_pow_right hy (by decide : 2≤3)
  refine ⟨by omega,?_⟩
  intro v hv
  have hm : v^3 ≤ (Y-1)^3 := Nat.pow_le_pow_left (by omega) _
  have hs : (Y-1)^3+Y^2 ≤ Y^3 := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    rw [Nat.succ_sub_one]
    show j^3+(j+1)^2 ≤ (j+1)^3
    have he' : (j+1)^3=j^3+(j+1)^2+(2*j^2+j) := by grind only
    omega
  omega

/-- The smallest cube base Y has at least k+1 positive representations,
distinguished by their fourth-power base. -/
def ManyMin (N Y k : Nat) : Prop :=
  (∀ v : Nat, v<Y → v^3<N) ∧
  ∃ x w : Fin (k+1) → Nat, (∀ i j, x i=x j → i=j) ∧
    ∀ i, 0<x i ∧ 0<w i ∧ Y^3=(x i)^4+(w i)^2+N

/-- Every sufficiently large cube in a fixed progression of bases
has many qualifying targets immediately below it. -/
def Cluster (m a k : Nat) : Prop :=
  ∃ d y : Nat, 0<d ∧ ∀ r Y : Nat, Y%m=y%m → d*(1+m*r)^2<Y →
    ∃ N : Fin (r+1) → Nat, (∀ i j, N i=N j → i=j) ∧
      ∀ j, N j=Y^3-d*(1+m*j.val)^4 ∧ 0<N j ∧ N j%m=a%m ∧ ManyMin (N j) Y k

private theorem strict_index {Y m d : Nat} (hm : 0<m) (hd : 0<d) {i j : Nat}
    (h : d*(1+m*j)^4<Y^3) (hij : i<j) :
    Y^3-d*(1+m*j)^4 < Y^3-d*(1+m*i)^4 := by
  have hm' := Nat.mul_lt_mul_of_pos_left hij hm
  have ht := Nat.pow_lt_pow_left (show 1+m*i<1+m*j by omega) (by decide : 4≠0)
  have := Nat.mul_lt_mul_of_pos_left ht hd
  omega

theorem from_seed (m a k : Nat) (hm : 0<m)
    (hseed : ∃ y z : Nat, 0<z ∧ y^3%m=(a+z^2)%m) : Cluster m a k := by
  obtain ⟨y,z,hz,hs⟩ := hseed
  obtain ⟨d,hd,hmod,x,w,inj,reps⟩ := common_shift m z k hm hz
  refine ⟨d,y,hd,?_⟩
  intro r Y hy hr
  have small (j : Fin (r+1)) : d*(1+m*j.val)^2<Y := by
    have h := Nat.mul_le_mul_left m (show j.val≤r by omega)
    have h' := Nat.pow_le_pow_left (show 1+m*j.val≤1+m*r by omega) 2
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ h') hr
  let N := fun j : Fin (r+1) => Y^3-d*(1+m*j.val)^4
  refine ⟨N,?_,?_⟩
  · intro i j he
    by_cases h : i.val<j.val
    · have : N j<N i := strict_index hm hd (minimal hd (small j)).1 h
      omega
    by_cases h' : j.val<i.val
    · have : N i<N j := strict_index hm hd (minimal hd (small i)).1 h'
      omega
    exact Fin.ext (by omega)
  intro j
  let t := 1+m*j.val
  have ht : 0<t := by dsimp [t]; omega
  obtain ⟨hl,hmin⟩ := minimal hd (small j)
  have he : N j+d*t^4=Y^3 := Nat.sub_add_cancel (Nat.le_of_lt hl)
  refine ⟨rfl,Nat.sub_pos_of_lt hl,scale_mod hs hmod hy (Nat.add_mul_mod_self_left 1 m j.val) he,
    hmin,(fun i => x i*t),(fun i => w i*t^2),?_,?_⟩
  · intro i l hi
    exact inj i l (Nat.eq_of_mul_eq_mul_right ht hi)
  · intro i
    obtain ⟨hx,hw,_,hh⟩ := reps i
    refine ⟨Nat.mul_pos hx ht,Nat.mul_pos hw (Nat.pow_pos ht),?_⟩
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul t,show 2*2=4 by decide,
      ← Nat.add_mul,hh,Nat.add_comm,he]

#print axioms from_seed
end A266004Tripling

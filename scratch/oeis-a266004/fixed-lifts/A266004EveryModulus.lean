import A266004Seed
import Mathlib.Data.Int.ModEq

/-! A quartic equation with a rational point and integral points
modulo every positive integer. See A266004FortySeven for descent. -/
namespace A266004FortySeven

private theorem step (x w d c : ℤ) (hx : x=2+7*w) (he : x^4+47=7*d*c) :
    ∃ y v e : ℤ, y=2+7*v ∧ y^4+47=7*(7*d)*e := by
  let r := -2*c
  have aux : c+4*x^3*r=7*(-c*(9+96*w+336*w^2+392*w^3)) := by
    unfold r
    rw [hx]; ring
  refine ⟨x+7*d*r,w+d*r,-c*(9+96*w+336*w^2+392*w^3)+
    d*r^2*(6*x^2+4*x*(7*d*r)+(7*d*r)^2),by rw [hx]; ring,?_⟩
  linear_combination he + 7*d*aux

private theorem seven (k : ℕ) :
    ∃ x w c : ℤ, x=2+7*w ∧ x^4+47=7*((7:ℤ)^k)*c := by
  induction k with
  | zero => exact ⟨2,0,9,by decide,by decide⟩
  | succ k ih =>
    obtain ⟨x,w,c,hx,he⟩ := ih
    rw [pow_succ']
    exact step x w (7^k) c hx he

private theorem prime_case {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ x u : ℤ, x^4+47 ≡ 147*u^2 [ZMOD ↑(p^k)] := by
  by_cases h7 : p=7
  · subst p
    obtain ⟨x,_,c,_,he⟩ := seven k
    refine ⟨x,0,?_⟩
    rw [zero_pow (by decide : 2≠0),mul_zero,Int.modEq_zero_iff_dvd]
    refine ⟨7*c,?_⟩
    push_cast
    rw [he]
    ring
  have hcop : Nat.Coprime 7 (p^k) := by
    have h0 : Nat.Coprime 7 p := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr
      (fun d => h7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp d).symm)
    exact h0.pow_right k
  obtain ⟨v,hv,ht⟩ := Nat.chineseRemainder hcop 0 4
  obtain ⟨u,hu⟩ := Nat.modEq_zero_iff_dvd.mp hv
  have h : (7:ℤ)*(u:ℤ) ≡ 4 [ZMOD ↑(p^k)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ (p^k)).mp
    rw [hu] at ht
    simpa using (ZMod.natCast_eq_natCast_iff _ _ (p^k)).mpr ht
  refine ⟨1,u,?_⟩
  rw [show 147*(u:ℤ)^2=3*(7*(u:ℤ))^2 by ring,show (1:ℤ)^4+47=3*4^2 by decide]
  exact (h.symm.pow 2).mul_left 3
private theorem crt {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (r s : ℤ) :
    ∃ x : ℤ, x ≡ r [ZMOD ↑a] ∧ x ≡ s [ZMOD ↑b] := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hc (r:ZMod a).val (s:ZMod b).val
  refine ⟨x, (ZMod.intCast_eq_intCast_iff _ _ a).mp ?_, (ZMod.intCast_eq_intCast_iff _ _ b).mp ?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff _ _ a).mpr hx
  · simpa using (ZMod.natCast_eq_natCast_iff _ _ b).mpr hy


private theorem transport {x y a b M : ℤ}
    (h : x^4+47 ≡ 147*y^2 [ZMOD M]) (hx : a ≡ x [ZMOD M]) (hy : b ≡ y [ZMOD M]) :
    a^4+47 ≡ 147*b^2 [ZMOD M] :=
  ((hx.pow 4).add_right 47).trans (h.trans ((hy.symm.pow 2).mul_left 147))

private theorem base : ∀ M : ℕ, 0<M → ∃ x u : ℤ, x^4+47 ≡ 147*u^2 [ZMOD ↑M] := by
  refine Nat.recOnPrimeCoprime (motive := fun q => 0<q →
    ∃ x u : ℤ, x^4+47 ≡ 147*u^2 [ZMOD ↑q]) ?_ ?_ ?_
  · exact fun h => (Nat.lt_irrefl 0 h).elim
  · exact fun p k hp _ => prime_case hp k
  · intro a b ha hb hc hA hB _
    obtain ⟨e,f,H⟩ := hA (by omega)
    obtain ⟨r,s,K⟩ := hB (by omega)
    obtain ⟨x,hx,kx⟩ := crt (by omega) (by omega) hc e r
    obtain ⟨y,hy,ky⟩ := crt (by omega) (by omega) hc f s
    refine ⟨x,y,?_⟩
    rw [Nat.cast_mul]
    apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).mp
    exact ⟨transport H hx hy,transport K kx ky⟩

theorem every_modulus (q : ℤ) (M : ℕ) (hm : 0<M) :
    ∃ x u : ℤ, x^4+47*q^4 ≡ 147*u^2 [ZMOD ↑M] := by
  obtain ⟨x,u,h⟩ := base M hm
  refine ⟨q*x,q^2*u,?_⟩
  rw [show (q*x)^4+47*q^4=q^4*(x^4+47) by ring,
    show 147*(q^2*u)^2=q^4*(147*u^2) by ring]
  exact h.mul_left _

end A266004FortySeven
#print axioms A266004FortySeven.every_modulus

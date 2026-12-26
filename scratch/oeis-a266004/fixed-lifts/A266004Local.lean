import A266004Seed
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp

/-! A cubic norm expression takes the value 1 modulo every positive integer. -/
namespace A266004Local
section
variable {R : Type*} [CommRing R]

def lin (n h l v : R) := (3*h-n*h^3)*l+(1-3*n*h^2)*v
def val (n h l v : R) := lin n h l v * (l^2+n*v^2)
def grad (n h l v j k : R) :=
  lin n h j k * (l^2+n*v^2) + lin n h l v * (2*(l*j+n*v*k))

theorem euler (n h l v : R) : grad n h l v l v = 3 * val n h l v := by
  unfold grad val
  ring
end

set_option maxHeartbeats 800000 in
theorem over_field {p : ℕ} (hp : p.Prime) (n : ZMod p) :
    ∃ h l v j k : ZMod p, val n h l v = 1 ∧ grad n h l v j k ≠ 0 := by
  by_cases h2 : p = 2
  · subst p
    exact (by decide : ∀ a : ZMod 2, ∃ h l v j k : ZMod 2,
      val a h l v = 1 ∧ grad a h l v j k ≠ 0) n
  by_cases h3 : p = 3
  · subst p
    exact (by decide : ∀ a : ZMod 3, ∃ h l v j k : ZMod 3,
      val a h l v = 1 ∧ grad a h l v j k ≠ 0) n
  let : Fact p.Prime := ⟨hp⟩
  have hge : 3 < p := by have := hp.two_le; omega
  have nz (k : ℕ) (hk : 0<k) (hlt : k<p) : (k:ZMod p)≠0 := by
    rw [Ne,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk hlt
  have n2 : (2:ZMod p)≠0 := nz 2 (by decide) (by omega)
  have n3 : (3:ZMod p)≠0 := nz 3 (by decide) hge
  suffices ∃ h l v : ZMod p, val n h l v = 1 by
    obtain ⟨h,l,v,he⟩ := this
    exact ⟨h,l,v,l,v,he, by rw [euler,he,mul_one]; exact n3⟩
  obtain ⟨y,z,hy,hs⟩ := A266004Seed.prime_seed hp n
  by_cases hy0 : y = 0
  · have hz : z ≠ 0 := by intro ee; simp [hy0,ee] at hs
    have hn : n = -z^2 := by rw [hy0] at hy; linear_combination -hy
    have n8 : (8:ZMod p) ≠ 0 := by
      rw [show (8:ZMod p)=2^3 by ring]
      exact pow_ne_zero _ n2
    refine ⟨1/z,(4+z)/8,(4-z)/(8*z),?_⟩
    rw [hn]
    unfold val lin
    field_simp
    ring
  refine ⟨0,z/y,1/y,?_⟩
  unfold val lin
  field_simp
  linear_combination -hy

private def err (n h l v : ℤ) := val n h l v - 1

private theorem taylor (n h l v j k r : ℤ) :
    ∃ w : ℤ, err n h (l+r*j) (v+r*k) = err n h l v + r*grad n h l v j k + r^2*w := by
  refine ⟨(lin n h l v+r*lin n h j k)*(j^2+n*k^2)+2*lin n h j k*(l*j+n*v*k),?_⟩
  unfold err grad val lin
  ring

private theorem lift_step {p : ℕ} [Fact p.Prime] (n h y z j k d : ℤ)
    (hp : (p : ℤ) ∣ d) (ha : d ∣ err n h y z)
    (hs : ((grad n h y z j k : ℤ) : ZMod p) ≠ 0) :
    ∃ Y Z : ℤ, d * p ∣ err n h Y Z ∧ ((grad n h Y Z j k : ℤ) : ZMod p) ≠ 0 := by
  obtain ⟨b,hb⟩ := ha
  let D := grad n h y z j k
  let c : ℤ := ((-(b : ZMod p) / (D : ZMod p)).val : ℕ)
  have hc : (c : ZMod p) = -(b : ZMod p) / (D : ZMod p) := by
    simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hzero : ((b + c*D : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hc, div_mul_cancel₀ _ hs, add_neg_cancel]
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzero
  obtain ⟨s,hds⟩ := hp
  obtain ⟨u,hu⟩ := taylor n h y z j k (d*c)
  refine ⟨y+d*c*j,z+d*c*k,?_,?_⟩
  · refine ⟨w+s*c^2*u,?_⟩
    rw [hu,hb]
    change d*b+d*c*D+(d*c)^2*u = _
    calc
      _ = d*(b+c*D)+d*d*c^2*u := by ring
      _ = _ := by rw [hw,hds]; ring
  · have hdp := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mpr (Dvd.intro s hds.symm)
    simpa [grad,lin,hdp] using hs

theorem prime_power {p : ℕ} (hp : p.Prime) (n : ℤ) (k : ℕ) :
    ∃ h l v : ℤ, val n h l v ≡ 1 [ZMOD ↑(p^k)] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨h,l,v,j,r,he,hn⟩ := over_field hp (n:ZMod p)
  have hinit : (p : ℤ) ∣ err n h.val l.val v.val := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [err,val,lin] at *
    exact sub_eq_zero.mpr he
  have hdir : ((grad n h.val l.val v.val j.val r.val : ℤ) : ZMod p) ≠ 0 := by
    simpa [grad,lin] using hn
  have allPow (i : ℕ) : ∃ Y Z : ℤ, (p:ℤ)^(i+1) ∣ err n h.val Y Z ∧
      ((grad n h.val Y Z j.val r.val : ℤ) : ZMod p) ≠ 0 := by
    induction i with
    | zero => exact ⟨l.val,v.val,by simpa using hinit,hdir⟩
    | succ i ih =>
      obtain ⟨Y,Z,hv,hd⟩ := ih
      simpa only [← pow_succ] using lift_step n h.val Y Z j.val r.val ((p:ℤ)^(i+1))
        (dvd_pow_self _ (by omega)) hv hd
  cases k with
  | zero => exact ⟨0,0,0,by simp [Int.ModEq]⟩
  | succ k =>
    obtain ⟨Y,Z,hv,_⟩ := allPow k
    exact ⟨h.val,Y,Z,Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by simpa [err] using hv))⟩

private theorem crt {a b : ℕ} (ha : 0<a) (hb : 0<b) (hc : a.Coprime b) (r s : ℤ) :
    ∃ x : ℤ, x ≡ r [ZMOD ↑a] ∧ x ≡ s [ZMOD ↑b] := by
  let : NeZero a := ⟨by omega⟩
  let : NeZero b := ⟨by omega⟩
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hc (r:ZMod a).val (s:ZMod b).val
  refine ⟨x, (ZMod.intCast_eq_intCast_iff _ _ a).mp ?_, (ZMod.intCast_eq_intCast_iff _ _ b).mp ?_⟩
  · simpa using (ZMod.natCast_eq_natCast_iff _ _ a).mpr hx
  · simpa using (ZMod.natCast_eq_natCast_iff _ _ b).mpr hy

theorem transport {n h l v a b c M : ℤ} (hh : h ≡ a [ZMOD M])
    (hl : l ≡ b [ZMOD M]) (hv : v ≡ c [ZMOD M]) :
    val n h l v ≡ val n a b c [ZMOD M] :=
  ((((hh.mul_left 3).sub ((hh.pow 3).mul_left n)).mul hl).add
    (((Int.ModEq.refl 1).sub ((hh.pow 2).mul_left (3*n))).mul hv)).mul
    ((hl.pow 2).add ((hv.pow 2).mul_left n))

theorem mod_all (n : ℤ) : ∀ M : ℕ, 0<M → ∃ h l v : ℤ, val n h l v ≡ 1 [ZMOD ↑M] := by
  refine Nat.recOnPrimeCoprime (motive := fun q => 0<q →
    ∃ h l v : ℤ, val n h l v ≡ 1 [ZMOD ↑q]) ?_ ?_ ?_
  · exact fun h => (Nat.lt_irrefl 0 h).elim
  · exact fun p k hp _ => prime_power hp n k
  · intro a b ha hb hc hA hB _
    obtain ⟨e,f,g,H⟩ := hA (by omega)
    obtain ⟨r,s,t,K⟩ := hB (by omega)
    obtain ⟨x,hx,kx⟩ := crt (by omega) (by omega) hc e r
    obtain ⟨y,hy,ky⟩ := crt (by omega) (by omega) hc f s
    obtain ⟨z,hz,kz⟩ := crt (by omega) (by omega) hc g t
    refine ⟨x,y,z,?_⟩
    rw [Nat.cast_mul]
    apply (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hc)).mp
    exact ⟨(transport hx hy hz).trans H, (transport kx ky kz).trans K⟩

end A266004Local

#print axioms A266004Local.mod_all

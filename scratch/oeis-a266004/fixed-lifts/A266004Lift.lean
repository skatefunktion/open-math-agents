import A266004Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Fix n first. For every modulus M and lower bound B there are positive
integers x,y,z,m, all above B, such that M divides x, m = 1 mod M and
y³ = x⁴ + z² + n m². This does not specialize m to one.
-/

namespace A266004Lift
open A266004Local

def D (a : ℤ) := 1+4*a
def L (a : ℤ) := 48*a^2-24*a-1
def Z (a N T : ℤ) := (D a)^3*T^3+N*(1-12*a)*T
def W (a N w T : ℤ) := w*(L a*T^2-N)

set_option maxHeartbeats 800000 in
theorem surface (a N T : ℤ) :
    ((D a)^2*T^2+N)^3 = 4096*N*a^3*T^4+(Z a N T)^2+N*(L a*T^2-N)^2 := by
  unfold D Z L
  unfold D
  ring

theorem rotation (n h s r z m : ℤ)
    (hz : (1+n*h^2)*z = (n*h^2-1)*s-2*n*h*r)
    (hm : (1+n*h^2)*m = 2*h*s+(n*h^2-1)*r)
    (hH : 0 < 1+n*h^2) : z^2+n*m^2=s^2+n*r^2 := by
  apply Int.eq_of_mul_eq_mul_left (pow_ne_zero 2 hH.ne')
  calc
    _ = ((1+n*h^2)*z)^2+n*((1+n*h^2)*m)^2 := by ring
    _ = _ := by rw [hz,hm]; ring

theorem initial (n h l v : ℤ) :
    (l-n*h*v)^2+n*(h*l+v)^2 = (1+n*h^2)*(l^2+n*v^2) := by ring

theorem integral {n h l v a T M : ℤ} (ha : a ≡ 0 [ZMOD (1+n*h^2)*M])
    (hT : T ≡ l-n*h*v [ZMOD (1+n*h^2)*M]) :
    let w := h*l+v
    let N := n*w^2
    let s := Z a N T
    let r := W a N w T
    ∃ z m : ℤ, m ≡ val n h l v [ZMOD M] ∧
      (1+n*h^2)*z = (n*h^2-1)*s-2*n*h*r ∧
      (1+n*h^2)*m = 2*h*s+(n*h^2-1)*r := by
  intro w N s r
  let H := 1+n*h^2
  let t := l-n*h*v
  let R := l^2+n*v^2
  have he : t^2+N = H*R := initial n h l v
  have hd : D a ≡ 1 [ZMOD H*M] := by
    simpa [D] using (ha.mul_left 4).add_left 1
  have hk : L a ≡ -1 [ZMOD H*M] := by
    simpa [L] using (((ha.pow 2).mul_left 48).sub (ha.mul_left 24)).sub_right 1
  have hs : s ≡ t*(H*R) [ZMOD H*M] := by
    have e : 1-12*a ≡ 1 [ZMOD H*M] := by
      simpa using (Int.ModEq.refl 1).sub (ha.mul_left 12)
    rw [← he,show t*(t^2+N) = 1^3*t^3+N*1*t by ring]
    exact ((hd.pow 3).mul (hT.pow 3)).add ((e.mul_left N).mul hT)
  have hr : r ≡ -w*(H*R) [ZMOD H*M] := by
    rw [← he,show -w*(t^2+N) = w*((-1)*t^2-N) by ring]
    exact (((hk.mul (hT.pow 2)).sub_right N).mul_left w)
  obtain ⟨j,hj⟩ := Int.modEq_iff_add_fac.mp hs.symm
  obtain ⟨k,hk'⟩ := Int.modEq_iff_add_fac.mp hr.symm
  refine ⟨((n*h^2-1)*t+2*n*h*w)*R+M*((n*h^2-1)*j-2*n*h*k),
    val n h l v+M*(2*h*j+(n*h^2-1)*k),?_,?_,?_⟩
  · exact (Int.modEq_iff_add_fac.mpr ⟨_,rfl⟩).symm
  · rw [hj,hk']
    unfold H
    ring
  · rw [hj,hk']
    unfold val lin H t w R
    ring

private theorem large {M : ℤ} (hM : 0<M) (r B : ℤ) :
    ∃ t : ℤ, B<t ∧ t ≡ r [ZMOD M] := by
  refine ⟨B+1+(r-(B+1))%M, ?_, ?_⟩
  · have := Int.emod_nonneg (r-(B+1)) hM.ne'
    omega
  · refine Int.modEq_iff_add_fac.mpr ⟨(r-(B+1))/M,?_⟩
    have := Int.emod_add_mul_ediv (r-(B+1)) M
    omega

private theorem growth {n h w a N T : ℤ} (hn : 0<n) (hh : 1<h)
    (hw : 0<w) (ha : N≤a) (hN : 0<N)
    (hT : 12*N*a+2*n*h*w*L a+1 < T) :
    0 < T ∧ 0 ≤ W a N w T ∧ T+2*n*h*W a N w T ≤ Z a N T := by
  have ha' : 1≤a := by omega
  have hl : N ≤ L a := by
    unfold L
    nlinarith only [ha,ha']
  have hl' : 0 < L a := by omega
  have ht : 1 < T := by
    have : 0 < 12*N*a+2*n*h*w*L a := by positivity
    omega
  have h2 : T ≤ T^2 := by nlinarith only [ht]
  have hd : 1 ≤ D a ^ 3 := by
    have : 1 ≤ D a := by unfold D; omega
    exact one_le_pow₀ this
  refine ⟨by omega, mul_nonneg hw.le (sub_nonneg.mpr ?_),?_⟩
  · exact hl.trans (le_mul_of_one_le_right hl'.le (by omega))
  · have hA := mul_le_mul_of_nonneg_right hT.le (sq_nonneg T)
    have hB := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 12*N*a by positivity)
    have hC := mul_le_mul_of_nonneg_right hd (show 0 ≤ T^3 by positivity)
    unfold W Z
    linarith only [hA,hB,hC,h2,show 0 ≤ N*T by positivity,show 0 ≤ 2*n*h*w*N by positivity]

set_option maxHeartbeats 1200000 in
theorem unbounded (n : ℤ) (M : ℕ) (B : ℤ) (hn : 0<n) (hM : 0<M) (hB : 0≤B) :
    ∃ x y z m : ℤ, B<x ∧ B<y ∧ B<z ∧ B<m ∧ (M:ℤ) ∣ x ∧ m ≡ 1 [ZMOD ↑M] ∧
      y^3=x^4+z^2+n*m^2 := by
  have hp : (0:ℤ)<M := by omega
  obtain ⟨i,j,k,he⟩ := mod_all n M hM
  obtain ⟨h,hh,hi⟩ := large hp i 1
  obtain ⟨l,hl,hj⟩ := large hp j 0
  obtain ⟨v,hv,hk⟩ := large hp k 0
  let H := 1+n*h^2
  let w := h*l+v
  let N := n*w^2
  let b := H*M
  let a := N*b^4
  have hw : 0<w := by unfold w; positivity
  have hN : 0<N := by unfold N; positivity
  have hH : 0<H := by unfold H; positivity
  have hb : 0<b := by unfold b; positivity
  have ha : N≤a := le_mul_of_one_le_right hN.le (one_le_pow₀ (by omega))
  have hab : a ≡ 0 [ZMOD b] := Int.modEq_zero_iff_dvd.mpr
    (dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 4≠0)) N)
  obtain ⟨T,hlarge,hT⟩ := large hb (l-n*h*v) (max (H*B) (12*N*a+2*n*h*w*L a+1))
  obtain ⟨ht,hr,hs⟩ := growth hn hh hw ha hN (lt_of_le_of_lt (le_max_right _ _) hlarge)
  have htb : H*B < T := lt_of_le_of_lt (le_max_left _ _) hlarge
  have htb' : B<T := lt_of_le_of_lt (le_mul_of_one_le_left hB (by omega : 1≤H)) htb
  obtain ⟨z,m,hm,hz,hm'⟩ := integral hab hT
  have hs' : 0 < Z a N T := by
    have : 0 ≤ 2*n*h*W a N w T := by positivity
    omega
  have hh' : 1≤n*h^2-1 := by
    have : h^2 ≤ n*h^2 := le_mul_of_one_le_left (sq_nonneg h) (by omega)
    nlinarith only [this,hh]
  refine ⟨8*N*b^3*T,(D a)^2*T^2+N,z,m,?_,?_,?_,?_,?_,hm.trans ((transport hi hj hk).trans he),?_⟩
  · exact lt_of_lt_of_le htb' (le_mul_of_one_le_left ht.le (by
      have : 0 < 8*N*b^3 := by positivity
      omega))
  · have hd : 1 ≤ D a := by unfold D; omega
    have hY : T^2 ≤ (D a)^2*T^2 := le_mul_of_one_le_left (sq_nonneg T) (one_le_pow₀ hd)
    nlinarith only [ht,htb',hY,hN]
  · apply lt_of_mul_lt_mul_left _ hH.le
    change H*z = (n*h^2-1)*Z a N T-2*n*h*W a N w T at hz
    rw [hz]
    have : Z a N T ≤ (n*h^2-1)*Z a N T := le_mul_of_one_le_left hs'.le hh'
    omega
  · apply lt_of_mul_lt_mul_left _ hH.le
    change H*m = 2*h*Z a N T+(n*h^2-1)*W a N w T at hm'
    rw [hm']
    have : Z a N T ≤ 2*h*Z a N T := le_mul_of_one_le_left hs'.le (by omega)
    have : 0 ≤ 2*n*h*W a N w T := by positivity
    have : 0 ≤ (n*h^2-1)*W a N w T := mul_nonneg (by omega) hr
    omega
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_pow (show (M:ℤ) ∣ b from dvd_mul_left _ _) (by decide : 3≠0)) _) _
  · rw [surface,add_assoc (_^4),rotation n h _ _ z m hz hm' hH]
    change 4096*N*a^3*T^4+Z a N T^2+N*(L a*T^2-N)^2 =
      (8*N*b^3*T)^4+(Z a N T^2+n*W a N w T^2)
    have hx : 4096*N*a^3*T^4=(8*N*b^3*T)^4 := by unfold a; ring
    rw [hx]
    unfold W
    generalize L a = c
    unfold N
    ring

end A266004Lift
#print axioms A266004Lift.unbounded

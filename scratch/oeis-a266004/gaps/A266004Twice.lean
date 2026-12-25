import Std.Tactic

/-!
# Two positive witnesses at the least cube base

The free parameters satisfy 0 < 2u ≤ v, m | u and v ≡ 1 (mod m).
The common shift D in the theorem is a positive definite quartic
in (u,v). Its growth, congruence and two distinct witnesses below
a prescribed cube are proved directly over the naturals.
-/
namespace A266004Twice

def X (m z u : Nat) := 2*m*z*u
def A (m z u v : Nat) := 4*m^4*z^3*(v^2-u^2)
def B (z u v : Nat) := z*(u^2+v^2)
def D (m z u v : Nat) := (X m z u)^4+(A m z u v+B z u v)^2
def K (m z : Nat) := (2*m*z)^4+(4*m^4*z^3+2*z)^2

private theorem compare (m z u v : Nat) (hm : 0<m) (hz : 0<z)
    (hu : 0<u) (hv : 2*u≤v) : B z u v < A m z u v := by
  have hs := Nat.pow_le_pow_left hv 2
  rw [Nat.mul_pow] at hs
  have hu₂ := Nat.pow_pos (n:=2) hu
  have hlt : u^2+v^2 < 4*(v^2-u^2) := by omega
  have h₁ := Nat.mul_lt_mul_of_pos_left hlt hz
  have h₂ : z≤m^4*z^3 :=
    Nat.le_trans (Nat.le_self_pow (by decide) _) (Nat.le_mul_of_pos_left _ (Nat.pow_pos hm))
  have h₃ := Nat.mul_le_mul_right (4*(v^2-u^2)) h₂
  refine Nat.lt_of_lt_of_le h₁ (Nat.le_trans h₃ ?_)
  unfold A
  exact Nat.le_of_eq (by grind only)

private theorem core (m z u v p q : Nat)
    (hp : p+u^2=v^2)
    (hq : q+z*(u^2+v^2)=4*m^4*z^3*p) :
    (2*m*z*u)^4+(4*m^4*z^3*p+z*(u^2+v^2))^2=(2*m*z*v)^4+q^2 := by
  have h := congrArg (fun e => e*(u^2+v^2)) hp
  have h' := congrArg (fun e => 16*m^4*z^4*e) h
  have h'' := congrArg (fun e => 4*z*(u^2+v^2)*e) hq
  rw [← hq]
  grind only

theorem identity (m z u v : Nat) (hm : 0<m) (hz : 0<z) (hu : 0<u) (hv : 2*u≤v) :
    X m z u < X m z v ∧ 0<A m z u v-B z u v ∧
    D m z u v=(X m z v)^4+(A m z u v-B z u v)^2 := by
  have hb := compare m z u v hm hz hu hv
  refine ⟨Nat.mul_lt_mul_of_pos_left (by omega)
    (Nat.mul_pos (Nat.mul_pos (by decide) hm) hz),Nat.sub_pos_of_lt hb,?_⟩
  exact core m z u v (v^2-u^2) (A m z u v-B z u v)
    (Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 2))
    (Nat.sub_add_cancel (Nat.le_of_lt hb))

private theorem small (m z u v : Nat) (hv : u≤v) :
    D m z u v≤K m z*v^4 := by
  have hx := Nat.pow_le_pow_left (Nat.mul_le_mul_left (2*m*z) hv) 4
  rw [Nat.mul_pow (2*m*z) v] at hx
  have hu₂ := Nat.pow_le_pow_left hv 2
  have ha : A m z u v ≤ 4*m^4*z^3*v^2 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hb : B z u v ≤ 2*z*v^2 := by
    have h₁ := Nat.mul_le_mul_left z (show u^2+v^2 ≤ 2*v^2 by omega)
    rw [show z*(2*v^2)=2*z*v^2 by grind only] at h₁
    exact h₁
  have hh := Nat.add_le_add ha hb
  rw [← Nat.add_mul] at hh
  have hw := Nat.pow_le_pow_left hh 2
  rw [Nat.mul_pow,← Nat.pow_mul v,show 2*2=4 by decide] at hw
  unfold K
  rw [Nat.add_mul]
  exact Nat.add_le_add hx hw

private theorem offset (m z u v : Nat) (hu : m ∣ u) (hv : v%m=1%m) :
    D m z u v%m=z^2%m := by
  have hx : X m z u%m=0 := Nat.mod_eq_zero_of_dvd ⟨2*z*u,by unfold X; grind only⟩
  have ha : A m z u v%m=0 := Nat.mod_eq_zero_of_dvd
    ⟨4*m^3*z^3*(v^2-u^2),by unfold A; grind only⟩
  have hb : B z u v%m=z%m := by
    unfold B
    rw [Nat.mul_mod,Nat.add_mod,Nat.pow_mod u,Nat.mod_eq_zero_of_dvd hu,
      Nat.pow_mod v,hv, ← Nat.pow_mod 1,Nat.one_pow,
      show 0^2=0 by decide,Nat.zero_mod,Nat.zero_add,Nat.mod_mod,
      ← Nat.mul_mod,Nat.mul_one]
  unfold D
  rw [Nat.add_mod, Nat.pow_mod (X m z u), hx,show 0^4=0 by decide,
    Nat.zero_mod,Nat.zero_add,Nat.pow_mod (A m z u v+B z u v),
    Nat.add_mod,ha,hb,Nat.zero_add,Nat.mod_mod,Nat.mod_mod,← Nat.pow_mod z]

private theorem bound (Y s : Nat) (h : s<Y^2) :
    0<Y^3-s ∧ ∀ j : Nat, j<Y → j^3<Y^3-s := by
  have hy : 0<Y := by
    by_cases he : Y=0
    · subst Y; simp at h
    · omega
  have hl := Nat.pow_le_pow_right hy (by decide : 2≤3)
  refine ⟨by omega,?_⟩
  intro j hj
  have hm : j^3 ≤ (Y-1)^3 := Nat.pow_le_pow_left (by omega) _
  have hs : (Y-1)^3+Y^2 ≤ Y^3 := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
    rw [Nat.succ_sub_one]
    show i^3+(i+1)^2 ≤ (i+1)^3
    have he' : (i+1)^3=i^3+(i+1)^2+(2*i^2+i) := by grind only
    omega
  omega

theorem many_pairs (m a y z u v Y : Nat) (hm : 0<m) (hz : 0<z)
    (hseed : y^3%m=(a+z^2)%m) (hu : 0<u) (hv : 2*u≤v) (hmu : m ∣ u)
    (hmv : v%m=1%m) (hy : Y%m=y%m) (hr : K m z*v^2<Y) :
    let N := Y^3-D m z u v
    0<N ∧ N%m=a%m ∧ (∀ j : Nat, j<Y → j^3<N) ∧
    0<X m z u ∧ X m z u<X m z v ∧ 0<A m z u v-B z u v ∧
    Y^3=(X m z u)^4+(A m z u v+B z u v)^2+N ∧
    Y^3=(X m z v)^4+(A m z u v-B z u v)^2+N := by
  let N := Y^3-D m z u v
  have hs := Nat.pow_lt_pow_left hr (by decide : 2≠0)
  rw [Nat.mul_pow,← Nat.pow_mul v,show 2*2=4 by decide] at hs
  have h₁ := Nat.mul_le_mul_right (v^4) (Nat.le_self_pow (by decide : 2≠0) (K m z))
  have hh := bound Y (D m z u v) (Nat.lt_of_le_of_lt (Nat.le_trans
    (small m z u v (by omega)) h₁) hs)
  obtain ⟨hx,hw,he⟩ := identity m z u v hm hz hu hv
  have hd : D m z u v+N=Y^3 := Nat.add_sub_of_le (by omega : D m z u v≤Y^3)
  refine ⟨hh.1,?_,hh.2,Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hm) hz) hu,
    hx,hw,hd.symm,?_⟩
  · have h : (N+z^2)%m=(a+z^2)%m := by
      rw [← Nat.add_mod_eq_add_mod_left N (offset m z u v hmu hmv),
          Nat.add_comm N,hd,Nat.pow_mod Y,hy, ← Nat.pow_mod y,hseed]
    have hi := congrArg (fun t : Nat => (t:Int)) h
    simp only [Int.natCast_emod, Int.natCast_add] at hi
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero] at hi
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
    rw [show (N:Int)+↑(z^2)-((a:Int)+↑(z^2))=(N:Int)-a by grind only] at hi
    exact hi
  · rw [← he]
    exact hd.symm

#print axioms identity
#print axioms many_pairs
end A266004Twice

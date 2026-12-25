import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! An elementary lifting criterion for an integer polynomial in
four inputs. Only the last argument is used for lifting. -/
namespace A266004Fixed
abbrev Map4 := ℤ → ℤ → ℤ → ℤ → ℤ
def Compatible (f : Map4) : Prop :=
  ∀ {m n a b t N A B T : ℤ}, n ≡ N [ZMOD m] → a ≡ A [ZMOD m] →
    b ≡ B [ZMOD m] → t ≡ T [ZMOD m] → f n a b t ≡ f N A B T [ZMOD m]

def Regular (f : Map4) : Prop :=
  Compatible f ∧ ∃ df : Map4, Compatible df ∧
    ∀ n a b t h : ℤ, ∃ w : ℤ, f n a b (t+h)= f n a b t + h*df n a b t + h^2*w

theorem Regular.const (x : ℤ) : Regular (fun _ _ _ _ => x) :=
  ⟨fun _ _ _ _ => .refl _,fun _ _ _ _ => 0,fun _ _ _ _ => .refl _,
    fun _ _ _ _ _ => ⟨0,by simp⟩⟩
theorem Regular.n : Regular (fun n _ _ _ => n) :=
  ⟨fun h _ _ _ => h,fun _ _ _ _ => 0,fun _ _ _ _ => .refl _,
    fun _ _ _ _ _ => ⟨0,by simp⟩⟩
theorem Regular.a : Regular (fun _ a _ _ => a) :=
  ⟨fun _ h _ _ => h,fun _ _ _ _ => 0,fun _ _ _ _ => .refl _,
    fun _ _ _ _ _ => ⟨0,by simp⟩⟩
theorem Regular.b : Regular (fun _ _ b _ => b) :=
  ⟨fun _ _ h _ => h,fun _ _ _ _ => 0,fun _ _ _ _ => .refl _,
    fun _ _ _ _ _ => ⟨0,by simp⟩⟩
theorem Regular.t : Regular (fun _ _ _ t => t) :=
  ⟨fun _ _ _ h => h,fun _ _ _ _ => 1,fun _ _ _ _ => .refl _,
    fun _ _ _ _ _ => ⟨0,by simp⟩⟩

variable {f g : Map4}
theorem Regular.add (hf : Regular f) (hg : Regular g) :
    Regular (fun n a b t => f n a b t + g n a b t) := by
  obtain ⟨cf,u,cu,hu⟩ := hf
  obtain ⟨cg,v,cv,hv⟩ := hg
  refine ⟨fun i j k l => (cf i j k l).add (cg i j k l), fun n a b t => u n a b t + v n a b t,
    fun i j k l => (cu i j k l).add (cv i j k l), ?_⟩
  intro n a b t h
  obtain ⟨x,hx⟩ := hu n a b t h
  obtain ⟨y,hy⟩ := hv n a b t h
  exact ⟨x+y,by dsimp only; rw [hx,hy];ring⟩

theorem Regular.mul (hf : Regular f) (hg : Regular g) :
    Regular (fun n a b t => f n a b t * g n a b t) := by
  obtain ⟨cf,u,cu,hu⟩ := hf
  obtain ⟨cg,v,cv,hv⟩ := hg
  refine ⟨fun i j k l => (cf i j k l).mul (cg i j k l),
    fun n a b t => u n a b t*g n a b t+f n a b t*v n a b t,
    fun i j k l => ((cu i j k l).mul (cg i j k l)).add
      ((cf i j k l).mul (cv i j k l)),?_⟩
  intro n a b t h
  obtain ⟨x,hx⟩ := hu n a b t h
  obtain ⟨y,hy⟩ := hv n a b t h
  refine ⟨x*g n a b t+f n a b t*y+(u n a b t+h*x)*(v n a b t+h*y),?_⟩
  dsimp only
  rw [hx,hy]
  ring

theorem Regular.sub (hf : Regular f) (hg : Regular g) :
    Regular (fun n a b t => f n a b t - g n a b t) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add ((Regular.const (-1)).mul hg)

theorem Regular.pow (hf : Regular f) (i : ℕ) :
    Regular (fun n a b t => f n a b t ^ i) := by
  induction i with
  | zero => simpa only [pow_zero] using Regular.const 1
  | succ i ih => simpa only [pow_succ] using ih.mul hf

/-- A nonzero finite difference divided by p certifies a unit derivative.
All witnesses and all test data in this criterion are integers. -/
theorem lift (hf : Regular f) {p : ℕ} (hp : p.Prime) {n i a b t R : ℤ}
    (hn : i ≡ n [ZMOD p]) (hr : f i a b t ≡ R [ZMOD p])
    (hs : ¬ f i a b (t+p) ≡ f i a b t [ZMOD (p:ℤ)^2]) (k : ℕ) :
    ∃ T : ℤ, f n a b T ≡ R [ZMOD (p:ℤ)^(k+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨cf,u,cu,exp⟩ := hf
  have hx : (u i a b t : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h
    obtain ⟨w,hw⟩ := exp i a b t p
    apply hs
    exact Int.modEq_iff_dvd.mpr ⟨-v-w,by rw [hw,hv];ring⟩
  suffices ∃ T : ℤ, f n a b T ≡ R [ZMOD (p:ℤ)^(k+1)] ∧ t ≡ T [ZMOD p] by
    exact ⟨this.choose,this.choose_spec.1⟩
  induction k with
  | zero =>
    rw [pow_one]
    exact ⟨t,(cf hn (.refl _) (.refl _) (.refl _)).symm.trans hr,.refl _⟩
  | succ k ih =>
    obtain ⟨T,ht,hT⟩ := ih
    let D := (p:ℤ)^(k+1)
    have hd : (p:ℤ) ∣ D := dvd_pow_self _ (by omega)
    have hu : (u n a b T : ZMod p) ≠ 0 :=
      ((ZMod.intCast_eq_intCast_iff _ _ p).mpr (cu hn (.refl _) (.refl _) hT)) ▸ hx
    obtain ⟨e,he⟩ := Int.modEq_iff_dvd.mp ht
    let c : ℤ := ((e : ZMod p)/(u n a b T : ZMod p)).val
    have hc : (c : ZMod p)=(e : ZMod p)/(u n a b T : ZMod p) := by
      simp only [c, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hz : ((e-c*u n a b T : ℤ) : ZMod p)=0 := by
      push_cast
      rw [hc,div_mul_cancel₀ _ hu,sub_self]
    obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    obtain ⟨w,hw⟩ := exp n a b T (D*c)
    obtain ⟨s,hsd⟩ := hd
    refine ⟨T+D*c,?_,?_⟩
    · rw [pow_succ (p:ℤ) (k+1)]
      change R - f n a b T = D*e at he
      apply Int.modEq_iff_dvd.mpr
      refine ⟨v-s*c^2*w,?_⟩
      change R-f n a b (T+D*c)= D*p*_
      rw [hw]
      linear_combination he + D*hv - D*c^2*w*hsd
    · apply hT.trans
      exact Int.modEq_iff_dvd.mpr ⟨s*c,by rw [hsd];ring⟩

end A266004Fixed
#print axioms A266004Fixed.lift

import A266004Crossing
import A266004Seed
import A266004Tripling

/-! # A prescribed minimum with many witnesses
We separate the local one-step obstruction from the global construction.
The hypothesis on obstacles is discharged in A266004Gaps. -/
namespace A266004Gaps

theorem clusters (m a k : ℕ) (hm : 0 < m) :
    A266004Tripling.Cluster m a k :=
  A266004Tripling.from_seed m a k hm (A266004Seed.seed m a hm)

def Obstacles : Prop :=
  ∀ L j : ℕ, 0 < L → 0 < j →
    ∃ P b : ℕ, 0 < P ∧ L.Coprime P ∧ ∀ Y s d t x z n : ℕ,
      Y ≡ b [MOD P] → s ≡ 0 [MOD P] → Y = t + j →
      Y^3 = d*s^4+n → t^3 = x^4+z^2+n → False

private theorem combine (obs : Obstacles) (m y H : ℕ) (hm : 0 < m) :
    ∃ L B C : ℕ, 0 < L ∧ ∀ Y s : ℕ, Y ≡ B [MOD L] → s ≡ C [MOD L] →
      Y ≡ y [MOD m] ∧ s ≡ 1 [MOD m] ∧
      ∀ j : ℕ, 0 < j → j ≤ H → ∀ d t x z n : ℕ, Y = t + j →
      Y^3 = d*s^4+n → t^3 = x^4+z^2+n → False := by
  induction H with
  | zero =>
    refine ⟨m,y,1,hm,fun _ _ hy hs => ⟨hy,hs,?_⟩⟩
    intro j hj hj'
    omega
  | succ H ih =>
    obtain ⟨L,B,C,hl,hi⟩ := ih
    obtain ⟨P,b,hp,hc,step⟩ := obs L (H+1) hl (by omega)
    obtain ⟨B',h₁,h₂⟩ := Nat.chineseRemainder hc B b
    obtain ⟨C',h₃,h₄⟩ := Nat.chineseRemainder hc C 0
    refine ⟨L*P,B',C',Nat.mul_pos hl hp,?_⟩
    intro Y s hy hs
    obtain ⟨hy₁,hy₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hy
    obtain ⟨hs₁,hs₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hs
    obtain ⟨hy₀,hs₀,old⟩ := hi Y s (hy₁.trans h₁) (hs₁.trans h₃)
    refine ⟨hy₀,hs₀,?_⟩
    intro j hj hj' d t x z n
    by_cases h : j ≤ H
    · exact old j hj h d t x z n
    · rw [show j=H+1 by omega]
      exact step Y s d t x z n (hy₂.trans h₂) (hs₂.trans h₄)

/-- T+1 is the upper cube root. No nonnegative representation below
Y is allowed, and at Y the witnesses have distinct positive x. -/
def ExactGap (m a H k bound : ℕ) : Prop :=
  ∃ n T Y : ℕ, bound < n ∧ n ≡ a [MOD m] ∧
    T^3 < n ∧ n < (T+1)^3 ∧ Y = T+1+H ∧
    (∀ t x z : ℕ, t^3 = x^4+z^2+n → Y ≤ t) ∧
    ∃ x w : Fin (k+1) → ℕ, Function.Injective x ∧
    ∀ i, 0<x i ∧ 0<w i ∧ m ∣ x i ∧ Y^3 = (x i)^4+(w i)^2+n

theorem via_obstacles (obs : Obstacles) (m a H k bound : ℕ) (hm : 0 < m) :
    ExactGap m a H k bound := by
  obtain ⟨y,z,hz,hy⟩ := A266004Seed.seed m a hm
  obtain ⟨d,hd,hdz,x,w,hinj,reps⟩ := A266004Tripling.common_shift m z k hm hz
  obtain ⟨L,B,C,hl,hi⟩ := combine obs m y H hm
  obtain ⟨T,s,n,Y,hb,hs,he,hY,hs₀,hn,hN,eq⟩ :=
    A266004Crossing.window L B C H d bound hl hd
  obtain ⟨hmy,hms,avoid⟩ := hi Y s hY hs₀
  refine ⟨n,T,Y,hb,?_,hn,hN,he,?_,fun i => x i*s,fun i => w i*s^2,?_,?_⟩
  · have hd' : d*s^4 ≡ z^2 [MOD m] := by
      simpa using (show d ≡ z^2 [MOD m] from hdz).mul (hms.pow 4)
    have hy' : Y^3 ≡ a+z^2 [MOD m] := (hmy.pow 3).trans hy
    rw [eq, Nat.add_comm (d*s^4) n] at hy'
    exact Nat.ModEq.add_right_cancel hd' hy'
  · intro t u v ht
    by_contra h
    have htt : T < t := by
      by_contra h'
      have := Nat.pow_le_pow_left (show t ≤ T by omega) 3
      omega
    exact avoid (Y-t) (by omega) (by omega) d t u v n (by omega) eq ht
  · exact fun {i j} h => hinj i j (Nat.mul_right_cancel hs h)
  · intro i
    obtain ⟨hx,hw,hmx,rep⟩ := reps i
    refine ⟨Nat.mul_pos hx hs,Nat.mul_pos hw (by positivity),dvd_mul_of_dvd_left hmx s,?_⟩
    rw [eq,← rep]
    ring

end A266004Gaps
#print axioms A266004Gaps.clusters
#print axioms A266004Gaps.via_obstacles

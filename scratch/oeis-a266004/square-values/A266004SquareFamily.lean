import A266004SquarePell

/-! Polynomial certificates for exact square multipliers. -/
namespace A266004SquarePell

set_option maxHeartbeats 1600000

/-- An integral quaternion of norm u² supplies the seed identity. -/
theorem quaternion (a b g e u : ℤ) (hu : a^2+b^2-3*g^2-3*e^2=u^2) :
    let c := (5*a+9*e)^2+6*(b+2*g)^2
    let h := 5*a^2+b^2+6*g^2+18*e^2+19*a*e+5*b*g
    let t := a*b-3*a*g+3*b*e-3*g*e
    t^2+c^2+6*h^2=c*u^2+6*c*h := by
  dsimp
  rw [← hu]
  ring

/-- A polynomial certificate at all k ≥ 0 with c = 6 modulo 8.
Here a=24(k+1)², b=1, g=4(k+1), e=0. -/
def C (k : ℕ) := (120*(k+1)^2)^2+6*(1+8*(k+1))^2
def H (k : ℕ) := 5*(24*(k+1)^2)^2+1+6*(4*(k+1))^2+20*(k+1)
def U (k : ℕ) := 24*k^2+48*k+23
def T (k : ℕ) := 24*(k+1)^2*(12*k+11)
def L (k : ℕ) := 2880*k^4+11520*k^3+17184*k^2+11340*k+2799
def target (k : ℕ) := 4*(C k)^2*(H k)^3*L k

theorem seed_family (k : ℕ) :
    (T k)^2+(C k)^2+6*(H k)^2=C k*(U k)^2+6*C k*H k ∧
    L k+9*H k=2*C k := by
  unfold C H L U T
  constructor <;> ring

private theorem square_mod (k : ℕ) : ¬ IsSquare (C k) := by
  have hc : C k = 6 + 8*(1800*(k+1)^4+48*(k+1)^2+12*(k+1)) := by unfold C; ring
  rintro ⟨a,ha⟩
  have hn : (a*a)%8 = 6 := by omega
  have hk : ∀ i : Fin 8, (i.val*i.val)%8 ≠ 6 := by decide
  exact hk ⟨a%8,Nat.mod_lt _ (by decide)⟩ (by rw [Nat.mul_mod] at hn; exact hn)

theorem target_gt (k : ℕ) : k < target k := by
  have hL : k<L k := by unfold L; omega
  have hp : 0<4*(C k)^2*(H k)^3 := by unfold C H; positivity
  exact hL.trans_le (Nat.le_mul_of_pos_left _ hp)

/-- Unboundedly many distinct inputs. The base c*u is fixed before M and B. -/
theorem family (k M B : ℕ) (hM : 0<M) :
    ∃ s y z : ℕ, B<s ∧ B<y ∧ B<z ∧ s ≡ 1 [MOD M] ∧
      s^2 ≡ 1 [MOD M] ∧ y^3=(C k*U k)^4*(s^2)^2+z^2+target k := by
  have h := seed_family k
  have hh : 2*C k-9*H k=L k := by omega
  have hl : 0 < L k := by unfold L; omega
  have hc : 0 < C k := by omega
  have hu : 0 < U k := by unfold U; omega
  exact square_fixed (target k) (C k) (H k) (T k) (U k) (by rw [hh]; rfl)
    (Nat.zero_le k |>.trans_lt (target_gt k))
    hc hu (square_mod k) h.1 M B hM

theorem example67760 (M B : ℕ) (hM : 0<M) :
    ∃ s y z : ℕ, B<s ∧ B<y ∧ B<z ∧ s ≡ 1 [MOD M] ∧
      s^2 ≡ 1 [MOD M] ∧ y^3=242^4*(s^2)^2+z^2+67760 := by
  have hn : ¬IsSquare (22:ℕ) := by
    rintro ⟨r,hr⟩
    by_cases h : r ≤ 4
    · have := Nat.mul_le_mul h h
      omega
    · have h5 : 5 ≤ r := by omega
      have := Nat.mul_le_mul h5 h5
      omega
  exact square_fixed 67760 22 1 48 11 (by decide) (by decide) (by decide)
    (by decide) hn (by decide) M B hM

#print axioms quaternion
#print axioms target_gt
#print axioms family
#print axioms example67760
end A266004SquarePell

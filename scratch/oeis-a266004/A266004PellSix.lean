import Std.Tactic

/-!
# Many fixed targets with unbounded positive witnesses

The degree-six polynomial T(s) = 4 D(s)² (2 D(s) − 9) has two properties.
For each s, the identity y³ = x⁴ + z² + T(s) holds on an unbounded
Pell orbit. Moreover, for each k, the k+1 values T(2k),...,T(3k)
belong to pairwise different rational square classes.
-/
namespace A266004PellSix

def D (s : Nat) := 3600*s^2 + 576*s + 24
def W (s : Nat) := 7200*s^2 + 1152*s + 39
def target (s : Nat) := 4*(D s)^2*W s

private theorem norm_step (d u v x t : Nat) (hu : u^2 = d*v^2+1) :
    (u*x+d*v*t)^2 + d*t^2 = x^2 + d*(v*x+u*t)^2 := by
  have h₁ := congrArg (fun r => r*x^2) hu
  have h₂ := congrArg (fun r => d*r*t^2) hu
  grind only

private theorem orbit (d u v p q : Nat) (hu : u^2 = d*v^2+1)
    (hbig : 2 ≤ u) (hp : 0 < p) (hq : 0 < q)
    (h : p^2 + 6*d^2 = d*q^2 + d^3 + 6*d) (bound : Nat) :
    ∃ x t : Nat, bound < x ∧ 0 < t ∧ x^2 + 6*d^2 = d*t^2 + d^3 + 6*d := by
  induction bound with
  | zero => exact ⟨p,q,hp,hq,h⟩
  | succ bound ih =>
    obtain ⟨x,t,hx,ht,he⟩ := ih
    have h₁ := Nat.mul_le_mul_right x hbig
    have h₂ := Nat.mul_pos (by omega : 0 < u) ht
    have h₃ := norm_step d u v x t hu
    exact ⟨u*x+d*v*t,v*x+u*t,by omega,by omega,by omega⟩

private theorem identity (d x t a b n : Nat)
    (hnorm : x^2 + 6*d^2 = d*t^2+d^3+6*d)
    (ha : a+4*d = d^2) (hb : b+6*d = d^2)
    (hn : n+36*d^2 = 8*d^3) :
    (t^2+a)^3 = x^4 + (t^3+b*t)^2 + n := by
  have e : (t^2+a)^3+(6*d^2)^2+2*(6*d^2)*(d*t^2+d^3+6*d) =
      (d*t^2+d^3+6*d)^2 + (t^3+b*t)^2 + n + 2*(6*d^2)^2 := by
    grind
  grind

theorem infinitely_many (s bound : Nat) :
    0 < target s ∧ ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧
      y^3 = x^4+z^2+target s := by
  let d := D s
  let u := 7500*s^2+1200*s+49
  let v := 125*s+10
  let p := (1800*s^2+288*s+12)*(18000*s^2+2880*s+113)
  let q := (150*s+12)*(3600*s^2+576*s+23)
  have hu : u^2 = d*v^2+1 := by dsimp [u,d,D,v]; grind only
  have hp : 0 < p := Nat.mul_pos (by omega) (by omega)
  have hq : 0 < q := Nat.mul_pos (by omega) (by omega)
  have h : p^2 + 6*d^2 = d*q^2 + d^3 + 6*d := by
    dsimp [p,d,D,q]
    grind only
  obtain ⟨x,t,hx,ht,he⟩ := orbit d u v p q hu (by dsimp [u]; omega) hp hq h bound
  let a := d*(3600*s^2+576*s+20)
  let b := d*(3600*s^2+576*s+18)
  have hd : 0 < D s := by dsimp [D]; omega
  have hn : 0 < target s :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos hd)) (by dsimp [W]; omega)
  have ht₂ : 0 < t^2 := Nat.pow_pos ht
  have ht₃ : 0 < t^3 := Nat.pow_pos ht
  refine ⟨hn,x,t^2+a,t^3+b*t,hx,by omega,by omega,?_⟩
  apply identity d x t a b (target s) he
  · dsimp [a,d,D]; grind only
  · dsimp [b,d,D]; grind only
  · dsimp [target,d,D,W]; grind only

private theorem class_gap (s t : Nat) (hlt : s < t) (hne : 2*t ≤ 3*s) :
    ∀ w : Nat, W s * W t ≠ w^2 := by
  obtain ⟨d,rd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
  subst t
  have hd : 0 < d := by omega
  have hs : 2*d ≤ s := by omega
  let M := 7200*(s*(s+d))+576*(s+(s+d))+38
  have e : W s * W (s+d) + 50976*d^2 = (M+1)^2 := by
    dsimp [W,M]
    grind only
  have e' : (M+1)^2=M^2+2*M+1 := by grind only
  have sq : 4*d^2 ≤ s*(s+d) := by
    have h := Nat.mul_le_mul hs (by omega : 2*d ≤ s+d)
    have h' : 4*d^2=(2*d)*(2*d) := by grind only
    omega
  have small : 50976*d^2 < 2*M+1 := by dsimp [M]; omega
  have pos : 0 < d^2 := Nat.pow_pos hd
  intro w hw
  by_cases h : w ≤ M
  · have := Nat.pow_le_pow_left h 2
    omega
  · have := Nat.pow_le_pow_left (show M+1 ≤ w by omega) 2
    omega

private theorem remove_square {n a b : Nat} (ha : 0 < a) (he : n*a^2 = b^2) :
    ∃ w : Nat, n=w^2 := by
  have h : a^2 ∣ b^2 := he ▸ Nat.dvd_mul_left (a^2) n
  obtain ⟨w,rfl⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp h
  rw [Nat.mul_pow, Nat.mul_comm n] at he
  exact ⟨w, Nat.mul_left_cancel (Nat.pow_pos ha) he⟩

private theorem target_mono {s t : Nat} (h : s ≤ t) : target s ≤ target t := by
  have hsq := Nat.pow_le_pow_left h 2
  have hp : D s ≤ D t := by dsimp [D]; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hp 2))
    (by dsimp [W]; omega)

theorem many_square_classes (k : Nat) :
    (∀ i : Nat, i ≤ k → 0 < target (2*k+i) ∧ target (2*k+i) ≤ target (3*k) ∧
      ∀ bound : Nat, ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧
        y^3=x^4+z^2+target (2*k+i)) ∧
    (∀ i j : Nat, i < j → j ≤ k → ∀ a b : Nat, 0 < a →
      target (2*k+i)*a^2 ≠ target (2*k+j)*b^2) := by
  constructor
  · intro i hi
    exact ⟨(infinitely_many (2*k+i) 0).1, target_mono (by omega),
      fun bound => (infinitely_many (2*k+i) bound).2⟩
  · intro i j hij hj a b ha he
    let s := 2*k+i
    let t := 2*k+j
    change 4*(D s)^2*W s*a^2 = 4*(D t)^2*W t*b^2 at he
    have hp : W s*W t * (2*D s*a)^2 = (W t*2*D t*b)^2 := by
      have h := congrArg (fun z => W t*z) he
      grind only
    have hd : 0 < D s := by dsimp [D]; omega
    obtain ⟨w,hw⟩ := remove_square (Nat.mul_pos (Nat.mul_pos (by decide) hd) ha) hp
    exact class_gap s t (by dsimp [s,t]; omega) (by dsimp [s,t]; omega) w hw

end A266004PellSix
#print axioms A266004PellSix.many_square_classes

import Std.Tactic

/-!
# A fixed target with infinitely many solutions in each positive square class

Given n > 0, put K = 4n+1, F = 3(12n+1)²−4, L = KF and d = 16 K L³.
The fixed integer n d² has representations with unbounded fourth-power
coordinate. The same d works for every bound. Since d = −16 modulo n,
the multiplier is coprime to every odd n. The construction uses a unit
of norm one in Z[√(3F)].
-/

namespace A266004CoprimeClass

/-- Cubing (3s²−2+s√D)/2 removes the denominators.
Here 3s²−2=2q+3, with s odd and D=9s²−12. -/
private theorem unit_from_half (q D s : Nat) (hs : 0 < s)
    (h : (2*q+3)^2 = D*s^2+4) :
    ∃ a b : Nat, 2 ≤ a ∧ 0 < b ∧ a^2 = D*b^2+1 := by
  let U := 2*q^2+6*q+3
  refine ⟨(2*q+3)*U, s*(U+1), ?_, Nat.mul_pos hs (Nat.succ_pos _), ?_⟩
  · have hmin := Nat.mul_le_mul (show 3 ≤ 2*q+3 by omega) (show 3 ≤ U by dsimp [U]; omega)
    omega
  · rw [Nat.mul_pow, Nat.mul_pow, ← Nat.mul_assoc]
    have h' : D*s^2 = 4*q^2 + 12*q + 5 := by grind
    rw [h']
    dsimp [U]
    grind

private theorem unit_exists (j : Nat) :
    ∃ a b : Nat, 2 ≤ a ∧ 0 < b ∧ a^2 = (1296*j^2+2808*j+1509)*b^2+1 := by
  apply unit_from_half (216*j^2+468*j+251) _ (12*j+13) (by omega)
  grind

private theorem large_unit (D a b : Nat) (ha : 2 ≤ a) (hb : 0 < b)
    (hu : a^2 = D*b^2+1) (bound : Nat) :
    ∃ u v : Nat, bound < u ∧ 0 < v ∧ u^2 = D*v^2+1 := by
  induction bound with
  | zero => exact ⟨a,b,by omega,hb,hu⟩
  | succ bound ih =>
    obtain ⟨u,v,hx,ht,hp⟩ := ih
    refine ⟨a*u+D*b*v, b*u+a*v, ?_, ?_, ?_⟩
    · have := Nat.mul_le_mul_right u ha
      omega
    · have := Nat.mul_pos hb (by omega : 0 < u)
      omega
    · have h₁ := congrArg (fun e => e*u^2) hu
      have h₂ := congrArg (fun e => D*v^2*e) hu
      grind

/-- In the identity below K=4n+1, h=n−1 and F=3(12n+1)²−4. -/
private theorem complete_square (h w : Nat) :
    (w^2+(4*h+5)*(36*h+37))^3 =
    ((4*h+5)*(3*w^2+(432*h^2+936*h+503)))^2 +
      (w^3+(4*h+5)*(36*h+33)*w)^2 + (h+1)*(16*(4*h+5))^2 := by grind

private theorem representation (j u v : Nat)
    (hp : u^2 = (1296*j^2+2808*j+1509)*v^2+1) :
    let k := 4*j+5
    let F := 432*j^2+936*j+503
    let L := k*F
    let w := F*v
    (L^2*(w^2+k*(36*j+37)))^3 =
      (L^2*u)^4+(L^3*(w^3+k*(36*j+33)*w))^2+(j+1)*(16*k*L^3)^2 := by
  let k := 4*j+5
  let F := 432*j^2+936*j+503
  let w := F*v
  let L := k*F
  have hc := complete_square j w
  have eq : k*(3*w^2+F) = L*u^2 := by
    have hp' : u^2 = 3*F*v^2+1 := by dsimp [F]; grind
    dsimp [L,w]
    rw [hp']
    grind
  change (w^2+k*(36*j+37))^3 =
    (k*(3*w^2+F))^2+(w^3+k*(36*j+33)*w)^2+(j+1)*(16*k)^2 at hc
  rw [eq] at hc
  change (L^2*(w^2+k*(36*j+37)))^3 =
    (L^2*u)^4+(L^3*(w^3+k*(36*j+33)*w))^2+(j+1)*(16*k*L^3)^2
  rw [Nat.mul_pow, hc]
  grind

private theorem control (j : Nat) :
    let k := 4*j+5
    let F := 432*j^2+936*j+503
    Nat.gcd (j+1) (16*k*(k*F)^3) = Nat.gcd (j+1) 16 := by
  let k := 4*j+5
  let F := 432*j^2+936*j+503
  let w := 432*j^2+936*j+502
  let M := 4*(k+1)*(k^2+1)*F^3+(432*j+504)*(F*w+1)
  have hd : 16*k*(k*F)^3+16 = 16*M*(j+1) := by
    dsimp [M,k,F,w]
    grind only
  have h : 16*k*(k*F)^3 = 16*M*(j+1) - 16 := by omega
  change Nat.gcd (j+1) (16*k*(k*F)^3) = _
  rw [h, Nat.gcd_mul_right_sub_right (by omega)]

/-- Each positive integer n admits a fixed d with gcd(n,d)=gcd(n,16)
such that n·d² has infinitely many positive representations y³−x⁴−z². -/
theorem square_class_infinite (n : Nat) (hn : 0 < n) :
    ∃ d : Nat, 0 < d ∧ Nat.gcd n d = Nat.gcd n 16 ∧ ∀ bound : Nat, ∃ x y z : Nat,
      bound < x ∧ 0 < y ∧ 0 < z ∧ y^3 = x^4+z^2+n*d^2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  let k := 4*j+5
  let F := 432*j^2+936*j+503
  let L := k*F
  have hk : 0 < k := by dsimp [k]; omega
  have hF : 0 < F := by dsimp [F]; omega
  have hL : 0 < L := Nat.mul_pos hk hF
  obtain ⟨a,b,ha,hb,hu⟩ := unit_exists j
  refine ⟨16*k*L^3, Nat.mul_pos (Nat.mul_pos (by decide) hk) (Nat.pow_pos hL), control j, ?_⟩
  intro bound
  obtain ⟨u,v,hx,ht,hp⟩ := large_unit _ a b ha hb hu bound
  let w := F*v
  have hw : 0 < w := Nat.mul_pos hF ht
  refine ⟨L^2*u, L^2*(w^2+k*(36*j+37)), L^3*(w^3+k*(36*j+33)*w), ?_, ?_, ?_,
    representation j u v hp⟩
  · have := Nat.mul_le_mul_right u (show 1 ≤ L^2 from Nat.pow_pos hL)
    omega
  · exact Nat.mul_pos (Nat.pow_pos hL) (Nat.add_pos_left (Nat.pow_pos hw) _)
  · exact Nat.mul_pos (Nat.pow_pos hL) (Nat.add_pos_left (Nat.pow_pos hw) _)

end A266004CoprimeClass
#print axioms A266004CoprimeClass.square_class_infinite

import Std.Tactic

/-!
# Two Pell equations for a fixed target with primitive representations

Let t²+1=5h² with h≥3 and K=h²+1. There are arbitrarily large such h.
For each one, the integer N=4K²(2K−9) is fixed. A second Pell equation
generates unboundedly many representations y³=x⁴+z²+N. Their coordinates
have no common odd prime factor, and x is always 2 modulo 4.
-/
namespace A266004DoublePell

/-- Multiply t+h√5 by 9+4√5. -/
theorem large_parameters (bound : Nat) :
    ∃ h t : Nat, bound < h ∧ h % 2 = 1 ∧ 0 < t ∧ t^2+1=5*h^2 := by
  induction bound with
  | zero => exact ⟨1,2,by decide,by decide,by decide,by decide⟩
  | succ bound ih =>
    obtain ⟨h,t,hh,ho,ht,he⟩ := ih
    exact ⟨9*h+4*t,20*h+9*t,by omega,by omega,by omega,by grind⟩

/-- For each fixed h, multiply Kq+t√K by 2h²+1+2h√K, where K=h²+1.
The equation is written without truncated subtraction. -/
private theorem large_seed (h t : Nat) (ho : h % 2 = 1) (ht : 0 < t) (he : t^2+1=5*h^2)
    (bound : Nat) :
    let K := h^2+1
    ∃ q w : Nat, bound < q ∧ q % 2 = 1 ∧ 0 < w ∧ w^2+K^2+6=K*q^2+6*K := by
  let K := h^2+1
  let a := 2*h^2+1
  let b := 2*h
  have hu : a^2=K*b^2+1 := by dsimp [a,K,b]; grind
  have ha : 2 ≤ a := by
    have := Nat.pow_pos (n:=2) (show 0<h by omega)
    dsimp [a]; omega
  induction bound with
  | zero =>
    refine ⟨h,t,by omega,ho,ht,?_⟩
    grind
  | succ bound ih =>
    obtain ⟨q,w,hq,hqo,hw,hn⟩ := ih
    refine ⟨a*q+b*w,b*K*q+a*w,?_,?_,?_,?_⟩
    · have := Nat.mul_le_mul_right q ha
      omega
    · have hp : a*q+b*w = 2*(h^2*q+h*w)+q := by dsimp [a,b]; grind
      omega
    · have := Nat.mul_pos (show 0 < a by omega) hw
      omega
    · change w^2+K^2+6=K*q^2+6*K at hn
      change (b*K*q+a*w)^2+K^2+6=K*(a*q+b*w)^2+6*K
      have h₁ := congrArg (fun e => e*w^2) hu
      have h₂ := congrArg (fun e => K*q^2*e) hu
      grind

private theorem not_three (h : Nat) : (h^2+1)%3 ≠ 0 := by
  rw [Nat.add_mod, Nat.pow_two, Nat.mul_mod]
  have hm := Nat.mod_lt h (by decide : 0 < 3)
  rcases (show h%3=0 ∨ h%3=1 ∨ h%3=2 by omega) with h | h | h <;> rw [h] <;> decide

private theorem small_divisor (g : Nat) (hg : g ∣ 108) (h₃ : ¬ 3 ∣ g) (h₄ : ¬ 4 ∣ g) :
    g ≤ 2 := by
  have hb := Nat.le_of_dvd (by decide : 0 < 108) hg
  have checked : ∀ i : Fin 109, i.val ∣ 108 → ¬ 3 ∣ i.val → ¬ 4 ∣ i.val → i.val ≤ 2 := by
    decide +kernel
  exact checked ⟨g,by omega⟩ hg h₃ h₄

private theorem dvd_succ {g n : Nat} (h : g ∣ n) (e : Nat) : g ∣ n^(e+1) := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.dvd_mul_right_of_dvd h _

private theorem poly (m w : Nat) :
    (w^2+(m+6)*(m+2))^3 =
      ((m+6)*(w^2+m^2+6*m+6))^2+(w*(w^2+(m+6)*m))^2+
        4*(m+6)^2*(2*m+3) := by grind only

private theorem identity_of_seed (K q w : Nat) (hk : 10 ≤ K)
    (hn : w^2+K^2+6=K*q^2+6*K) :
    (w^2+K*(K-4))^3 = (K*q)^4 + (w*(w^2+K*(K-6)))^2+4*K^2*(2*K-9) := by
  obtain ⟨m,hm⟩ : ∃ m, K = m+6 := ⟨K-6,by omega⟩
  subst K
  have he : w^2+m^2+6*m+6=(m+6)*q^2 := by grind only
  have hp := poly m w
  rw [he] at hp
  rw [show m+6-4=m+2 by omega, show m+6-6=m by omega, show 2*(m+6)-9=2*m+3 by omega]
  rw [hp]
  grind only

private theorem poly108 (m : Nat) :
    4*(m+6)^2*(2*m+3) + 108 = (2*m+6)^2*(2*(m+6)+3) := by grind only

private theorem primitive (K q x y z n : Nat) (hk : K%3 ≠ 0) (hkmin : 10 ≤ K)
    (hx4 : x%4=2) (hx : x=K*q) (hy : y+6=K*q^2+2*K)
    (he : y^3=x^4+z^2+n) (hn : n=4*K^2*(2*K-9))
    (g : Nat) (gx : g ∣ x) (gy : g ∣ y) (gz : g ∣ z) : g ≤ 2 := by
  have gn : g ∣ n := by
    have h := dvd_succ gy 2
    rw [he] at h
    exact (Nat.dvd_add_right (Nat.dvd_add (dvd_succ gx 3)
      (dvd_succ gz 1))).mp h
  obtain ⟨a,ha⟩ := gx
  obtain ⟨c,hc⟩ := gy
  have congr : 2*K+g*(a*q)=6+g*c := by
    rw [← Nat.mul_assoc, ← ha, hx, ← hc, Nat.mul_assoc, ← Nat.pow_two]
    omega
  have ng3 : ¬ 3 ∣ g := by
    intro hg
    have h1 := Nat.dvd_mul_right_of_dvd hg (a*q)
    have h2 := Nat.dvd_mul_right_of_dvd hg c
    omega
  have ng4 : ¬ 4 ∣ g := by
    intro hg
    have := Nat.dvd_mul_right_of_dvd hg a
    omega
  have ident : n + 108 = (2*K-6)^2*(2*K+3) := by
    obtain ⟨m,hm⟩ : ∃ m, K = m+6 := ⟨K-6,by omega⟩
    rw [hn, hm, show 2*(m+6)-9=2*m+3 by omega, show 2*(m+6)-6=2*m+6 by omega]
    exact poly108 _
  have gd : g ∣ 2*K-6 := by
    rw [show 2*K-6 = g*c-g*(a*q) by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  apply small_divisor _ _ ng3 ng4
  apply (Nat.dvd_add_right gn).mp
  rw [ident]
  exact Nat.dvd_mul_right_of_dvd (dvd_succ gd 1) _

/-- Every admissible h gives a fixed target with infinitely many positive
representations. Common factors of the three coordinates are at most 2. -/
theorem primitive_orbit (h t : Nat) (hh : 3 ≤ h) (ho : h%2=1) (ht : 0<t)
    (he : t^2+1=5*h^2) (bound : Nat) :
    ∃ x y z : Nat, bound < x ∧ 0 < y ∧ 0 < z ∧ x%4=2 ∧
      y^3=x^4+z^2+4*(h^2+1)^2*(2*h^2-7) ∧
      ∀ g : Nat, g ∣ x → g ∣ y → g ∣ z → g ≤ 2 := by
  let K := h^2+1
  have hk : 10 ≤ K := Nat.succ_le_succ (Nat.pow_le_pow_left hh 2)
  obtain ⟨q,w,hq,hqo,hw,hn⟩ := large_seed h t ho ht he bound
  change w^2+K^2+6=K*q^2+6*K at hn
  let x := K*q
  let y := w^2+K*(K-4)
  let z := w*(w^2+K*(K-6))
  let n := 4*K^2*(2*h^2-7)
  have hx : bound < x := by
    have hmul := Nat.mul_le_mul_right q (show 1 ≤ K by omega)
    dsimp [x]; omega
  have hx4 : x%4=2 := by
    have eh : h = 2*(h/2)+1 := by omega
    have eq : q = 2*(q/2)+1 := by omega
    have hp : x = 4*((h/2)*(h/2)*q+(h/2)*q+q/2)+2 := by
      dsimp [x,K]
      grind
    omega
  have hy : y+6=K*q^2+2*K := by
    have hd : K-4+4=K := by omega
    dsimp [y]; grind
  have hN : n=4*K^2*(2*K-9) := by
    dsimp [n]
    rw [show 2*K-9=2*h^2-7 by dsimp [K]; omega]
  have result : y^3=x^4+z^2+n := by
    rw [hN]
    exact identity_of_seed K q w hk hn
  refine ⟨x,y,z,hx,Nat.add_pos_left (Nat.pow_pos hw) _,
    Nat.mul_pos hw (Nat.add_pos_left (Nat.pow_pos hw) _),hx4,result,?_⟩
  exact primitive K q x y z n (not_three h) hk hx4 rfl hy result hN

end A266004DoublePell
#print axioms A266004DoublePell.large_parameters
#print axioms A266004DoublePell.primitive_orbit

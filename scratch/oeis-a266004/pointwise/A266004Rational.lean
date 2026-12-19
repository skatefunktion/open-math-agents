import A266004Universal

/-!
# A fixed set of denominators for every positive target of A266004

For each n and each d > 0, the target n (16791852 d)^12 has a
positive integral solution. Dividing the three coordinates by the
third, fourth and sixth powers of 16791852 d gives rational solutions
at n. For d = 2^k the numerator of the fourth-power base is 8 mod 16
and the rational bases grow without bound. All denominators have
prime factors among 2, 3, 7, 11, 17, 1069.

The statements use naturals and cleared denominators only. Dividing
produces rational points, with no assertion of integrality at n.
-/
namespace A266004Universal

def scale : Nat := 16791852

theorem scale_factorization : scale = 2^2*3*7*11*17*1069 := by decide

private def H : Nat := 2330972593661198592

private theorem constants : K*(H:Int) = (scale:Int)^12 := by decide +kernel

private def Xpos (u : Nat) : Nat :=
  18355883910936471768 +
  111327293913182556*u +
  230176566195840*u^2 +
  159844837636*u^3

private theorem Xexpand (u : Nat) :
    X ((u:Int)+512) 1 = (Xpos u : Int) := by
  simp only [X, Xpos, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  grind only

private def Ypos (u : Nat) : Nat :=
  144724895492893711842231396 +
  1240656510541990909910400*u +
  3965779098872100924216*u^2 +
  5577331649969333760*u^3 +
  2904860234359028*u^4

private theorem Yexpand (u : Nat) :
    Y ((u:Int)+512) 1 = (Ypos u : Int) := by
  simp only [Y, Ypos, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  grind only

private def Zpos (u : Nat) : Nat :=
  1708150473034072213832469478078139542248 +
  22013166414285015934333951839539931264*u +
  117717329885498174823054352040267208*u^2 +
  333988283229130107810275959001856*u^3 +
  529692727982921972386017106776*u^4 +
  444855206200704070923486720*u^5 +
  154463613264133357959544*u^6

private theorem Zexpand (u : Nat) :
    Z ((u:Int)+512) 1 = (Zpos u : Int) := by
  simp only [Z, Zpos, Int.natCast_add, Int.natCast_mul, Int.natCast_pow]
  grind only

private theorem scaled_aux (n d : Nat) (hn : 0<n) (hd : 0<d) :
    ∃ x y z : Nat, d^12 ≤ x ∧ 0<y ∧ 0<z ∧ x%16=8 ∧
      y^3=x^4+z^2+n*(scale*d)^12 := by
  let a := n*d^12
  have h₁ : d^12 ≤ a := Nat.le_mul_of_pos_left _ hn
  have h₂ : 0 < a := Nat.lt_of_lt_of_le (Nat.pow_pos hd) h₁
  obtain ⟨u,hu⟩ : ∃ u : Nat, H*a=u+512 := by
    unfold H
    exact ⟨2330972593661198592*a-512,by omega⟩
  have hu' : (H:Int)*a=(u:Int)+512 := by
    have h := congrArg Int.ofNat hu
    simp only [Int.ofNat_eq_natCast, Int.natCast_mul, Int.natCast_add] at h
    exact h
  have he := identity ((u:Int)+512) 1
  rw [Xexpand,Yexpand,Zexpand] at he
  have target : K*((u:Int)+512)*(1:Int)^11=(n:Int)*((scale:Int)*d)^12 := by
    rw [← hu', ← Int.mul_assoc, constants]
    simp only [a, Int.natCast_mul, Int.natCast_pow, Int.mul_pow]
    grind only
  rw [target] at he
  refine ⟨Xpos u,Ypos u,Zpos u,?_,?_,?_,?_,?_⟩
  · unfold Xpos
    unfold H at hu
    omega
  · unfold Ypos
    omega
  · unfold Zpos
    omega
  · obtain ⟨j,hj⟩ : ∃ j : Nat, u=16*j := by
      unfold H at hu
      exact ⟨u/16,by omega⟩
    rw [hj]
    simp only [Xpos, Nat.mul_pow]
    omega
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_pow, Int.natCast_add, Int.natCast_mul]
    exact he

theorem all_twelfth_multiples (n d : Nat) (hn : 0<n) (hd : 0<d) :
    ∃ x y z : Nat, 0<x ∧ 0<y ∧ 0<z ∧ x%16=8 ∧
      y^3=x^4+z^2+n*(scale*d)^12 := by
  obtain ⟨x,y,z,hx,r⟩ := scaled_aux n d hn hd
  exact ⟨x,y,z,Nat.lt_of_lt_of_le (Nat.pow_pos hd) hx,r⟩

/-- The rational fourth-power base is larger than any given bound.
The numerator is exactly divisible by 8 before reduction. -/
theorem unbounded_rational (n bound : Nat) (hn : 0<n) :
    ∃ k x y z : Nat, bound*(scale*2^k)^3<x ∧ 0<y ∧ 0<z ∧ x%16=8 ∧
      y^3=x^4+z^2+n*(scale*2^k)^12 := by
  let k := bound*scale^3
  let d := 2^k
  have hd : 0 < d := Nat.pow_pos (by decide : 0<2)
  obtain ⟨x,y,z,hx,r⟩ := scaled_aux n d hn hd
  refine ⟨k,x,y,z,?_,r⟩
  calc
    bound*(scale*2^k)^3 = k*d^3 := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ < d*d^3 := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.pow_pos hd)
    _ = d^4 := by rw [Nat.mul_comm, Nat.pow_succ d 3]
    _ ≤ d^12 := Nat.pow_le_pow_right hd (by decide)
    _ ≤ x := hx

#print axioms all_twelfth_multiples
#print axioms unbounded_rational
end A266004Universal

import Std.Tactic

/-!
# A signed sum of unlike powers representing an arithmetic progression

The homogeneous polynomial identity has degrees 3, 4, 6 and a linear
factor of multiplicity eleven on the right-hand target. The reduced
version uses the substitution (t,v) ↦ ((23518*t+887*v)/23518,v/23518)
in the first identity. Every coefficient of all three reduced forms is
a positive integer. Both identities are checked directly.
-/

namespace A266004Universal

def K : Int := 215598634714577623921824207504968268782955710093181580871750204325888

def X (t v : Int) : Int :=
   159844837636*t^3
    - 15345104413056*t^2*v
    + 1333585480397148*t*v^2
    + 241704256196473048*v^3

def Y (t v : Int) : Int :=
   2904860234359028*t^4
    - 371822109997955584*t^3*v
    - 32052227825917514952*t^2*v^2
    + 6355834192777553264000*t*v^3
    + 157651125113876222461028*v^4

def Z (t v : Int) : Int :=
   154463613264133357959544*t^6
    - 29657013746713604728232448*t^5*v
    - 1760958358185824343908361384*t^4*v^2
    + 703703443226724158563719680768*t^3*v^3
    - 8720726668509863044939262652984*t^2*v^4
    - 4070276608558240730892370935117696*t*v^5
    - 22477424436997266122645473741886744*v^6

theorem identity (t v : Int) :
    (Y t v)^3 = (X t v)^4 + (Z t v)^2 + K*t*v^11 := by
  dsimp [X,Y,Z,K]
  grind only

theorem multiples (m : Int) (hm : 0 < m) :
    ∃ x y z : Int, 0 < y ∧ y^3=x^4+z^2+K*m := by
  have h : (Y m 1)^3 = (X m 1)^4 + (Z m 1)^2 + K*m := by
    simpa using identity m 1
  have hk : 0 < K := by decide
  have hp := Int.mul_pos hk hm
  have hx : 0 ≤ (X m 1)^4 := by
    have he : (X m 1)^4 = ((X m 1)^2)^2 := by grind only
    rw [he]
    exact Int.sq_nonneg _
  have hz : 0 ≤ (Z m 1)^2 := Int.sq_nonneg _
  refine ⟨X m 1,Y m 1,Z m 1,?_,h⟩
  apply Classical.byContradiction
  intro hn
  have hy : (Y m 1)^3 ≤ 0 := by
    rw [Int.pow_succ]
    exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.sq_nonneg _) (by omega)
  omega

def M : Int := 7530804509065488

def reducedX (t v : Int) : Int :=
   159844837636*t^3
    + 17433540630*t^2*v
    + 635321994*t*v^2
    + 7757049*v^3

def reducedY (t v : Int) : Int :=
   2904860234359028*t^4
    + 422426311825320*t^3*v
    + 22945827837084*t^2*v^2
    + 552031558200*t*v^3
    + 4966143921*v^4

def reducedZ (t v : Int) : Int :=
   154463613264133357959544*t^6
    + 33693270518113960640040*t^5*v
    + 3054834846160129980024*t^4*v^2
    + 147375246941907487608*t^3*v^3
    + 3990619960948030158*t^2*v^4
    + 57515047315667298*t*v^5
    + 344756873972952*v^6

theorem reduced_identity (t v : Int) :
    (reducedY t v)^3 = (reducedX t v)^4 + (reducedZ t v)^2 +
      M*(23518*t+887*v)*v^11 := by
  dsimp [reducedX,reducedY,reducedZ,M]
  grind only

theorem positive_forms (t v : Int) (ht : 0 ≤ t) (hv : 0 < v) :
    0 < reducedX t v ∧ 0 < reducedY t v ∧ 0 < reducedZ t v := by
  have ha (j : Nat) : 0 ≤ t^j := Int.pow_nonneg ht
  have hb (j : Nat) : 0 < v^j := Int.pow_pos hv
  have hc (i j : Nat) : 0 ≤ t^i*v^j :=
    Int.mul_nonneg (ha i) (Int.le_of_lt (hb j))
  dsimp [reducedX,reducedY,reducedZ]
  simp only [Int.mul_assoc]
  have h1 := ha 3
  have h2 := ha 4
  have h3 := ha 6
  have h4 := hb 3
  have h5 := hb 4
  have h6 := hb 6
  have h7 := hc 2 1
  have h8 := hc 1 2
  have h9 := hc 3 1
  have h10 := hc 2 2
  have h11 := hc 1 3
  have h12 := hc 5 1
  have h13 := hc 4 2
  have h14 := hc 3 3
  have h15 := hc 2 4
  have h16 := hc 1 5
  simp only [Int.pow_one] at h7 h8 h9 h11 h12 h16
  omega

theorem progression (m : Int) (hm : 0 ≤ m) :
    ∃ x y z : Int, 0 < x ∧ 0 < y ∧ 0 < z ∧
      y^3 = x^4 + z^2 + (177109460444202146784*m + 6679823599541087856) := by
  obtain ⟨hx,hy,hz⟩ := positive_forms m 1 hm (by decide)
  refine ⟨reducedX m 1,reducedY m 1,reducedZ m 1,hx,hy,hz,?_⟩
  rw [reduced_identity]
  dsimp [M]
  grind only

end A266004Universal

#print axioms A266004Universal.identity
#print axioms A266004Universal.multiples
#print axioms A266004Universal.reduced_identity
#print axioms A266004Universal.progression

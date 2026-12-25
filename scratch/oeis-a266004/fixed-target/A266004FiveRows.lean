import A266004CubicNorm

/-!
Five integral starting matrices for the Gaussian cubic norm.
Each row is (h,p,q,r,s,d), with determinant d = p*s - q*r.
The quotient polynomials below give all three divisibilities exactly.
-/

namespace A266004Fixed

def base (i : Nat) : Int × Int × Int × Int × Int × Int :=
  match i with
  | 0 => (1, -1, -1, 0, -1, 1)
  | 1 => (2, -2, 0, -1, -1, 2)
  | 2 => (2, -2, 0, 0, -1, 2)
  | 3 => (4, -2, -2, 0, -1, 2)
  | _ => (4, -4, 0, -1, -1, 4)

def Setup (n h d p q r s : Int) : Prop :=
  p*s-q*r=d ∧ 2*d*h≠0 ∧ (2*d*h)^3 ∣ (32768 : Int) ∧
  (2*d*h)^2 ∣ rawY n h d p q r s ∧
  (2*d*h)^3 ∣ rawF n h d p q r s ∧
  (2*d*h)^3 ∣ rawG n h d p q r s

private theorem row0 (t : Int) : Setup (2*t+1) 1 1 (-1) (-1) 0 (-1) := by
  refine ⟨by decide, by decide, by decide, ⟨t^2+4*t+3, ?_⟩,
    ⟨t^3+6*t^2+10*t+5, ?_⟩, ⟨t^2+3*t+1, ?_⟩⟩
  all_goals dsimp [rawY,rawF,rawG,U,V,Y,F,G] <;> grind only

private theorem row1 (t : Int) : Setup (4*t+2) 2 2 (-2) 0 (-1) (-1) := by
  refine ⟨by decide, by decide, by decide, ⟨2*t^2+6*t+3, ?_⟩,
    ⟨-2*t^3-8*t^2-9*t-3, ?_⟩, ⟨-2*t^3-10*t^2-13*t-4, ?_⟩⟩
  all_goals dsimp [rawY,rawF,rawG,U,V,Y,F,G] <;> grind only

private theorem row2 (t : Int) : Setup (8*t+4) 2 2 (-2) 0 0 (-1) := by
  refine ⟨by decide, by decide, by decide, ⟨t^2+2*t+2, ?_⟩,
    ⟨t^3+3*t^2+4*t, ?_⟩, ⟨-(t^2)-4*t-2, ?_⟩⟩
  all_goals dsimp [rawY,rawF,rawG,U,V,Y,F,G] <;> grind only

private theorem row3 (t : Int) : Setup (16*t) 4 2 (-2) (-2) 0 (-1) := by
  refine ⟨by decide, by decide, by decide, ⟨t^2+4*t+1, ?_⟩,
    ⟨t^3+6*t^2+7*t, ?_⟩, ⟨t^2+2*t-1, ?_⟩⟩
  all_goals dsimp [rawY,rawF,rawG,U,V,Y,F,G] <;> grind only

private theorem row4 (t : Int) : Setup (16*t+8) 4 4 (-4) 0 (-1) (-1) := by
  refine ⟨by decide, by decide, by decide, ⟨2*t^2+8*t+6, ?_⟩,
    ⟨-2*t^3-10*t^2-14*t-8, ?_⟩, ⟨-2*t^3-14*t^2-26*t-12, ?_⟩⟩
  all_goals dsimp [rawY,rawF,rawG,U,V,Y,F,G] <;> grind only

theorem base_ok (n : Nat) :
    ∃ i : Fin 5, let (h,p,q,r,s,d) := base i.val; Setup n h d p q r s := by
  have cases : (n : Int) = 2*(n/2 : Int)+1 ∨
      (n : Int) = 4*(n/4 : Int)+2 ∨ (n : Int) = 8*(n/8 : Int)+4 ∨
      (n : Int) = 16*(n/16 : Int) ∨ (n : Int) = 16*(n/16 : Int)+8 := by omega
  rcases cases with e | e | e | e | e
  · refine ⟨0, ?_⟩
    rw [e]
    exact row0 _
  · refine ⟨1, ?_⟩
    rw [e]
    exact row1 _
  · refine ⟨2, ?_⟩
    rw [e]
    exact row2 _
  · refine ⟨3, ?_⟩
    rw [e]
    exact row3 _
  · refine ⟨4, ?_⟩
    rw [e]
    exact row4 _

end A266004Fixed
#print axioms A266004Fixed.base_ok

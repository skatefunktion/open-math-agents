import A266004Rigidity
import A266004Residues
import A266004NoMordell

/-!
# A limitation of the centered quadratic Pell ansatz

`ViaPell N` is a construction hypothesis. It is stronger than the original
representation problem. Denominators and the signs of coefficients are
unrestricted. No restriction is put on general solutions of A266004.
-/
namespace A266004Rigidity

def ViaPell (N : Nat) : Prop :=
  ∃ (A B C D c e f w : Int) (d X Y : Nat), 0 < d ∧
    Identity A B C D c e f ((N:Int)*d^6) ∧
    c*w^2+e*w+f = (d:Int)^3*X^2 ∧ w^2+A = (d:Int)^2*Y

theorem only_if_cube_minus_square (N : Nat) (h : ViaPell N) :
    ∃ v s : Nat, v^3 = s^2+N := by
  obtain ⟨A,B,C,D,c,e,f,w,d,X,Y,hd,hh,hx,hy⟩ := h
  obtain ⟨v,s,_,hv,_⟩ := descent hd hh hx hy
  exact ⟨v,s,hv⟩

def passes (n : Nat) : Bool :=
  decide ((n%16=4 ∨ n%16=15 ∨ n%64=0 ∨ n%64=48) ∧ n%7≠1)

theorem residue_test (N : Nat) (h : ViaPell N) : passes N = true := by
  obtain ⟨A,B,C,D,c,e,f,w,d,X,Y,hd,hh,hx,hy⟩ := h
  obtain ⟨v,s,m,hv,hs,hm⟩ := descent hd hh hx hy
  simp only [passes,decide_eq_true_eq]
  exact A266004Descent.pell_residues v s Y N X m hv hs hm

theorem periodic (N : Nat) : passes (N%448) = passes N := by
  simp only [passes,decide_eq_decide]
  omega

theorem at_most_sixty :
    ∃ residues : List Nat, residues.Nodup ∧ residues.length = 60 ∧
      ∀ N, ViaPell N → N%448 ∈ residues := by
  refine ⟨(List.range 448).filter passes,List.filter_sublist.nodup List.nodup_range,
    by decide +kernel,?_⟩
  intro N hn
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
    (periodic N).trans (residue_test N hn)⟩

/-- For odd u an actual representation exists with least possible
fourth-power coordinate exactly 1. The ansatz misses the entire family. -/
theorem missed_family (u : Nat) (hu : u%2=1) :
    (∃ y z : Nat, y^3 = 1^4+z^2+3*u^6) ∧
    (∀ x y z : Nat, y^3 = x^4+z^2+3*u^6 → 0<x) ∧ ¬ ViaPell (3*u^6) := by
  have hn := A266004Descent.no_mordell_odd u
  refine ⟨⟨4*(u^3)^2+1,8*(u^3)^3+3*u^3,by grind only⟩,?_,?_⟩
  · intro x y z h
    by_cases hx : x=0
    · exact False.elim (hn y z hu (by simpa [hx] using h))
    · omega
  · intro h
    obtain ⟨y,z,he⟩ := only_if_cube_minus_square _ h
    exact hn y z hu he

end A266004Rigidity
#print axioms A266004Rigidity.at_most_sixty
#print axioms A266004Rigidity.missed_family

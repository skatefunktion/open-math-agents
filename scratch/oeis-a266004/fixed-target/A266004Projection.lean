import A266004Lift
import A266004ResidueData

namespace A266004Fixed
variable {p q r s : Map4}
theorem regular_components (h d : ℤ)
    (hp : Regular p) (hq : Regular q) (hr : Regular r) (hs : Regular s) :
    Regular (fun n a b t => rawF n h d (p n a b t) (q n a b t) (r n a b t) (s n a b t)) ∧
    Regular (fun n a b t => rawG n h d (p n a b t) (q n a b t) (r n a b t) (s n a b t)) ∧
    Regular (fun n a b t => rawY n h d (p n a b t) (q n a b t) (r n a b t) (s n a b t)) := by
  have N := Regular.n
  have A := (hp.pow 2).add (hq.pow 2)
  have B := (Regular.const (h^2)).add (N.mul ((hr.pow 2).add (hs.pow 2)))
  have u := (hq.mul A).sub (hs.mul B)
  have v := (hr.mul B).sub (hp.mul A)
  have J := Regular.const (2*d)
  have P := J.mul hp
  have Q := J.mul hq
  have R := J.mul hr
  have S := J.mul hs
  have c := Regular.const 3
  have L := (P.mul R).sub (Q.mul S)
  have M := (P.mul S).add (Q.mul R)
  have re {x y : Map4} (X : Regular x) (Y : Regular y) :=
    (X.pow 3).sub ((c.mul X).mul (Y.pow 2))
  have im {x y : Map4} (X : Regular x) (Y : Regular y) :=
    ((c.mul (X.pow 2)).mul Y).sub (Y.pow 3)
  exact ⟨(((re u v).add (N.mul (re P Q))).add ((N.pow 2).mul (re R S))).sub
      ((c.mul N).mul ((u.mul L).sub (v.mul M))),
    (((im u v).add (N.mul (im P Q))).add ((N.pow 2).mul (im R S))).sub
      ((c.mul N).mul ((v.mul L).add (u.mul M))),
    ((u.pow 2).add (v.pow 2)).add
      (((Regular.const 2).mul N).mul ((P.mul R).add (Q.mul S)))⟩

def second (h d p q r s n a b t : ℤ) : ℤ :=
  let (P,Q,R,S) := moved p q r s a b t
  rawG n h d P Q R S

def cube (h d p q r s n a b t : ℤ) : ℤ :=
  let (P,Q,R,S) := moved p q r s a b t
  rawY n h d P Q R S

theorem regular (h d p q r s : ℤ) :
    Regular (projection h d p q r s) ∧ Regular (second h d p q r s) ∧
    Regular (cube h d p q r s) := by
  have P := (Regular.const p).add (Regular.a.mul (Regular.const r))
  have Q := (Regular.const q).add (Regular.a.mul (Regular.const s))
  have R := (Regular.const r).add (Regular.b.mul P)
  have S := (Regular.const s).add (Regular.b.mul Q)
  exact regular_components h d (P.add (Regular.t.mul R)) (Q.add (Regular.t.mul S)) R S

theorem regular_coord (j : ℕ) : Regular (coord j) := by
  unfold coord
  generalize base j = row
  obtain ⟨h,p,q,r,s,d⟩ := row
  exact (regular h d p q r s).1

abbrev Certificate (m : ℕ) (data : List ℕ) : Prop :=
  ∀ j : Fin 5, ∀ i v : Fin m,
    test m j.val i.val v.val (code m j.val i.val v.val data) = true

def Hits (j : ℕ) (n R : ℤ) (m : ℕ) : Prop :=
  ∃ a b t : ℤ, coord j n a b t ≡ R [ZMOD m]

theorem hit_power {m : ℕ} {data : List ℕ} (hm : m.Prime)
    (ok : Certificate m data) (j : Fin 5) (n R : ℤ) (k : ℕ) :
    Hits j.val n R (m^(k+1)) := by
  let : NeZero m := ⟨hm.ne_zero⟩
  let i : Fin m := ⟨(n : ZMod m).val,ZMod.val_lt _⟩
  let v : Fin m := ⟨(R : ZMod m).val,ZMod.val_lt _⟩
  let z := code m j.val i.val v.val data
  let a : ℤ := z / 10000
  let b : ℤ := (z / 100) % 100
  let t : ℤ := z % 100
  have hi : (i.val : ℤ) ≡ n [ZMOD m] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    simp [i]
  have hv : (v.val : ℤ) ≡ R [ZMOD m] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ m).mp
    simp [v]
  have e := ok j i v
  unfold test at e
  simp only [decide_eq_true_eq] at e
  have ha : coord j.val i.val a b t % m = (v.val:ℤ) ∧
      coord j.val i.val a b (t+m) % (m:ℤ)^2 ≠ coord j.val i.val a b t % (m:ℤ)^2 := e
  have hv' : (v.val:ℤ) % m = v.val :=
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast v.isLt)
  have hc : coord j.val i.val a b t ≡ R [ZMOD m] := ha.1.trans (hv'.symm.trans hv)
  obtain ⟨T,hT⟩ := lift (regular_coord j.val) hm hi hc ha.2 k
  exact ⟨a,b,T,by simpa only [Nat.cast_pow] using hT⟩

end A266004Fixed

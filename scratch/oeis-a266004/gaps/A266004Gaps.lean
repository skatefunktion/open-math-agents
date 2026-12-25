import A266004GapCore
import A266004Obstruction

/-! # Arbitrary prescribed gaps and multiplicities in all progressions -/
namespace A266004Gaps

/-- For any positive modulus, residue, gap, multiplicity minus one
and lower bound there is a larger target in that residue class for
which the least cube base has precisely the prescribed gap above
the ceiling cube root. At least k+1 distinct positive witnesses occur
at this least cube base. -/
theorem prescribed (m a H k bound : ℕ) (hm : 0 < m) :
    ExactGap m a H k bound :=
  via_obstacles A266004Obstruction.obstacle m a H k bound hm

end A266004Gaps
#print A266004Gaps.ExactGap
#print axioms A266004Gaps.prescribed

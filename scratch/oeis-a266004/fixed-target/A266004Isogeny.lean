import Std.Tactic

/-!
# The two maps and the single quadratic contact in A266004Isogeny.tex

Only polynomial identities are proved below. The local choices,
valuation arguments and approximation are separate paper arguments.
-/

namespace A266004Isogeny

/-- Send z^2 = y^3 - B to u^3 + 3v^2 = B,
with common weighted denominator 3y^2 for u and 9y^3 for v. -/
theorem toTwist (y z B : Int) (h : y^3 = B + z^2) :
    (4*B - y^3)^3 + (z*(y^3 + 8*B))^2 = 27*y^6*B := by
  have hh := congrArg (fun t => t*(y^3+8*B)^2) h
  grind only

/-- Return to the original curve, with respective denominators u^2 and u^3. -/
theorem fromTwist (u v B : Int) (h : u^3 + 3*v^2 = B) :
    (u^3+4*v^2)^3 = (3*v*u^3+8*v^3)^2 + B*u^6 := by
  rw [← h]
  grind only

/-- The first contact with F(s) = z^2 + a*s + g*s^2 + h*s^3 + k*s^4. -/
theorem first (z a g h k : Int) :
    let b := 4*z^2*g-a^2
    let d := b^2-64*z^6*k
    let r := 8*z^4*h-a*b
    let s := 8*z^2*r
    let w := z*(d^2+4*a*r*d+8*b*r^2)
    w^2 = z^2*d^4+a*s*d^3+g*s^2*d^2+h*s^3*d+k*s^4 := by
  dsimp
  grind only

end A266004Isogeny

#print axioms A266004Isogeny.toTwist
#print axioms A266004Isogeny.fromTwist
#print axioms A266004Isogeny.first

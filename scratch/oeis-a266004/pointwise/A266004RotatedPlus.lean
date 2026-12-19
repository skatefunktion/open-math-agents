import A266004Rigidity

/-!
# A mod 32 obstruction allowing two cubic coordinates

When the leading coefficients of the two cubics are L,M with L²+M²=a³,
dot product and determinant against (L,M) reduce the degree of one of
the coordinates. Scaling the parameter by a³ and the quadratic by a⁵
keeps the coefficients integral. Only integrality of the sampled Y is
needed. All nineteen remaining residues have examples with positive
integer original witnesses and both cubic coordinates of degree three.
-/
namespace A266004Descent

private theorem square_four (z : Nat) : z^2%4=0 ∧ z%2=0 ∨ z^2%4=1 ∧ z%2=1 := by
  rw [Nat.pow_mod z]
  rcases (show z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 by omega) with h|h|h|h <;>
    rw [h] <;> omega

private theorem square_eight (z : Nat) :
    z^2%8=0 ∨ z^2%8=1 ∨ z^2%8=4 := by
  rw [Nat.pow_mod z]
  have ht : ∀ i : Fin 8, i.val^2%8=0 ∨ i.val^2%8=1 ∨ i.val^2%8=4 := by decide
  exact ht ⟨z%8,by omega⟩

private theorem odd_eight (z : Nat) (ho : z%2=1) : z^2%8=1 := by
  have := square_eight z
  have := square_four z
  omega

/-- A rational representation by two squares of an integer also has
a representation with an odd denominator, by repeatedly removing 2. -/
private theorem norm_eight (d x y r n : Nat) (hd : 0 < d) (hr : r%8=0)
    (he : d^2*r=x^2+y^2+d^2*n) :
    n%8=0 ∨ n%8=3 ∨ n%8=4 ∨ n%8=6 ∨ n%8=7 := by
  induction d using Nat.strongRecOn generalizing x y with
  | ind d ih =>
    by_cases ho : d%2=1
    · have hm := congrArg (fun t => t%8) he
      change (d^2*r)%8=(x^2+y^2+d^2*n)%8 at hm
      rw [Nat.mul_mod,Nat.add_mod,Nat.mul_mod (d^2) n,odd_eight d ho,hr,
        Nat.mul_zero,Nat.one_mul,Nat.mod_mod] at hm
      have hx := square_eight x
      have hy := square_eight y
      omega
    obtain ⟨k,hk⟩ : ∃ k, d=2*k := ⟨d/2,by omega⟩
    rw [hk, Nat.mul_pow, Nat.mul_assoc, Nat.mul_assoc 4] at he
    have hx := square_four x
    have hy := square_four y
    obtain ⟨a,ha⟩ : ∃ a, x=2*a := ⟨x/2,by omega⟩
    obtain ⟨b,hb⟩ : ∃ b, y=2*b := ⟨y/2,by omega⟩
    rw [ha,hb] at he
    exact ih k (by omega) a b (by omega) (by grind only)

private theorem even_num (V S C Y K g a b : Nat) (hg : 0<g)
    (ha : V=g*a) (hb : C=g*b) (hv : V^3=S^2+C^3*Y)
    (W : Nat) (hm : K^2+9*V^4=4*S^2*(C*W+2*V)) : a%2=0 ∧ ∃ k, k^2+9*a^4+4*(b^3*Y*(b*W+2*a))=4*(a^3*(b*W+2*a)) := by
  have e : K^2+g^4*(9*a^4+4*b^3*Y*(b*W+2*a))=g^4*(4*a^3*(b*W+2*a)) := by
    rw [ha,hb] at hv hm
    have h := congrArg (fun t => 4*t*(g*b*W+2*(g*a))) hv
    grind only
  have hd : g^2 ∣ K := by
    apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [← Nat.pow_mul,show 2*2=4 by decide]
    apply (Nat.dvd_add_left (Nat.dvd_mul_right (g^4)
      (9*a^4+4*b^3*Y*(b*W+2*a)))).mp
    rw [e]
    exact Nat.dvd_mul_right _ _
  obtain ⟨k,hk⟩ := hd
  have h : k^2+9*a^4+4*(b^3*Y*(b*W+2*a))=4*(a^3*(b*W+2*a)) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=4) hg)
    rw [hk] at e
    grind only
  refine ⟨?_,k,h⟩
  have h₁ := square_four k
  have h₂ := square_four (a^2)
  have h₃ := square_four a
  rw [← Nat.pow_mul, show 2*2=4 by decide] at h₂
  omega

private theorem multiple_four (a b N k W : Nat) (he : a%2=0) (ho : b%2=1)
    (hm : k^2+9*a^4+4*(b^3*N*W)=4*(a^3*W)) (hn : N%32=8) : 4 ∣ a := by
  obtain ⟨r,hr⟩ : ∃ r, a=2*r := ⟨a/2,by omega⟩
  obtain ⟨n,hn'⟩ : ∃ n, N=8*n := ⟨N/8,by omega⟩
  have hno : n%2=1 := by omega
  rw [hr,hn'] at hm
  have e : k^2+16*(9*r^4)+32*(b^3*n*W)=32*(r^3*W) := by grind only
  have hk : 4 ∣ k := by
    apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    change 16 ∣ k^2
    omega
  obtain ⟨t,ht⟩ := hk
  rw [ht] at e
  have e' : t^2+9*r^4+2*(b^3*n*W)=2*(r^3*W) := by grind only
  by_cases hh : r%2=0
  · omega
  have hr' : r%2=1 := by omega
  have hp : (b^3*n*W)%2=(r^3*W)%2 := by
    rw [Nat.mul_mod, Nat.mul_mod (b^3) n, Nat.pow_mod, ho, hno,
      Nat.mul_mod (r^3), Nat.pow_mod r, hr']
  have ht' := square_four t
  have hr₄ := square_four (r^2)
  have hr₂ := square_four r
  rw [← Nat.pow_mul, show 2*2=4 by decide] at hr₄
  omega

private theorem reject_eight (a b N d x y : Nat) (hd : 0<d) (ha : 4 ∣ a) (ho : b%2=1)
    (e : d^2*(a*b)^3=x^2+y^2+d^2*(b^6*N)) (hn : N%32=8) : False := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨n,hn'⟩ : ∃ n, N=8*n := ⟨N/8,by omega⟩
  have hno : n%4=1 := by omega
  rw [hr,hn'] at e
  have e' : (4*d)^2*(8*(r*b)^3)=(x+y)^2+((x-y)+(y-x))^2+(4*d)^2*(b^6*n) := by
    rcases Nat.le_total x y with h|h
    · rw [Nat.sub_eq_zero_of_le h, Nat.zero_add]
      have h' := Nat.sub_add_cancel h
      have he := congrArg (fun z => z^2) h'
      have hx := congrArg (fun z => x*z) h'
      grind only
    · rw [Nat.sub_eq_zero_of_le h, Nat.add_zero]
      have h' := Nat.sub_add_cancel h
      have he := congrArg (fun z => z^2) h'
      have hy := congrArg (fun z => y*z) h'
      grind only
  have h := norm_eight _ _ _ _ _ (by omega) (by omega) e'
  have h₆ : (b^6*n)%8=n%8 := by
    rw [show b^6=(b^2)^3 by rw [← Nat.pow_mul], Nat.mul_mod,Nat.pow_mod,odd_eight b ho]
    simp
  rw [h₆] at h
  omega

theorem rotated_residues_32 (V S C N Y K L M : Nat) (hc : 0<C) (hv : V^3=S^2+C^3*N)
    (hm : K^2+9*V^4=4*S^2*(C*Y+2*V)) (hl : L^2+M^2=C^3) :
    (N%8=0 ∨ N%8=3 ∨ N%8=4 ∨ N%8=6 ∨ N%8=7) ∧ N%32≠8 := by
  let g := Nat.gcd V C
  let a := V/g
  let b := C/g
  have hg := Nat.gcd_pos_of_pos_right V hc
  have hab : Nat.gcd a b = 1 := Nat.gcd_div_gcd_div_gcd_of_pos_right hc
  have ha : V=g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left V C)).symm
  have hb : C=g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right V C)).symm
  obtain ⟨he,k,hk⟩ := even_num V S C N K g a b hg ha hb hv Y hm
  have ho : b%2=1 := by
    by_cases h : b%2=0
    · have h₂ : 2 ∣ Nat.gcd a b :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero h)
      rw [hab] at h₂
      contradiction
    · omega
  have hd : 0 < g^3 := Nat.pow_pos hg
  have hr : (a*b)^3%8=0 := by
    obtain ⟨u,hu⟩ : ∃ u, a=2*u := ⟨a/2,by omega⟩
    rw [hu,Nat.mul_assoc,Nat.mul_pow]
    omega
  have e : (g^3)^2*(a*b)^3=(S*L)^2+(S*M)^2+(g^3)^2*(b^6*N) := by
    have h₁ := congrArg (fun t => t*C^3) hv
    have h₂ := congrArg (fun t => S^2*t) hl
    rw [ha,hb] at h₁
    rw [hb] at h₂
    grind only
  have h := norm_eight _ _ _ _ _ hd hr e
  have h₆ : (b^6*N)%8=N%8 := by
    rw [show b^6=(b^2)^3 by rw [← Nat.pow_mul], Nat.mul_mod,Nat.pow_mod,odd_eight b ho]
    simp
  rw [h₆] at h
  refine ⟨h,?_⟩
  intro hn
  exact reject_eight _ _ _ _ _ _ hd (multiple_four a b N k _ he ho hk hn) ho e hn

open A266004Rigidity

/-- General centered quadratic and two cubic coordinates. -/
def TwoCubics (a b l r s t m u v w T : Int) : Prop :=
  ∀ k : Int, (a*k^2+b)^3=(l*k^3+r*k^2+s*k+t)^2+(m*k^3+u*k^2+v*k+w)^2+T

set_option maxHeartbeats 1200000 in
private theorem leading {a b l r s t m u v w T : Int} (h : TwoCubics a b l r s t m u v w T) :
    l^2+m^2=a^3 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h (-1)
  have h₅ := h (-2)
  have h₆ := h (-3)
  grind only

private theorem remove_power (k h : Int) (n : Nat) (hk : 0 < k) (he : k^n*h=0) :
    h=0 := (Int.mul_eq_zero.mp he).resolve_left (Int.ne_of_gt (Int.pow_pos hk))

private theorem vanish (a b c d e f : Int)
    (h : ∀ w : Int, a*w^5+b*w^4+c*w^3+d*w^2+e*w+f=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  have h₄ := h (-1)
  have h₅ := h (-2)
  grind only

set_option maxHeartbeats 1200000 in
private theorem multiples (A B C D c e f T k : Int) (hk : 0 < k)
    (h : ∀ w : Int, ((k*w)^2+A)^3=((k*w)^3+B*(k*w)^2+C*(k*w)+D)^2+
      (c*(k*w)^2+e*(k*w)+f)^2+T) :
    Identity A B C D c e f T := by
  have hc := vanish (k^5*(2*B)) (k^4*(2*C+B^2+c^2-3*A))
    (k^3*(2*D+2*B*C+2*c*e)) (k^2*(2*B*D+C^2+e^2+2*c*f-3*A^2))
    (k^1*(2*C*D+2*e*f)) (D^2+f^2+T-A^3) (by
      intro w
      have hh := h w
      grind only)
  obtain ⟨h₅,h₄,h₃,h₂,h₁,h₀⟩ := hc
  intro x
  have e₅ := congrArg (fun v => v*x^5) (remove_power _ _ _ hk h₅)
  have e₄ := congrArg (fun v => v*x^4) (remove_power _ _ _ hk h₄)
  have e₃ := congrArg (fun v => v*x^3) (remove_power _ _ _ hk h₃)
  have e₂ := congrArg (fun v => v*x^2) (remove_power _ _ _ hk h₂)
  have e₁ := congrArg (fun v => v*x) (remove_power _ _ _ hk h₁)
  grind only

private theorem dot_det (l m P Z a y T : Int) (hl : l^2+m^2=a^3) (he : y^3=P^2+Z^2+T) :
    (a^5*y)^3=(a^6*(l*P+m*Z))^2+(a^6*(m*P-l*Z))^2+a^15*T := by
  have h₁ := congrArg (fun e => a^12*e*(P^2+Z^2)) hl
  have h₂ := congrArg (fun e => a^15*e) he
  grind only

private theorem rotate {a b l r s t m u v w T : Int} (ha : 0 < a)
    (h : TwoCubics a b l r s t m u v w T) :
    Identity (a^5*b) (l*r+m*u) (a^3*(l*s+m*v)) (a^6*(l*t+m*w))
      (m*r-l*u) (a^3*(m*s-l*v)) (a^6*(m*t-l*w)) (a^15*T) := by
  apply multiples _ _ _ _ _ _ _ _ (a^3) (Int.pow_pos ha)
  intro k
  have hl := leading h
  have h₁ : (a^3*k)^2+a^5*b=a^5*(a*k^2+b) := by grind only
  have h₂ : (a^3*k)^3+(l*r+m*u)*(a^3*k)^2+a^3*(l*s+m*v)*(a^3*k)+a^6*(l*t+m*w)=
      a^6*(l*(l*k^3+r*k^2+s*k+t)+m*(m*k^3+u*k^2+v*k+w)) := by
    have e := congrArg (fun y => a^6*k^3*y) hl
    grind only
  have h₃ : (m*r-l*u)*(a^3*k)^2+a^3*(m*s-l*v)*(a^3*k)+a^6*(m*t-l*w)=
      a^6*(m*(l*k^3+r*k^2+s*k+t)-l*(m*k^3+u*k^2+v*k+w)) := by grind only
  rw [h₁,h₂,h₃]
  exact dot_det _ _ _ _ _ _ _ hl (h k)

private theorem abs_sq (z : Int) : (z.natAbs:Int)^2=z^2 := by
  rw [show (z.natAbs:Int)^2=(z.natAbs:Int)*z.natAbs by grind only,
    ← Int.natCast_mul, Int.natAbs_mul_self]
  grind only

private theorem normalized {A B D E c e f t : Int} {C N Y : Nat} {L M : Int}
    (hc : 0<C) (hl : L^2+M^2=(C:Int)^3)
    (h : Identity A B D E c e f ((C:Int)^3*N))
    (hy : t^2+A=(C:Int)*Y) :
    (N%8=0 ∨ N%8=3 ∨ N%8=4 ∨ N%8=6 ∨ N%8=7) ∧ N%32≠8 := by
  obtain ⟨_,_,_,hy',he,hv⟩ := normal_form h
  let V := A-D
  let S := f-c*D
  change V^3=S^2+(C:Int)^3*N at hv
  change 2*c*S=3*V^2 at he
  change A+2*V=c^2 at hy'
  have hp : 0≤V := by
    by_cases hV : V<0
    · have h₁ := Int.sq_nonneg S
      have h₂ := Int.mul_nonneg (Int.pow_nonneg (m:=3) (show 0≤(C:Int) by omega))
        (show 0≤(N:Int) by omega)
      have h₃ := Int.mul_neg_of_pos_of_neg (Int.mul_pos_of_neg_of_neg hV hV) hV
      rw [← show V^2=V*V by grind only, ← Int.pow_succ] at h₃
      change V^3<0 at h₃
      omega
    · omega
  apply rotated_residues_32 V.natAbs S.natAbs C N Y (2*S*t).natAbs L.natAbs M.natAbs hc
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.natAbs_of_nonneg hp,abs_sq]
    exact hv
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,abs_sq,
      Int.natAbs_of_nonneg hp]
    have h₁ := congrArg (fun z => z^2) he
    have h₂ : t^2+c^2=(C:Int)*Y+2*V := by grind only
    have h₃ := congrArg (fun z => 4*S^2*z) h₂
    grind only
  · apply Int.ofNat_inj.mp
    simp only [Int.natCast_add,Int.natCast_pow,abs_sq]
    exact hl

/-- Both coordinates may be cubic. The quadratic is centered and the
common denominators of the coefficients are absorbed by d. The sampled
integer Y is the only coordinate whose integrality is used. -/
theorem two_cubic_residues_32 {a d Y N : Nat} {b l r s t m u v w k : Int}
    (ha : 0<a) (hd : 0<d)
    (h : TwoCubics a b l r s t m u v w ((d:Int)^6*N))
    (hy : (a:Int)*k^2+b=(d:Int)^2*Y) :
    (N%8=0 ∨ N%8=3 ∨ N%8=4 ∨ N%8=6 ∨ N%8=7) ∧ N%32≠8 := by
  let C := a^5*d^2
  have hc : 0<C := Nat.mul_pos (Nat.pow_pos ha) (Nat.pow_pos hd)
  have hL := leading h
  have hrot := rotate (by omega) h
  have e : (a:Int)^15*((d:Int)^6*N)=(C:Int)^3*N := by
    simp only [C,Int.natCast_mul,Int.natCast_pow]
    grind only
  rw [e] at hrot
  apply normalized (Y:=Y) (L:=(a:Int)^6*d^3*l) (M:=(a:Int)^6*d^3*m) (t:=(a:Int)^3*k) hc _ hrot
  · have h₁ := congrArg (fun z => (a:Int)^5*z) hy
    simp only [C,Int.natCast_mul,Int.natCast_pow]
    grind only
  · have h₂ := congrArg (fun z => (a:Int)^12*d^6*z) hL
    simp only [C,Int.natCast_mul,Int.natCast_pow]
    grind only

theorem two_cubic_residues {a d Y N : Nat} {b l r s t m u v w k : Int}
    (ha : 0<a) (hd : 0<d)
    (h : TwoCubics a b l r s t m u v w ((d:Int)^6*N))
    (hy : (a:Int)*k^2+b=(d:Int)^2*Y) :
    N%8=0 ∨ N%8=3 ∨ N%8=4 ∨ N%8=6 ∨ N%8=7 := by
  exact (two_cubic_residues_32 ha hd h hy).1

/-- The two cubic coordinates both have degree three. The sampled
positive integral coordinates solve the original equation as well. -/
def Achieved (N : Nat) : Prop :=
  ∃ a d : Nat, ∃ b l r s t m u v w k : Int, ∃ X Y Z : Nat,
    TwoCubics a b l r s t m u v w ((d:Int)^6*N) ∧
    (0<a ∧ 0<d ∧ l≠0 ∧ m≠0 ∧ 0<X ∧ 0<Y ∧ 0<Z ∧
     (a:Int)*k^2+b=(d:Int)^2*Y ∧
     l*k^3+r*k^2+s*k+t=(d:Int)^3*X^2 ∧
     m*k^3+u*k^2+v*k+w=(d:Int)^3*Z ∧
     Y^3=X^4+Z^2+N)

private theorem example0 : Achieved 32 := by
  refine ⟨32,32,10240,-128,3072,-24576,720896,128,3072,24576,720896,24,2,28,148,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example3 : Achieved 3 := by
  refine ⟨5,5,80,-10,30,-60,305,5,60,30,610,3,1,5,11,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example4 : Achieved 164 := by
  refine ⟨52,52,119184,-312,11232,-617760,22801792,208,16848,411840,34202688,36,2,69,573,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example6 : Achieved 6 := by
  refine ⟨2,2,56,-2,12,-48,296,2,12,48,296,6,1,32,181,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example7 : Achieved 39 := by
  refine ⟨25,25,9400,-75,2400,-20700,724900,100,1800,27600,543675,32,2,56,419,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example11 : Achieved 395 := by
  refine ⟨117,117,859248,-702,101088,-4498416,662186421,1053,67392,6747624,441457614,144,3,240,3718,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example12 : Achieved 12 := by
  refine ⟨52,52,8320,-312,4992,14976,322816,208,7488,-9984,484224,16,2,8,22,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example14 : Achieved 206 := by
  refine ⟨10,10,27960,-30,540,-82080,1478440,10,1620,27360,4435320,18,1,312,5511,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example15 : Achieved 47 := by
  refine ⟨17,17,7480,-68,408,-25296,156689,17,1632,6324,626756,6,1,28,148,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example16 : Achieved 112 := by
  refine ⟨400,400,1126400,-4800,614400,1843200,788070400,6400,460800,-2457600,591052800,128,4,48,332,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example19 : Achieved 19 := by
  refine ⟨981,981,2825280,-29430,1324350,203949900,-681060231,8829,4414500,-61184970,-2270200770,45,3,5,5,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example20 : Achieved 84 := by
  refine ⟨916,916,3828880,-27480,549600,136850400,337293184,3664,4122000,-18246720,2529698880,20,2,5,5,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example22 : Achieved 54 := by
  refine ⟨162,162,157464,-1458,78732,0,38263752,1458,78732,0,38263752,54,3,24,117,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example23 : Achieved 87 := by
  refine ⟨2657,2657,31990280,-130193,12498528,3275395494,-14318169136,42512,38276742,-1069516896,-43849392979,96,4,8,13,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example24 : Achieved 24 := by
  refine ⟨40,40,10240,-240,-1920,-23040,-312320,-80,5760,-7680,936960,-28,8,26,116,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example27 : Achieved 27 := by
  refine ⟨37,37,10360,-222,888,-29304,167869,37,5328,4884,1007214,4,1,8,22,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example28 : Achieved 220 := by
  refine ⟨292,292,1326848,-1752,448512,-3868416,1388667904,4672,168192,10315776,520750464,256,4,240,3718,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example30 : Achieved 126 := by
  refine ⟨90,90,165240,-270,43740,-349920,63248040,810,14580,1049760,21082680,162,3,312,5511,?_,by decide +kernel⟩
  intro q
  grind only

private theorem example31 : Achieved 255 := by
  refine ⟨257,257,1311728,-4112,24672,-12533376,92174849,257,394752,783336,1474797584,6,1,20,88,?_,by decide +kernel⟩
  intro q
  grind only

/-- The complete list of attainable residue classes for N mod 32. -/
theorem sharp_32 (r : Fin 32) :
    (∃ N : Nat, N%32=r.val ∧ Achieved N) ↔
    ((r.val%8=0 ∨ r.val%8=3 ∨ r.val%8=4 ∨ r.val%8=6 ∨ r.val%8=7) ∧ r.val≠8) := by
  constructor
  · rintro ⟨N,hr,a,d,b,l,r',s,t,m,u,v,w,k,X,Y,Z,h,ha,hd,_,_,_,_,_,hy,_⟩
    have hN := two_cubic_residues_32 ha hd h hy
    rw [← hr,Nat.mod_mod_of_dvd N (by decide : 8 ∣ 32)]
    exact hN
  · intro hr
    rcases (show r.val=0 ∨ r.val=3 ∨ r.val=4 ∨ r.val=6 ∨ r.val=7 ∨ r.val=11 ∨ r.val=12 ∨ r.val=14 ∨ r.val=15 ∨ r.val=16 ∨ r.val=19 ∨ r.val=20 ∨ r.val=22 ∨ r.val=23 ∨ r.val=24 ∨ r.val=27 ∨ r.val=28 ∨ r.val=30 ∨ r.val=31 by omega) with
      h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
    · exact ⟨32,by decide,example0⟩
    · exact ⟨3,by decide,example3⟩
    · exact ⟨164,by decide,example4⟩
    · exact ⟨6,by decide,example6⟩
    · exact ⟨39,by decide,example7⟩
    · exact ⟨395,by decide,example11⟩
    · exact ⟨12,by decide,example12⟩
    · exact ⟨206,by decide,example14⟩
    · exact ⟨47,by decide,example15⟩
    · exact ⟨112,by decide,example16⟩
    · exact ⟨19,by decide,example19⟩
    · exact ⟨84,by decide,example20⟩
    · exact ⟨54,by decide,example22⟩
    · exact ⟨87,by decide,example23⟩
    · exact ⟨24,by decide,example24⟩
    · exact ⟨27,by decide,example27⟩
    · exact ⟨220,by decide,example28⟩
    · exact ⟨126,by decide,example30⟩
    · exact ⟨255,by decide,example31⟩


/-- The original shorter list modulo eight. -/
theorem all_five :
    Achieved 6 ∧ Achieved 3 ∧ Achieved 47 ∧ Achieved 44 ∧ Achieved 32 := by
  refine ⟨example6,example3,example15,?_,example0⟩
  refine ⟨20,20,8320,-40,1920,-13440,677120,80,960,26880,338560,48,2,136,1586,?_,by decide +kernel⟩
  intro q
  grind only


end A266004Descent

#print axioms A266004Descent.rotated_residues_32
#print axioms A266004Descent.two_cubic_residues_32
#print axioms A266004Descent.two_cubic_residues
#print axioms A266004Descent.all_five
#print axioms A266004Descent.sharp_32

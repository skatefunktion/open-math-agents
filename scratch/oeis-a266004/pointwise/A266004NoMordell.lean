import Std.Tactic

/-!
# An infinite family excluded by the integrality obstruction

For every odd u, the equation y³=z²+3u⁶ has no natural solution.
Put g=gcd(y,u²), a=y/g, b=u²/g. Then g² divides uz, so
b a³=x²+3b⁴ with x=uz/g². The integer r=a²−ab+b² is 3 mod 4,
coprime to 2b² and divides x²+(2b²)². This contradicts elementary
descent on divisors of a square plus one.
-/
namespace A266004Descent

/-- An unsigned Bézout identity, keeping both signs of the inverse. -/
private theorem inverse (a b : Nat) (hc : Nat.gcd a b = 1) :
    ∃ i j : Nat, i*b=1+j*a ∨ i*b+1=j*a := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases ha : a=0
    · subst a
      rw [Nat.gcd_zero_left] at hc
      exact ⟨1,0,Or.inl (by omega)⟩
    have hp : 0 < a := by omega
    rw [Nat.gcd_rec] at hc
    obtain ⟨i,j,h⟩ := ih (b%a) (Nat.mod_lt b hp) a hc
    have hb := congrArg (fun v => j*v) (Nat.mod_add_div b a)
    refine ⟨j,i+j*(b/a),?_⟩
    rcases h with h|h
    · right; grind only
    · left; grind only

private theorem divide_square_one (r u x : Nat) (hc : Nat.gcd r u = 1)
    (hd : r ∣ x^2+u^2) : ∃ t : Nat, r ∣ t^2+1 := by
  obtain ⟨i,j,hi⟩ := inverse r u hc
  have h := Nat.dvd_mul_left_of_dvd hd (i^2)
  rw [Nat.mul_add, ← Nat.mul_pow, ← Nat.mul_pow] at h
  refine ⟨i*x,?_⟩
  rcases hi with hi|hi
  · have h' : (i*x)^2+(i*u)^2=((i*x)^2+1)+r*(2*j+j^2*r) := by rw [hi]; grind only
    rw [h'] at h
    exact (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).mp h
  ·
    have e : ((i*x)^2+(i*u)^2)+r*(2*j)=((i*x)^2+1)+r*(j^2*r) := by
      have hh := congrArg (fun v => v^2) hi
      grind only
    have h₁ := Nat.dvd_add h (Nat.dvd_mul_right r (2*j))
    rw [e] at h₁
    exact (Nat.dvd_add_left (Nat.dvd_mul_right _ _)).mp h₁

/-- Replace t by either t mod r or its negative, whichever is even. -/
private theorem even_residue (r t : Nat) (hr : r%4=3) (hd : r ∣ t^2+1) :
    ∃ v, v < r ∧ v%2=0 ∧ r ∣ v^2+1 := by
  let b := t%r
  have hb : b < r := Nat.mod_lt t (by omega)
  have hd' : r ∣ b^2+1 := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, show b^2%r=t^2%r from (Nat.pow_mod t 2 r).symm,
      ← Nat.add_mod, ← Nat.dvd_iff_mod_eq_zero]
    exact hd
  by_cases he : b%2=0
  · exact ⟨b,hb,he,hd'⟩
  let c := r-b
  have hbc : c+b=r := by dsimp [c]; omega
  refine ⟨c,by omega,by omega,?_⟩
  have h : c^2+1+r*(2*b)=b^2+1+r*r := by rw [← hbc]; grind only
  apply (Nat.dvd_add_left (Nat.dvd_mul_right r (2*b))).mp
  rw [h]
  exact Nat.dvd_add hd' (Nat.dvd_mul_right _ _)

/-- Elementary descent, without prime factorization. -/
private theorem no_square_one (r t : Nat) (hr : r%4=3) (hd : r ∣ t^2+1) : False := by
  induction r using Nat.strongRecOn generalizing t with
  | ind r ih =>
    obtain ⟨v,hv,he,hdv⟩ := even_residue r t hr hd
    obtain ⟨s,hs⟩ := hdv
    have hm : (r*s)%4=1 := by
      have h : v^2=4*(v/2)^2 := by
        have eq : v=2*(v/2) := by omega
        calc
          v^2 = (2*(v/2))^2 := congrArg (fun t => t^2) eq
          _ = 4*(v/2)^2 := by grind only
      rw [← hs,h]; omega
    rw [Nat.mul_mod,hr] at hm
    have hs₄ : s%4=3 := by omega
    have hinc := Nat.pow_le_pow_left hv 2
    change (v+1)^2 ≤ r^2 at hinc
    have hlt : s < r := by
      apply Nat.lt_of_mul_lt_mul_left (a:=r)
      rw [← hs, ← Nat.pow_two]
      have h : (v+1)^2=v^2+2*v+1 := by grind only
      by_cases hz : v=0
      · have hrr : 3^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) _
        rw [hz]; exact Nat.lt_of_lt_of_le (by decide) hrr
      · omega
    exact ih s hlt v hs₄ ⟨r,by rw [hs,Nat.mul_comm]⟩

private theorem reduce (u y z : Nat) (hu : u%2=1) (he : y^3=z^2+3*u^6) :
    ∃ a b x : Nat, b%2=1 ∧ Nat.gcd a b = 1 ∧ b*a^3=x^2+3*b^4 := by
  let g := Nat.gcd y (u^2)
  let a := y/g
  let b := (u^2)/g
  have hp : 0 < u^2 := Nat.pow_pos (by omega)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hp
  have ha : y=g*a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left y (u^2))).symm
  have hb : u^2=g*b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right y (u^2))).symm
  have ho : b%2=1 := by
    have hm : (g*b)%2=1 := by rw [← hb,Nat.pow_mod,hu]
    rw [Nat.mul_mod] at hm
    by_cases h : b%2=0
    · rw [h] at hm; simp at hm
    · omega
  have e : g^4*(b*a^3)=(u*z)^2+g^4*(3*b^4) := by
    have h := congrArg (fun t => u^2*t) he
    change u^2*y^3=u^2*(z^2+3*u^6) at h
    rw [show (u*z)^2=u^2*z^2 by rw [Nat.mul_pow],hb]
    rw [ha,show u^6=(u^2)^3 by rw [← Nat.pow_mul],hb] at h
    grind only
  have hd : g^2 ∣ u*z := by
    apply (Nat.pow_dvd_pow_iff (n:=2) (by decide)).mp
    rw [← Nat.pow_mul, show 2*2=4 by decide]
    apply (Nat.dvd_add_left (Nat.dvd_mul_right (g^4) (3*b^4))).mp
    rw [← e]
    exact Nat.dvd_mul_right _ _
  obtain ⟨x,hx⟩ := hd
  refine ⟨a,b,x,ho,Nat.gcd_div_gcd_div_gcd_of_pos_right hp,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n:=4) hg)
  rw [hx] at e
  grind only

private theorem residues (a b x : Nat) (ho : b%2=1)
    (he : b*a^3=x^2+3*b^4) : (a^2+b^2)%4=2 ∧ (a*b)%4=3 := by
  have tab : ∀ i j k : Fin 8, j.val%2=1 →
      (j.val*i.val^3)%8=(k.val^2+3*j.val^4)%8 →
      (i.val^2+j.val^2)%4=2 ∧ (i.val*j.val)%4=3 := by decide +kernel
  have e : ((b%8)*(a%8)^3)%8=((x%8)^2+3*(b%8)^4)%8 := by
    have h := congrArg (fun t => t%8) he
    change (b*a^3)%8=(x^2+3*b^4)%8 at h
    rw [Nat.mul_mod, Nat.pow_mod a, Nat.add_mod, Nat.pow_mod x, Nat.mul_mod 3,
      Nat.pow_mod b] at h
    rw [Nat.mul_mod, Nat.mod_mod, Nat.add_mod, Nat.mul_mod 3]
    exact h
  have h := tab ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ ⟨x%8,by omega⟩ (by simp; omega) e
  change ((a%8)^2+(b%8)^2)%4=2 ∧ ((a%8)*(b%8))%4=3 at h
  rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod (b%8),Nat.mul_mod,
    Nat.mod_mod_of_dvd a (by decide : 4 ∣ 8),Nat.mod_mod_of_dvd b (by decide : 4 ∣ 8)] at h
  rw [Nat.add_mod,Nat.pow_mod,Nat.pow_mod b,Nat.mul_mod]
  exact h

theorem no_mordell_odd (u y z : Nat) (hu : u%2=1) : y^3 ≠ z^2+3*u^6 := by
  intro h
  obtain ⟨a,b,x,ho,hc,he⟩ := reduce u y z hu h
  let r := a^2+b^2-a*b
  have hab : a*b ≤ a^2+b^2 := by
    rw [Nat.pow_two, Nat.pow_two]
    rcases Nat.le_total a b with h|h
    · have := Nat.mul_le_mul_right b h; omega
    · have := Nat.mul_le_mul_left a h; omega
  have er : r+a*b=a^2+b^2 := Nat.sub_add_cancel hab
  obtain ⟨h₁,h₂⟩ := residues a b x ho he
  have hr : r%4=3 := by omega
  have hb : Nat.gcd r b = 1 := by
    rw [← Nat.gcd_add_mul_right_left b r a, er, Nat.pow_two b,
      Nat.gcd_add_mul_right_left]
    exact Nat.gcd_pow_left_of_gcd_eq_one hc
  have h₂r : Nat.gcd r 2 = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, show r%2=1 by omega,Nat.gcd_one_left]
  have hco : Nat.gcd r (2*b^2) = 1 := by
    rw [Nat.gcd_mul_right_right_of_gcd_eq_one h₂r]
    exact Nat.gcd_pow_right_of_gcd_eq_one hb
  have hd : r ∣ x^2+(2*b^2)^2 := by
    refine ⟨b*(a+b),?_⟩
    have e := congrArg (fun t => t*(b*(a+b))) er
    grind only
  obtain ⟨t,ht⟩ := divide_square_one _ _ _ hco hd
  exact no_square_one r t hr ht

end A266004Descent

#print axioms A266004Descent.no_mordell_odd

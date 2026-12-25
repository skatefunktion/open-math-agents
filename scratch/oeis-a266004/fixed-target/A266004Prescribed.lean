import A266004Projection

/-! The target n and the desired value of one square coordinate modulo
385^k are both prescribed before constructing a solution of the equation
with two square coordinates. -/
namespace A266004Fixed

private theorem bez {m l : ℕ} (h : m.Coprime l) :
    ∃ u v : ℤ, (m:ℤ)*u + (l:ℤ)*v = 1 := by
  refine ⟨m.gcdA l,m.gcdB l,?_⟩
  rw [← Nat.gcd_eq_gcd_ab,h.gcd_eq_one]
  rfl

private theorem join {m l : ℕ} (h : m.Coprime l) (x y : ℤ) :
    ∃ z : ℤ, z ≡ x [ZMOD m] ∧ z ≡ y [ZMOD l] := by
  obtain ⟨u,v,e⟩ := bez h
  exact ⟨m*u*y+l*v*x,Int.modEq_iff_dvd.mpr ⟨u*(x-y),by linear_combination -x*e⟩,
    Int.modEq_iff_dvd.mpr ⟨v*(y-x),by linear_combination -y*e⟩⟩

private theorem combine {j : ℕ} {n R : ℤ} {m l : ℕ} (h : m.Coprime l)
    (hm : Hits j n R m) (hl : Hits j n R l) : Hits j n R (m*l) := by
  obtain ⟨a,b,t,h₁⟩ := hm
  obtain ⟨a',b',t',h₂⟩ := hl
  obtain ⟨A,u₁,u₂⟩ := join h a a'
  obtain ⟨B,v₁,v₂⟩ := join h b b'
  obtain ⟨T,w₁,w₂⟩ := join h t t'
  have C : Compatible (coord j) := (regular_coord j).1
  refine ⟨A,B,T,?_⟩
  rw [Nat.cast_mul]
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using h)).mp
    ⟨(C (.refl n) u₁ v₁ w₁).trans h₁,(C (.refl n) u₂ v₂ w₂).trans h₂⟩

theorem all_powers (j : Fin 5) (n R : ℤ) (k : ℕ) : Hits j.val n R (385^(k+1)) := by
  rw [show 385=(5*7)*11 by decide,mul_pow,mul_pow]
  exact combine (((show Nat.Coprime (5*7) 11 by decide).pow_left (k+1)).pow_right (k+1)
    |> (fun h => by rw [mul_pow] at h;exact h))
    (combine (((show Nat.Coprime 5 7 by decide).pow_left (k+1)).pow_right (k+1))
      (hit_power (by decide : Nat.Prime 5) check5 j n R k)
      (hit_power (by decide : Nat.Prime 7) check7 j n R k))
    (hit_power (by decide : Nat.Prime 11) check11 j n R k)

private theorem cancel {m : ℕ} (h : m.Coprime 32768) {c x y : ℤ}
    (hc : c ∣ 32768) (e : c*x ≡ c*y [ZMOD m]) : x ≡ y [ZMOD m] := by
  obtain ⟨u,v,E⟩ := bez h
  obtain ⟨s,hs⟩ := hc
  obtain ⟨w,hw⟩ := Int.modEq_iff_dvd.mp e
  norm_num at E
  rw [hs] at E
  exact Int.modEq_iff_dvd.mpr ⟨u*(y-x)+v*s*w,by linear_combination (x-y)*E + v*s*hw⟩

private theorem realize (n h d p q r s R : ℤ) (m : ℕ)
    (h₀ : Setup n h d p q r s) (cop : m.Coprime 32768)
    (L : ∃ a b t : ℤ, projection h d p q r s n a b t ≡ (2*d*h)^3*R [ZMOD m]) :
    ∃ y f g : ℤ, y^3=f^2+g^2+n ∧ f ≡ R [ZMOD m] := by
  obtain ⟨a,b,t,ht⟩ := L
  obtain ⟨A,a₁,a₂⟩ := join cop a 0
  obtain ⟨B,b₁,b₂⟩ := join cop b 0
  obtain ⟨T,t₁,t₂⟩ := join cop t 0
  obtain ⟨hd,hn,hdv,hy,hf,hg⟩ := h₀
  obtain ⟨F,G,Y⟩ := regular h d p q r s
  have H := (F.1 (.refl n) a₁ b₁ t₁).trans ht
  have hs : (2*d*h)^2 ∣ (32768:ℤ) := dvd_trans
    (pow_dvd_pow (2*d*h) (by decide : 2 ≤ 3)) hdv
  have remY := Int.ModEq.of_dvd hs (Y.1 (.refl n) a₂ b₂ t₂)
  have remF := Int.ModEq.of_dvd hdv (F.1 (.refl n) a₂ b₂ t₂)
  have remG := Int.ModEq.of_dvd hdv (G.1 (.refl n) a₂ b₂ t₂)
  have normal : moved p q r s 0 0 0 = (p,q,r,s) := by simp [moved]
  unfold projection at H remF
  unfold second at remG
  unfold cube at remY
  have D : (moved p q r s A B T).1 * (moved p q r s A B T).2.2.2 -
      (moved p q r s A B T).2.1 * (moved p q r s A B T).2.2.1 = d := by
    dsimp [moved]
    linear_combination hd
  generalize e : moved p q r s A B T = W at H remF remG remY D
  obtain ⟨P,Q,U,V⟩ := W
  rw [normal] at remY remF remG
  obtain ⟨f,hf'⟩ := remF.dvd_iff.mpr hf
  obtain ⟨g,hg'⟩ := remG.dvd_iff.mpr hg
  obtain ⟨y,hy'⟩ := remY.dvd_iff.mpr hy
  exact ⟨y,f,g,clear n h d P Q U V y f g D hn hy' hf' hg',
    cancel cop hdv (by rw [← hf'];exact H)⟩

/-- Unconditional surjectivity of the signed coordinate f on integral
solutions, for every prescribed input and every power of 5*7*11. -/
theorem prescribe (n : ℕ) (R : ℤ) (k : ℕ) :
    ∃ y f g : ℤ, y^3=f^2+g^2+n ∧ f ≡ R [ZMOD (385:ℤ)^k] := by
  obtain ⟨j,hj⟩ := base_ok n
  generalize he : base j.val = W at hj
  obtain ⟨h,p,q,r,s,d⟩ := W
  have H := all_powers j n ((2*d*h)^3*R) k
  unfold Hits coord at H
  rw [he] at H
  obtain ⟨y,f,g,e,hf⟩ := realize n h d p q r s R (385^(k+1)) hj
    ((show Nat.Coprime 385 32768 by decide).pow_left _) H
  rw [Nat.cast_pow, Nat.cast_ofNat] at hf
  exact ⟨y,f,g,e,Int.ModEq.of_dvd (pow_dvd_pow _ (Nat.le_succ k)) hf⟩
end A266004Fixed
#print axioms A266004Fixed.prescribe

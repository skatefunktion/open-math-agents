import A266004Rational

/-!
# Many different witnesses at every multiple of a given integer

For each k there is a fixed integer such that every positive multiple
has at least k+1 positive representations. The fourth-power bases are
distinguished by the exact powers of two dividing them.
-/
namespace A266004Universal

private theorem compare_bases {i j a b : Nat}
    (ha : a%16=8) (hb : b%16=8) (he : 8^i*a=8^j*b) : j ≤ i := by
  by_cases h : j ≤ i
  · exact h
  obtain ⟨r,hr⟩ : ∃ r : Nat, j=i+(r+1) := ⟨j-i-1,by omega⟩
  rw [hr, Nat.pow_add, Nat.mul_assoc] at he
  have hc := Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<8)) he
  rw [Nat.pow_succ] at hc
  have hd : 8 ∣ b := ⟨b/8,by omega⟩
  obtain ⟨s,rfl⟩ := hd
  have hz : 16 ∣ a := ⟨4*8^r*s,by rw [hc]; grind only⟩
  have := Nat.mod_eq_zero_of_dvd hz
  omega

theorem many_at_every_multiple (n k : Nat) (hn : 0<n) :
    ∃ x : Fin (k+1) → Nat, (∀ i j, x i=x j → i=j) ∧
      ∀ i, 0<x i ∧ ∃ y z : Nat, 0<y ∧ 0<z ∧
        y^3=(x i)^4+z^2+n*(scale*2^k)^12 := by
  have one (i : Fin (k+1)) :
      ∃ a : Nat, a%16=8 ∧ 0<a ∧ ∃ y z : Nat, 0<y ∧ 0<z ∧
        y^3=a^4+z^2+n*(scale*2^(k-i.val))^12 := by
    obtain ⟨a,y,z,ha,hy,hz,hr,he⟩ :=
      all_twelfth_multiples n (2^(k-i.val)) hn (Nat.pow_pos (by decide))
    exact ⟨a,hr,ha,y,z,hy,hz,he⟩
  let b := fun i => Classical.choose (one i)
  have hs (i) : b i%16=8 ∧ 0<b i ∧ ∃ y z : Nat, 0<y ∧ 0<z ∧
      y^3=(b i)^4+z^2+n*(scale*2^(k-i.val))^12 := Classical.choose_spec (one i)
  refine ⟨fun i => 8^i.val*b i,?_,?_⟩
  · intro i j he
    apply Fin.ext
    exact Nat.le_antisymm (compare_bases (hs j).1 (hs i).1 he.symm)
      (compare_bases (hs i).1 (hs j).1 he)
  intro i
  obtain ⟨_,hb,y,z,hy,hz,he⟩ := hs i
  let w := 2^i.val
  have hw : 0<w := Nat.pow_pos (by decide)
  have hq : 8^i.val=w^3 := by
    dsimp [w]
    rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have hd : scale*2^k=scale*2^(k-i.val)*w := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega : i.val≤k)]
  refine ⟨Nat.mul_pos (Nat.pow_pos (by decide)) hb,w^4*y,w^6*z,
    Nat.mul_pos (Nat.pow_pos hw) hy,Nat.mul_pos (Nat.pow_pos hw) hz,?_⟩
  dsimp only
  rw [hq,hd,Nat.mul_pow,he]
  grind only

#print axioms many_at_every_multiple
end A266004Universal

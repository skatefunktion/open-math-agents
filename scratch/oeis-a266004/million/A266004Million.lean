import A266004Block00
import A266004Block01
import A266004Block02
import A266004Block03
import A266004Block04
import A266004Block05
import A266004Block06
import A266004Block07
import A266004Block08
import A266004Block09
import A266004Block10
import A266004Block11
import A266004Block12
import A266004Block13
import A266004Block14
import A266004Block15
import A266004Block16
import A266004Block17
import A266004Block18
import A266004Block19
import A266004Block20
import A266004Block21
import A266004Block22
import A266004Block23
import A266004Block24
import A266004Block25
import A266004Block26
import A266004Block27
import A266004Block28
import A266004Block29
import A266004Block30

namespace A266004Finite

theorem covers_million : Covers 1 1000001 := (join (join (join (join A266004Block00.block (join A266004Block01.block A266004Block02.block)) (join (join A266004Block03.block A266004Block04.block) (join A266004Block05.block A266004Block06.block))) (join (join (join A266004Block07.block A266004Block08.block) (join A266004Block09.block A266004Block10.block)) (join (join A266004Block11.block A266004Block12.block) (join A266004Block13.block A266004Block14.block)))) (join (join (join (join A266004Block15.block A266004Block16.block) (join A266004Block17.block A266004Block18.block)) (join (join A266004Block19.block A266004Block20.block) (join A266004Block21.block A266004Block22.block))) (join (join (join A266004Block23.block A266004Block24.block) (join A266004Block25.block A266004Block26.block)) (join (join A266004Block27.block A266004Block28.block) (join A266004Block29.block A266004Block30.block)))))

theorem bounded_through_one_million (n : Nat) (hn : 0 < n) (hmax : n ≤ 1000000) :
    ∃ x y z : Nat, y^3 = x^4+z^2+n ∧ y ≤ n^2 ∧ 50*y ≤ 1011*n ∧
      (n ≥ 47579 → y ≤ n) := covers_million n hn (by omega)

theorem through_one_million (n : Nat) (hn : 0 < n) (hmax : n ≤ 1000000) :
    ∃ x y z : Nat, y^3 = x^4+z^2+n := by
  obtain ⟨x,y,z,he,_⟩ := bounded_through_one_million n hn hmax
  exact ⟨x,y,z,he⟩

end A266004Finite
#print axioms A266004Finite.through_one_million

#print axioms A266004Finite.bounded_through_one_million

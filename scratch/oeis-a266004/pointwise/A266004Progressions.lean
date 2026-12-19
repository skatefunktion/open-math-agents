import A266004Universal

/-!
# Exact integral witnesses on six arithmetic progressions

All statements are over the naturals in the form of the OEIS question.
The six binary forms are obtained from A266004Universal by replacing
(t,v) with ((23518*t+r*v)/23518,v/23518). The identities are
verified directly over the naturals without division or an external oracle.
-/

namespace A266004Progressions

def represented (n : Nat) : Prop := ∃ x y z : Nat, y^3 = x^4 + z^2 + n

def M : Nat := 7530804509065488
def period : Nat := 177109460444202146784

def allowed (r : Nat) : Prop :=
  r = 887 ∨ r = 7273 ∨ r = 7971 ∨ r = 15825 ∨ r = 15853 ∨ r = 22937

theorem six_families (r t v : Nat) (hr : allowed r) :
    represented (M*(23518*t+r*v)*v^11) := by
  unfold M
  rcases hr with h|h|h|h|h|h <;> subst r
  · refine ⟨159844837636*t^3 +
        17433540630*t^2*v +
        635321994*t*v^2 +
        7757049*v^3,
        2904860234359028*t^4 +
        422426311825320*t^3*v +
        22945827837084*t^2*v^2 +
        552031558200*t*v^3 +
        4966143921*v^4,
        154463613264133357959544*t^6 +
        33693270518113960640040*t^5*v +
        3054834846160129980024*t^4*v^2 +
        147375246941907487608*t^3*v^3 +
        3990619960948030158*t^2*v^4 +
        57515047315667298*t*v^5 +
        344756873972952*v^6,?_⟩
    grind only
  · refine ⟨159844837636*t^3 +
        147644757546*t^2*v +
        45460137546*t*v^2 +
        4665935345*v^3,
        2904860234359028*t^4 +
        3577530905177944*t^3*v +
        1652148573890076*t^2*v^2 +
        339085264717672*t*v^3 +
        26096183148065*v^4,
        154463613264133357959544*t^6 +
        285348505054576829233368*t^5*v +
        219633708348073917731064*t^4*v^2 +
        90158450331178145661640*t^3*v^3 +
        20817176972999989724142*t^2*v^4 +
        2563430142003202035942*t*v^5 +
        131521129589552437924*v^6,?_⟩
    grind only
  · refine ⟨159844837636*t^3 +
        161877051534*t^2*v +
        54646557426*t*v^2 +
        6149398933*v^3,
        2904860234359028*t^4 +
        3922388876703176*t^3*v +
        1986038190848556*t^2*v^2 +
        446912558086088*t*v^3 +
        37711134186065*v^4,
        154463613264133357959544*t^6 +
        312854824144218401779272*t^5*v +
        264019489853809850978664*t^4*v^2 +
        118827136155420156529016*t^3*v^3 +
        30081927528058305006366*t^2*v^4 +
        4061461659780183664026*t*v^5 +
        228473498263969277284*v^6,?_⟩
    grind only
  · refine ⟨159844837636*t^3 +
        322020944058*t^2*v +
        216247665402*t*v^2 +
        48406170889*v^3,
        2904860234359028*t^4 +
        7802782155154712*t^3*v +
        7859592061344252*t^2*v^2 +
        3518544586622600*t*v^3 +
        590680266588353*v^4,
        154463613264133357959544*t^6 +
        622360024903595064781464*t^5*v +
        1044823281037321094108184*t^4*v^2 +
        935491022259064713930824*t^3*v^3 +
        471146367286455146013966*t^2*v^4 +
        126551623447881879901878*t*v^5 +
        14163327126589812000844*v^6,?_⟩
    grind only
  · refine ⟨159844837636*t^3 +
        322591867026*t^2*v +
        217015126866*t*v^2 +
        48664087205*v^3,
        2904860234359028*t^4 +
        7816615999284664*t^3*v +
        7887486215714796*t^2*v^2 +
        3537292692803992*t*v^3 +
        594880520305985*v^4,
        154463613264133357959544*t^6 +
        623463430253895872849208*t^5*v +
        1048531404256175774167464*t^4*v^2 +
        940475621335130941165000*t^3*v^3 +
        474496587348379522031742*t^2*v^4 +
        127677481073788328195982*t*v^5 +
        14314666052067859888144*v^6,?_⟩
    grind only
  · refine ⟨159844837636*t^3 +
        467035377930*t^2*v +
        454863557994*t*v^2 +
        147670168449*v^3,
        2904860234359028*t^4 +
        11316578564162520*t^3*v +
        16532325293493084*t^2*v^2 +
        10734155045289000*t*v^3 +
        2613549355053921*v^4,
        154463613264133357959544*t^6 +
        902624983880000313988440*t^5*v +
        2197737366255975989700024*t^4*v^2 +
        2853917985707636382155208*t^3*v^3 +
        2084626436879106977904558*t^2*v^4 +
        812105131259189331619398*t*v^5 +
        131820684492322543599252*v^6,?_⟩
    grind only

/-- Congruence test on n itself with a single fixed period. -/
theorem six_progressions (n : Nat)
    (h : n%period=6679823599541087856 ∨ n%period=54771541194433294224 ∨
         n%period=60028042741761004848 ∨ n%period=119174981355961347600 ∨
         n%period=119385843882215181264 ∨ n%period=172734063024435098256) :
    ∃ x y z : Nat, y^3=x^4+z^2+n := by
  have hf (r : Nat) (hr : allowed r) (he : n%period=M*r) : represented n := by
    have hh := six_families r (n/period) 1 hr
    have hd := Nat.mod_add_div n period
    have heq : M*(23518*(n/period)+r*1)*1^11=n := by
      rw [he] at hd
      rw [Nat.one_pow, Nat.mul_one, Nat.mul_one, Nat.mul_add, ← Nat.mul_assoc, Nat.add_comm]
      exact hd
    rw [heq] at hh
    exact hh
  rcases h with h|h|h|h|h|h
  · exact hf 887 (by simp [allowed]) h
  · exact hf 7273 (by simp [allowed]) h
  · exact hf 7971 (by simp [allowed]) h
  · exact hf 15825 (by simp [allowed]) h
  · exact hf 15853 (by simp [allowed]) h
  · exact hf 22937 (by simp [allowed]) h

private theorem descend (n : Nat) (h : ∃ x y z : Int, 0<y ∧ y^3=x^4+z^2+(n:Int)) :
    ∃ x y z : Nat, y^3=x^4+z^2+n := by
  obtain ⟨x,y,z,hy,he⟩ := h
  refine ⟨x.natAbs,y.natAbs,z.natAbs,?_⟩
  apply Int.ofNat_inj.mp
  rw [show x.natAbs^4=(x.natAbs*x.natAbs)*(x.natAbs*x.natAbs) by grind only,
    Nat.pow_two z.natAbs]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_pow,
    Int.natAbs_of_nonneg (Int.le_of_lt hy)]
  have hx := Int.natAbs_mul_self (a:=x)
  have hz := Int.natAbs_mul_self (a:=z)
  simp only [Int.natCast_mul] at hx hz
  rw [hx,hz]
  grind only

theorem fixed_multiple (n : Nat) (hn : 0<n) :
    ∃ x y z : Nat, y^3=x^4+z^2+(M*23518^12)*n := by
  apply descend
  have hk : ((M*23518^12:Nat):Int) = A266004Universal.K := by decide +kernel
  rw [Int.natCast_mul,hk]
  exact A266004Universal.multiples n (by omega)

#print axioms six_families
#print axioms six_progressions
#print axioms fixed_multiple
end A266004Progressions

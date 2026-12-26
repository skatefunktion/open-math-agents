import Std.Tactic
namespace A266004Sharp
set_option maxHeartbeats 10000000
set_option maxRecDepth 5000

/- The four Newton steps only propose a dividing point. Both strict
bounds are independently checked. No approximation theorem is required. -/
private def bracket (d : Nat) : Nat :=
  let a := 2 ^ (Nat.log2 d / 2 + 1)
  let b := (a + d / a) / 2
  let c := (b + d / b) / 2
  let e := (c + d / c) / 2
  let f := (e + d / e) / 2
  if d < f ^ 2 then f-1 else f

private def clear (d : Nat) : Bool :=
  let q := bracket d
  decide (q ^ 2 < d ∧ d < (q+1) ^ 2)

private theorem cleared {d : Nat} (h : clear d = true) (z : Nat) : d ≠ z ^ 2 := by
  let q := bracket d
  have hc : q ^ 2 < d ∧ d < (q+1) ^ 2 := of_decide_eq_true h
  by_cases le : z ≤ q
  · exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left le 2) hc.1)
  · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hc.2 (Nat.pow_le_pow_left (show q+1 ≤ z by omega) 2))

private def row : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k+1, b, a => decide (b < a ^ 4 + 50) ||
    (clear (b - (a ^ 4 + 50)) && row k b (a+1))

private def rows : Nat → Nat → Bool
  | 0, _ => true
  | k+1, i => row 180 (i ^ 3) 0 && rows k (i+1)

private theorem row_lemma (k b a : Nat) (h : row k b a = true) :
    ∀ x z : Nat, a ≤ x → x < a+k → b ≠ x ^ 4 + z ^ 2 + 50 := by
  induction k generalizing a with
  | zero => intro x z l r; omega
  | succ k ih =>
    intro x z l r
    rw [row, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with stop | cont
    · have hb : b < a ^ 4 + 50 := of_decide_eq_true stop
      have := Nat.pow_le_pow_left l 4
      omega
    by_cases eq : x = a
    · subst x
      have := cleared cont.1 z
      omega
    · exact ih (a+1) cont.2 x z (by omega) (by omega)

private def Segment (i k : Nat) : Prop := ∀ y x z : Nat, i ≤ y → y < i+k →
    x < 180 → y ^ 3 ≠ x ^ 4 + z ^ 2 + 50

private theorem verified (k i : Nat) (h : rows k i = true) : Segment i k := by
  induction k generalizing i with
  | zero => intro y x z l r; omega
  | succ k ih =>
    rw [rows, Bool.and_eq_true] at h
    intro y x z lo hi hx
    by_cases e : y = i
    · subst y
      exact row_lemma _ _ _ h.1 x z (Nat.zero_le _) hx
    · exact ih (i+1) h.2 y x z (by omega) (by omega) hx

private theorem join {i k l : Nat} (h : Segment i k) (g : Segment (i+k) l) :
    Segment i (k+l) := by
  intro j x z lo hi hx
  by_cases c : j < i+k
  · exact h j x z lo c hx
  · exact g j x z (by omega) (by omega) hx

private theorem lower (h : Segment 0 1011) (x y z : Nat)
    (eq : y ^ 3 = x ^ 4 + z ^ 2 + 50) : 1011 ≤ y := by
  by_cases u : 1011 ≤ y
  · exact u
  by_cases v : x < 180
  · exact False.elim (h y x z (Nat.zero_le _) (by omega) v eq)
  have h₁ := Nat.pow_le_pow_left (show 180 ≤ x by omega) 4
  have h₂ := Nat.pow_le_pow_left (show y ≤ 1010 by omega) 3
  have h₃ : 1010 ^ 3 < 180 ^ 4 := by decide
  omega


private theorem c0 : Segment 0 10 := verified 10 0 (by decide +kernel)
private theorem c10 : Segment 10 10 := verified 10 10 (by decide +kernel)
private theorem c20 : Segment 20 10 := verified 10 20 (by decide +kernel)
private theorem c30 : Segment 30 10 := verified 10 30 (by decide +kernel)
private theorem c40 : Segment 40 10 := verified 10 40 (by decide +kernel)
private theorem c50 : Segment 50 10 := verified 10 50 (by decide +kernel)
private theorem c60 : Segment 60 10 := verified 10 60 (by decide +kernel)
private theorem c70 : Segment 70 10 := verified 10 70 (by decide +kernel)
private theorem c80 : Segment 80 10 := verified 10 80 (by decide +kernel)
private theorem c90 : Segment 90 10 := verified 10 90 (by decide +kernel)
private theorem c100 : Segment 100 10 := verified 10 100 (by decide +kernel)
private theorem c110 : Segment 110 10 := verified 10 110 (by decide +kernel)
private theorem c120 : Segment 120 10 := verified 10 120 (by decide +kernel)
private theorem c130 : Segment 130 10 := verified 10 130 (by decide +kernel)
private theorem c140 : Segment 140 10 := verified 10 140 (by decide +kernel)
private theorem c150 : Segment 150 10 := verified 10 150 (by decide +kernel)
private theorem c160 : Segment 160 10 := verified 10 160 (by decide +kernel)
private theorem c170 : Segment 170 10 := verified 10 170 (by decide +kernel)
private theorem c180 : Segment 180 10 := verified 10 180 (by decide +kernel)
private theorem c190 : Segment 190 10 := verified 10 190 (by decide +kernel)
private theorem c200 : Segment 200 10 := verified 10 200 (by decide +kernel)
private theorem c210 : Segment 210 10 := verified 10 210 (by decide +kernel)
private theorem c220 : Segment 220 10 := verified 10 220 (by decide +kernel)
private theorem c230 : Segment 230 10 := verified 10 230 (by decide +kernel)
private theorem c240 : Segment 240 10 := verified 10 240 (by decide +kernel)
private theorem c250 : Segment 250 10 := verified 10 250 (by decide +kernel)
private theorem c260 : Segment 260 10 := verified 10 260 (by decide +kernel)
private theorem c270 : Segment 270 10 := verified 10 270 (by decide +kernel)
private theorem c280 : Segment 280 10 := verified 10 280 (by decide +kernel)
private theorem c290 : Segment 290 10 := verified 10 290 (by decide +kernel)
private theorem c300 : Segment 300 10 := verified 10 300 (by decide +kernel)
private theorem c310 : Segment 310 10 := verified 10 310 (by decide +kernel)
private theorem c320 : Segment 320 10 := verified 10 320 (by decide +kernel)
private theorem c330 : Segment 330 10 := verified 10 330 (by decide +kernel)
private theorem c340 : Segment 340 10 := verified 10 340 (by decide +kernel)
private theorem c350 : Segment 350 10 := verified 10 350 (by decide +kernel)
private theorem c360 : Segment 360 10 := verified 10 360 (by decide +kernel)
private theorem c370 : Segment 370 10 := verified 10 370 (by decide +kernel)
private theorem c380 : Segment 380 10 := verified 10 380 (by decide +kernel)
private theorem c390 : Segment 390 10 := verified 10 390 (by decide +kernel)
private theorem c400 : Segment 400 10 := verified 10 400 (by decide +kernel)
private theorem c410 : Segment 410 10 := verified 10 410 (by decide +kernel)
private theorem c420 : Segment 420 10 := verified 10 420 (by decide +kernel)
private theorem c430 : Segment 430 10 := verified 10 430 (by decide +kernel)
private theorem c440 : Segment 440 10 := verified 10 440 (by decide +kernel)
private theorem c450 : Segment 450 10 := verified 10 450 (by decide +kernel)
private theorem c460 : Segment 460 10 := verified 10 460 (by decide +kernel)
private theorem c470 : Segment 470 10 := verified 10 470 (by decide +kernel)
private theorem c480 : Segment 480 10 := verified 10 480 (by decide +kernel)
private theorem c490 : Segment 490 10 := verified 10 490 (by decide +kernel)
private theorem c500 : Segment 500 10 := verified 10 500 (by decide +kernel)
private theorem c510 : Segment 510 10 := verified 10 510 (by decide +kernel)
private theorem c520 : Segment 520 10 := verified 10 520 (by decide +kernel)
private theorem c530 : Segment 530 10 := verified 10 530 (by decide +kernel)
private theorem c540 : Segment 540 10 := verified 10 540 (by decide +kernel)
private theorem c550 : Segment 550 10 := verified 10 550 (by decide +kernel)
private theorem c560 : Segment 560 10 := verified 10 560 (by decide +kernel)
private theorem c570 : Segment 570 10 := verified 10 570 (by decide +kernel)
private theorem c580 : Segment 580 10 := verified 10 580 (by decide +kernel)
private theorem c590 : Segment 590 10 := verified 10 590 (by decide +kernel)
private theorem c600 : Segment 600 10 := verified 10 600 (by decide +kernel)
private theorem c610 : Segment 610 10 := verified 10 610 (by decide +kernel)
private theorem c620 : Segment 620 10 := verified 10 620 (by decide +kernel)
private theorem c630 : Segment 630 10 := verified 10 630 (by decide +kernel)
private theorem c640 : Segment 640 10 := verified 10 640 (by decide +kernel)
private theorem c650 : Segment 650 10 := verified 10 650 (by decide +kernel)
private theorem c660 : Segment 660 10 := verified 10 660 (by decide +kernel)
private theorem c670 : Segment 670 10 := verified 10 670 (by decide +kernel)
private theorem c680 : Segment 680 10 := verified 10 680 (by decide +kernel)
private theorem c690 : Segment 690 10 := verified 10 690 (by decide +kernel)
private theorem c700 : Segment 700 10 := verified 10 700 (by decide +kernel)
private theorem c710 : Segment 710 10 := verified 10 710 (by decide +kernel)
private theorem c720 : Segment 720 10 := verified 10 720 (by decide +kernel)
private theorem c730 : Segment 730 10 := verified 10 730 (by decide +kernel)
private theorem c740 : Segment 740 10 := verified 10 740 (by decide +kernel)
private theorem c750 : Segment 750 10 := verified 10 750 (by decide +kernel)
private theorem c760 : Segment 760 10 := verified 10 760 (by decide +kernel)
private theorem c770 : Segment 770 10 := verified 10 770 (by decide +kernel)
private theorem c780 : Segment 780 10 := verified 10 780 (by decide +kernel)
private theorem c790 : Segment 790 10 := verified 10 790 (by decide +kernel)
private theorem c800 : Segment 800 10 := verified 10 800 (by decide +kernel)
private theorem c810 : Segment 810 10 := verified 10 810 (by decide +kernel)
private theorem c820 : Segment 820 10 := verified 10 820 (by decide +kernel)
private theorem c830 : Segment 830 10 := verified 10 830 (by decide +kernel)
private theorem c840 : Segment 840 10 := verified 10 840 (by decide +kernel)
private theorem c850 : Segment 850 10 := verified 10 850 (by decide +kernel)
private theorem c860 : Segment 860 10 := verified 10 860 (by decide +kernel)
private theorem c870 : Segment 870 10 := verified 10 870 (by decide +kernel)
private theorem c880 : Segment 880 10 := verified 10 880 (by decide +kernel)
private theorem c890 : Segment 890 10 := verified 10 890 (by decide +kernel)
private theorem c900 : Segment 900 10 := verified 10 900 (by decide +kernel)
private theorem c910 : Segment 910 10 := verified 10 910 (by decide +kernel)
private theorem c920 : Segment 920 10 := verified 10 920 (by decide +kernel)
private theorem c930 : Segment 930 10 := verified 10 930 (by decide +kernel)
private theorem c940 : Segment 940 10 := verified 10 940 (by decide +kernel)
private theorem c950 : Segment 950 10 := verified 10 950 (by decide +kernel)
private theorem c960 : Segment 960 10 := verified 10 960 (by decide +kernel)
private theorem c970 : Segment 970 10 := verified 10 970 (by decide +kernel)
private theorem c980 : Segment 980 10 := verified 10 980 (by decide +kernel)
private theorem c990 : Segment 990 10 := verified 10 990 (by decide +kernel)
private theorem c1000 : Segment 1000 10 := verified 10 1000 (by decide +kernel)
private theorem c1010 : Segment 1010 1 := verified 1 1010 (by decide +kernel)
private theorem j0_0 : Segment 0 20 := join c0 c10
private theorem j0_20 : Segment 20 20 := join c20 c30
private theorem j0_40 : Segment 40 20 := join c40 c50
private theorem j0_60 : Segment 60 20 := join c60 c70
private theorem j0_80 : Segment 80 20 := join c80 c90
private theorem j0_100 : Segment 100 20 := join c100 c110
private theorem j0_120 : Segment 120 20 := join c120 c130
private theorem j0_140 : Segment 140 20 := join c140 c150
private theorem j0_160 : Segment 160 20 := join c160 c170
private theorem j0_180 : Segment 180 20 := join c180 c190
private theorem j0_200 : Segment 200 20 := join c200 c210
private theorem j0_220 : Segment 220 20 := join c220 c230
private theorem j0_240 : Segment 240 20 := join c240 c250
private theorem j0_260 : Segment 260 20 := join c260 c270
private theorem j0_280 : Segment 280 20 := join c280 c290
private theorem j0_300 : Segment 300 20 := join c300 c310
private theorem j0_320 : Segment 320 20 := join c320 c330
private theorem j0_340 : Segment 340 20 := join c340 c350
private theorem j0_360 : Segment 360 20 := join c360 c370
private theorem j0_380 : Segment 380 20 := join c380 c390
private theorem j0_400 : Segment 400 20 := join c400 c410
private theorem j0_420 : Segment 420 20 := join c420 c430
private theorem j0_440 : Segment 440 20 := join c440 c450
private theorem j0_460 : Segment 460 20 := join c460 c470
private theorem j0_480 : Segment 480 20 := join c480 c490
private theorem j0_500 : Segment 500 20 := join c500 c510
private theorem j0_520 : Segment 520 20 := join c520 c530
private theorem j0_540 : Segment 540 20 := join c540 c550
private theorem j0_560 : Segment 560 20 := join c560 c570
private theorem j0_580 : Segment 580 20 := join c580 c590
private theorem j0_600 : Segment 600 20 := join c600 c610
private theorem j0_620 : Segment 620 20 := join c620 c630
private theorem j0_640 : Segment 640 20 := join c640 c650
private theorem j0_660 : Segment 660 20 := join c660 c670
private theorem j0_680 : Segment 680 20 := join c680 c690
private theorem j0_700 : Segment 700 20 := join c700 c710
private theorem j0_720 : Segment 720 20 := join c720 c730
private theorem j0_740 : Segment 740 20 := join c740 c750
private theorem j0_760 : Segment 760 20 := join c760 c770
private theorem j0_780 : Segment 780 20 := join c780 c790
private theorem j0_800 : Segment 800 20 := join c800 c810
private theorem j0_820 : Segment 820 20 := join c820 c830
private theorem j0_840 : Segment 840 20 := join c840 c850
private theorem j0_860 : Segment 860 20 := join c860 c870
private theorem j0_880 : Segment 880 20 := join c880 c890
private theorem j0_900 : Segment 900 20 := join c900 c910
private theorem j0_920 : Segment 920 20 := join c920 c930
private theorem j0_940 : Segment 940 20 := join c940 c950
private theorem j0_960 : Segment 960 20 := join c960 c970
private theorem j0_980 : Segment 980 20 := join c980 c990
private theorem j0_1000 : Segment 1000 11 := join c1000 c1010
private theorem j1_0 : Segment 0 40 := join j0_0 j0_20
private theorem j1_40 : Segment 40 40 := join j0_40 j0_60
private theorem j1_80 : Segment 80 40 := join j0_80 j0_100
private theorem j1_120 : Segment 120 40 := join j0_120 j0_140
private theorem j1_160 : Segment 160 40 := join j0_160 j0_180
private theorem j1_200 : Segment 200 40 := join j0_200 j0_220
private theorem j1_240 : Segment 240 40 := join j0_240 j0_260
private theorem j1_280 : Segment 280 40 := join j0_280 j0_300
private theorem j1_320 : Segment 320 40 := join j0_320 j0_340
private theorem j1_360 : Segment 360 40 := join j0_360 j0_380
private theorem j1_400 : Segment 400 40 := join j0_400 j0_420
private theorem j1_440 : Segment 440 40 := join j0_440 j0_460
private theorem j1_480 : Segment 480 40 := join j0_480 j0_500
private theorem j1_520 : Segment 520 40 := join j0_520 j0_540
private theorem j1_560 : Segment 560 40 := join j0_560 j0_580
private theorem j1_600 : Segment 600 40 := join j0_600 j0_620
private theorem j1_640 : Segment 640 40 := join j0_640 j0_660
private theorem j1_680 : Segment 680 40 := join j0_680 j0_700
private theorem j1_720 : Segment 720 40 := join j0_720 j0_740
private theorem j1_760 : Segment 760 40 := join j0_760 j0_780
private theorem j1_800 : Segment 800 40 := join j0_800 j0_820
private theorem j1_840 : Segment 840 40 := join j0_840 j0_860
private theorem j1_880 : Segment 880 40 := join j0_880 j0_900
private theorem j1_920 : Segment 920 40 := join j0_920 j0_940
private theorem j1_960 : Segment 960 40 := join j0_960 j0_980
private theorem j2_0 : Segment 0 80 := join j1_0 j1_40
private theorem j2_80 : Segment 80 80 := join j1_80 j1_120
private theorem j2_160 : Segment 160 80 := join j1_160 j1_200
private theorem j2_240 : Segment 240 80 := join j1_240 j1_280
private theorem j2_320 : Segment 320 80 := join j1_320 j1_360
private theorem j2_400 : Segment 400 80 := join j1_400 j1_440
private theorem j2_480 : Segment 480 80 := join j1_480 j1_520
private theorem j2_560 : Segment 560 80 := join j1_560 j1_600
private theorem j2_640 : Segment 640 80 := join j1_640 j1_680
private theorem j2_720 : Segment 720 80 := join j1_720 j1_760
private theorem j2_800 : Segment 800 80 := join j1_800 j1_840
private theorem j2_880 : Segment 880 80 := join j1_880 j1_920
private theorem j2_960 : Segment 960 51 := join j1_960 j0_1000
private theorem j3_0 : Segment 0 160 := join j2_0 j2_80
private theorem j3_160 : Segment 160 160 := join j2_160 j2_240
private theorem j3_320 : Segment 320 160 := join j2_320 j2_400
private theorem j3_480 : Segment 480 160 := join j2_480 j2_560
private theorem j3_640 : Segment 640 160 := join j2_640 j2_720
private theorem j3_800 : Segment 800 160 := join j2_800 j2_880
private theorem j4_0 : Segment 0 320 := join j3_0 j3_160
private theorem j4_320 : Segment 320 320 := join j3_320 j3_480
private theorem j4_640 : Segment 640 320 := join j3_640 j3_800
private theorem j5_0 : Segment 0 640 := join j4_0 j4_320
private theorem j5_640 : Segment 640 371 := join j4_640 j2_960
private theorem j6_0 : Segment 0 1011 := join j5_0 j5_640

/-- No smaller cube base works at 50, even when zero is permitted. -/
theorem sharp (x y z : Nat) (h : y ^ 3 = x ^ 4 + z ^ 2 + 50) : 1011 ≤ y :=
  lower j6_0 x y z h

theorem attained : (1011 : Nat)^3 = 78^4 + 31565^2 + 50 := by decide

#print axioms sharp
#print axioms attained
end A266004Sharp

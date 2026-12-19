import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2854part3 : blocks chiPrefix (fun q => (q : Int)) 2854 2758 286 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2854 2758 286 9 2855 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2854 2749 2855 (by decide)) (by decide)
theorem RRow2854part2 : blocks chiPrefix (fun q => (q : Int)) 2854 2790 68 = (-38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2854 2790 68 32 286 (-39) (1) (-38)
    (by decide) (by decide) (by decide) (RRow2854part3) (by decide)
theorem RRow2854part1 : blocks chiPrefix (fun q => (q : Int)) 2854 2822 33 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2854 2822 33 32 68 (130) (-38) (92)
    (by decide) (by decide) (by decide) (RRow2854part2) (by decide)
theorem RRow2854part0 : blocks chiPrefix (fun q => (q : Int)) 2854 2854 1 = (3174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2854 2854 1 32 33 (3082) (92) (3174)
    (by decide) (by decide) (by decide) (RRow2854part1) (by decide)
theorem RRow2854 : checkR 2854 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2854part0]
  decide
theorem ARow2854part3 : blocks rTable aTable 2854 2758 318 = (928 : Int) := by
  exact blocks_piece rTable aTable 2854 2758 318 8 2855 (928) (0) (928)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2854 2750 2855 (by decide)) (by decide)
theorem ARow2854part2 : blocks rTable aTable 2854 2790 70 = (553 : Int) := by
  exact blocks_piece rTable aTable 2854 2790 70 32 318 (-375) (928) (553)
    (by decide) (by decide) (by decide) (ARow2854part3) (by decide)
theorem ARow2854part1 : blocks rTable aTable 2854 2822 34 = (489 : Int) := by
  exact blocks_piece rTable aTable 2854 2822 34 32 70 (-64) (553) (489)
    (by decide) (by decide) (by decide) (ARow2854part2) (by decide)
theorem ARow2854part0 : blocks rTable aTable 2854 2854 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 2854 2854 2 32 34 (-395) (489) (94)
    (by decide) (by decide) (by decide) (ARow2854part1) (by decide)
theorem ARow2854 : checkA 2854 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2854 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2854part0]
  decide
theorem RRow2844part3 : blocks chiPrefix (fun q => (q : Int)) 2844 2748 285 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2844 2748 285 9 2845 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2844 2739 2845 (by decide)) (by decide)
theorem RRow2844part2 : blocks chiPrefix (fun q => (q : Int)) 2844 2780 68 = (-39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2844 2780 68 32 285 (-32) (-7) (-39)
    (by decide) (by decide) (by decide) (RRow2844part3) (by decide)
theorem RRow2844part1 : blocks chiPrefix (fun q => (q : Int)) 2844 2812 33 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2844 2812 33 32 68 (131) (-39) (92)
    (by decide) (by decide) (by decide) (RRow2844part2) (by decide)
theorem RRow2844part0 : blocks chiPrefix (fun q => (q : Int)) 2844 2844 1 = (3164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2844 2844 1 32 33 (3072) (92) (3164)
    (by decide) (by decide) (by decide) (RRow2844part1) (by decide)
theorem RRow2844 : checkR 2844 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2844part0]
  decide
theorem ARow2844part3 : blocks rTable aTable 2844 2748 317 = (926 : Int) := by
  exact blocks_piece rTable aTable 2844 2748 317 8 2845 (926) (0) (926)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2844 2740 2845 (by decide)) (by decide)
theorem ARow2844part2 : blocks rTable aTable 2844 2780 70 = (555 : Int) := by
  exact blocks_piece rTable aTable 2844 2780 70 32 317 (-371) (926) (555)
    (by decide) (by decide) (by decide) (ARow2844part3) (by decide)
theorem ARow2844part1 : blocks rTable aTable 2844 2812 34 = (479 : Int) := by
  exact blocks_piece rTable aTable 2844 2812 34 32 70 (-76) (555) (479)
    (by decide) (by decide) (by decide) (ARow2844part2) (by decide)
theorem ARow2844part0 : blocks rTable aTable 2844 2844 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2844 2844 2 32 34 (-379) (479) (100)
    (by decide) (by decide) (by decide) (ARow2844part1) (by decide)
theorem ARow2844 : checkA 2844 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2844 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2844part0]
  decide
theorem RRow2834part3 : blocks chiPrefix (fun q => (q : Int)) 2834 2738 284 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2834 2738 284 9 2835 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2834 2729 2835 (by decide)) (by decide)
theorem RRow2834part2 : blocks chiPrefix (fun q => (q : Int)) 2834 2770 68 = (-39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2834 2770 68 32 284 (-30) (-9) (-39)
    (by decide) (by decide) (by decide) (RRow2834part3) (by decide)
theorem RRow2834part1 : blocks chiPrefix (fun q => (q : Int)) 2834 2802 33 = (90 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2834 2802 33 32 68 (129) (-39) (90)
    (by decide) (by decide) (by decide) (RRow2834part2) (by decide)
theorem RRow2834part0 : blocks chiPrefix (fun q => (q : Int)) 2834 2834 1 = (3150 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2834 2834 1 32 33 (3060) (90) (3150)
    (by decide) (by decide) (by decide) (RRow2834part1) (by decide)
theorem RRow2834 : checkR 2834 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2834part0]
  decide
theorem ARow2834part3 : blocks rTable aTable 2834 2738 315 = (924 : Int) := by
  exact blocks_piece rTable aTable 2834 2738 315 8 2835 (924) (0) (924)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2834 2730 2835 (by decide)) (by decide)
theorem ARow2834part2 : blocks rTable aTable 2834 2770 70 = (545 : Int) := by
  exact blocks_piece rTable aTable 2834 2770 70 32 315 (-379) (924) (545)
    (by decide) (by decide) (by decide) (ARow2834part3) (by decide)
theorem ARow2834part1 : blocks rTable aTable 2834 2802 34 = (485 : Int) := by
  exact blocks_piece rTable aTable 2834 2802 34 32 70 (-60) (545) (485)
    (by decide) (by decide) (by decide) (ARow2834part2) (by decide)
theorem ARow2834part0 : blocks rTable aTable 2834 2834 2 = (110 : Int) := by
  exact blocks_piece rTable aTable 2834 2834 2 32 34 (-375) (485) (110)
    (by decide) (by decide) (by decide) (ARow2834part1) (by decide)
theorem ARow2834 : checkA 2834 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2834 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2834part0]
  decide
theorem RRow2823part3 : blocks chiPrefix (fun q => (q : Int)) 2823 2727 283 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2823 2727 283 9 2824 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2823 2718 2824 (by decide)) (by decide)
theorem RRow2823part2 : blocks chiPrefix (fun q => (q : Int)) 2823 2759 68 = (-38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2823 2759 68 32 283 (-39) (1) (-38)
    (by decide) (by decide) (by decide) (RRow2823part3) (by decide)
theorem RRow2823part1 : blocks chiPrefix (fun q => (q : Int)) 2823 2791 33 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2823 2791 33 32 68 (127) (-38) (89)
    (by decide) (by decide) (by decide) (RRow2823part2) (by decide)
theorem RRow2823part0 : blocks chiPrefix (fun q => (q : Int)) 2823 2823 1 = (3136 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2823 2823 1 32 33 (3047) (89) (3136)
    (by decide) (by decide) (by decide) (RRow2823part1) (by decide)
theorem RRow2823 : checkR 2823 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2823part0]
  decide
theorem ARow2823part3 : blocks rTable aTable 2823 2727 314 = (916 : Int) := by
  exact blocks_piece rTable aTable 2823 2727 314 8 2824 (916) (0) (916)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2823 2719 2824 (by decide)) (by decide)
theorem ARow2823part2 : blocks rTable aTable 2823 2759 69 = (539 : Int) := by
  exact blocks_piece rTable aTable 2823 2759 69 32 314 (-377) (916) (539)
    (by decide) (by decide) (by decide) (ARow2823part3) (by decide)
theorem ARow2823part1 : blocks rTable aTable 2823 2791 34 = (487 : Int) := by
  exact blocks_piece rTable aTable 2823 2791 34 32 69 (-52) (539) (487)
    (by decide) (by decide) (by decide) (ARow2823part2) (by decide)
theorem ARow2823part0 : blocks rTable aTable 2823 2823 2 = (120 : Int) := by
  exact blocks_piece rTable aTable 2823 2823 2 32 34 (-367) (487) (120)
    (by decide) (by decide) (by decide) (ARow2823part1) (by decide)
theorem ARow2823 : checkA 2823 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2823 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2823part0]
  decide
theorem RRow2813part3 : blocks chiPrefix (fun q => (q : Int)) 2813 2717 282 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2813 2717 282 9 2814 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2813 2708 2814 (by decide)) (by decide)
theorem RRow2813part2 : blocks chiPrefix (fun q => (q : Int)) 2813 2749 67 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2813 2749 67 32 282 (-2) (-2) (-4)
    (by decide) (by decide) (by decide) (RRow2813part3) (by decide)
theorem RRow2813part1 : blocks chiPrefix (fun q => (q : Int)) 2813 2781 33 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2813 2781 33 32 67 (86) (-4) (82)
    (by decide) (by decide) (by decide) (RRow2813part2) (by decide)
theorem RRow2813part0 : blocks chiPrefix (fun q => (q : Int)) 2813 2813 1 = (3120 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2813 2813 1 32 33 (3038) (82) (3120)
    (by decide) (by decide) (by decide) (RRow2813part1) (by decide)
theorem RRow2813 : checkR 2813 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2813part0]
  decide
theorem ARow2813part3 : blocks rTable aTable 2813 2717 313 = (916 : Int) := by
  exact blocks_piece rTable aTable 2813 2717 313 8 2814 (916) (0) (916)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2813 2709 2814 (by decide)) (by decide)
theorem ARow2813part2 : blocks rTable aTable 2813 2749 69 = (533 : Int) := by
  exact blocks_piece rTable aTable 2813 2749 69 32 313 (-383) (916) (533)
    (by decide) (by decide) (by decide) (ARow2813part3) (by decide)
theorem ARow2813part1 : blocks rTable aTable 2813 2781 34 = (485 : Int) := by
  exact blocks_piece rTable aTable 2813 2781 34 32 69 (-48) (533) (485)
    (by decide) (by decide) (by decide) (ARow2813part2) (by decide)
theorem ARow2813part0 : blocks rTable aTable 2813 2813 2 = (108 : Int) := by
  exact blocks_piece rTable aTable 2813 2813 2 32 34 (-377) (485) (108)
    (by decide) (by decide) (by decide) (ARow2813part1) (by decide)
theorem ARow2813 : checkA 2813 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2813 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2813part0]
  decide
theorem RRow2803part3 : blocks chiPrefix (fun q => (q : Int)) 2803 2707 312 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2803 2707 312 8 2804 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2803 2699 2804 (by decide)) (by decide)
theorem RRow2803part2 : blocks chiPrefix (fun q => (q : Int)) 2803 2739 69 = (-42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2803 2739 69 32 312 (-51) (9) (-42)
    (by decide) (by decide) (by decide) (RRow2803part3) (by decide)
theorem RRow2803part1 : blocks chiPrefix (fun q => (q : Int)) 2803 2771 33 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2803 2771 33 32 69 (130) (-42) (88)
    (by decide) (by decide) (by decide) (RRow2803part2) (by decide)
theorem RRow2803part0 : blocks chiPrefix (fun q => (q : Int)) 2803 2803 1 = (3115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2803 2803 1 32 33 (3027) (88) (3115)
    (by decide) (by decide) (by decide) (RRow2803part1) (by decide)
theorem RRow2803 : checkR 2803 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2803part0]
  decide
theorem ARow2803part3 : blocks rTable aTable 2803 2707 351 = (915 : Int) := by
  exact blocks_piece rTable aTable 2803 2707 351 7 2804 (915) (0) (915)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2803 2700 2804 (by decide)) (by decide)
theorem ARow2803part2 : blocks rTable aTable 2803 2739 71 = (532 : Int) := by
  exact blocks_piece rTable aTable 2803 2739 71 32 351 (-383) (915) (532)
    (by decide) (by decide) (by decide) (ARow2803part3) (by decide)
theorem ARow2803part1 : blocks rTable aTable 2803 2771 34 = (484 : Int) := by
  exact blocks_piece rTable aTable 2803 2771 34 32 71 (-48) (532) (484)
    (by decide) (by decide) (by decide) (ARow2803part2) (by decide)
theorem ARow2803part0 : blocks rTable aTable 2803 2803 2 = (111 : Int) := by
  exact blocks_piece rTable aTable 2803 2803 2 32 34 (-373) (484) (111)
    (by decide) (by decide) (by decide) (ARow2803part1) (by decide)
theorem ARow2803 : checkA 2803 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2803 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2803part0]
  decide
theorem RRow2793part3 : blocks chiPrefix (fun q => (q : Int)) 2793 2697 311 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2793 2697 311 8 2794 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2793 2689 2794 (by decide)) (by decide)
theorem RRow2793part2 : blocks chiPrefix (fun q => (q : Int)) 2793 2729 69 = (-39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2793 2729 69 32 311 (-40) (1) (-39)
    (by decide) (by decide) (by decide) (RRow2793part3) (by decide)
theorem RRow2793part1 : blocks chiPrefix (fun q => (q : Int)) 2793 2761 33 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2793 2761 33 32 69 (127) (-39) (88)
    (by decide) (by decide) (by decide) (RRow2793part2) (by decide)
theorem RRow2793part0 : blocks chiPrefix (fun q => (q : Int)) 2793 2793 1 = (3103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2793 2793 1 32 33 (3015) (88) (3103)
    (by decide) (by decide) (by decide) (RRow2793part1) (by decide)
theorem RRow2793 : checkR 2793 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2793part0]
  decide
theorem ARow2793part3 : blocks rTable aTable 2793 2697 350 = (907 : Int) := by
  exact blocks_piece rTable aTable 2793 2697 350 7 2794 (907) (0) (907)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2793 2690 2794 (by decide)) (by decide)
theorem ARow2793part2 : blocks rTable aTable 2793 2729 70 = (528 : Int) := by
  exact blocks_piece rTable aTable 2793 2729 70 32 350 (-379) (907) (528)
    (by decide) (by decide) (by decide) (ARow2793part3) (by decide)
theorem ARow2793part1 : blocks rTable aTable 2793 2761 34 = (480 : Int) := by
  exact blocks_piece rTable aTable 2793 2761 34 32 70 (-48) (528) (480)
    (by decide) (by decide) (by decide) (ARow2793part2) (by decide)
theorem ARow2793part0 : blocks rTable aTable 2793 2793 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 2793 2793 2 32 34 (-373) (480) (107)
    (by decide) (by decide) (by decide) (ARow2793part1) (by decide)
theorem ARow2793 : checkA 2793 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2793 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2793part0]
  decide
theorem RRow2783part3 : blocks chiPrefix (fun q => (q : Int)) 2783 2687 310 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2783 2687 310 8 2784 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2783 2679 2784 (by decide)) (by decide)
theorem RRow2783part2 : blocks chiPrefix (fun q => (q : Int)) 2783 2719 68 = (-40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2783 2719 68 32 310 (-37) (-3) (-40)
    (by decide) (by decide) (by decide) (RRow2783part3) (by decide)
theorem RRow2783part1 : blocks chiPrefix (fun q => (q : Int)) 2783 2751 33 = (85 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2783 2751 33 32 68 (125) (-40) (85)
    (by decide) (by decide) (by decide) (RRow2783part2) (by decide)
theorem RRow2783part0 : blocks chiPrefix (fun q => (q : Int)) 2783 2783 1 = (3091 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2783 2783 1 32 33 (3006) (85) (3091)
    (by decide) (by decide) (by decide) (RRow2783part1) (by decide)
theorem RRow2783 : checkR 2783 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2783part0]
  decide
theorem ARow2783part3 : blocks rTable aTable 2783 2687 348 = (903 : Int) := by
  exact blocks_piece rTable aTable 2783 2687 348 7 2784 (903) (0) (903)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2783 2680 2784 (by decide)) (by decide)
theorem ARow2783part2 : blocks rTable aTable 2783 2719 70 = (528 : Int) := by
  exact blocks_piece rTable aTable 2783 2719 70 32 348 (-375) (903) (528)
    (by decide) (by decide) (by decide) (ARow2783part3) (by decide)
theorem ARow2783part1 : blocks rTable aTable 2783 2751 34 = (484 : Int) := by
  exact blocks_piece rTable aTable 2783 2751 34 32 70 (-44) (528) (484)
    (by decide) (by decide) (by decide) (ARow2783part2) (by decide)
theorem ARow2783part0 : blocks rTable aTable 2783 2783 2 = (111 : Int) := by
  exact blocks_piece rTable aTable 2783 2783 2 32 34 (-373) (484) (111)
    (by decide) (by decide) (by decide) (ARow2783part1) (by decide)
theorem ARow2783 : checkA 2783 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2783 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2783part0]
  decide
theorem RRow2773part3 : blocks chiPrefix (fun q => (q : Int)) 2773 2677 309 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2773 2677 309 8 2774 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2773 2669 2774 (by decide)) (by decide)
theorem RRow2773part2 : blocks chiPrefix (fun q => (q : Int)) 2773 2709 68 = (-37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2773 2709 68 32 309 (-31) (-6) (-37)
    (by decide) (by decide) (by decide) (RRow2773part3) (by decide)
theorem RRow2773part1 : blocks chiPrefix (fun q => (q : Int)) 2773 2741 33 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2773 2741 33 32 68 (126) (-37) (89)
    (by decide) (by decide) (by decide) (RRow2773part2) (by decide)
theorem RRow2773part0 : blocks chiPrefix (fun q => (q : Int)) 2773 2773 1 = (3083 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2773 2773 1 32 33 (2994) (89) (3083)
    (by decide) (by decide) (by decide) (RRow2773part1) (by decide)
theorem RRow2773 : checkR 2773 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2773part0]
  decide
theorem ARow2773part3 : blocks rTable aTable 2773 2677 347 = (901 : Int) := by
  exact blocks_piece rTable aTable 2773 2677 347 7 2774 (901) (0) (901)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2773 2670 2774 (by decide)) (by decide)
theorem ARow2773part2 : blocks rTable aTable 2773 2709 70 = (526 : Int) := by
  exact blocks_piece rTable aTable 2773 2709 70 32 347 (-375) (901) (526)
    (by decide) (by decide) (by decide) (ARow2773part3) (by decide)
theorem ARow2773part1 : blocks rTable aTable 2773 2741 34 = (486 : Int) := by
  exact blocks_piece rTable aTable 2773 2741 34 32 70 (-40) (526) (486)
    (by decide) (by decide) (by decide) (ARow2773part2) (by decide)
theorem ARow2773part0 : blocks rTable aTable 2773 2773 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 2773 2773 2 32 34 (-379) (486) (107)
    (by decide) (by decide) (by decide) (ARow2773part1) (by decide)
theorem ARow2773 : checkA 2773 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2773 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2773part0]
  decide
theorem RRow2763part3 : blocks chiPrefix (fun q => (q : Int)) 2763 2667 308 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2763 2667 308 8 2764 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2763 2659 2764 (by decide)) (by decide)
theorem RRow2763part2 : blocks chiPrefix (fun q => (q : Int)) 2763 2699 68 = (-33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2763 2699 68 32 308 (-26) (-7) (-33)
    (by decide) (by decide) (by decide) (RRow2763part3) (by decide)
theorem RRow2763part1 : blocks chiPrefix (fun q => (q : Int)) 2763 2731 33 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2763 2731 33 32 68 (126) (-33) (93)
    (by decide) (by decide) (by decide) (RRow2763part2) (by decide)
theorem RRow2763part0 : blocks chiPrefix (fun q => (q : Int)) 2763 2763 1 = (3077 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2763 2763 1 32 33 (2984) (93) (3077)
    (by decide) (by decide) (by decide) (RRow2763part1) (by decide)
theorem RRow2763 : checkR 2763 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2763part0]
  decide
theorem ARow2763part3 : blocks rTable aTable 2763 2667 346 = (895 : Int) := by
  exact blocks_piece rTable aTable 2763 2667 346 7 2764 (895) (0) (895)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2763 2660 2764 (by decide)) (by decide)
theorem ARow2763part2 : blocks rTable aTable 2763 2699 70 = (524 : Int) := by
  exact blocks_piece rTable aTable 2763 2699 70 32 346 (-371) (895) (524)
    (by decide) (by decide) (by decide) (ARow2763part3) (by decide)
theorem ARow2763part1 : blocks rTable aTable 2763 2731 34 = (484 : Int) := by
  exact blocks_piece rTable aTable 2763 2731 34 32 70 (-40) (524) (484)
    (by decide) (by decide) (by decide) (ARow2763part2) (by decide)
theorem ARow2763part0 : blocks rTable aTable 2763 2763 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 2763 2763 2 32 34 (-375) (484) (109)
    (by decide) (by decide) (by decide) (ARow2763part1) (by decide)
theorem ARow2763 : checkA 2763 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2763 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2763part0]
  decide
theorem RRow2754part3 : blocks chiPrefix (fun q => (q : Int)) 2754 2658 345 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2754 2658 345 7 2755 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2754 2651 2755 (by decide)) (by decide)
theorem RRow2754part2 : blocks chiPrefix (fun q => (q : Int)) 2754 2690 69 = (-37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2754 2690 69 32 345 (-44) (7) (-37)
    (by decide) (by decide) (by decide) (RRow2754part3) (by decide)
theorem RRow2754part1 : blocks chiPrefix (fun q => (q : Int)) 2754 2722 33 = (90 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2754 2722 33 32 69 (127) (-37) (90)
    (by decide) (by decide) (by decide) (RRow2754part2) (by decide)
theorem RRow2754part0 : blocks chiPrefix (fun q => (q : Int)) 2754 2754 1 = (3067 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2754 2754 1 32 33 (2977) (90) (3067)
    (by decide) (by decide) (by decide) (RRow2754part1) (by decide)
theorem RRow2754 : checkR 2754 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2754part0]
  decide
theorem ARow2754part3 : blocks rTable aTable 2754 2658 394 = (841 : Int) := by
  exact blocks_piece rTable aTable 2754 2658 394 6 2755 (841) (0) (841)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2754 2652 2755 (by decide)) (by decide)
theorem ARow2754part2 : blocks rTable aTable 2754 2690 71 = (520 : Int) := by
  exact blocks_piece rTable aTable 2754 2690 71 32 394 (-321) (841) (520)
    (by decide) (by decide) (by decide) (ARow2754part3) (by decide)
theorem ARow2754part1 : blocks rTable aTable 2754 2722 34 = (480 : Int) := by
  exact blocks_piece rTable aTable 2754 2722 34 32 71 (-40) (520) (480)
    (by decide) (by decide) (by decide) (ARow2754part2) (by decide)
theorem ARow2754part0 : blocks rTable aTable 2754 2754 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 2754 2754 2 32 34 (-373) (480) (107)
    (by decide) (by decide) (by decide) (ARow2754part1) (by decide)
theorem ARow2754 : checkA 2754 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2754 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2754part0]
  decide
theorem RRow2744part3 : blocks chiPrefix (fun q => (q : Int)) 2744 2648 344 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2744 2648 344 7 2745 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2744 2641 2745 (by decide)) (by decide)
theorem RRow2744part2 : blocks chiPrefix (fun q => (q : Int)) 2744 2680 69 = (-39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2744 2680 69 32 344 (-46) (7) (-39)
    (by decide) (by decide) (by decide) (RRow2744part3) (by decide)
theorem RRow2744part1 : blocks chiPrefix (fun q => (q : Int)) 2744 2712 33 = (87 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2744 2712 33 32 69 (126) (-39) (87)
    (by decide) (by decide) (by decide) (RRow2744part2) (by decide)
theorem RRow2744part0 : blocks chiPrefix (fun q => (q : Int)) 2744 2744 1 = (3049 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2744 2744 1 32 33 (2962) (87) (3049)
    (by decide) (by decide) (by decide) (RRow2744part1) (by decide)
theorem RRow2744 : checkR 2744 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2744part0]
  decide
theorem ARow2744part3 : blocks rTable aTable 2744 2648 393 = (837 : Int) := by
  exact blocks_piece rTable aTable 2744 2648 393 6 2745 (837) (0) (837)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2744 2642 2745 (by decide)) (by decide)
theorem ARow2744part2 : blocks rTable aTable 2744 2680 71 = (530 : Int) := by
  exact blocks_piece rTable aTable 2744 2680 71 32 393 (-307) (837) (530)
    (by decide) (by decide) (by decide) (ARow2744part3) (by decide)
theorem ARow2744part1 : blocks rTable aTable 2744 2712 34 = (456 : Int) := by
  exact blocks_piece rTable aTable 2744 2712 34 32 71 (-74) (530) (456)
    (by decide) (by decide) (by decide) (ARow2744part2) (by decide)
theorem ARow2744part0 : blocks rTable aTable 2744 2744 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 2744 2744 2 32 34 (-339) (456) (117)
    (by decide) (by decide) (by decide) (ARow2744part1) (by decide)
theorem ARow2744 : checkA 2744 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2744 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2744part0]
  decide
theorem RRow2734part3 : blocks chiPrefix (fun q => (q : Int)) 2734 2638 342 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2734 2638 342 7 2735 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2734 2631 2735 (by decide)) (by decide)
theorem RRow2734part2 : blocks chiPrefix (fun q => (q : Int)) 2734 2670 69 = (-45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2734 2670 69 32 342 (-43) (-2) (-45)
    (by decide) (by decide) (by decide) (RRow2734part3) (by decide)
theorem RRow2734part1 : blocks chiPrefix (fun q => (q : Int)) 2734 2702 33 = (79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2734 2702 33 32 69 (124) (-45) (79)
    (by decide) (by decide) (by decide) (RRow2734part2) (by decide)
theorem RRow2734part0 : blocks chiPrefix (fun q => (q : Int)) 2734 2734 1 = (3030 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2734 2734 1 32 33 (2951) (79) (3030)
    (by decide) (by decide) (by decide) (RRow2734part1) (by decide)
theorem RRow2734 : checkR 2734 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2734part0]
  decide
theorem ARow2734part3 : blocks rTable aTable 2734 2638 391 = (832 : Int) := by
  exact blocks_piece rTable aTable 2734 2638 391 6 2735 (832) (0) (832)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2734 2632 2735 (by decide)) (by decide)
theorem ARow2734part2 : blocks rTable aTable 2734 2670 71 = (518 : Int) := by
  exact blocks_piece rTable aTable 2734 2670 71 32 391 (-314) (832) (518)
    (by decide) (by decide) (by decide) (ARow2734part3) (by decide)
theorem ARow2734part1 : blocks rTable aTable 2734 2702 34 = (456 : Int) := by
  exact blocks_piece rTable aTable 2734 2702 34 32 71 (-62) (518) (456)
    (by decide) (by decide) (by decide) (ARow2734part2) (by decide)
theorem ARow2734part0 : blocks rTable aTable 2734 2734 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2734 2734 2 32 34 (-356) (456) (100)
    (by decide) (by decide) (by decide) (ARow2734part1) (by decide)
theorem ARow2734 : checkA 2734 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2734 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2734part0]
  decide
theorem RRow2725part3 : blocks chiPrefix (fun q => (q : Int)) 2725 2629 341 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2725 2629 341 7 2726 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2725 2622 2726 (by decide)) (by decide)
theorem RRow2725part2 : blocks chiPrefix (fun q => (q : Int)) 2725 2661 69 = (-43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2725 2661 69 32 341 (-37) (-6) (-43)
    (by decide) (by decide) (by decide) (RRow2725part3) (by decide)
theorem RRow2725part1 : blocks chiPrefix (fun q => (q : Int)) 2725 2693 33 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2725 2693 33 32 69 (124) (-43) (81)
    (by decide) (by decide) (by decide) (RRow2725part2) (by decide)
theorem RRow2725part0 : blocks chiPrefix (fun q => (q : Int)) 2725 2725 1 = (3024 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2725 2725 1 32 33 (2943) (81) (3024)
    (by decide) (by decide) (by decide) (RRow2725part1) (by decide)
theorem RRow2725 : checkR 2725 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2725part0]
  decide
theorem ARow2725part3 : blocks rTable aTable 2725 2629 390 = (826 : Int) := by
  exact blocks_piece rTable aTable 2725 2629 390 6 2726 (826) (0) (826)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2725 2623 2726 (by decide)) (by decide)
theorem ARow2725part2 : blocks rTable aTable 2725 2661 70 = (512 : Int) := by
  exact blocks_piece rTable aTable 2725 2661 70 32 390 (-314) (826) (512)
    (by decide) (by decide) (by decide) (ARow2725part3) (by decide)
theorem ARow2725part1 : blocks rTable aTable 2725 2693 34 = (450 : Int) := by
  exact blocks_piece rTable aTable 2725 2693 34 32 70 (-62) (512) (450)
    (by decide) (by decide) (by decide) (ARow2725part2) (by decide)
theorem ARow2725part0 : blocks rTable aTable 2725 2725 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 2725 2725 2 32 34 (-356) (450) (94)
    (by decide) (by decide) (by decide) (ARow2725part1) (by decide)
theorem ARow2725 : checkA 2725 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2725 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2725part0]
  decide
theorem RRow2715part3 : blocks chiPrefix (fun q => (q : Int)) 2715 2619 340 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2715 2619 340 7 2716 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2715 2612 2716 (by decide)) (by decide)
theorem RRow2715part2 : blocks chiPrefix (fun q => (q : Int)) 2715 2651 68 = (-40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2715 2651 68 32 340 (-35) (-5) (-40)
    (by decide) (by decide) (by decide) (RRow2715part3) (by decide)
theorem RRow2715part1 : blocks chiPrefix (fun q => (q : Int)) 2715 2683 33 = (84 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2715 2683 33 32 68 (124) (-40) (84)
    (by decide) (by decide) (by decide) (RRow2715part2) (by decide)
theorem RRow2715part0 : blocks chiPrefix (fun q => (q : Int)) 2715 2715 1 = (3014 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2715 2715 1 32 33 (2930) (84) (3014)
    (by decide) (by decide) (by decide) (RRow2715part1) (by decide)
theorem RRow2715 : checkR 2715 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2715part0]
  decide
theorem ARow2715part3 : blocks rTable aTable 2715 2619 388 = (824 : Int) := by
  exact blocks_piece rTable aTable 2715 2619 388 6 2716 (824) (0) (824)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2715 2613 2716 (by decide)) (by decide)
theorem ARow2715part2 : blocks rTable aTable 2715 2651 70 = (512 : Int) := by
  exact blocks_piece rTable aTable 2715 2651 70 32 388 (-312) (824) (512)
    (by decide) (by decide) (by decide) (ARow2715part3) (by decide)
theorem ARow2715part1 : blocks rTable aTable 2715 2683 34 = (450 : Int) := by
  exact blocks_piece rTable aTable 2715 2683 34 32 70 (-62) (512) (450)
    (by decide) (by decide) (by decide) (ARow2715part2) (by decide)
theorem ARow2715part0 : blocks rTable aTable 2715 2715 2 = (104 : Int) := by
  exact blocks_piece rTable aTable 2715 2715 2 32 34 (-346) (450) (104)
    (by decide) (by decide) (by decide) (ARow2715part1) (by decide)
theorem ARow2715 : checkA 2715 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2715 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2715part0]
  decide
theorem RRow2706part3 : blocks chiPrefix (fun q => (q : Int)) 2706 2610 339 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2706 2610 339 7 2707 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2706 2603 2707 (by decide)) (by decide)
theorem RRow2706part2 : blocks chiPrefix (fun q => (q : Int)) 2706 2642 68 = (-40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2706 2642 68 32 339 (-42) (2) (-40)
    (by decide) (by decide) (by decide) (RRow2706part3) (by decide)
theorem RRow2706part1 : blocks chiPrefix (fun q => (q : Int)) 2706 2674 33 = (83 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2706 2674 33 32 68 (123) (-40) (83)
    (by decide) (by decide) (by decide) (RRow2706part2) (by decide)
theorem RRow2706part0 : blocks chiPrefix (fun q => (q : Int)) 2706 2706 1 = (3006 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2706 2706 1 32 33 (2923) (83) (3006)
    (by decide) (by decide) (by decide) (RRow2706part1) (by decide)
theorem RRow2706 : checkR 2706 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2706part0]
  decide
theorem ARow2706part3 : blocks rTable aTable 2706 2610 387 = (822 : Int) := by
  exact blocks_piece rTable aTable 2706 2610 387 6 2707 (822) (0) (822)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2706 2604 2707 (by decide)) (by decide)
theorem ARow2706part2 : blocks rTable aTable 2706 2642 70 = (508 : Int) := by
  exact blocks_piece rTable aTable 2706 2642 70 32 387 (-314) (822) (508)
    (by decide) (by decide) (by decide) (ARow2706part3) (by decide)
theorem ARow2706part1 : blocks rTable aTable 2706 2674 34 = (446 : Int) := by
  exact blocks_piece rTable aTable 2706 2674 34 32 70 (-62) (508) (446)
    (by decide) (by decide) (by decide) (ARow2706part2) (by decide)
theorem ARow2706part0 : blocks rTable aTable 2706 2706 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 2706 2706 2 32 34 (-350) (446) (96)
    (by decide) (by decide) (by decide) (ARow2706part1) (by decide)
theorem ARow2706 : checkA 2706 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2706 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2706part0]
  decide
theorem RHigh17single0 : (List.range' 273 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2854 && true) = true
  simp only [RRow2854, Bool.true_and]
theorem RHigh17prefix0 : (List.range' 273 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh17single0
theorem RHigh17single1 : (List.range' 274 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2844 && true) = true
  simp only [RRow2844, Bool.true_and]
theorem RHigh17prefix1 : (List.range' 273 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 1 1 RHigh17prefix0 RHigh17single1
theorem RHigh17single2 : (List.range' 275 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2834 && true) = true
  simp only [RRow2834, Bool.true_and]
theorem RHigh17prefix2 : (List.range' 273 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 2 1 RHigh17prefix1 RHigh17single2
theorem RHigh17single3 : (List.range' 276 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2823 && true) = true
  simp only [RRow2823, Bool.true_and]
theorem RHigh17prefix3 : (List.range' 273 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 3 1 RHigh17prefix2 RHigh17single3
theorem RHigh17single4 : (List.range' 277 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2813 && true) = true
  simp only [RRow2813, Bool.true_and]
theorem RHigh17prefix4 : (List.range' 273 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 4 1 RHigh17prefix3 RHigh17single4
theorem RHigh17single5 : (List.range' 278 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2803 && true) = true
  simp only [RRow2803, Bool.true_and]
theorem RHigh17prefix5 : (List.range' 273 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 5 1 RHigh17prefix4 RHigh17single5
theorem RHigh17single6 : (List.range' 279 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2793 && true) = true
  simp only [RRow2793, Bool.true_and]
theorem RHigh17prefix6 : (List.range' 273 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 6 1 RHigh17prefix5 RHigh17single6
theorem RHigh17single7 : (List.range' 280 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2783 && true) = true
  simp only [RRow2783, Bool.true_and]
theorem RHigh17prefix7 : (List.range' 273 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 7 1 RHigh17prefix6 RHigh17single7
theorem RHigh17single8 : (List.range' 281 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2773 && true) = true
  simp only [RRow2773, Bool.true_and]
theorem RHigh17prefix8 : (List.range' 273 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 8 1 RHigh17prefix7 RHigh17single8
theorem RHigh17single9 : (List.range' 282 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2763 && true) = true
  simp only [RRow2763, Bool.true_and]
theorem RHigh17prefix9 : (List.range' 273 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 9 1 RHigh17prefix8 RHigh17single9
theorem RHigh17single10 : (List.range' 283 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2754 && true) = true
  simp only [RRow2754, Bool.true_and]
theorem RHigh17prefix10 : (List.range' 273 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 10 1 RHigh17prefix9 RHigh17single10
theorem RHigh17single11 : (List.range' 284 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2744 && true) = true
  simp only [RRow2744, Bool.true_and]
theorem RHigh17prefix11 : (List.range' 273 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 11 1 RHigh17prefix10 RHigh17single11
theorem RHigh17single12 : (List.range' 285 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2734 && true) = true
  simp only [RRow2734, Bool.true_and]
theorem RHigh17prefix12 : (List.range' 273 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 12 1 RHigh17prefix11 RHigh17single12
theorem RHigh17single13 : (List.range' 286 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2725 && true) = true
  simp only [RRow2725, Bool.true_and]
theorem RHigh17prefix13 : (List.range' 273 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 13 1 RHigh17prefix12 RHigh17single13
theorem RHigh17single14 : (List.range' 287 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2715 && true) = true
  simp only [RRow2715, Bool.true_and]
theorem RHigh17prefix14 : (List.range' 273 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 14 1 RHigh17prefix13 RHigh17single14
theorem RHigh17single15 : (List.range' 288 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2706 && true) = true
  simp only [RRow2706, Bool.true_and]
theorem RHigh17prefix15 : (List.range' 273 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 273 15 1 RHigh17prefix14 RHigh17single15
theorem RHigh17 : (List.range' 273 16).all (fun k => checkR (limit/k)) = true := RHigh17prefix15
theorem AHigh17single0 : (List.range' 273 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2854 && true) = true
  simp only [ARow2854, Bool.true_and]
theorem AHigh17prefix0 : (List.range' 273 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh17single0
theorem AHigh17single1 : (List.range' 274 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2844 && true) = true
  simp only [ARow2844, Bool.true_and]
theorem AHigh17prefix1 : (List.range' 273 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 1 1 AHigh17prefix0 AHigh17single1
theorem AHigh17single2 : (List.range' 275 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2834 && true) = true
  simp only [ARow2834, Bool.true_and]
theorem AHigh17prefix2 : (List.range' 273 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 2 1 AHigh17prefix1 AHigh17single2
theorem AHigh17single3 : (List.range' 276 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2823 && true) = true
  simp only [ARow2823, Bool.true_and]
theorem AHigh17prefix3 : (List.range' 273 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 3 1 AHigh17prefix2 AHigh17single3
theorem AHigh17single4 : (List.range' 277 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2813 && true) = true
  simp only [ARow2813, Bool.true_and]
theorem AHigh17prefix4 : (List.range' 273 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 4 1 AHigh17prefix3 AHigh17single4
theorem AHigh17single5 : (List.range' 278 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2803 && true) = true
  simp only [ARow2803, Bool.true_and]
theorem AHigh17prefix5 : (List.range' 273 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 5 1 AHigh17prefix4 AHigh17single5
theorem AHigh17single6 : (List.range' 279 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2793 && true) = true
  simp only [ARow2793, Bool.true_and]
theorem AHigh17prefix6 : (List.range' 273 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 6 1 AHigh17prefix5 AHigh17single6
theorem AHigh17single7 : (List.range' 280 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2783 && true) = true
  simp only [ARow2783, Bool.true_and]
theorem AHigh17prefix7 : (List.range' 273 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 7 1 AHigh17prefix6 AHigh17single7
theorem AHigh17single8 : (List.range' 281 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2773 && true) = true
  simp only [ARow2773, Bool.true_and]
theorem AHigh17prefix8 : (List.range' 273 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 8 1 AHigh17prefix7 AHigh17single8
theorem AHigh17single9 : (List.range' 282 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2763 && true) = true
  simp only [ARow2763, Bool.true_and]
theorem AHigh17prefix9 : (List.range' 273 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 9 1 AHigh17prefix8 AHigh17single9
theorem AHigh17single10 : (List.range' 283 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2754 && true) = true
  simp only [ARow2754, Bool.true_and]
theorem AHigh17prefix10 : (List.range' 273 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 10 1 AHigh17prefix9 AHigh17single10
theorem AHigh17single11 : (List.range' 284 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2744 && true) = true
  simp only [ARow2744, Bool.true_and]
theorem AHigh17prefix11 : (List.range' 273 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 11 1 AHigh17prefix10 AHigh17single11
theorem AHigh17single12 : (List.range' 285 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2734 && true) = true
  simp only [ARow2734, Bool.true_and]
theorem AHigh17prefix12 : (List.range' 273 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 12 1 AHigh17prefix11 AHigh17single12
theorem AHigh17single13 : (List.range' 286 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2725 && true) = true
  simp only [ARow2725, Bool.true_and]
theorem AHigh17prefix13 : (List.range' 273 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 13 1 AHigh17prefix12 AHigh17single13
theorem AHigh17single14 : (List.range' 287 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2715 && true) = true
  simp only [ARow2715, Bool.true_and]
theorem AHigh17prefix14 : (List.range' 273 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 14 1 AHigh17prefix13 AHigh17single14
theorem AHigh17single15 : (List.range' 288 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2706 && true) = true
  simp only [ARow2706, Bool.true_and]
theorem AHigh17prefix15 : (List.range' 273 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 273 15 1 AHigh17prefix14 AHigh17single15
theorem AHigh17 : (List.range' 273 16).all (fun k => checkA (limit/k)) = true := AHigh17prefix15
end SunIdealNumeric

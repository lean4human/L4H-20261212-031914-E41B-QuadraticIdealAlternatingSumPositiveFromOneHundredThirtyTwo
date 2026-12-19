import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2696part3 : blocks chiPrefix (fun q => (q : Int)) 2696 2600 386 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2696 2600 386 6 2697 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2696 2594 2697 (by decide)) (by decide)
theorem RRow2696part2 : blocks chiPrefix (fun q => (q : Int)) 2696 2632 70 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2696 2632 70 32 386 (-4) (1) (-3)
    (by decide) (by decide) (by decide) (RRow2696part3) (by decide)
theorem RRow2696part1 : blocks chiPrefix (fun q => (q : Int)) 2696 2664 33 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2696 2664 33 32 70 (84) (-3) (81)
    (by decide) (by decide) (by decide) (RRow2696part2) (by decide)
theorem RRow2696part0 : blocks chiPrefix (fun q => (q : Int)) 2696 2696 1 = (2991 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2696 2696 1 32 33 (2910) (81) (2991)
    (by decide) (by decide) (by decide) (RRow2696part1) (by decide)
theorem RRow2696 : checkR 2696 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2696part0]
  decide
theorem ARow2696part3 : blocks rTable aTable 2696 2600 450 = (746 : Int) := by
  exact blocks_piece rTable aTable 2696 2600 450 5 2697 (746) (0) (746)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2696 2595 2697 (by decide)) (by decide)
theorem ARow2696part2 : blocks rTable aTable 2696 2632 71 = (501 : Int) := by
  exact blocks_piece rTable aTable 2696 2632 71 32 450 (-245) (746) (501)
    (by decide) (by decide) (by decide) (ARow2696part3) (by decide)
theorem ARow2696part1 : blocks rTable aTable 2696 2664 34 = (441 : Int) := by
  exact blocks_piece rTable aTable 2696 2664 34 32 71 (-60) (501) (441)
    (by decide) (by decide) (by decide) (ARow2696part2) (by decide)
theorem ARow2696part0 : blocks rTable aTable 2696 2696 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 2696 2696 2 32 34 (-336) (441) (105)
    (by decide) (by decide) (by decide) (ARow2696part1) (by decide)
theorem ARow2696 : checkA 2696 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2696 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2696part0]
  decide
theorem RRow2687part3 : blocks chiPrefix (fun q => (q : Int)) 2687 2591 384 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2687 2591 384 6 2688 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2687 2585 2688 (by decide)) (by decide)
theorem RRow2687part2 : blocks chiPrefix (fun q => (q : Int)) 2687 2623 69 = (-45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2687 2623 69 32 384 (-46) (1) (-45)
    (by decide) (by decide) (by decide) (RRow2687part3) (by decide)
theorem RRow2687part1 : blocks chiPrefix (fun q => (q : Int)) 2687 2655 33 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2687 2655 33 32 69 (123) (-45) (78)
    (by decide) (by decide) (by decide) (RRow2687part2) (by decide)
theorem RRow2687part0 : blocks chiPrefix (fun q => (q : Int)) 2687 2687 1 = (2981 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2687 2687 1 32 33 (2903) (78) (2981)
    (by decide) (by decide) (by decide) (RRow2687part1) (by decide)
theorem RRow2687 : checkR 2687 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2687part0]
  decide
theorem ARow2687part3 : blocks rTable aTable 2687 2591 448 = (742 : Int) := by
  exact blocks_piece rTable aTable 2687 2591 448 5 2688 (742) (0) (742)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2687 2586 2688 (by decide)) (by decide)
theorem ARow2687part2 : blocks rTable aTable 2687 2623 71 = (497 : Int) := by
  exact blocks_piece rTable aTable 2687 2623 71 32 448 (-245) (742) (497)
    (by decide) (by decide) (by decide) (ARow2687part3) (by decide)
theorem ARow2687part1 : blocks rTable aTable 2687 2655 34 = (437 : Int) := by
  exact blocks_piece rTable aTable 2687 2655 34 32 71 (-60) (497) (437)
    (by decide) (by decide) (by decide) (ARow2687part2) (by decide)
theorem ARow2687part0 : blocks rTable aTable 2687 2687 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 2687 2687 2 32 34 (-338) (437) (99)
    (by decide) (by decide) (by decide) (ARow2687part1) (by decide)
theorem ARow2687 : checkA 2687 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2687 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2687part0]
  decide
theorem RRow2678part3 : blocks chiPrefix (fun q => (q : Int)) 2678 2582 383 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2678 2582 383 6 2679 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2678 2576 2679 (by decide)) (by decide)
theorem RRow2678part2 : blocks chiPrefix (fun q => (q : Int)) 2678 2614 69 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2678 2614 69 32 383 (-36) (1) (-35)
    (by decide) (by decide) (by decide) (RRow2678part3) (by decide)
theorem RRow2678part1 : blocks chiPrefix (fun q => (q : Int)) 2678 2646 33 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2678 2646 33 32 69 (123) (-35) (88)
    (by decide) (by decide) (by decide) (RRow2678part2) (by decide)
theorem RRow2678part0 : blocks chiPrefix (fun q => (q : Int)) 2678 2678 1 = (2979 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2678 2678 1 32 33 (2891) (88) (2979)
    (by decide) (by decide) (by decide) (RRow2678part1) (by decide)
theorem RRow2678 : checkR 2678 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2678part0]
  decide
theorem ARow2678part3 : blocks rTable aTable 2678 2582 447 = (740 : Int) := by
  exact blocks_piece rTable aTable 2678 2582 447 5 2679 (740) (0) (740)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2678 2577 2679 (by decide)) (by decide)
theorem ARow2678part2 : blocks rTable aTable 2678 2614 71 = (495 : Int) := by
  exact blocks_piece rTable aTable 2678 2614 71 32 447 (-245) (740) (495)
    (by decide) (by decide) (by decide) (ARow2678part3) (by decide)
theorem ARow2678part1 : blocks rTable aTable 2678 2646 34 = (435 : Int) := by
  exact blocks_piece rTable aTable 2678 2646 34 32 71 (-60) (495) (435)
    (by decide) (by decide) (by decide) (ARow2678part2) (by decide)
theorem ARow2678part0 : blocks rTable aTable 2678 2678 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 2678 2678 2 32 34 (-338) (435) (97)
    (by decide) (by decide) (by decide) (ARow2678part1) (by decide)
theorem ARow2678 : checkA 2678 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2678 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2678part0]
  decide
theorem RRow2669part3 : blocks chiPrefix (fun q => (q : Int)) 2669 2573 382 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2669 2573 382 6 2670 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2669 2567 2670 (by decide)) (by decide)
theorem RRow2669part2 : blocks chiPrefix (fun q => (q : Int)) 2669 2605 69 = (-37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2669 2605 69 32 382 (-39) (2) (-37)
    (by decide) (by decide) (by decide) (RRow2669part3) (by decide)
theorem RRow2669part1 : blocks chiPrefix (fun q => (q : Int)) 2669 2637 33 = (85 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2669 2637 33 32 69 (122) (-37) (85)
    (by decide) (by decide) (by decide) (RRow2669part2) (by decide)
theorem RRow2669part0 : blocks chiPrefix (fun q => (q : Int)) 2669 2669 1 = (2965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2669 2669 1 32 33 (2880) (85) (2965)
    (by decide) (by decide) (by decide) (RRow2669part1) (by decide)
theorem RRow2669 : checkR 2669 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2669part0]
  decide
theorem ARow2669part3 : blocks rTable aTable 2669 2573 445 = (746 : Int) := by
  exact blocks_piece rTable aTable 2669 2573 445 5 2670 (746) (0) (746)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2669 2568 2670 (by decide)) (by decide)
theorem ARow2669part2 : blocks rTable aTable 2669 2605 71 = (495 : Int) := by
  exact blocks_piece rTable aTable 2669 2605 71 32 445 (-251) (746) (495)
    (by decide) (by decide) (by decide) (ARow2669part3) (by decide)
theorem ARow2669part1 : blocks rTable aTable 2669 2637 34 = (435 : Int) := by
  exact blocks_piece rTable aTable 2669 2637 34 32 71 (-60) (495) (435)
    (by decide) (by decide) (by decide) (ARow2669part2) (by decide)
theorem ARow2669part0 : blocks rTable aTable 2669 2669 2 = (111 : Int) := by
  exact blocks_piece rTable aTable 2669 2669 2 32 34 (-324) (435) (111)
    (by decide) (by decide) (by decide) (ARow2669part1) (by decide)
theorem ARow2669 : checkA 2669 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2669 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2669part0]
  decide
theorem RRow2660part3 : blocks chiPrefix (fun q => (q : Int)) 2660 2564 381 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2660 2564 381 6 2661 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2660 2558 2661 (by decide)) (by decide)
theorem RRow2660part2 : blocks chiPrefix (fun q => (q : Int)) 2660 2596 69 = (-31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2660 2596 69 32 381 (-28) (-3) (-31)
    (by decide) (by decide) (by decide) (RRow2660part3) (by decide)
theorem RRow2660part1 : blocks chiPrefix (fun q => (q : Int)) 2660 2628 33 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2660 2628 33 32 69 (120) (-31) (89)
    (by decide) (by decide) (by decide) (RRow2660part2) (by decide)
theorem RRow2660part0 : blocks chiPrefix (fun q => (q : Int)) 2660 2660 1 = (2961 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2660 2660 1 32 33 (2872) (89) (2961)
    (by decide) (by decide) (by decide) (RRow2660part1) (by decide)
theorem RRow2660 : checkR 2660 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2660part0]
  decide
theorem ARow2660part3 : blocks rTable aTable 2660 2564 444 = (746 : Int) := by
  exact blocks_piece rTable aTable 2660 2564 444 5 2661 (746) (0) (746)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2660 2559 2661 (by decide)) (by decide)
theorem ARow2660part2 : blocks rTable aTable 2660 2596 71 = (495 : Int) := by
  exact blocks_piece rTable aTable 2660 2596 71 32 444 (-251) (746) (495)
    (by decide) (by decide) (by decide) (ARow2660part3) (by decide)
theorem ARow2660part1 : blocks rTable aTable 2660 2628 34 = (435 : Int) := by
  exact blocks_piece rTable aTable 2660 2628 34 32 71 (-60) (495) (435)
    (by decide) (by decide) (by decide) (ARow2660part2) (by decide)
theorem ARow2660part0 : blocks rTable aTable 2660 2660 2 = (115 : Int) := by
  exact blocks_piece rTable aTable 2660 2660 2 32 34 (-320) (435) (115)
    (by decide) (by decide) (by decide) (ARow2660part1) (by decide)
theorem ARow2660 : checkA 2660 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2660 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2660part0]
  decide
theorem RRow2651part3 : blocks chiPrefix (fun q => (q : Int)) 2651 2555 442 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2651 2555 442 5 2652 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2651 2550 2652 (by decide)) (by decide)
theorem RRow2651part2 : blocks chiPrefix (fun q => (q : Int)) 2651 2587 70 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2651 2587 70 32 442 (5) (2) (7)
    (by decide) (by decide) (by decide) (RRow2651part3) (by decide)
theorem RRow2651part1 : blocks chiPrefix (fun q => (q : Int)) 2651 2619 33 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2651 2619 33 32 70 (81) (7) (88)
    (by decide) (by decide) (by decide) (RRow2651part2) (by decide)
theorem RRow2651part0 : blocks chiPrefix (fun q => (q : Int)) 2651 2651 1 = (2951 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2651 2651 1 32 33 (2863) (88) (2951)
    (by decide) (by decide) (by decide) (RRow2651part1) (by decide)
theorem RRow2651 : checkR 2651 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2651part0]
  decide
theorem ARow2651part3 : blocks rTable aTable 2651 2555 531 = (840 : Int) := by
  exact blocks_piece rTable aTable 2651 2555 531 4 2652 (840) (0) (840)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2651 2551 2652 (by decide)) (by decide)
theorem ARow2651part2 : blocks rTable aTable 2651 2587 72 = (491 : Int) := by
  exact blocks_piece rTable aTable 2651 2587 72 32 531 (-349) (840) (491)
    (by decide) (by decide) (by decide) (ARow2651part3) (by decide)
theorem ARow2651part1 : blocks rTable aTable 2651 2619 34 = (431 : Int) := by
  exact blocks_piece rTable aTable 2651 2619 34 32 72 (-60) (491) (431)
    (by decide) (by decide) (by decide) (ARow2651part2) (by decide)
theorem ARow2651part0 : blocks rTable aTable 2651 2651 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 2651 2651 2 32 34 (-322) (431) (109)
    (by decide) (by decide) (by decide) (ARow2651part1) (by decide)
theorem ARow2651 : checkA 2651 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2651 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2651part0]
  decide
theorem RRow2642part3 : blocks chiPrefix (fun q => (q : Int)) 2642 2546 441 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2642 2546 441 5 2643 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2642 2541 2643 (by decide)) (by decide)
theorem RRow2642part2 : blocks chiPrefix (fun q => (q : Int)) 2642 2578 70 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2642 2578 70 32 441 (-5) (4) (-1)
    (by decide) (by decide) (by decide) (RRow2642part3) (by decide)
theorem RRow2642part1 : blocks chiPrefix (fun q => (q : Int)) 2642 2610 33 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2642 2610 33 32 70 (82) (-1) (81)
    (by decide) (by decide) (by decide) (RRow2642part2) (by decide)
theorem RRow2642part0 : blocks chiPrefix (fun q => (q : Int)) 2642 2642 1 = (2933 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2642 2642 1 32 33 (2852) (81) (2933)
    (by decide) (by decide) (by decide) (RRow2642part1) (by decide)
theorem RRow2642 : checkR 2642 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2642part0]
  decide
theorem ARow2642part3 : blocks rTable aTable 2642 2546 529 = (839 : Int) := by
  exact blocks_piece rTable aTable 2642 2546 529 4 2643 (839) (0) (839)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2642 2542 2643 (by decide)) (by decide)
theorem ARow2642part2 : blocks rTable aTable 2642 2578 72 = (495 : Int) := by
  exact blocks_piece rTable aTable 2642 2578 72 32 529 (-344) (839) (495)
    (by decide) (by decide) (by decide) (ARow2642part3) (by decide)
theorem ARow2642part1 : blocks rTable aTable 2642 2610 34 = (435 : Int) := by
  exact blocks_piece rTable aTable 2642 2610 34 32 72 (-60) (495) (435)
    (by decide) (by decide) (by decide) (ARow2642part2) (by decide)
theorem ARow2642part0 : blocks rTable aTable 2642 2642 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 2642 2642 2 32 34 (-316) (435) (119)
    (by decide) (by decide) (by decide) (ARow2642part1) (by decide)
theorem ARow2642 : checkA 2642 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2642 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2642part0]
  decide
theorem RRow2633part3 : blocks chiPrefix (fun q => (q : Int)) 2633 2537 439 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2633 2537 439 5 2634 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2633 2532 2634 (by decide)) (by decide)
theorem RRow2633part2 : blocks chiPrefix (fun q => (q : Int)) 2633 2569 70 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2633 2569 70 32 439 (-1) (1) (0)
    (by decide) (by decide) (by decide) (RRow2633part3) (by decide)
theorem RRow2633part1 : blocks chiPrefix (fun q => (q : Int)) 2633 2601 33 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2633 2601 33 32 70 (82) (0) (82)
    (by decide) (by decide) (by decide) (RRow2633part2) (by decide)
theorem RRow2633part0 : blocks chiPrefix (fun q => (q : Int)) 2633 2633 1 = (2925 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2633 2633 1 32 33 (2843) (82) (2925)
    (by decide) (by decide) (by decide) (RRow2633part1) (by decide)
theorem RRow2633 : checkR 2633 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2633part0]
  decide
theorem ARow2633part3 : blocks rTable aTable 2633 2537 527 = (829 : Int) := by
  exact blocks_piece rTable aTable 2633 2537 527 4 2634 (829) (0) (829)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2633 2533 2634 (by decide)) (by decide)
theorem ARow2633part2 : blocks rTable aTable 2633 2569 72 = (493 : Int) := by
  exact blocks_piece rTable aTable 2633 2569 72 32 527 (-336) (829) (493)
    (by decide) (by decide) (by decide) (ARow2633part3) (by decide)
theorem ARow2633part1 : blocks rTable aTable 2633 2601 34 = (433 : Int) := by
  exact blocks_piece rTable aTable 2633 2601 34 32 72 (-60) (493) (433)
    (by decide) (by decide) (by decide) (ARow2633part2) (by decide)
theorem ARow2633part0 : blocks rTable aTable 2633 2633 2 = (123 : Int) := by
  exact blocks_piece rTable aTable 2633 2633 2 32 34 (-310) (433) (123)
    (by decide) (by decide) (by decide) (ARow2633part1) (by decide)
theorem ARow2633 : checkA 2633 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2633 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2633part0]
  decide
theorem RRow2624part3 : blocks chiPrefix (fun q => (q : Int)) 2624 2528 438 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2624 2528 438 5 2625 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2624 2523 2625 (by decide)) (by decide)
theorem RRow2624part2 : blocks chiPrefix (fun q => (q : Int)) 2624 2560 70 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2624 2560 70 32 438 (1) (-2) (-1)
    (by decide) (by decide) (by decide) (RRow2624part3) (by decide)
theorem RRow2624part1 : blocks chiPrefix (fun q => (q : Int)) 2624 2592 33 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2624 2592 33 32 70 (83) (-1) (82)
    (by decide) (by decide) (by decide) (RRow2624part2) (by decide)
theorem RRow2624part0 : blocks chiPrefix (fun q => (q : Int)) 2624 2624 1 = (2917 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2624 2624 1 32 33 (2835) (82) (2917)
    (by decide) (by decide) (by decide) (RRow2624part1) (by decide)
theorem RRow2624 : checkR 2624 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2624part0]
  decide
theorem ARow2624part3 : blocks rTable aTable 2624 2528 525 = (829 : Int) := by
  exact blocks_piece rTable aTable 2624 2528 525 4 2625 (829) (0) (829)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2624 2524 2625 (by decide)) (by decide)
theorem ARow2624part2 : blocks rTable aTable 2624 2560 71 = (487 : Int) := by
  exact blocks_piece rTable aTable 2624 2560 71 32 525 (-342) (829) (487)
    (by decide) (by decide) (by decide) (ARow2624part3) (by decide)
theorem ARow2624part1 : blocks rTable aTable 2624 2592 34 = (433 : Int) := by
  exact blocks_piece rTable aTable 2624 2592 34 32 71 (-54) (487) (433)
    (by decide) (by decide) (by decide) (ARow2624part2) (by decide)
theorem ARow2624part0 : blocks rTable aTable 2624 2624 2 = (115 : Int) := by
  exact blocks_piece rTable aTable 2624 2624 2 32 34 (-318) (433) (115)
    (by decide) (by decide) (by decide) (ARow2624part1) (by decide)
theorem ARow2624 : checkA 2624 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2624 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2624part0]
  decide
theorem RRow2615part3 : blocks chiPrefix (fun q => (q : Int)) 2615 2519 436 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2615 2519 436 5 2616 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2615 2514 2616 (by decide)) (by decide)
theorem RRow2615part2 : blocks chiPrefix (fun q => (q : Int)) 2615 2551 69 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2615 2551 69 32 436 (-30) (-5) (-35)
    (by decide) (by decide) (by decide) (RRow2615part3) (by decide)
theorem RRow2615part1 : blocks chiPrefix (fun q => (q : Int)) 2615 2583 33 = (84 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2615 2583 33 32 69 (119) (-35) (84)
    (by decide) (by decide) (by decide) (RRow2615part2) (by decide)
theorem RRow2615part0 : blocks chiPrefix (fun q => (q : Int)) 2615 2615 1 = (2905 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2615 2615 1 32 33 (2821) (84) (2905)
    (by decide) (by decide) (by decide) (RRow2615part1) (by decide)
theorem RRow2615 : checkR 2615 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2615part0]
  decide
theorem ARow2615part3 : blocks rTable aTable 2615 2519 524 = (827 : Int) := by
  exact blocks_piece rTable aTable 2615 2519 524 4 2616 (827) (0) (827)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2615 2515 2616 (by decide)) (by decide)
theorem ARow2615part2 : blocks rTable aTable 2615 2551 71 = (485 : Int) := by
  exact blocks_piece rTable aTable 2615 2551 71 32 524 (-342) (827) (485)
    (by decide) (by decide) (by decide) (ARow2615part3) (by decide)
theorem ARow2615part1 : blocks rTable aTable 2615 2583 34 = (431 : Int) := by
  exact blocks_piece rTable aTable 2615 2583 34 32 71 (-54) (485) (431)
    (by decide) (by decide) (by decide) (ARow2615part2) (by decide)
theorem ARow2615part0 : blocks rTable aTable 2615 2615 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 2615 2615 2 32 34 (-312) (431) (119)
    (by decide) (by decide) (by decide) (ARow2615part1) (by decide)
theorem ARow2615 : checkA 2615 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2615 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2615part0]
  decide
theorem RRow2606part3 : blocks chiPrefix (fun q => (q : Int)) 2606 2510 435 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2606 2510 435 5 2607 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2606 2505 2607 (by decide)) (by decide)
theorem RRow2606part2 : blocks chiPrefix (fun q => (q : Int)) 2606 2542 69 = (-33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2606 2542 69 32 435 (-34) (1) (-33)
    (by decide) (by decide) (by decide) (RRow2606part3) (by decide)
theorem RRow2606part1 : blocks chiPrefix (fun q => (q : Int)) 2606 2574 33 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2606 2574 33 32 69 (119) (-33) (86)
    (by decide) (by decide) (by decide) (RRow2606part2) (by decide)
theorem RRow2606part0 : blocks chiPrefix (fun q => (q : Int)) 2606 2606 1 = (2899 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2606 2606 1 32 33 (2813) (86) (2899)
    (by decide) (by decide) (by decide) (RRow2606part1) (by decide)
theorem RRow2606 : checkR 2606 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2606part0]
  decide
theorem ARow2606part3 : blocks rTable aTable 2606 2510 522 = (821 : Int) := by
  exact blocks_piece rTable aTable 2606 2510 522 4 2607 (821) (0) (821)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2606 2506 2607 (by decide)) (by decide)
theorem ARow2606part2 : blocks rTable aTable 2606 2542 71 = (481 : Int) := by
  exact blocks_piece rTable aTable 2606 2542 71 32 522 (-340) (821) (481)
    (by decide) (by decide) (by decide) (ARow2606part3) (by decide)
theorem ARow2606part1 : blocks rTable aTable 2606 2574 34 = (427 : Int) := by
  exact blocks_piece rTable aTable 2606 2574 34 32 71 (-54) (481) (427)
    (by decide) (by decide) (by decide) (ARow2606part2) (by decide)
theorem ARow2606part0 : blocks rTable aTable 2606 2606 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 2606 2606 2 32 34 (-310) (427) (117)
    (by decide) (by decide) (by decide) (ARow2606part1) (by decide)
theorem ARow2606 : checkA 2606 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2606 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2606part0]
  decide
theorem RRow2598part3 : blocks chiPrefix (fun q => (q : Int)) 2598 2502 520 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2598 2502 520 4 2599 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2598 2498 2599 (by decide)) (by decide)
theorem RRow2598part2 : blocks chiPrefix (fun q => (q : Int)) 2598 2534 71 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2598 2534 71 32 520 (-5) (5) (0)
    (by decide) (by decide) (by decide) (RRow2598part3) (by decide)
theorem RRow2598part1 : blocks chiPrefix (fun q => (q : Int)) 2598 2566 33 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2598 2566 33 32 71 (80) (0) (80)
    (by decide) (by decide) (by decide) (RRow2598part2) (by decide)
theorem RRow2598part0 : blocks chiPrefix (fun q => (q : Int)) 2598 2598 1 = (2886 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2598 2598 1 32 33 (2806) (80) (2886)
    (by decide) (by decide) (by decide) (RRow2598part1) (by decide)
theorem RRow2598 : checkR 2598 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2598part0]
  decide
theorem ARow2598part3 : blocks rTable aTable 2598 2502 650 = (967 : Int) := by
  exact blocks_piece rTable aTable 2598 2502 650 3 2599 (967) (0) (967)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2598 2499 2599 (by decide)) (by decide)
theorem ARow2598part2 : blocks rTable aTable 2598 2534 73 = (487 : Int) := by
  exact blocks_piece rTable aTable 2598 2534 73 32 650 (-480) (967) (487)
    (by decide) (by decide) (by decide) (ARow2598part3) (by decide)
theorem ARow2598part1 : blocks rTable aTable 2598 2566 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2598 2566 34 32 73 (-70) (487) (417)
    (by decide) (by decide) (by decide) (ARow2598part2) (by decide)
theorem ARow2598part0 : blocks rTable aTable 2598 2598 2 = (126 : Int) := by
  exact blocks_piece rTable aTable 2598 2598 2 32 34 (-291) (417) (126)
    (by decide) (by decide) (by decide) (ARow2598part1) (by decide)
theorem ARow2598 : checkA 2598 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2598 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2598part0]
  decide
theorem RRow2589part3 : blocks chiPrefix (fun q => (q : Int)) 2589 2493 518 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2589 2493 518 4 2590 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2589 2489 2590 (by decide)) (by decide)
theorem RRow2589part2 : blocks chiPrefix (fun q => (q : Int)) 2589 2525 70 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2589 2525 70 32 518 (-4) (-2) (-6)
    (by decide) (by decide) (by decide) (RRow2589part3) (by decide)
theorem RRow2589part1 : blocks chiPrefix (fun q => (q : Int)) 2589 2557 33 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2589 2557 33 32 70 (79) (-6) (73)
    (by decide) (by decide) (by decide) (RRow2589part2) (by decide)
theorem RRow2589part0 : blocks chiPrefix (fun q => (q : Int)) 2589 2589 1 = (2869 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2589 2589 1 32 33 (2796) (73) (2869)
    (by decide) (by decide) (by decide) (RRow2589part1) (by decide)
theorem RRow2589 : checkR 2589 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2589part0]
  decide
theorem ARow2589part3 : blocks rTable aTable 2589 2493 648 = (959 : Int) := by
  exact blocks_piece rTable aTable 2589 2493 648 3 2590 (959) (0) (959)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2589 2490 2590 (by decide)) (by decide)
theorem ARow2589part2 : blocks rTable aTable 2589 2525 72 = (480 : Int) := by
  exact blocks_piece rTable aTable 2589 2525 72 32 648 (-479) (959) (480)
    (by decide) (by decide) (by decide) (ARow2589part3) (by decide)
theorem ARow2589part1 : blocks rTable aTable 2589 2557 34 = (427 : Int) := by
  exact blocks_piece rTable aTable 2589 2557 34 32 72 (-53) (480) (427)
    (by decide) (by decide) (by decide) (ARow2589part2) (by decide)
theorem ARow2589part0 : blocks rTable aTable 2589 2589 2 = (121 : Int) := by
  exact blocks_piece rTable aTable 2589 2589 2 32 34 (-306) (427) (121)
    (by decide) (by decide) (by decide) (ARow2589part1) (by decide)
theorem ARow2589 : checkA 2589 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2589 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2589part0]
  decide
theorem RRow2580part3 : blocks chiPrefix (fun q => (q : Int)) 2580 2484 517 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2580 2484 517 4 2581 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2580 2480 2581 (by decide)) (by decide)
theorem RRow2580part2 : blocks chiPrefix (fun q => (q : Int)) 2580 2516 70 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2580 2516 70 32 517 (-1) (-2) (-3)
    (by decide) (by decide) (by decide) (RRow2580part3) (by decide)
theorem RRow2580part1 : blocks chiPrefix (fun q => (q : Int)) 2580 2548 33 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2580 2548 33 32 70 (81) (-3) (78)
    (by decide) (by decide) (by decide) (RRow2580part2) (by decide)
theorem RRow2580part0 : blocks chiPrefix (fun q => (q : Int)) 2580 2580 1 = (2863 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2580 2580 1 32 33 (2785) (78) (2863)
    (by decide) (by decide) (by decide) (RRow2580part1) (by decide)
theorem RRow2580 : checkR 2580 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2580part0]
  decide
theorem ARow2580part3 : blocks rTable aTable 2580 2484 646 = (951 : Int) := by
  exact blocks_piece rTable aTable 2580 2484 646 3 2581 (951) (0) (951)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2580 2481 2581 (by decide)) (by decide)
theorem ARow2580part2 : blocks rTable aTable 2580 2516 72 = (484 : Int) := by
  exact blocks_piece rTable aTable 2580 2516 72 32 646 (-467) (951) (484)
    (by decide) (by decide) (by decide) (ARow2580part3) (by decide)
theorem ARow2580part1 : blocks rTable aTable 2580 2548 34 = (435 : Int) := by
  exact blocks_piece rTable aTable 2580 2548 34 32 72 (-49) (484) (435)
    (by decide) (by decide) (by decide) (ARow2580part2) (by decide)
theorem ARow2580part0 : blocks rTable aTable 2580 2580 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 2580 2580 2 32 34 (-316) (435) (119)
    (by decide) (by decide) (by decide) (ARow2580part1) (by decide)
theorem ARow2580 : checkA 2580 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2580 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2580part0]
  decide
theorem RRow2572part3 : blocks chiPrefix (fun q => (q : Int)) 2572 2476 515 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2572 2476 515 4 2573 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2572 2472 2573 (by decide)) (by decide)
theorem RRow2572part2 : blocks chiPrefix (fun q => (q : Int)) 2572 2508 70 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2572 2508 70 32 515 (-5) (2) (-3)
    (by decide) (by decide) (by decide) (RRow2572part3) (by decide)
theorem RRow2572part1 : blocks chiPrefix (fun q => (q : Int)) 2572 2540 33 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2572 2540 33 32 70 (80) (-3) (77)
    (by decide) (by decide) (by decide) (RRow2572part2) (by decide)
theorem RRow2572part0 : blocks chiPrefix (fun q => (q : Int)) 2572 2572 1 = (2855 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2572 2572 1 32 33 (2778) (77) (2855)
    (by decide) (by decide) (by decide) (RRow2572part1) (by decide)
theorem RRow2572 : checkR 2572 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2572part0]
  decide
theorem ARow2572part3 : blocks rTable aTable 2572 2476 644 = (949 : Int) := by
  exact blocks_piece rTable aTable 2572 2476 644 3 2573 (949) (0) (949)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2572 2473 2573 (by decide)) (by decide)
theorem ARow2572part2 : blocks rTable aTable 2572 2508 72 = (482 : Int) := by
  exact blocks_piece rTable aTable 2572 2508 72 32 644 (-467) (949) (482)
    (by decide) (by decide) (by decide) (ARow2572part3) (by decide)
theorem ARow2572part1 : blocks rTable aTable 2572 2540 34 = (433 : Int) := by
  exact blocks_piece rTable aTable 2572 2540 34 32 72 (-49) (482) (433)
    (by decide) (by decide) (by decide) (ARow2572part2) (by decide)
theorem ARow2572part0 : blocks rTable aTable 2572 2572 2 = (123 : Int) := by
  exact blocks_piece rTable aTable 2572 2572 2 32 34 (-310) (433) (123)
    (by decide) (by decide) (by decide) (ARow2572part1) (by decide)
theorem ARow2572 : checkA 2572 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2572 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2572part0]
  decide
theorem RRow2563part3 : blocks chiPrefix (fun q => (q : Int)) 2563 2467 513 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2563 2467 513 4 2564 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2563 2463 2564 (by decide)) (by decide)
theorem RRow2563part2 : blocks chiPrefix (fun q => (q : Int)) 2563 2499 70 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2563 2499 70 32 513 (-9) (4) (-5)
    (by decide) (by decide) (by decide) (RRow2563part3) (by decide)
theorem RRow2563part1 : blocks chiPrefix (fun q => (q : Int)) 2563 2531 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2563 2531 33 32 70 (80) (-5) (75)
    (by decide) (by decide) (by decide) (RRow2563part2) (by decide)
theorem RRow2563part0 : blocks chiPrefix (fun q => (q : Int)) 2563 2563 1 = (2841 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2563 2563 1 32 33 (2766) (75) (2841)
    (by decide) (by decide) (by decide) (RRow2563part1) (by decide)
theorem RRow2563 : checkR 2563 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2563part0]
  decide
theorem ARow2563part3 : blocks rTable aTable 2563 2467 641 = (937 : Int) := by
  exact blocks_piece rTable aTable 2563 2467 641 3 2564 (937) (0) (937)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2563 2464 2564 (by decide)) (by decide)
theorem ARow2563part2 : blocks rTable aTable 2563 2499 72 = (478 : Int) := by
  exact blocks_piece rTable aTable 2563 2499 72 32 641 (-459) (937) (478)
    (by decide) (by decide) (by decide) (ARow2563part3) (by decide)
theorem ARow2563part1 : blocks rTable aTable 2563 2531 34 = (429 : Int) := by
  exact blocks_piece rTable aTable 2563 2531 34 32 72 (-49) (478) (429)
    (by decide) (by decide) (by decide) (ARow2563part2) (by decide)
theorem ARow2563part0 : blocks rTable aTable 2563 2563 2 = (121 : Int) := by
  exact blocks_piece rTable aTable 2563 2563 2 32 34 (-308) (429) (121)
    (by decide) (by decide) (by decide) (ARow2563part1) (by decide)
theorem ARow2563 : checkA 2563 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2563 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2563part0]
  decide
theorem RHigh18single0 : (List.range' 289 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2696 && true) = true
  simp only [RRow2696, Bool.true_and]
theorem RHigh18prefix0 : (List.range' 289 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh18single0
theorem RHigh18single1 : (List.range' 290 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2687 && true) = true
  simp only [RRow2687, Bool.true_and]
theorem RHigh18prefix1 : (List.range' 289 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 1 1 RHigh18prefix0 RHigh18single1
theorem RHigh18single2 : (List.range' 291 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2678 && true) = true
  simp only [RRow2678, Bool.true_and]
theorem RHigh18prefix2 : (List.range' 289 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 2 1 RHigh18prefix1 RHigh18single2
theorem RHigh18single3 : (List.range' 292 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2669 && true) = true
  simp only [RRow2669, Bool.true_and]
theorem RHigh18prefix3 : (List.range' 289 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 3 1 RHigh18prefix2 RHigh18single3
theorem RHigh18single4 : (List.range' 293 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2660 && true) = true
  simp only [RRow2660, Bool.true_and]
theorem RHigh18prefix4 : (List.range' 289 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 4 1 RHigh18prefix3 RHigh18single4
theorem RHigh18single5 : (List.range' 294 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2651 && true) = true
  simp only [RRow2651, Bool.true_and]
theorem RHigh18prefix5 : (List.range' 289 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 5 1 RHigh18prefix4 RHigh18single5
theorem RHigh18single6 : (List.range' 295 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2642 && true) = true
  simp only [RRow2642, Bool.true_and]
theorem RHigh18prefix6 : (List.range' 289 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 6 1 RHigh18prefix5 RHigh18single6
theorem RHigh18single7 : (List.range' 296 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2633 && true) = true
  simp only [RRow2633, Bool.true_and]
theorem RHigh18prefix7 : (List.range' 289 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 7 1 RHigh18prefix6 RHigh18single7
theorem RHigh18single8 : (List.range' 297 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2624 && true) = true
  simp only [RRow2624, Bool.true_and]
theorem RHigh18prefix8 : (List.range' 289 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 8 1 RHigh18prefix7 RHigh18single8
theorem RHigh18single9 : (List.range' 298 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2615 && true) = true
  simp only [RRow2615, Bool.true_and]
theorem RHigh18prefix9 : (List.range' 289 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 9 1 RHigh18prefix8 RHigh18single9
theorem RHigh18single10 : (List.range' 299 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2606 && true) = true
  simp only [RRow2606, Bool.true_and]
theorem RHigh18prefix10 : (List.range' 289 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 10 1 RHigh18prefix9 RHigh18single10
theorem RHigh18single11 : (List.range' 300 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2598 && true) = true
  simp only [RRow2598, Bool.true_and]
theorem RHigh18prefix11 : (List.range' 289 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 11 1 RHigh18prefix10 RHigh18single11
theorem RHigh18single12 : (List.range' 301 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2589 && true) = true
  simp only [RRow2589, Bool.true_and]
theorem RHigh18prefix12 : (List.range' 289 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 12 1 RHigh18prefix11 RHigh18single12
theorem RHigh18single13 : (List.range' 302 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2580 && true) = true
  simp only [RRow2580, Bool.true_and]
theorem RHigh18prefix13 : (List.range' 289 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 13 1 RHigh18prefix12 RHigh18single13
theorem RHigh18single14 : (List.range' 303 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2572 && true) = true
  simp only [RRow2572, Bool.true_and]
theorem RHigh18prefix14 : (List.range' 289 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 14 1 RHigh18prefix13 RHigh18single14
theorem RHigh18single15 : (List.range' 304 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2563 && true) = true
  simp only [RRow2563, Bool.true_and]
theorem RHigh18prefix15 : (List.range' 289 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 289 15 1 RHigh18prefix14 RHigh18single15
theorem RHigh18 : (List.range' 289 16).all (fun k => checkR (limit/k)) = true := RHigh18prefix15
theorem AHigh18single0 : (List.range' 289 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2696 && true) = true
  simp only [ARow2696, Bool.true_and]
theorem AHigh18prefix0 : (List.range' 289 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh18single0
theorem AHigh18single1 : (List.range' 290 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2687 && true) = true
  simp only [ARow2687, Bool.true_and]
theorem AHigh18prefix1 : (List.range' 289 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 1 1 AHigh18prefix0 AHigh18single1
theorem AHigh18single2 : (List.range' 291 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2678 && true) = true
  simp only [ARow2678, Bool.true_and]
theorem AHigh18prefix2 : (List.range' 289 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 2 1 AHigh18prefix1 AHigh18single2
theorem AHigh18single3 : (List.range' 292 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2669 && true) = true
  simp only [ARow2669, Bool.true_and]
theorem AHigh18prefix3 : (List.range' 289 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 3 1 AHigh18prefix2 AHigh18single3
theorem AHigh18single4 : (List.range' 293 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2660 && true) = true
  simp only [ARow2660, Bool.true_and]
theorem AHigh18prefix4 : (List.range' 289 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 4 1 AHigh18prefix3 AHigh18single4
theorem AHigh18single5 : (List.range' 294 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2651 && true) = true
  simp only [ARow2651, Bool.true_and]
theorem AHigh18prefix5 : (List.range' 289 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 5 1 AHigh18prefix4 AHigh18single5
theorem AHigh18single6 : (List.range' 295 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2642 && true) = true
  simp only [ARow2642, Bool.true_and]
theorem AHigh18prefix6 : (List.range' 289 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 6 1 AHigh18prefix5 AHigh18single6
theorem AHigh18single7 : (List.range' 296 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2633 && true) = true
  simp only [ARow2633, Bool.true_and]
theorem AHigh18prefix7 : (List.range' 289 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 7 1 AHigh18prefix6 AHigh18single7
theorem AHigh18single8 : (List.range' 297 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2624 && true) = true
  simp only [ARow2624, Bool.true_and]
theorem AHigh18prefix8 : (List.range' 289 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 8 1 AHigh18prefix7 AHigh18single8
theorem AHigh18single9 : (List.range' 298 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2615 && true) = true
  simp only [ARow2615, Bool.true_and]
theorem AHigh18prefix9 : (List.range' 289 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 9 1 AHigh18prefix8 AHigh18single9
theorem AHigh18single10 : (List.range' 299 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2606 && true) = true
  simp only [ARow2606, Bool.true_and]
theorem AHigh18prefix10 : (List.range' 289 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 10 1 AHigh18prefix9 AHigh18single10
theorem AHigh18single11 : (List.range' 300 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2598 && true) = true
  simp only [ARow2598, Bool.true_and]
theorem AHigh18prefix11 : (List.range' 289 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 11 1 AHigh18prefix10 AHigh18single11
theorem AHigh18single12 : (List.range' 301 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2589 && true) = true
  simp only [ARow2589, Bool.true_and]
theorem AHigh18prefix12 : (List.range' 289 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 12 1 AHigh18prefix11 AHigh18single12
theorem AHigh18single13 : (List.range' 302 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2580 && true) = true
  simp only [ARow2580, Bool.true_and]
theorem AHigh18prefix13 : (List.range' 289 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 13 1 AHigh18prefix12 AHigh18single13
theorem AHigh18single14 : (List.range' 303 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2572 && true) = true
  simp only [ARow2572, Bool.true_and]
theorem AHigh18prefix14 : (List.range' 289 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 14 1 AHigh18prefix13 AHigh18single14
theorem AHigh18single15 : (List.range' 304 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2563 && true) = true
  simp only [ARow2563, Bool.true_and]
theorem AHigh18prefix15 : (List.range' 289 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 289 15 1 AHigh18prefix14 AHigh18single15
theorem AHigh18 : (List.range' 289 16).all (fun k => checkA (limit/k)) = true := AHigh18prefix15
end SunIdealNumeric

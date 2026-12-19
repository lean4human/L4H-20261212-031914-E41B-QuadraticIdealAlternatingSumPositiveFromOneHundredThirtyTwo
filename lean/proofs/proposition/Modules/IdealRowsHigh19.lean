import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2555part3 : blocks chiPrefix (fun q => (q : Int)) 2555 2459 512 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2555 2459 512 4 2556 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2555 2455 2556 (by decide)) (by decide)
theorem RRow2555part2 : blocks chiPrefix (fun q => (q : Int)) 2555 2491 70 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2555 2491 70 32 512 (-7) (6) (-1)
    (by decide) (by decide) (by decide) (RRow2555part3) (by decide)
theorem RRow2555part1 : blocks chiPrefix (fun q => (q : Int)) 2555 2523 33 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2555 2523 33 32 70 (81) (-1) (80)
    (by decide) (by decide) (by decide) (RRow2555part2) (by decide)
theorem RRow2555part0 : blocks chiPrefix (fun q => (q : Int)) 2555 2555 1 = (2837 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2555 2555 1 32 33 (2757) (80) (2837)
    (by decide) (by decide) (by decide) (RRow2555part1) (by decide)
theorem RRow2555 : checkR 2555 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2555part0]
  decide
theorem ARow2555part3 : blocks rTable aTable 2555 2459 639 = (933 : Int) := by
  exact blocks_piece rTable aTable 2555 2459 639 3 2556 (933) (0) (933)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2555 2456 2556 (by decide)) (by decide)
theorem ARow2555part2 : blocks rTable aTable 2555 2491 71 = (478 : Int) := by
  exact blocks_piece rTable aTable 2555 2491 71 32 639 (-455) (933) (478)
    (by decide) (by decide) (by decide) (ARow2555part3) (by decide)
theorem ARow2555part1 : blocks rTable aTable 2555 2523 34 = (429 : Int) := by
  exact blocks_piece rTable aTable 2555 2523 34 32 71 (-49) (478) (429)
    (by decide) (by decide) (by decide) (ARow2555part2) (by decide)
theorem ARow2555part0 : blocks rTable aTable 2555 2555 2 = (125 : Int) := by
  exact blocks_piece rTable aTable 2555 2555 2 32 34 (-304) (429) (125)
    (by decide) (by decide) (by decide) (ARow2555part1) (by decide)
theorem ARow2555 : checkA 2555 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2555 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2555part0]
  decide
theorem RRow2547part3 : blocks chiPrefix (fun q => (q : Int)) 2547 2451 637 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2547 2451 637 3 2548 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2547 2448 2548 (by decide)) (by decide)
theorem RRow2547part2 : blocks chiPrefix (fun q => (q : Int)) 2547 2483 71 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2547 2483 71 32 637 (3) (-2) (1)
    (by decide) (by decide) (by decide) (RRow2547part3) (by decide)
theorem RRow2547part1 : blocks chiPrefix (fun q => (q : Int)) 2547 2515 33 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2547 2515 33 32 71 (80) (1) (81)
    (by decide) (by decide) (by decide) (RRow2547part2) (by decide)
theorem RRow2547part0 : blocks chiPrefix (fun q => (q : Int)) 2547 2547 1 = (2833 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2547 2547 1 32 33 (2752) (81) (2833)
    (by decide) (by decide) (by decide) (RRow2547part1) (by decide)
theorem RRow2547 : checkR 2547 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2547part0]
  decide
theorem ARow2547part3 : blocks rTable aTable 2547 2451 850 = (1419 : Int) := by
  exact blocks_piece rTable aTable 2547 2451 850 2 2548 (1419) (0) (1419)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2547 2449 2548 (by decide)) (by decide)
theorem ARow2547part2 : blocks rTable aTable 2547 2483 73 = (491 : Int) := by
  exact blocks_piece rTable aTable 2547 2483 73 32 850 (-928) (1419) (491)
    (by decide) (by decide) (by decide) (ARow2547part3) (by decide)
theorem ARow2547part1 : blocks rTable aTable 2547 2515 34 = (421 : Int) := by
  exact blocks_piece rTable aTable 2547 2515 34 32 73 (-70) (491) (421)
    (by decide) (by decide) (by decide) (ARow2547part2) (by decide)
theorem ARow2547part0 : blocks rTable aTable 2547 2547 2 = (129 : Int) := by
  exact blocks_piece rTable aTable 2547 2547 2 32 34 (-292) (421) (129)
    (by decide) (by decide) (by decide) (ARow2547part1) (by decide)
theorem ARow2547 : checkA 2547 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2547 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2547part0]
  decide
theorem RRow2538part3 : blocks chiPrefix (fun q => (q : Int)) 2538 2442 635 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2538 2442 635 3 2539 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2538 2439 2539 (by decide)) (by decide)
theorem RRow2538part2 : blocks chiPrefix (fun q => (q : Int)) 2538 2474 71 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2538 2474 71 32 635 (1) (0) (1)
    (by decide) (by decide) (by decide) (RRow2538part3) (by decide)
theorem RRow2538part1 : blocks chiPrefix (fun q => (q : Int)) 2538 2506 33 = (79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2538 2506 33 32 71 (78) (1) (79)
    (by decide) (by decide) (by decide) (RRow2538part2) (by decide)
theorem RRow2538part0 : blocks chiPrefix (fun q => (q : Int)) 2538 2538 1 = (2821 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2538 2538 1 32 33 (2742) (79) (2821)
    (by decide) (by decide) (by decide) (RRow2538part1) (by decide)
theorem RRow2538 : checkR 2538 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2538part0]
  decide
theorem ARow2538part3 : blocks rTable aTable 2538 2442 847 = (1411 : Int) := by
  exact blocks_piece rTable aTable 2538 2442 847 2 2539 (1411) (0) (1411)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2538 2440 2539 (by decide)) (by decide)
theorem ARow2538part2 : blocks rTable aTable 2538 2474 73 = (489 : Int) := by
  exact blocks_piece rTable aTable 2538 2474 73 32 847 (-922) (1411) (489)
    (by decide) (by decide) (by decide) (ARow2538part3) (by decide)
theorem ARow2538part1 : blocks rTable aTable 2538 2506 34 = (419 : Int) := by
  exact blocks_piece rTable aTable 2538 2506 34 32 73 (-70) (489) (419)
    (by decide) (by decide) (by decide) (ARow2538part2) (by decide)
theorem ARow2538part0 : blocks rTable aTable 2538 2538 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 2538 2538 2 32 34 (-302) (419) (117)
    (by decide) (by decide) (by decide) (ARow2538part1) (by decide)
theorem ARow2538 : checkA 2538 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2538 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2538part0]
  decide
theorem RRow2530part3 : blocks chiPrefix (fun q => (q : Int)) 2530 2434 633 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2530 2434 633 3 2531 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2530 2431 2531 (by decide)) (by decide)
theorem RRow2530part2 : blocks chiPrefix (fun q => (q : Int)) 2530 2466 71 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2530 2466 71 32 633 (-2) (4) (2)
    (by decide) (by decide) (by decide) (RRow2530part3) (by decide)
theorem RRow2530part1 : blocks chiPrefix (fun q => (q : Int)) 2530 2498 33 = (79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2530 2498 33 32 71 (77) (2) (79)
    (by decide) (by decide) (by decide) (RRow2530part2) (by decide)
theorem RRow2530part0 : blocks chiPrefix (fun q => (q : Int)) 2530 2530 1 = (2811 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2530 2530 1 32 33 (2732) (79) (2811)
    (by decide) (by decide) (by decide) (RRow2530part1) (by decide)
theorem RRow2530 : checkR 2530 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2530part0]
  decide
theorem ARow2530part3 : blocks rTable aTable 2530 2434 844 = (1405 : Int) := by
  exact blocks_piece rTable aTable 2530 2434 844 2 2531 (1405) (0) (1405)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2530 2432 2531 (by decide)) (by decide)
theorem ARow2530part2 : blocks rTable aTable 2530 2466 73 = (483 : Int) := by
  exact blocks_piece rTable aTable 2530 2466 73 32 844 (-922) (1405) (483)
    (by decide) (by decide) (by decide) (ARow2530part3) (by decide)
theorem ARow2530part1 : blocks rTable aTable 2530 2498 34 = (421 : Int) := by
  exact blocks_piece rTable aTable 2530 2498 34 32 73 (-62) (483) (421)
    (by decide) (by decide) (by decide) (ARow2530part2) (by decide)
theorem ARow2530part0 : blocks rTable aTable 2530 2530 2 = (123 : Int) := by
  exact blocks_piece rTable aTable 2530 2530 2 32 34 (-298) (421) (123)
    (by decide) (by decide) (by decide) (ARow2530part1) (by decide)
theorem ARow2530 : checkA 2530 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2530 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2530part0]
  decide
theorem RRow2522part3 : blocks chiPrefix (fun q => (q : Int)) 2522 2426 631 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2522 2426 631 3 2523 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2522 2423 2523 (by decide)) (by decide)
theorem RRow2522part2 : blocks chiPrefix (fun q => (q : Int)) 2522 2458 71 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2522 2458 71 32 631 (4) (-1) (3)
    (by decide) (by decide) (by decide) (RRow2522part3) (by decide)
theorem RRow2522part1 : blocks chiPrefix (fun q => (q : Int)) 2522 2490 33 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2522 2490 33 32 71 (78) (3) (81)
    (by decide) (by decide) (by decide) (RRow2522part2) (by decide)
theorem RRow2522part0 : blocks chiPrefix (fun q => (q : Int)) 2522 2522 1 = (2803 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2522 2522 1 32 33 (2722) (81) (2803)
    (by decide) (by decide) (by decide) (RRow2522part1) (by decide)
theorem RRow2522 : checkR 2522 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2522part0]
  decide
theorem ARow2522part3 : blocks rTable aTable 2522 2426 841 = (1397 : Int) := by
  exact blocks_piece rTable aTable 2522 2426 841 2 2523 (1397) (0) (1397)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2522 2424 2523 (by decide)) (by decide)
theorem ARow2522part2 : blocks rTable aTable 2522 2458 73 = (479 : Int) := by
  exact blocks_piece rTable aTable 2522 2458 73 32 841 (-918) (1397) (479)
    (by decide) (by decide) (by decide) (ARow2522part3) (by decide)
theorem ARow2522part1 : blocks rTable aTable 2522 2490 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2522 2490 34 32 73 (-62) (479) (417)
    (by decide) (by decide) (by decide) (ARow2522part2) (by decide)
theorem ARow2522part0 : blocks rTable aTable 2522 2522 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 2522 2522 2 32 34 (-298) (417) (119)
    (by decide) (by decide) (by decide) (ARow2522part1) (by decide)
theorem ARow2522 : checkA 2522 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2522 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2522part0]
  decide
theorem RRow2514part3 : blocks chiPrefix (fun q => (q : Int)) 2514 2418 629 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2514 2418 629 3 2515 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2514 2415 2515 (by decide)) (by decide)
theorem RRow2514part2 : blocks chiPrefix (fun q => (q : Int)) 2514 2450 70 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2514 2450 70 32 629 (7) (-3) (4)
    (by decide) (by decide) (by decide) (RRow2514part3) (by decide)
theorem RRow2514part1 : blocks chiPrefix (fun q => (q : Int)) 2514 2482 33 = (84 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2514 2482 33 32 70 (80) (4) (84)
    (by decide) (by decide) (by decide) (RRow2514part2) (by decide)
theorem RRow2514part0 : blocks chiPrefix (fun q => (q : Int)) 2514 2514 1 = (2799 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2514 2514 1 32 33 (2715) (84) (2799)
    (by decide) (by decide) (by decide) (RRow2514part1) (by decide)
theorem RRow2514 : checkR 2514 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2514part0]
  decide
theorem ARow2514part3 : blocks rTable aTable 2514 2418 839 = (1395 : Int) := by
  exact blocks_piece rTable aTable 2514 2418 839 2 2515 (1395) (0) (1395)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2514 2416 2515 (by decide)) (by decide)
theorem ARow2514part2 : blocks rTable aTable 2514 2450 72 = (468 : Int) := by
  exact blocks_piece rTable aTable 2514 2450 72 32 839 (-927) (1395) (468)
    (by decide) (by decide) (by decide) (ARow2514part3) (by decide)
theorem ARow2514part1 : blocks rTable aTable 2514 2482 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2514 2482 34 32 72 (-53) (468) (415)
    (by decide) (by decide) (by decide) (ARow2514part2) (by decide)
theorem ARow2514part0 : blocks rTable aTable 2514 2514 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 2514 2514 2 32 34 (-296) (415) (119)
    (by decide) (by decide) (by decide) (ARow2514part1) (by decide)
theorem ARow2514 : checkA 2514 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2514 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2514part0]
  decide
theorem RRow2506part3 : blocks chiPrefix (fun q => (q : Int)) 2506 2410 627 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2506 2410 627 3 2507 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2506 2407 2507 (by decide)) (by decide)
theorem RRow2506part2 : blocks chiPrefix (fun q => (q : Int)) 2506 2442 70 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2506 2442 70 32 627 (3) (1) (4)
    (by decide) (by decide) (by decide) (RRow2506part3) (by decide)
theorem RRow2506part1 : blocks chiPrefix (fun q => (q : Int)) 2506 2474 33 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2506 2474 33 32 70 (78) (4) (82)
    (by decide) (by decide) (by decide) (RRow2506part2) (by decide)
theorem RRow2506part0 : blocks chiPrefix (fun q => (q : Int)) 2506 2506 1 = (2787 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2506 2506 1 32 33 (2705) (82) (2787)
    (by decide) (by decide) (by decide) (RRow2506part1) (by decide)
theorem RRow2506 : checkR 2506 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2506part0]
  decide
theorem ARow2506part3 : blocks rTable aTable 2506 2410 836 = (1395 : Int) := by
  exact blocks_piece rTable aTable 2506 2410 836 2 2507 (1395) (0) (1395)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2506 2408 2507 (by decide)) (by decide)
theorem ARow2506part2 : blocks rTable aTable 2506 2442 72 = (468 : Int) := by
  exact blocks_piece rTable aTable 2506 2442 72 32 836 (-927) (1395) (468)
    (by decide) (by decide) (by decide) (ARow2506part3) (by decide)
theorem ARow2506part1 : blocks rTable aTable 2506 2474 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2506 2474 34 32 72 (-53) (468) (415)
    (by decide) (by decide) (by decide) (ARow2506part2) (by decide)
theorem ARow2506part0 : blocks rTable aTable 2506 2506 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 2506 2506 2 32 34 (-308) (415) (107)
    (by decide) (by decide) (by decide) (ARow2506part1) (by decide)
theorem ARow2506 : checkA 2506 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2506 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2506part0]
  decide
theorem RRow2498part3 : blocks chiPrefix (fun q => (q : Int)) 2498 2402 833 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2498 2402 833 2 2499 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2498 2400 2499 (by decide)) (by decide)
theorem RRow2498part2 : blocks chiPrefix (fun q => (q : Int)) 2498 2434 72 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2498 2434 72 32 833 (34) (2) (36)
    (by decide) (by decide) (by decide) (RRow2498part3) (by decide)
theorem RRow2498part1 : blocks chiPrefix (fun q => (q : Int)) 2498 2466 33 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2498 2466 33 32 72 (41) (36) (77)
    (by decide) (by decide) (by decide) (RRow2498part2) (by decide)
theorem RRow2498part0 : blocks chiPrefix (fun q => (q : Int)) 2498 2498 1 = (2774 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2498 2498 1 32 33 (2697) (77) (2774)
    (by decide) (by decide) (by decide) (RRow2498part1) (by decide)
theorem RRow2498 : checkR 2498 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2498part0]
  decide
theorem ARow2498part3 : blocks rTable aTable 2498 2402 1250 = (1391 : Int) := by
  exact blocks_piece rTable aTable 2498 2402 1250 1 2499 (1391) (0) (1391)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2498 2401 2499 (by decide)) (by decide)
theorem ARow2498part2 : blocks rTable aTable 2498 2434 74 = (487 : Int) := by
  exact blocks_piece rTable aTable 2498 2434 74 32 1250 (-904) (1391) (487)
    (by decide) (by decide) (by decide) (ARow2498part3) (by decide)
theorem ARow2498part1 : blocks rTable aTable 2498 2466 34 = (418 : Int) := by
  exact blocks_piece rTable aTable 2498 2466 34 32 74 (-69) (487) (418)
    (by decide) (by decide) (by decide) (ARow2498part2) (by decide)
theorem ARow2498part0 : blocks rTable aTable 2498 2498 2 = (111 : Int) := by
  exact blocks_piece rTable aTable 2498 2498 2 32 34 (-307) (418) (111)
    (by decide) (by decide) (by decide) (ARow2498part1) (by decide)
theorem ARow2498 : checkA 2498 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2498 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2498part0]
  decide
theorem RRow2490part3 : blocks chiPrefix (fun q => (q : Int)) 2490 2394 831 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2490 2394 831 2 2491 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2490 2392 2491 (by decide)) (by decide)
theorem RRow2490part2 : blocks chiPrefix (fun q => (q : Int)) 2490 2426 72 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2490 2426 72 32 831 (36) (0) (36)
    (by decide) (by decide) (by decide) (RRow2490part3) (by decide)
theorem RRow2490part1 : blocks chiPrefix (fun q => (q : Int)) 2490 2458 33 = (79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2490 2458 33 32 72 (43) (36) (79)
    (by decide) (by decide) (by decide) (RRow2490part2) (by decide)
theorem RRow2490part0 : blocks chiPrefix (fun q => (q : Int)) 2490 2490 1 = (2768 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2490 2490 1 32 33 (2689) (79) (2768)
    (by decide) (by decide) (by decide) (RRow2490part1) (by decide)
theorem RRow2490 : checkR 2490 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2490part0]
  decide
theorem ARow2490part3 : blocks rTable aTable 2490 2394 1246 = (1387 : Int) := by
  exact blocks_piece rTable aTable 2490 2394 1246 1 2491 (1387) (0) (1387)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2490 2393 2491 (by decide)) (by decide)
theorem ARow2490part2 : blocks rTable aTable 2490 2426 74 = (487 : Int) := by
  exact blocks_piece rTable aTable 2490 2426 74 32 1246 (-900) (1387) (487)
    (by decide) (by decide) (by decide) (ARow2490part3) (by decide)
theorem ARow2490part1 : blocks rTable aTable 2490 2458 34 = (418 : Int) := by
  exact blocks_piece rTable aTable 2490 2458 34 32 74 (-69) (487) (418)
    (by decide) (by decide) (by decide) (ARow2490part2) (by decide)
theorem ARow2490part0 : blocks rTable aTable 2490 2490 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 2490 2490 2 32 34 (-301) (418) (117)
    (by decide) (by decide) (by decide) (ARow2490part1) (by decide)
theorem ARow2490 : checkA 2490 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2490 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2490part0]
  decide
theorem RRow2482part3 : blocks chiPrefix (fun q => (q : Int)) 2482 2386 828 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2482 2386 828 2 2483 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2482 2384 2483 (by decide)) (by decide)
theorem RRow2482part2 : blocks chiPrefix (fun q => (q : Int)) 2482 2418 71 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2482 2418 71 32 828 (4) (-2) (2)
    (by decide) (by decide) (by decide) (RRow2482part3) (by decide)
theorem RRow2482part1 : blocks chiPrefix (fun q => (q : Int)) 2482 2450 33 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2482 2450 33 32 71 (78) (2) (80)
    (by decide) (by decide) (by decide) (RRow2482part2) (by decide)
theorem RRow2482part0 : blocks chiPrefix (fun q => (q : Int)) 2482 2482 1 = (2760 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2482 2482 1 32 33 (2680) (80) (2760)
    (by decide) (by decide) (by decide) (RRow2482part1) (by decide)
theorem RRow2482 : checkR 2482 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2482part0]
  decide
theorem ARow2482part3 : blocks rTable aTable 2482 2386 1242 = (1383 : Int) := by
  exact blocks_piece rTable aTable 2482 2386 1242 1 2483 (1383) (0) (1383)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2482 2385 2483 (by decide)) (by decide)
theorem ARow2482part2 : blocks rTable aTable 2482 2418 74 = (487 : Int) := by
  exact blocks_piece rTable aTable 2482 2418 74 32 1242 (-896) (1383) (487)
    (by decide) (by decide) (by decide) (ARow2482part3) (by decide)
theorem ARow2482part1 : blocks rTable aTable 2482 2450 34 = (418 : Int) := by
  exact blocks_piece rTable aTable 2482 2450 34 32 74 (-69) (487) (418)
    (by decide) (by decide) (by decide) (ARow2482part2) (by decide)
theorem ARow2482part0 : blocks rTable aTable 2482 2482 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 2482 2482 2 32 34 (-301) (418) (117)
    (by decide) (by decide) (by decide) (ARow2482part1) (by decide)
theorem ARow2482 : checkA 2482 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2482 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2482part0]
  decide
theorem RRow2474part3 : blocks chiPrefix (fun q => (q : Int)) 2474 2378 825 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2474 2378 825 2 2475 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2474 2376 2475 (by decide)) (by decide)
theorem RRow2474part2 : blocks chiPrefix (fun q => (q : Int)) 2474 2410 71 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2474 2410 71 32 825 (-7) (2) (-5)
    (by decide) (by decide) (by decide) (RRow2474part3) (by decide)
theorem RRow2474part1 : blocks chiPrefix (fun q => (q : Int)) 2474 2442 33 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2474 2442 33 32 71 (78) (-5) (73)
    (by decide) (by decide) (by decide) (RRow2474part2) (by decide)
theorem RRow2474part0 : blocks chiPrefix (fun q => (q : Int)) 2474 2474 1 = (2744 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2474 2474 1 32 33 (2671) (73) (2744)
    (by decide) (by decide) (by decide) (RRow2474part1) (by decide)
theorem RRow2474 : checkR 2474 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2474part0]
  decide
theorem ARow2474part3 : blocks rTable aTable 2474 2378 1238 = (1373 : Int) := by
  exact blocks_piece rTable aTable 2474 2378 1238 1 2475 (1373) (0) (1373)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2474 2377 2475 (by decide)) (by decide)
theorem ARow2474part2 : blocks rTable aTable 2474 2410 73 = (479 : Int) := by
  exact blocks_piece rTable aTable 2474 2410 73 32 1238 (-894) (1373) (479)
    (by decide) (by decide) (by decide) (ARow2474part3) (by decide)
theorem ARow2474part1 : blocks rTable aTable 2474 2442 34 = (420 : Int) := by
  exact blocks_piece rTable aTable 2474 2442 34 32 73 (-59) (479) (420)
    (by decide) (by decide) (by decide) (ARow2474part2) (by decide)
theorem ARow2474part0 : blocks rTable aTable 2474 2474 2 = (121 : Int) := by
  exact blocks_piece rTable aTable 2474 2474 2 32 34 (-299) (420) (121)
    (by decide) (by decide) (by decide) (ARow2474part1) (by decide)
theorem ARow2474 : checkA 2474 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2474 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2474part0]
  decide
theorem RRow2466part3 : blocks chiPrefix (fun q => (q : Int)) 2466 2370 823 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2466 2370 823 2 2467 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2466 2368 2467 (by decide)) (by decide)
theorem RRow2466part2 : blocks chiPrefix (fun q => (q : Int)) 2466 2402 71 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2466 2402 71 32 823 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (RRow2466part3) (by decide)
theorem RRow2466part1 : blocks chiPrefix (fun q => (q : Int)) 2466 2434 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2466 2434 33 32 71 (77) (-2) (75)
    (by decide) (by decide) (by decide) (RRow2466part2) (by decide)
theorem RRow2466part0 : blocks chiPrefix (fun q => (q : Int)) 2466 2466 1 = (2738 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2466 2466 1 32 33 (2663) (75) (2738)
    (by decide) (by decide) (by decide) (RRow2466part1) (by decide)
theorem RRow2466 : checkR 2466 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2466part0]
  decide
theorem ARow2466part3 : blocks rTable aTable 2466 2370 1234 = (1369 : Int) := by
  exact blocks_piece rTable aTable 2466 2370 1234 1 2467 (1369) (0) (1369)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2466 2369 2467 (by decide)) (by decide)
theorem ARow2466part2 : blocks rTable aTable 2466 2402 73 = (473 : Int) := by
  exact blocks_piece rTable aTable 2466 2402 73 32 1234 (-896) (1369) (473)
    (by decide) (by decide) (by decide) (ARow2466part3) (by decide)
theorem ARow2466part1 : blocks rTable aTable 2466 2434 34 = (414 : Int) := by
  exact blocks_piece rTable aTable 2466 2434 34 32 73 (-59) (473) (414)
    (by decide) (by decide) (by decide) (ARow2466part2) (by decide)
theorem ARow2466part0 : blocks rTable aTable 2466 2466 2 = (115 : Int) := by
  exact blocks_piece rTable aTable 2466 2466 2 32 34 (-299) (414) (115)
    (by decide) (by decide) (by decide) (ARow2466part1) (by decide)
theorem ARow2466 : checkA 2466 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2466 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2466part0]
  decide
theorem RRow2458part3 : blocks chiPrefix (fun q => (q : Int)) 2458 2362 820 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2458 2362 820 2 2459 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2458 2360 2459 (by decide)) (by decide)
theorem RRow2458part2 : blocks chiPrefix (fun q => (q : Int)) 2458 2394 71 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2458 2394 71 32 820 (1) (-2) (-1)
    (by decide) (by decide) (by decide) (RRow2458part3) (by decide)
theorem RRow2458part1 : blocks chiPrefix (fun q => (q : Int)) 2458 2426 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2458 2426 33 32 71 (76) (-1) (75)
    (by decide) (by decide) (by decide) (RRow2458part2) (by decide)
theorem RRow2458part0 : blocks chiPrefix (fun q => (q : Int)) 2458 2458 1 = (2730 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2458 2458 1 32 33 (2655) (75) (2730)
    (by decide) (by decide) (by decide) (RRow2458part1) (by decide)
theorem RRow2458 : checkR 2458 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2458part0]
  decide
theorem ARow2458part3 : blocks rTable aTable 2458 2362 1230 = (1367 : Int) := by
  exact blocks_piece rTable aTable 2458 2362 1230 1 2459 (1367) (0) (1367)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2458 2361 2459 (by decide)) (by decide)
theorem ARow2458part2 : blocks rTable aTable 2458 2394 73 = (471 : Int) := by
  exact blocks_piece rTable aTable 2458 2394 73 32 1230 (-896) (1367) (471)
    (by decide) (by decide) (by decide) (ARow2458part3) (by decide)
theorem ARow2458part1 : blocks rTable aTable 2458 2426 34 = (412 : Int) := by
  exact blocks_piece rTable aTable 2458 2426 34 32 73 (-59) (471) (412)
    (by decide) (by decide) (by decide) (ARow2458part2) (by decide)
theorem ARow2458part0 : blocks rTable aTable 2458 2458 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 2458 2458 2 32 34 (-293) (412) (119)
    (by decide) (by decide) (by decide) (ARow2458part1) (by decide)
theorem ARow2458 : checkA 2458 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2458 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2458part0]
  decide
theorem RRow2450part3 : blocks chiPrefix (fun q => (q : Int)) 2450 2354 817 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2450 2354 817 2 2451 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2450 2352 2451 (by decide)) (by decide)
theorem RRow2450part2 : blocks chiPrefix (fun q => (q : Int)) 2450 2386 71 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2450 2386 71 32 817 (-6) (2) (-4)
    (by decide) (by decide) (by decide) (RRow2450part3) (by decide)
theorem RRow2450part1 : blocks chiPrefix (fun q => (q : Int)) 2450 2418 33 = (72 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2450 2418 33 32 71 (76) (-4) (72)
    (by decide) (by decide) (by decide) (RRow2450part2) (by decide)
theorem RRow2450part0 : blocks chiPrefix (fun q => (q : Int)) 2450 2450 1 = (2716 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2450 2450 1 32 33 (2644) (72) (2716)
    (by decide) (by decide) (by decide) (RRow2450part1) (by decide)
theorem RRow2450 : checkR 2450 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2450part0]
  decide
theorem ARow2450part3 : blocks rTable aTable 2450 2354 1226 = (1359 : Int) := by
  exact blocks_piece rTable aTable 2450 2354 1226 1 2451 (1359) (0) (1359)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2450 2353 2451 (by decide)) (by decide)
theorem ARow2450part2 : blocks rTable aTable 2450 2386 73 = (479 : Int) := by
  exact blocks_piece rTable aTable 2450 2386 73 32 1226 (-880) (1359) (479)
    (by decide) (by decide) (by decide) (ARow2450part3) (by decide)
theorem ARow2450part1 : blocks rTable aTable 2450 2418 34 = (420 : Int) := by
  exact blocks_piece rTable aTable 2450 2418 34 32 73 (-59) (479) (420)
    (by decide) (by decide) (by decide) (ARow2450part2) (by decide)
theorem ARow2450part0 : blocks rTable aTable 2450 2450 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 2450 2450 2 32 34 (-311) (420) (109)
    (by decide) (by decide) (by decide) (ARow2450part1) (by decide)
theorem ARow2450 : checkA 2450 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2450 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2450part0]
  decide
theorem RRow2443part3 : blocks chiPrefix (fun q => (q : Int)) 2443 2347 1222 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2443 2347 1222 1 2444 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2443 2346 2444 (by decide)) (by decide)
theorem RRow2443part2 : blocks chiPrefix (fun q => (q : Int)) 2443 2379 72 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2443 2379 72 32 1222 (30) (1) (31)
    (by decide) (by decide) (by decide) (RRow2443part3) (by decide)
theorem RRow2443part1 : blocks chiPrefix (fun q => (q : Int)) 2443 2411 33 = (71 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2443 2411 33 32 72 (40) (31) (71)
    (by decide) (by decide) (by decide) (RRow2443part2) (by decide)
theorem RRow2443part0 : blocks chiPrefix (fun q => (q : Int)) 2443 2443 1 = (2709 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2443 2443 1 32 33 (2638) (71) (2709)
    (by decide) (by decide) (by decide) (RRow2443part1) (by decide)
theorem RRow2443 : checkR 2443 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2443part0]
  decide
theorem ARow2443part2 : blocks rTable aTable 2443 2379 75 = (490 : Int) := by
  exact blocks_piece rTable aTable 2443 2379 75 32 2444 (490) (0) (490)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2443 2347 2444 (by decide)) (by decide)
theorem ARow2443part1 : blocks rTable aTable 2443 2411 34 = (421 : Int) := by
  exact blocks_piece rTable aTable 2443 2411 34 32 75 (-69) (490) (421)
    (by decide) (by decide) (by decide) (ARow2443part2) (by decide)
theorem ARow2443part0 : blocks rTable aTable 2443 2443 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 2443 2443 2 32 34 (-319) (421) (102)
    (by decide) (by decide) (by decide) (ARow2443part1) (by decide)
theorem ARow2443 : checkA 2443 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2443 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2443part0]
  decide
theorem RRow2435part3 : blocks chiPrefix (fun q => (q : Int)) 2435 2339 1218 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2435 2339 1218 1 2436 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2435 2338 2436 (by decide)) (by decide)
theorem RRow2435part2 : blocks chiPrefix (fun q => (q : Int)) 2435 2371 72 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2435 2371 72 32 1218 (33) (1) (34)
    (by decide) (by decide) (by decide) (RRow2435part3) (by decide)
theorem RRow2435part1 : blocks chiPrefix (fun q => (q : Int)) 2435 2403 33 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2435 2403 33 32 72 (42) (34) (76)
    (by decide) (by decide) (by decide) (RRow2435part2) (by decide)
theorem RRow2435part0 : blocks chiPrefix (fun q => (q : Int)) 2435 2435 1 = (2707 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2435 2435 1 32 33 (2631) (76) (2707)
    (by decide) (by decide) (by decide) (RRow2435part1) (by decide)
theorem RRow2435 : checkR 2435 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2435part0]
  decide
theorem ARow2435part2 : blocks rTable aTable 2435 2371 74 = (488 : Int) := by
  exact blocks_piece rTable aTable 2435 2371 74 32 2436 (488) (0) (488)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2435 2339 2436 (by decide)) (by decide)
theorem ARow2435part1 : blocks rTable aTable 2435 2403 34 = (419 : Int) := by
  exact blocks_piece rTable aTable 2435 2403 34 32 74 (-69) (488) (419)
    (by decide) (by decide) (by decide) (ARow2435part2) (by decide)
theorem ARow2435part0 : blocks rTable aTable 2435 2435 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2435 2435 2 32 34 (-319) (419) (100)
    (by decide) (by decide) (by decide) (ARow2435part1) (by decide)
theorem ARow2435 : checkA 2435 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2435 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2435part0]
  decide
theorem RHigh19single0 : (List.range' 305 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2555 && true) = true
  simp only [RRow2555, Bool.true_and]
theorem RHigh19prefix0 : (List.range' 305 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh19single0
theorem RHigh19single1 : (List.range' 306 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2547 && true) = true
  simp only [RRow2547, Bool.true_and]
theorem RHigh19prefix1 : (List.range' 305 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 1 1 RHigh19prefix0 RHigh19single1
theorem RHigh19single2 : (List.range' 307 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2538 && true) = true
  simp only [RRow2538, Bool.true_and]
theorem RHigh19prefix2 : (List.range' 305 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 2 1 RHigh19prefix1 RHigh19single2
theorem RHigh19single3 : (List.range' 308 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2530 && true) = true
  simp only [RRow2530, Bool.true_and]
theorem RHigh19prefix3 : (List.range' 305 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 3 1 RHigh19prefix2 RHigh19single3
theorem RHigh19single4 : (List.range' 309 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2522 && true) = true
  simp only [RRow2522, Bool.true_and]
theorem RHigh19prefix4 : (List.range' 305 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 4 1 RHigh19prefix3 RHigh19single4
theorem RHigh19single5 : (List.range' 310 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2514 && true) = true
  simp only [RRow2514, Bool.true_and]
theorem RHigh19prefix5 : (List.range' 305 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 5 1 RHigh19prefix4 RHigh19single5
theorem RHigh19single6 : (List.range' 311 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2506 && true) = true
  simp only [RRow2506, Bool.true_and]
theorem RHigh19prefix6 : (List.range' 305 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 6 1 RHigh19prefix5 RHigh19single6
theorem RHigh19single7 : (List.range' 312 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2498 && true) = true
  simp only [RRow2498, Bool.true_and]
theorem RHigh19prefix7 : (List.range' 305 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 7 1 RHigh19prefix6 RHigh19single7
theorem RHigh19single8 : (List.range' 313 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2490 && true) = true
  simp only [RRow2490, Bool.true_and]
theorem RHigh19prefix8 : (List.range' 305 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 8 1 RHigh19prefix7 RHigh19single8
theorem RHigh19single9 : (List.range' 314 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2482 && true) = true
  simp only [RRow2482, Bool.true_and]
theorem RHigh19prefix9 : (List.range' 305 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 9 1 RHigh19prefix8 RHigh19single9
theorem RHigh19single10 : (List.range' 315 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2474 && true) = true
  simp only [RRow2474, Bool.true_and]
theorem RHigh19prefix10 : (List.range' 305 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 10 1 RHigh19prefix9 RHigh19single10
theorem RHigh19single11 : (List.range' 316 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2466 && true) = true
  simp only [RRow2466, Bool.true_and]
theorem RHigh19prefix11 : (List.range' 305 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 11 1 RHigh19prefix10 RHigh19single11
theorem RHigh19single12 : (List.range' 317 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2458 && true) = true
  simp only [RRow2458, Bool.true_and]
theorem RHigh19prefix12 : (List.range' 305 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 12 1 RHigh19prefix11 RHigh19single12
theorem RHigh19single13 : (List.range' 318 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2450 && true) = true
  simp only [RRow2450, Bool.true_and]
theorem RHigh19prefix13 : (List.range' 305 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 13 1 RHigh19prefix12 RHigh19single13
theorem RHigh19single14 : (List.range' 319 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2443 && true) = true
  simp only [RRow2443, Bool.true_and]
theorem RHigh19prefix14 : (List.range' 305 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 14 1 RHigh19prefix13 RHigh19single14
theorem RHigh19single15 : (List.range' 320 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2435 && true) = true
  simp only [RRow2435, Bool.true_and]
theorem RHigh19prefix15 : (List.range' 305 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 305 15 1 RHigh19prefix14 RHigh19single15
theorem RHigh19 : (List.range' 305 16).all (fun k => checkR (limit/k)) = true := RHigh19prefix15
theorem AHigh19single0 : (List.range' 305 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2555 && true) = true
  simp only [ARow2555, Bool.true_and]
theorem AHigh19prefix0 : (List.range' 305 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh19single0
theorem AHigh19single1 : (List.range' 306 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2547 && true) = true
  simp only [ARow2547, Bool.true_and]
theorem AHigh19prefix1 : (List.range' 305 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 1 1 AHigh19prefix0 AHigh19single1
theorem AHigh19single2 : (List.range' 307 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2538 && true) = true
  simp only [ARow2538, Bool.true_and]
theorem AHigh19prefix2 : (List.range' 305 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 2 1 AHigh19prefix1 AHigh19single2
theorem AHigh19single3 : (List.range' 308 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2530 && true) = true
  simp only [ARow2530, Bool.true_and]
theorem AHigh19prefix3 : (List.range' 305 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 3 1 AHigh19prefix2 AHigh19single3
theorem AHigh19single4 : (List.range' 309 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2522 && true) = true
  simp only [ARow2522, Bool.true_and]
theorem AHigh19prefix4 : (List.range' 305 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 4 1 AHigh19prefix3 AHigh19single4
theorem AHigh19single5 : (List.range' 310 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2514 && true) = true
  simp only [ARow2514, Bool.true_and]
theorem AHigh19prefix5 : (List.range' 305 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 5 1 AHigh19prefix4 AHigh19single5
theorem AHigh19single6 : (List.range' 311 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2506 && true) = true
  simp only [ARow2506, Bool.true_and]
theorem AHigh19prefix6 : (List.range' 305 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 6 1 AHigh19prefix5 AHigh19single6
theorem AHigh19single7 : (List.range' 312 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2498 && true) = true
  simp only [ARow2498, Bool.true_and]
theorem AHigh19prefix7 : (List.range' 305 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 7 1 AHigh19prefix6 AHigh19single7
theorem AHigh19single8 : (List.range' 313 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2490 && true) = true
  simp only [ARow2490, Bool.true_and]
theorem AHigh19prefix8 : (List.range' 305 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 8 1 AHigh19prefix7 AHigh19single8
theorem AHigh19single9 : (List.range' 314 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2482 && true) = true
  simp only [ARow2482, Bool.true_and]
theorem AHigh19prefix9 : (List.range' 305 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 9 1 AHigh19prefix8 AHigh19single9
theorem AHigh19single10 : (List.range' 315 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2474 && true) = true
  simp only [ARow2474, Bool.true_and]
theorem AHigh19prefix10 : (List.range' 305 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 10 1 AHigh19prefix9 AHigh19single10
theorem AHigh19single11 : (List.range' 316 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2466 && true) = true
  simp only [ARow2466, Bool.true_and]
theorem AHigh19prefix11 : (List.range' 305 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 11 1 AHigh19prefix10 AHigh19single11
theorem AHigh19single12 : (List.range' 317 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2458 && true) = true
  simp only [ARow2458, Bool.true_and]
theorem AHigh19prefix12 : (List.range' 305 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 12 1 AHigh19prefix11 AHigh19single12
theorem AHigh19single13 : (List.range' 318 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2450 && true) = true
  simp only [ARow2450, Bool.true_and]
theorem AHigh19prefix13 : (List.range' 305 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 13 1 AHigh19prefix12 AHigh19single13
theorem AHigh19single14 : (List.range' 319 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2443 && true) = true
  simp only [ARow2443, Bool.true_and]
theorem AHigh19prefix14 : (List.range' 305 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 14 1 AHigh19prefix13 AHigh19single14
theorem AHigh19single15 : (List.range' 320 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2435 && true) = true
  simp only [ARow2435, Bool.true_and]
theorem AHigh19prefix15 : (List.range' 305 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 305 15 1 AHigh19prefix14 AHigh19single15
theorem AHigh19 : (List.range' 305 16).all (fun k => checkA (limit/k)) = true := AHigh19prefix15
end SunIdealNumeric

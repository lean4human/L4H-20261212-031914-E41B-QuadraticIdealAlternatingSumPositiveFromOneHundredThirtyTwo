import IdealNumericParts
namespace SunIdealNumeric
theorem RRow544part1 : blocks chiPrefix (fun q => (q : Int)) 544 512 39 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 544 512 39 13 545 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 544 499 545 (by decide)) (by decide)
theorem RRow544part0 : blocks chiPrefix (fun q => (q : Int)) 544 544 1 = (607 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 544 544 1 32 39 (607) (0) (607)
    (by decide) (by decide) (by decide) (RRow544part1) (by decide)
theorem RRow544 : checkR 544 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow544part0]
  decide
theorem ARow544part1 : blocks rTable aTable 544 512 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 544 512 42 12 545 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 544 500 545 (by decide)) (by decide)
theorem ARow544part0 : blocks rTable aTable 544 544 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 544 544 2 32 42 (-202) (218) (16)
    (by decide) (by decide) (by decide) (ARow544part1) (by decide)
theorem ARow544 : checkA 544 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (544 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow544part0]
  decide
theorem RRow545part1 : blocks chiPrefix (fun q => (q : Int)) 545 513 39 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 545 513 39 13 546 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 545 500 546 (by decide)) (by decide)
theorem RRow545part0 : blocks chiPrefix (fun q => (q : Int)) 545 545 1 = (607 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 545 545 1 32 39 (607) (0) (607)
    (by decide) (by decide) (by decide) (RRow545part1) (by decide)
theorem RRow545 : checkR 545 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow545part0]
  decide
theorem ARow545part1 : blocks rTable aTable 545 513 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 545 513 42 12 546 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 545 501 546 (by decide)) (by decide)
theorem ARow545part0 : blocks rTable aTable 545 545 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 545 545 2 32 42 (-202) (218) (16)
    (by decide) (by decide) (by decide) (ARow545part1) (by decide)
theorem ARow545 : checkA 545 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (545 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow545part0]
  decide
theorem RRow546part1 : blocks chiPrefix (fun q => (q : Int)) 546 514 40 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 546 514 40 13 547 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 546 501 547 (by decide)) (by decide)
theorem RRow546part0 : blocks chiPrefix (fun q => (q : Int)) 546 546 1 = (607 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 546 546 1 32 40 (592) (15) (607)
    (by decide) (by decide) (by decide) (RRow546part1) (by decide)
theorem RRow546 : checkR 546 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow546part0]
  decide
theorem ARow546part1 : blocks rTable aTable 546 514 43 = (218 : Int) := by
  exact blocks_piece rTable aTable 546 514 43 12 547 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 546 502 547 (by decide)) (by decide)
theorem ARow546part0 : blocks rTable aTable 546 546 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 546 546 2 32 43 (-202) (218) (16)
    (by decide) (by decide) (by decide) (ARow546part1) (by decide)
theorem ARow546 : checkA 546 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (546 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow546part0]
  decide
theorem RRow547part1 : blocks chiPrefix (fun q => (q : Int)) 547 515 40 = (16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 547 515 40 13 548 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 547 502 548 (by decide)) (by decide)
theorem RRow547part0 : blocks chiPrefix (fun q => (q : Int)) 547 547 1 = (609 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 547 547 1 32 40 (593) (16) (609)
    (by decide) (by decide) (by decide) (RRow547part1) (by decide)
theorem RRow547 : checkR 547 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow547part0]
  decide
theorem ARow547part1 : blocks rTable aTable 547 515 43 = (220 : Int) := by
  exact blocks_piece rTable aTable 547 515 43 12 548 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 547 503 548 (by decide)) (by decide)
theorem ARow547part0 : blocks rTable aTable 547 547 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 547 547 2 32 43 (-202) (220) (18)
    (by decide) (by decide) (by decide) (ARow547part1) (by decide)
theorem ARow547 : checkA 547 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (547 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow547part0]
  decide
theorem RRow548part1 : blocks chiPrefix (fun q => (q : Int)) 548 516 40 = (17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 548 516 40 13 549 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 548 503 549 (by decide)) (by decide)
theorem RRow548part0 : blocks chiPrefix (fun q => (q : Int)) 548 548 1 = (611 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 548 548 1 32 40 (594) (17) (611)
    (by decide) (by decide) (by decide) (RRow548part1) (by decide)
theorem RRow548 : checkR 548 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow548part0]
  decide
theorem ARow548part1 : blocks rTable aTable 548 516 43 = (222 : Int) := by
  exact blocks_piece rTable aTable 548 516 43 12 549 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 548 504 549 (by decide)) (by decide)
theorem ARow548part0 : blocks rTable aTable 548 548 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 548 548 2 32 43 (-202) (222) (20)
    (by decide) (by decide) (by decide) (ARow548part1) (by decide)
theorem ARow548 : checkA 548 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (548 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow548part0]
  decide
theorem RRow549part1 : blocks chiPrefix (fun q => (q : Int)) 549 517 40 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 549 517 40 13 550 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 549 504 550 (by decide)) (by decide)
theorem RRow549part0 : blocks chiPrefix (fun q => (q : Int)) 549 549 1 = (611 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 549 549 1 32 40 (597) (14) (611)
    (by decide) (by decide) (by decide) (RRow549part1) (by decide)
theorem RRow549 : checkR 549 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow549part0]
  decide
theorem ARow549part1 : blocks rTable aTable 549 517 43 = (222 : Int) := by
  exact blocks_piece rTable aTable 549 517 43 12 550 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 549 505 550 (by decide)) (by decide)
theorem ARow549part0 : blocks rTable aTable 549 549 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 549 549 2 32 43 (-202) (222) (20)
    (by decide) (by decide) (by decide) (ARow549part1) (by decide)
theorem ARow549 : checkA 549 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (549 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow549part0]
  decide
theorem RRow550part1 : blocks chiPrefix (fun q => (q : Int)) 550 518 40 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 550 518 40 13 551 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 550 505 551 (by decide)) (by decide)
theorem RRow550part0 : blocks chiPrefix (fun q => (q : Int)) 550 550 1 = (613 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 550 550 1 32 40 (599) (14) (613)
    (by decide) (by decide) (by decide) (RRow550part1) (by decide)
theorem RRow550 : checkR 550 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow550part0]
  decide
theorem ARow550part1 : blocks rTable aTable 550 518 43 = (220 : Int) := by
  exact blocks_piece rTable aTable 550 518 43 12 551 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 550 506 551 (by decide)) (by decide)
theorem ARow550part0 : blocks rTable aTable 550 550 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 550 550 2 32 43 (-198) (220) (22)
    (by decide) (by decide) (by decide) (ARow550part1) (by decide)
theorem ARow550 : checkA 550 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (550 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow550part0]
  decide
theorem RRow551part1 : blocks chiPrefix (fun q => (q : Int)) 551 519 40 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 551 519 40 13 552 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 551 506 552 (by decide)) (by decide)
theorem RRow551part0 : blocks chiPrefix (fun q => (q : Int)) 551 551 1 = (613 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 551 551 1 32 40 (600) (13) (613)
    (by decide) (by decide) (by decide) (RRow551part1) (by decide)
theorem RRow551 : checkR 551 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow551part0]
  decide
theorem ARow551part1 : blocks rTable aTable 551 519 43 = (220 : Int) := by
  exact blocks_piece rTable aTable 551 519 43 12 552 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 551 507 552 (by decide)) (by decide)
theorem ARow551part0 : blocks rTable aTable 551 551 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 551 551 2 32 43 (-198) (220) (22)
    (by decide) (by decide) (by decide) (ARow551part1) (by decide)
theorem ARow551 : checkA 551 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (551 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow551part0]
  decide
theorem RRow552part1 : blocks chiPrefix (fun q => (q : Int)) 552 520 37 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 552 520 37 14 553 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 552 506 553 (by decide)) (by decide)
theorem RRow552part0 : blocks chiPrefix (fun q => (q : Int)) 552 552 1 = (613 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 552 552 1 32 37 (629) (-16) (613)
    (by decide) (by decide) (by decide) (RRow552part1) (by decide)
theorem RRow552 : checkR 552 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow552part0]
  decide
theorem ARow552part1 : blocks rTable aTable 552 520 40 = (218 : Int) := by
  exact blocks_piece rTable aTable 552 520 40 13 553 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 552 507 553 (by decide)) (by decide)
theorem ARow552part0 : blocks rTable aTable 552 552 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 552 552 2 32 40 (-196) (218) (22)
    (by decide) (by decide) (by decide) (ARow552part1) (by decide)
theorem ARow552 : checkA 552 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (552 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow552part0]
  decide
theorem RRow553part1 : blocks chiPrefix (fun q => (q : Int)) 553 521 37 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 553 521 37 14 554 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 553 507 554 (by decide)) (by decide)
theorem RRow553part0 : blocks chiPrefix (fun q => (q : Int)) 553 553 1 = (613 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 553 553 1 32 37 (629) (-16) (613)
    (by decide) (by decide) (by decide) (RRow553part1) (by decide)
theorem RRow553 : checkR 553 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow553part0]
  decide
theorem ARow553part1 : blocks rTable aTable 553 521 40 = (218 : Int) := by
  exact blocks_piece rTable aTable 553 521 40 13 554 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 553 508 554 (by decide)) (by decide)
theorem ARow553part0 : blocks rTable aTable 553 553 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 553 553 2 32 40 (-196) (218) (22)
    (by decide) (by decide) (by decide) (ARow553part1) (by decide)
theorem ARow553 : checkA 553 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (553 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow553part0]
  decide
theorem RRow554part1 : blocks chiPrefix (fun q => (q : Int)) 554 522 37 = (-17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 554 522 37 14 555 (-17) (0) (-17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 554 508 555 (by decide)) (by decide)
theorem RRow554part0 : blocks chiPrefix (fun q => (q : Int)) 554 554 1 = (613 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 554 554 1 32 37 (630) (-17) (613)
    (by decide) (by decide) (by decide) (RRow554part1) (by decide)
theorem RRow554 : checkR 554 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow554part0]
  decide
theorem ARow554part1 : blocks rTable aTable 554 522 40 = (218 : Int) := by
  exact blocks_piece rTable aTable 554 522 40 13 555 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 554 509 555 (by decide)) (by decide)
theorem ARow554part0 : blocks rTable aTable 554 554 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 554 554 2 32 40 (-196) (218) (22)
    (by decide) (by decide) (by decide) (ARow554part1) (by decide)
theorem ARow554 : checkA 554 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (554 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow554part0]
  decide
theorem RRow555part1 : blocks chiPrefix (fun q => (q : Int)) 555 523 38 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 555 523 38 14 556 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 555 509 556 (by decide)) (by decide)
theorem RRow555part0 : blocks chiPrefix (fun q => (q : Int)) 555 555 1 = (613 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 555 555 1 32 38 (615) (-2) (613)
    (by decide) (by decide) (by decide) (RRow555part1) (by decide)
theorem RRow555 : checkR 555 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow555part0]
  decide
theorem ARow555part1 : blocks rTable aTable 555 523 40 = (218 : Int) := by
  exact blocks_piece rTable aTable 555 523 40 13 556 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 555 510 556 (by decide)) (by decide)
theorem ARow555part0 : blocks rTable aTable 555 555 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 555 555 2 32 40 (-196) (218) (22)
    (by decide) (by decide) (by decide) (ARow555part1) (by decide)
theorem ARow555 : checkA 555 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (555 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow555part0]
  decide
theorem RRow556part1 : blocks chiPrefix (fun q => (q : Int)) 556 524 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 556 524 38 14 557 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 556 510 557 (by decide)) (by decide)
theorem RRow556part0 : blocks chiPrefix (fun q => (q : Int)) 556 556 1 = (615 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 556 556 1 32 38 (616) (-1) (615)
    (by decide) (by decide) (by decide) (RRow556part1) (by decide)
theorem RRow556 : checkR 556 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow556part0]
  decide
theorem ARow556part1 : blocks rTable aTable 556 524 40 = (220 : Int) := by
  exact blocks_piece rTable aTable 556 524 40 13 557 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 556 511 557 (by decide)) (by decide)
theorem ARow556part0 : blocks rTable aTable 556 556 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 556 556 2 32 40 (-196) (220) (24)
    (by decide) (by decide) (by decide) (ARow556part1) (by decide)
theorem ARow556 : checkA 556 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (556 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow556part0]
  decide
theorem RRow557part1 : blocks chiPrefix (fun q => (q : Int)) 557 525 38 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 557 525 38 14 558 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 557 511 558 (by decide)) (by decide)
theorem RRow557part0 : blocks chiPrefix (fun q => (q : Int)) 557 557 1 = (615 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 557 557 1 32 38 (617) (-2) (615)
    (by decide) (by decide) (by decide) (RRow557part1) (by decide)
theorem RRow557 : checkR 557 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow557part0]
  decide
theorem ARow557part1 : blocks rTable aTable 557 525 40 = (220 : Int) := by
  exact blocks_piece rTable aTable 557 525 40 13 558 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 557 512 558 (by decide)) (by decide)
theorem ARow557part0 : blocks rTable aTable 557 557 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 557 557 2 32 40 (-196) (220) (24)
    (by decide) (by decide) (by decide) (ARow557part1) (by decide)
theorem ARow557 : checkA 557 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (557 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow557part0]
  decide
theorem RRow558part1 : blocks chiPrefix (fun q => (q : Int)) 558 526 38 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 558 526 38 14 559 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 558 512 559 (by decide)) (by decide)
theorem RRow558part0 : blocks chiPrefix (fun q => (q : Int)) 558 558 1 = (615 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 558 558 1 32 38 (619) (-4) (615)
    (by decide) (by decide) (by decide) (RRow558part1) (by decide)
theorem RRow558 : checkR 558 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow558part0]
  decide
theorem ARow558part1 : blocks rTable aTable 558 526 40 = (220 : Int) := by
  exact blocks_piece rTable aTable 558 526 40 13 559 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 558 513 559 (by decide)) (by decide)
theorem ARow558part0 : blocks rTable aTable 558 558 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 558 558 2 32 40 (-196) (220) (24)
    (by decide) (by decide) (by decide) (ARow558part1) (by decide)
theorem ARow558 : checkA 558 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (558 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow558part0]
  decide
theorem RRow559part1 : blocks chiPrefix (fun q => (q : Int)) 559 527 38 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 559 527 38 14 560 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 559 513 560 (by decide)) (by decide)
theorem RRow559part0 : blocks chiPrefix (fun q => (q : Int)) 559 559 1 = (615 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 559 559 1 32 38 (619) (-4) (615)
    (by decide) (by decide) (by decide) (RRow559part1) (by decide)
theorem RRow559 : checkR 559 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow559part0]
  decide
theorem ARow559part1 : blocks rTable aTable 559 527 40 = (220 : Int) := by
  exact blocks_piece rTable aTable 559 527 40 13 560 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 559 514 560 (by decide)) (by decide)
theorem ARow559part0 : blocks rTable aTable 559 559 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 559 559 2 32 40 (-196) (220) (24)
    (by decide) (by decide) (by decide) (ARow559part1) (by decide)
theorem ARow559 : checkA 559 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (559 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow559part0]
  decide
theorem RRow560part1 : blocks chiPrefix (fun q => (q : Int)) 560 528 38 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 560 528 38 14 561 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 560 514 561 (by decide)) (by decide)
theorem RRow560part0 : blocks chiPrefix (fun q => (q : Int)) 560 560 1 = (615 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 560 560 1 32 38 (619) (-4) (615)
    (by decide) (by decide) (by decide) (RRow560part1) (by decide)
theorem RRow560 : checkR 560 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow560part0]
  decide
theorem ARow560part1 : blocks rTable aTable 560 528 41 = (220 : Int) := by
  exact blocks_piece rTable aTable 560 528 41 13 561 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 560 515 561 (by decide)) (by decide)
theorem ARow560part0 : blocks rTable aTable 560 560 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 560 560 2 32 41 (-196) (220) (24)
    (by decide) (by decide) (by decide) (ARow560part1) (by decide)
theorem ARow560 : checkA 560 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (560 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow560part0]
  decide
theorem RRow561part1 : blocks chiPrefix (fun q => (q : Int)) 561 529 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 561 529 38 14 562 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 561 515 562 (by decide)) (by decide)
theorem RRow561part0 : blocks chiPrefix (fun q => (q : Int)) 561 561 1 = (623 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 561 561 1 32 38 (624) (-1) (623)
    (by decide) (by decide) (by decide) (RRow561part1) (by decide)
theorem RRow561 : checkR 561 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow561part0]
  decide
theorem ARow561part1 : blocks rTable aTable 561 529 41 = (212 : Int) := by
  exact blocks_piece rTable aTable 561 529 41 13 562 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 561 516 562 (by decide)) (by decide)
theorem ARow561part0 : blocks rTable aTable 561 561 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 561 561 2 32 41 (-180) (212) (32)
    (by decide) (by decide) (by decide) (ARow561part1) (by decide)
theorem ARow561 : checkA 561 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (561 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow561part0]
  decide
theorem RRow562part1 : blocks chiPrefix (fun q => (q : Int)) 562 530 38 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 562 530 38 14 563 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 562 516 563 (by decide)) (by decide)
theorem RRow562part0 : blocks chiPrefix (fun q => (q : Int)) 562 562 1 = (625 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 562 562 1 32 38 (625) (0) (625)
    (by decide) (by decide) (by decide) (RRow562part1) (by decide)
theorem RRow562 : checkR 562 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow562part0]
  decide
theorem ARow562part1 : blocks rTable aTable 562 530 41 = (212 : Int) := by
  exact blocks_piece rTable aTable 562 530 41 13 563 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 562 517 563 (by decide)) (by decide)
theorem ARow562part0 : blocks rTable aTable 562 562 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 562 562 2 32 41 (-182) (212) (30)
    (by decide) (by decide) (by decide) (ARow562part1) (by decide)
theorem ARow562 : checkA 562 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (562 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow562part0]
  decide
theorem RRow563part1 : blocks chiPrefix (fun q => (q : Int)) 563 531 38 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 563 531 38 14 564 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 563 517 564 (by decide)) (by decide)
theorem RRow563part0 : blocks chiPrefix (fun q => (q : Int)) 563 563 1 = (627 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 563 563 1 32 38 (626) (1) (627)
    (by decide) (by decide) (by decide) (RRow563part1) (by decide)
theorem RRow563 : checkR 563 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow563part0]
  decide
theorem ARow563part1 : blocks rTable aTable 563 531 41 = (214 : Int) := by
  exact blocks_piece rTable aTable 563 531 41 13 564 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 563 518 564 (by decide)) (by decide)
theorem ARow563part0 : blocks rTable aTable 563 563 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 563 563 2 32 41 (-182) (214) (32)
    (by decide) (by decide) (by decide) (ARow563part1) (by decide)
theorem ARow563 : checkA 563 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (563 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow563part0]
  decide
theorem RRow564part1 : blocks chiPrefix (fun q => (q : Int)) 564 532 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 564 532 38 14 565 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 564 518 565 (by decide)) (by decide)
theorem RRow564part0 : blocks chiPrefix (fun q => (q : Int)) 564 564 1 = (627 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 564 564 1 32 38 (628) (-1) (627)
    (by decide) (by decide) (by decide) (RRow564part1) (by decide)
theorem RRow564 : checkR 564 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow564part0]
  decide
theorem ARow564part1 : blocks rTable aTable 564 532 41 = (214 : Int) := by
  exact blocks_piece rTable aTable 564 532 41 13 565 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 564 519 565 (by decide)) (by decide)
theorem ARow564part0 : blocks rTable aTable 564 564 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 564 564 2 32 41 (-182) (214) (32)
    (by decide) (by decide) (by decide) (ARow564part1) (by decide)
theorem ARow564 : checkA 564 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (564 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow564part0]
  decide
theorem RRow565part1 : blocks chiPrefix (fun q => (q : Int)) 565 533 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 565 533 38 14 566 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 565 519 566 (by decide)) (by decide)
theorem RRow565part0 : blocks chiPrefix (fun q => (q : Int)) 565 565 1 = (627 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 565 565 1 32 38 (628) (-1) (627)
    (by decide) (by decide) (by decide) (RRow565part1) (by decide)
theorem RRow565 : checkR 565 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow565part0]
  decide
theorem ARow565part1 : blocks rTable aTable 565 533 41 = (214 : Int) := by
  exact blocks_piece rTable aTable 565 533 41 13 566 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 565 520 566 (by decide)) (by decide)
theorem ARow565part0 : blocks rTable aTable 565 565 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 565 565 2 32 41 (-182) (214) (32)
    (by decide) (by decide) (by decide) (ARow565part1) (by decide)
theorem ARow565 : checkA 565 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (565 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow565part0]
  decide
theorem RRow566part1 : blocks chiPrefix (fun q => (q : Int)) 566 534 38 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 566 534 38 14 567 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 566 520 567 (by decide)) (by decide)
theorem RRow566part0 : blocks chiPrefix (fun q => (q : Int)) 566 566 1 = (629 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 566 566 1 32 38 (629) (0) (629)
    (by decide) (by decide) (by decide) (RRow566part1) (by decide)
theorem RRow566 : checkR 566 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow566part0]
  decide
theorem ARow566part1 : blocks rTable aTable 566 534 41 = (214 : Int) := by
  exact blocks_piece rTable aTable 566 534 41 13 567 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 566 521 567 (by decide)) (by decide)
theorem ARow566part0 : blocks rTable aTable 566 566 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 566 566 2 32 41 (-184) (214) (30)
    (by decide) (by decide) (by decide) (ARow566part1) (by decide)
theorem ARow566 : checkA 566 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (566 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow566part0]
  decide
theorem RRow567part1 : blocks chiPrefix (fun q => (q : Int)) 567 535 38 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 567 535 38 14 568 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 567 521 568 (by decide)) (by decide)
theorem RRow567part0 : blocks chiPrefix (fun q => (q : Int)) 567 567 1 = (629 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 567 567 1 32 38 (631) (-2) (629)
    (by decide) (by decide) (by decide) (RRow567part1) (by decide)
theorem RRow567 : checkR 567 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow567part0]
  decide
theorem ARow567part1 : blocks rTable aTable 567 535 41 = (214 : Int) := by
  exact blocks_piece rTable aTable 567 535 41 13 568 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 567 522 568 (by decide)) (by decide)
theorem ARow567part0 : blocks rTable aTable 567 567 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 567 567 2 32 41 (-184) (214) (30)
    (by decide) (by decide) (by decide) (ARow567part1) (by decide)
theorem ARow567 : checkA 567 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (567 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow567part0]
  decide
theorem RRow568part1 : blocks chiPrefix (fun q => (q : Int)) 568 536 38 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 568 536 38 14 569 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 568 522 569 (by decide)) (by decide)
theorem RRow568part0 : blocks chiPrefix (fun q => (q : Int)) 568 568 1 = (629 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 568 568 1 32 38 (632) (-3) (629)
    (by decide) (by decide) (by decide) (RRow568part1) (by decide)
theorem RRow568 : checkR 568 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow568part0]
  decide
theorem ARow568part1 : blocks rTable aTable 568 536 41 = (214 : Int) := by
  exact blocks_piece rTable aTable 568 536 41 13 569 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 568 523 569 (by decide)) (by decide)
theorem ARow568part0 : blocks rTable aTable 568 568 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 568 568 2 32 41 (-184) (214) (30)
    (by decide) (by decide) (by decide) (ARow568part1) (by decide)
theorem ARow568 : checkA 568 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (568 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow568part0]
  decide
theorem RRow569part1 : blocks chiPrefix (fun q => (q : Int)) 569 537 38 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 569 537 38 14 570 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 569 523 570 (by decide)) (by decide)
theorem RRow569part0 : blocks chiPrefix (fun q => (q : Int)) 569 569 1 = (631 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 569 569 1 32 38 (633) (-2) (631)
    (by decide) (by decide) (by decide) (RRow569part1) (by decide)
theorem RRow569 : checkR 569 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow569part0]
  decide
theorem ARow569part1 : blocks rTable aTable 569 537 41 = (216 : Int) := by
  exact blocks_piece rTable aTable 569 537 41 13 570 (216) (0) (216)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 569 524 570 (by decide)) (by decide)
theorem ARow569part0 : blocks rTable aTable 569 569 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 569 569 2 32 41 (-184) (216) (32)
    (by decide) (by decide) (by decide) (ARow569part1) (by decide)
theorem ARow569 : checkA 569 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (569 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow569part0]
  decide
theorem RRow570part1 : blocks chiPrefix (fun q => (q : Int)) 570 538 39 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 570 538 39 14 571 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 570 524 571 (by decide)) (by decide)
theorem RRow570part0 : blocks chiPrefix (fun q => (q : Int)) 570 570 1 = (631 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 570 570 1 32 39 (634) (-3) (631)
    (by decide) (by decide) (by decide) (RRow570part1) (by decide)
theorem RRow570 : checkR 570 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow570part0]
  decide
theorem ARow570part1 : blocks rTable aTable 570 538 41 = (216 : Int) := by
  exact blocks_piece rTable aTable 570 538 41 13 571 (216) (0) (216)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 570 525 571 (by decide)) (by decide)
theorem ARow570part0 : blocks rTable aTable 570 570 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 570 570 2 32 41 (-184) (216) (32)
    (by decide) (by decide) (by decide) (ARow570part1) (by decide)
theorem ARow570 : checkA 570 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (570 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow570part0]
  decide
theorem RRow571part1 : blocks chiPrefix (fun q => (q : Int)) 571 539 39 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 571 539 39 14 572 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 571 525 572 (by decide)) (by decide)
theorem RRow571part0 : blocks chiPrefix (fun q => (q : Int)) 571 571 1 = (633 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 571 571 1 32 39 (635) (-2) (633)
    (by decide) (by decide) (by decide) (RRow571part1) (by decide)
theorem RRow571 : checkR 571 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow571part0]
  decide
theorem ARow571part1 : blocks rTable aTable 571 539 41 = (218 : Int) := by
  exact blocks_piece rTable aTable 571 539 41 13 572 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 571 526 572 (by decide)) (by decide)
theorem ARow571part0 : blocks rTable aTable 571 571 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 571 571 2 32 41 (-184) (218) (34)
    (by decide) (by decide) (by decide) (ARow571part1) (by decide)
theorem ARow571 : checkA 571 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (571 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow571part0]
  decide
theorem RRow572part1 : blocks chiPrefix (fun q => (q : Int)) 572 540 39 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 572 540 39 14 573 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 572 526 573 (by decide)) (by decide)
theorem RRow572part0 : blocks chiPrefix (fun q => (q : Int)) 572 572 1 = (633 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 572 572 1 32 39 (636) (-3) (633)
    (by decide) (by decide) (by decide) (RRow572part1) (by decide)
theorem RRow572 : checkR 572 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow572part0]
  decide
theorem ARow572part1 : blocks rTable aTable 572 540 41 = (218 : Int) := by
  exact blocks_piece rTable aTable 572 540 41 13 573 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 572 527 573 (by decide)) (by decide)
theorem ARow572part0 : blocks rTable aTable 572 572 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 572 572 2 32 41 (-184) (218) (34)
    (by decide) (by decide) (by decide) (ARow572part1) (by decide)
theorem ARow572 : checkA 572 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (572 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow572part0]
  decide
theorem RRow573part1 : blocks chiPrefix (fun q => (q : Int)) 573 541 39 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 573 541 39 14 574 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 573 527 574 (by decide)) (by decide)
theorem RRow573part0 : blocks chiPrefix (fun q => (q : Int)) 573 573 1 = (633 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 573 573 1 32 39 (638) (-5) (633)
    (by decide) (by decide) (by decide) (RRow573part1) (by decide)
theorem RRow573 : checkR 573 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow573part0]
  decide
theorem ARow573part1 : blocks rTable aTable 573 541 41 = (218 : Int) := by
  exact blocks_piece rTable aTable 573 541 41 13 574 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 573 528 574 (by decide)) (by decide)
theorem ARow573part0 : blocks rTable aTable 573 573 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 573 573 2 32 41 (-184) (218) (34)
    (by decide) (by decide) (by decide) (ARow573part1) (by decide)
theorem ARow573 : checkA 573 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (573 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow573part0]
  decide
theorem RRow574part1 : blocks chiPrefix (fun q => (q : Int)) 574 542 39 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 574 542 39 14 575 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 574 528 575 (by decide)) (by decide)
theorem RRow574part0 : blocks chiPrefix (fun q => (q : Int)) 574 574 1 = (633 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 574 574 1 32 39 (638) (-5) (633)
    (by decide) (by decide) (by decide) (RRow574part1) (by decide)
theorem RRow574 : checkR 574 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow574part0]
  decide
theorem ARow574part1 : blocks rTable aTable 574 542 42 = (220 : Int) := by
  exact blocks_piece rTable aTable 574 542 42 13 575 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 574 529 575 (by decide)) (by decide)
theorem ARow574part0 : blocks rTable aTable 574 574 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 574 574 2 32 42 (-186) (220) (34)
    (by decide) (by decide) (by decide) (ARow574part1) (by decide)
theorem ARow574 : checkA 574 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (574 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow574part0]
  decide
theorem RRow575part1 : blocks chiPrefix (fun q => (q : Int)) 575 543 39 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 575 543 39 14 576 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 575 529 576 (by decide)) (by decide)
theorem RRow575part0 : blocks chiPrefix (fun q => (q : Int)) 575 575 1 = (633 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 575 575 1 32 39 (638) (-5) (633)
    (by decide) (by decide) (by decide) (RRow575part1) (by decide)
theorem RRow575 : checkR 575 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow575part0]
  decide
theorem ARow575part1 : blocks rTable aTable 575 543 42 = (220 : Int) := by
  exact blocks_piece rTable aTable 575 543 42 13 576 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 575 530 576 (by decide)) (by decide)
theorem ARow575part0 : blocks rTable aTable 575 575 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 575 575 2 32 42 (-186) (220) (34)
    (by decide) (by decide) (by decide) (ARow575part1) (by decide)
theorem ARow575 : checkA 575 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (575 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow575part0]
  decide
theorem RLow17single0 : (List.range' 544 1).all checkR = true := by
  change (checkR 544 && true) = true
  simp only [RRow544, Bool.true_and]
theorem RLow17prefix0 : (List.range' 544 1).all checkR = true := by
  exact RLow17single0
theorem RLow17single1 : (List.range' 545 1).all checkR = true := by
  change (checkR 545 && true) = true
  simp only [RRow545, Bool.true_and]
theorem RLow17prefix1 : (List.range' 544 2).all checkR = true := by
  exact range_all_combine checkR 544 1 1 RLow17prefix0 RLow17single1
theorem RLow17single2 : (List.range' 546 1).all checkR = true := by
  change (checkR 546 && true) = true
  simp only [RRow546, Bool.true_and]
theorem RLow17prefix2 : (List.range' 544 3).all checkR = true := by
  exact range_all_combine checkR 544 2 1 RLow17prefix1 RLow17single2
theorem RLow17single3 : (List.range' 547 1).all checkR = true := by
  change (checkR 547 && true) = true
  simp only [RRow547, Bool.true_and]
theorem RLow17prefix3 : (List.range' 544 4).all checkR = true := by
  exact range_all_combine checkR 544 3 1 RLow17prefix2 RLow17single3
theorem RLow17single4 : (List.range' 548 1).all checkR = true := by
  change (checkR 548 && true) = true
  simp only [RRow548, Bool.true_and]
theorem RLow17prefix4 : (List.range' 544 5).all checkR = true := by
  exact range_all_combine checkR 544 4 1 RLow17prefix3 RLow17single4
theorem RLow17single5 : (List.range' 549 1).all checkR = true := by
  change (checkR 549 && true) = true
  simp only [RRow549, Bool.true_and]
theorem RLow17prefix5 : (List.range' 544 6).all checkR = true := by
  exact range_all_combine checkR 544 5 1 RLow17prefix4 RLow17single5
theorem RLow17single6 : (List.range' 550 1).all checkR = true := by
  change (checkR 550 && true) = true
  simp only [RRow550, Bool.true_and]
theorem RLow17prefix6 : (List.range' 544 7).all checkR = true := by
  exact range_all_combine checkR 544 6 1 RLow17prefix5 RLow17single6
theorem RLow17single7 : (List.range' 551 1).all checkR = true := by
  change (checkR 551 && true) = true
  simp only [RRow551, Bool.true_and]
theorem RLow17prefix7 : (List.range' 544 8).all checkR = true := by
  exact range_all_combine checkR 544 7 1 RLow17prefix6 RLow17single7
theorem RLow17single8 : (List.range' 552 1).all checkR = true := by
  change (checkR 552 && true) = true
  simp only [RRow552, Bool.true_and]
theorem RLow17prefix8 : (List.range' 544 9).all checkR = true := by
  exact range_all_combine checkR 544 8 1 RLow17prefix7 RLow17single8
theorem RLow17single9 : (List.range' 553 1).all checkR = true := by
  change (checkR 553 && true) = true
  simp only [RRow553, Bool.true_and]
theorem RLow17prefix9 : (List.range' 544 10).all checkR = true := by
  exact range_all_combine checkR 544 9 1 RLow17prefix8 RLow17single9
theorem RLow17single10 : (List.range' 554 1).all checkR = true := by
  change (checkR 554 && true) = true
  simp only [RRow554, Bool.true_and]
theorem RLow17prefix10 : (List.range' 544 11).all checkR = true := by
  exact range_all_combine checkR 544 10 1 RLow17prefix9 RLow17single10
theorem RLow17single11 : (List.range' 555 1).all checkR = true := by
  change (checkR 555 && true) = true
  simp only [RRow555, Bool.true_and]
theorem RLow17prefix11 : (List.range' 544 12).all checkR = true := by
  exact range_all_combine checkR 544 11 1 RLow17prefix10 RLow17single11
theorem RLow17single12 : (List.range' 556 1).all checkR = true := by
  change (checkR 556 && true) = true
  simp only [RRow556, Bool.true_and]
theorem RLow17prefix12 : (List.range' 544 13).all checkR = true := by
  exact range_all_combine checkR 544 12 1 RLow17prefix11 RLow17single12
theorem RLow17single13 : (List.range' 557 1).all checkR = true := by
  change (checkR 557 && true) = true
  simp only [RRow557, Bool.true_and]
theorem RLow17prefix13 : (List.range' 544 14).all checkR = true := by
  exact range_all_combine checkR 544 13 1 RLow17prefix12 RLow17single13
theorem RLow17single14 : (List.range' 558 1).all checkR = true := by
  change (checkR 558 && true) = true
  simp only [RRow558, Bool.true_and]
theorem RLow17prefix14 : (List.range' 544 15).all checkR = true := by
  exact range_all_combine checkR 544 14 1 RLow17prefix13 RLow17single14
theorem RLow17single15 : (List.range' 559 1).all checkR = true := by
  change (checkR 559 && true) = true
  simp only [RRow559, Bool.true_and]
theorem RLow17prefix15 : (List.range' 544 16).all checkR = true := by
  exact range_all_combine checkR 544 15 1 RLow17prefix14 RLow17single15
theorem RLow17single16 : (List.range' 560 1).all checkR = true := by
  change (checkR 560 && true) = true
  simp only [RRow560, Bool.true_and]
theorem RLow17prefix16 : (List.range' 544 17).all checkR = true := by
  exact range_all_combine checkR 544 16 1 RLow17prefix15 RLow17single16
theorem RLow17single17 : (List.range' 561 1).all checkR = true := by
  change (checkR 561 && true) = true
  simp only [RRow561, Bool.true_and]
theorem RLow17prefix17 : (List.range' 544 18).all checkR = true := by
  exact range_all_combine checkR 544 17 1 RLow17prefix16 RLow17single17
theorem RLow17single18 : (List.range' 562 1).all checkR = true := by
  change (checkR 562 && true) = true
  simp only [RRow562, Bool.true_and]
theorem RLow17prefix18 : (List.range' 544 19).all checkR = true := by
  exact range_all_combine checkR 544 18 1 RLow17prefix17 RLow17single18
theorem RLow17single19 : (List.range' 563 1).all checkR = true := by
  change (checkR 563 && true) = true
  simp only [RRow563, Bool.true_and]
theorem RLow17prefix19 : (List.range' 544 20).all checkR = true := by
  exact range_all_combine checkR 544 19 1 RLow17prefix18 RLow17single19
theorem RLow17single20 : (List.range' 564 1).all checkR = true := by
  change (checkR 564 && true) = true
  simp only [RRow564, Bool.true_and]
theorem RLow17prefix20 : (List.range' 544 21).all checkR = true := by
  exact range_all_combine checkR 544 20 1 RLow17prefix19 RLow17single20
theorem RLow17single21 : (List.range' 565 1).all checkR = true := by
  change (checkR 565 && true) = true
  simp only [RRow565, Bool.true_and]
theorem RLow17prefix21 : (List.range' 544 22).all checkR = true := by
  exact range_all_combine checkR 544 21 1 RLow17prefix20 RLow17single21
theorem RLow17single22 : (List.range' 566 1).all checkR = true := by
  change (checkR 566 && true) = true
  simp only [RRow566, Bool.true_and]
theorem RLow17prefix22 : (List.range' 544 23).all checkR = true := by
  exact range_all_combine checkR 544 22 1 RLow17prefix21 RLow17single22
theorem RLow17single23 : (List.range' 567 1).all checkR = true := by
  change (checkR 567 && true) = true
  simp only [RRow567, Bool.true_and]
theorem RLow17prefix23 : (List.range' 544 24).all checkR = true := by
  exact range_all_combine checkR 544 23 1 RLow17prefix22 RLow17single23
theorem RLow17single24 : (List.range' 568 1).all checkR = true := by
  change (checkR 568 && true) = true
  simp only [RRow568, Bool.true_and]
theorem RLow17prefix24 : (List.range' 544 25).all checkR = true := by
  exact range_all_combine checkR 544 24 1 RLow17prefix23 RLow17single24
theorem RLow17single25 : (List.range' 569 1).all checkR = true := by
  change (checkR 569 && true) = true
  simp only [RRow569, Bool.true_and]
theorem RLow17prefix25 : (List.range' 544 26).all checkR = true := by
  exact range_all_combine checkR 544 25 1 RLow17prefix24 RLow17single25
theorem RLow17single26 : (List.range' 570 1).all checkR = true := by
  change (checkR 570 && true) = true
  simp only [RRow570, Bool.true_and]
theorem RLow17prefix26 : (List.range' 544 27).all checkR = true := by
  exact range_all_combine checkR 544 26 1 RLow17prefix25 RLow17single26
theorem RLow17single27 : (List.range' 571 1).all checkR = true := by
  change (checkR 571 && true) = true
  simp only [RRow571, Bool.true_and]
theorem RLow17prefix27 : (List.range' 544 28).all checkR = true := by
  exact range_all_combine checkR 544 27 1 RLow17prefix26 RLow17single27
theorem RLow17single28 : (List.range' 572 1).all checkR = true := by
  change (checkR 572 && true) = true
  simp only [RRow572, Bool.true_and]
theorem RLow17prefix28 : (List.range' 544 29).all checkR = true := by
  exact range_all_combine checkR 544 28 1 RLow17prefix27 RLow17single28
theorem RLow17single29 : (List.range' 573 1).all checkR = true := by
  change (checkR 573 && true) = true
  simp only [RRow573, Bool.true_and]
theorem RLow17prefix29 : (List.range' 544 30).all checkR = true := by
  exact range_all_combine checkR 544 29 1 RLow17prefix28 RLow17single29
theorem RLow17single30 : (List.range' 574 1).all checkR = true := by
  change (checkR 574 && true) = true
  simp only [RRow574, Bool.true_and]
theorem RLow17prefix30 : (List.range' 544 31).all checkR = true := by
  exact range_all_combine checkR 544 30 1 RLow17prefix29 RLow17single30
theorem RLow17single31 : (List.range' 575 1).all checkR = true := by
  change (checkR 575 && true) = true
  simp only [RRow575, Bool.true_and]
theorem RLow17prefix31 : (List.range' 544 32).all checkR = true := by
  exact range_all_combine checkR 544 31 1 RLow17prefix30 RLow17single31
theorem RLow17 : (List.range' 544 32).all checkR = true := RLow17prefix31
theorem ALow17single0 : (List.range' 544 1).all checkA = true := by
  change (checkA 544 && true) = true
  simp only [ARow544, Bool.true_and]
theorem ALow17prefix0 : (List.range' 544 1).all checkA = true := by
  exact ALow17single0
theorem ALow17single1 : (List.range' 545 1).all checkA = true := by
  change (checkA 545 && true) = true
  simp only [ARow545, Bool.true_and]
theorem ALow17prefix1 : (List.range' 544 2).all checkA = true := by
  exact range_all_combine checkA 544 1 1 ALow17prefix0 ALow17single1
theorem ALow17single2 : (List.range' 546 1).all checkA = true := by
  change (checkA 546 && true) = true
  simp only [ARow546, Bool.true_and]
theorem ALow17prefix2 : (List.range' 544 3).all checkA = true := by
  exact range_all_combine checkA 544 2 1 ALow17prefix1 ALow17single2
theorem ALow17single3 : (List.range' 547 1).all checkA = true := by
  change (checkA 547 && true) = true
  simp only [ARow547, Bool.true_and]
theorem ALow17prefix3 : (List.range' 544 4).all checkA = true := by
  exact range_all_combine checkA 544 3 1 ALow17prefix2 ALow17single3
theorem ALow17single4 : (List.range' 548 1).all checkA = true := by
  change (checkA 548 && true) = true
  simp only [ARow548, Bool.true_and]
theorem ALow17prefix4 : (List.range' 544 5).all checkA = true := by
  exact range_all_combine checkA 544 4 1 ALow17prefix3 ALow17single4
theorem ALow17single5 : (List.range' 549 1).all checkA = true := by
  change (checkA 549 && true) = true
  simp only [ARow549, Bool.true_and]
theorem ALow17prefix5 : (List.range' 544 6).all checkA = true := by
  exact range_all_combine checkA 544 5 1 ALow17prefix4 ALow17single5
theorem ALow17single6 : (List.range' 550 1).all checkA = true := by
  change (checkA 550 && true) = true
  simp only [ARow550, Bool.true_and]
theorem ALow17prefix6 : (List.range' 544 7).all checkA = true := by
  exact range_all_combine checkA 544 6 1 ALow17prefix5 ALow17single6
theorem ALow17single7 : (List.range' 551 1).all checkA = true := by
  change (checkA 551 && true) = true
  simp only [ARow551, Bool.true_and]
theorem ALow17prefix7 : (List.range' 544 8).all checkA = true := by
  exact range_all_combine checkA 544 7 1 ALow17prefix6 ALow17single7
theorem ALow17single8 : (List.range' 552 1).all checkA = true := by
  change (checkA 552 && true) = true
  simp only [ARow552, Bool.true_and]
theorem ALow17prefix8 : (List.range' 544 9).all checkA = true := by
  exact range_all_combine checkA 544 8 1 ALow17prefix7 ALow17single8
theorem ALow17single9 : (List.range' 553 1).all checkA = true := by
  change (checkA 553 && true) = true
  simp only [ARow553, Bool.true_and]
theorem ALow17prefix9 : (List.range' 544 10).all checkA = true := by
  exact range_all_combine checkA 544 9 1 ALow17prefix8 ALow17single9
theorem ALow17single10 : (List.range' 554 1).all checkA = true := by
  change (checkA 554 && true) = true
  simp only [ARow554, Bool.true_and]
theorem ALow17prefix10 : (List.range' 544 11).all checkA = true := by
  exact range_all_combine checkA 544 10 1 ALow17prefix9 ALow17single10
theorem ALow17single11 : (List.range' 555 1).all checkA = true := by
  change (checkA 555 && true) = true
  simp only [ARow555, Bool.true_and]
theorem ALow17prefix11 : (List.range' 544 12).all checkA = true := by
  exact range_all_combine checkA 544 11 1 ALow17prefix10 ALow17single11
theorem ALow17single12 : (List.range' 556 1).all checkA = true := by
  change (checkA 556 && true) = true
  simp only [ARow556, Bool.true_and]
theorem ALow17prefix12 : (List.range' 544 13).all checkA = true := by
  exact range_all_combine checkA 544 12 1 ALow17prefix11 ALow17single12
theorem ALow17single13 : (List.range' 557 1).all checkA = true := by
  change (checkA 557 && true) = true
  simp only [ARow557, Bool.true_and]
theorem ALow17prefix13 : (List.range' 544 14).all checkA = true := by
  exact range_all_combine checkA 544 13 1 ALow17prefix12 ALow17single13
theorem ALow17single14 : (List.range' 558 1).all checkA = true := by
  change (checkA 558 && true) = true
  simp only [ARow558, Bool.true_and]
theorem ALow17prefix14 : (List.range' 544 15).all checkA = true := by
  exact range_all_combine checkA 544 14 1 ALow17prefix13 ALow17single14
theorem ALow17single15 : (List.range' 559 1).all checkA = true := by
  change (checkA 559 && true) = true
  simp only [ARow559, Bool.true_and]
theorem ALow17prefix15 : (List.range' 544 16).all checkA = true := by
  exact range_all_combine checkA 544 15 1 ALow17prefix14 ALow17single15
theorem ALow17single16 : (List.range' 560 1).all checkA = true := by
  change (checkA 560 && true) = true
  simp only [ARow560, Bool.true_and]
theorem ALow17prefix16 : (List.range' 544 17).all checkA = true := by
  exact range_all_combine checkA 544 16 1 ALow17prefix15 ALow17single16
theorem ALow17single17 : (List.range' 561 1).all checkA = true := by
  change (checkA 561 && true) = true
  simp only [ARow561, Bool.true_and]
theorem ALow17prefix17 : (List.range' 544 18).all checkA = true := by
  exact range_all_combine checkA 544 17 1 ALow17prefix16 ALow17single17
theorem ALow17single18 : (List.range' 562 1).all checkA = true := by
  change (checkA 562 && true) = true
  simp only [ARow562, Bool.true_and]
theorem ALow17prefix18 : (List.range' 544 19).all checkA = true := by
  exact range_all_combine checkA 544 18 1 ALow17prefix17 ALow17single18
theorem ALow17single19 : (List.range' 563 1).all checkA = true := by
  change (checkA 563 && true) = true
  simp only [ARow563, Bool.true_and]
theorem ALow17prefix19 : (List.range' 544 20).all checkA = true := by
  exact range_all_combine checkA 544 19 1 ALow17prefix18 ALow17single19
theorem ALow17single20 : (List.range' 564 1).all checkA = true := by
  change (checkA 564 && true) = true
  simp only [ARow564, Bool.true_and]
theorem ALow17prefix20 : (List.range' 544 21).all checkA = true := by
  exact range_all_combine checkA 544 20 1 ALow17prefix19 ALow17single20
theorem ALow17single21 : (List.range' 565 1).all checkA = true := by
  change (checkA 565 && true) = true
  simp only [ARow565, Bool.true_and]
theorem ALow17prefix21 : (List.range' 544 22).all checkA = true := by
  exact range_all_combine checkA 544 21 1 ALow17prefix20 ALow17single21
theorem ALow17single22 : (List.range' 566 1).all checkA = true := by
  change (checkA 566 && true) = true
  simp only [ARow566, Bool.true_and]
theorem ALow17prefix22 : (List.range' 544 23).all checkA = true := by
  exact range_all_combine checkA 544 22 1 ALow17prefix21 ALow17single22
theorem ALow17single23 : (List.range' 567 1).all checkA = true := by
  change (checkA 567 && true) = true
  simp only [ARow567, Bool.true_and]
theorem ALow17prefix23 : (List.range' 544 24).all checkA = true := by
  exact range_all_combine checkA 544 23 1 ALow17prefix22 ALow17single23
theorem ALow17single24 : (List.range' 568 1).all checkA = true := by
  change (checkA 568 && true) = true
  simp only [ARow568, Bool.true_and]
theorem ALow17prefix24 : (List.range' 544 25).all checkA = true := by
  exact range_all_combine checkA 544 24 1 ALow17prefix23 ALow17single24
theorem ALow17single25 : (List.range' 569 1).all checkA = true := by
  change (checkA 569 && true) = true
  simp only [ARow569, Bool.true_and]
theorem ALow17prefix25 : (List.range' 544 26).all checkA = true := by
  exact range_all_combine checkA 544 25 1 ALow17prefix24 ALow17single25
theorem ALow17single26 : (List.range' 570 1).all checkA = true := by
  change (checkA 570 && true) = true
  simp only [ARow570, Bool.true_and]
theorem ALow17prefix26 : (List.range' 544 27).all checkA = true := by
  exact range_all_combine checkA 544 26 1 ALow17prefix25 ALow17single26
theorem ALow17single27 : (List.range' 571 1).all checkA = true := by
  change (checkA 571 && true) = true
  simp only [ARow571, Bool.true_and]
theorem ALow17prefix27 : (List.range' 544 28).all checkA = true := by
  exact range_all_combine checkA 544 27 1 ALow17prefix26 ALow17single27
theorem ALow17single28 : (List.range' 572 1).all checkA = true := by
  change (checkA 572 && true) = true
  simp only [ARow572, Bool.true_and]
theorem ALow17prefix28 : (List.range' 544 29).all checkA = true := by
  exact range_all_combine checkA 544 28 1 ALow17prefix27 ALow17single28
theorem ALow17single29 : (List.range' 573 1).all checkA = true := by
  change (checkA 573 && true) = true
  simp only [ARow573, Bool.true_and]
theorem ALow17prefix29 : (List.range' 544 30).all checkA = true := by
  exact range_all_combine checkA 544 29 1 ALow17prefix28 ALow17single29
theorem ALow17single30 : (List.range' 574 1).all checkA = true := by
  change (checkA 574 && true) = true
  simp only [ARow574, Bool.true_and]
theorem ALow17prefix30 : (List.range' 544 31).all checkA = true := by
  exact range_all_combine checkA 544 30 1 ALow17prefix29 ALow17single30
theorem ALow17single31 : (List.range' 575 1).all checkA = true := by
  change (checkA 575 && true) = true
  simp only [ARow575, Bool.true_and]
theorem ALow17prefix31 : (List.range' 544 32).all checkA = true := by
  exact range_all_combine checkA 544 31 1 ALow17prefix30 ALow17single31
theorem ALow17 : (List.range' 544 32).all checkA = true := ALow17prefix31
end SunIdealNumeric

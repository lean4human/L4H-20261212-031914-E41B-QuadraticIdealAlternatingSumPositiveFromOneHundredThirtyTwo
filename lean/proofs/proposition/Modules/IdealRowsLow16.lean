import IdealNumericParts
namespace SunIdealNumeric
theorem RRow512part1 : blocks chiPrefix (fun q => (q : Int)) 512 480 40 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 512 480 40 12 513 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 512 468 513 (by decide)) (by decide)
theorem RRow512part0 : blocks chiPrefix (fun q => (q : Int)) 512 512 1 = (562 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 512 512 1 32 40 (554) (8) (562)
    (by decide) (by decide) (by decide) (RRow512part1) (by decide)
theorem RRow512 : checkR 512 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow512part0]
  decide
theorem ARow512part1 : blocks rTable aTable 512 480 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 512 480 43 11 513 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 512 469 513 (by decide)) (by decide)
theorem ARow512part0 : blocks rTable aTable 512 512 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 512 512 2 32 43 (-180) (207) (27)
    (by decide) (by decide) (by decide) (ARow512part1) (by decide)
theorem ARow512 : checkA 512 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (512 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow512part0]
  decide
theorem RRow513part1 : blocks chiPrefix (fun q => (q : Int)) 513 481 40 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 513 481 40 12 514 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 513 469 514 (by decide)) (by decide)
theorem RRow513part0 : blocks chiPrefix (fun q => (q : Int)) 513 513 1 = (570 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 513 513 1 32 40 (559) (11) (570)
    (by decide) (by decide) (by decide) (RRow513part1) (by decide)
theorem RRow513 : checkR 513 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow513part0]
  decide
theorem ARow513part1 : blocks rTable aTable 513 481 43 = (215 : Int) := by
  exact blocks_piece rTable aTable 513 481 43 11 514 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 513 470 514 (by decide)) (by decide)
theorem ARow513part0 : blocks rTable aTable 513 513 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 513 513 2 32 43 (-196) (215) (19)
    (by decide) (by decide) (by decide) (ARow513part1) (by decide)
theorem ARow513 : checkA 513 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (513 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow513part0]
  decide
theorem RRow514part1 : blocks chiPrefix (fun q => (q : Int)) 514 482 40 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 514 482 40 12 515 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 514 470 515 (by decide)) (by decide)
theorem RRow514part0 : blocks chiPrefix (fun q => (q : Int)) 514 514 1 = (572 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 514 514 1 32 40 (560) (12) (572)
    (by decide) (by decide) (by decide) (RRow514part1) (by decide)
theorem RRow514 : checkR 514 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow514part0]
  decide
theorem ARow514part1 : blocks rTable aTable 514 482 43 = (215 : Int) := by
  exact blocks_piece rTable aTable 514 482 43 11 515 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 514 471 515 (by decide)) (by decide)
theorem ARow514part0 : blocks rTable aTable 514 514 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 514 514 2 32 43 (-198) (215) (17)
    (by decide) (by decide) (by decide) (ARow514part1) (by decide)
theorem ARow514 : checkA 514 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (514 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow514part0]
  decide
theorem RRow515part1 : blocks chiPrefix (fun q => (q : Int)) 515 483 40 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 515 483 40 12 516 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 515 471 516 (by decide)) (by decide)
theorem RRow515part0 : blocks chiPrefix (fun q => (q : Int)) 515 515 1 = (572 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 515 515 1 32 40 (560) (12) (572)
    (by decide) (by decide) (by decide) (RRow515part1) (by decide)
theorem RRow515 : checkR 515 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow515part0]
  decide
theorem ARow515part1 : blocks rTable aTable 515 483 43 = (215 : Int) := by
  exact blocks_piece rTable aTable 515 483 43 11 516 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 515 472 516 (by decide)) (by decide)
theorem ARow515part0 : blocks rTable aTable 515 515 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 515 515 2 32 43 (-198) (215) (17)
    (by decide) (by decide) (by decide) (ARow515part1) (by decide)
theorem ARow515 : checkA 515 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (515 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow515part0]
  decide
theorem RRow516part1 : blocks chiPrefix (fun q => (q : Int)) 516 484 40 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 516 484 40 12 517 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 516 472 517 (by decide)) (by decide)
theorem RRow516part0 : blocks chiPrefix (fun q => (q : Int)) 516 516 1 = (576 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 516 516 1 32 40 (562) (14) (576)
    (by decide) (by decide) (by decide) (RRow516part1) (by decide)
theorem RRow516 : checkR 516 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow516part0]
  decide
theorem ARow516part1 : blocks rTable aTable 516 484 44 = (217 : Int) := by
  exact blocks_piece rTable aTable 516 484 44 11 517 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 516 473 517 (by decide)) (by decide)
theorem ARow516part0 : blocks rTable aTable 516 516 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 516 516 2 32 44 (-204) (217) (13)
    (by decide) (by decide) (by decide) (ARow516part1) (by decide)
theorem ARow516 : checkA 516 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (516 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow516part0]
  decide
theorem RRow517part1 : blocks chiPrefix (fun q => (q : Int)) 517 485 40 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 517 485 40 12 518 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 517 473 518 (by decide)) (by decide)
theorem RRow517part0 : blocks chiPrefix (fun q => (q : Int)) 517 517 1 = (576 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 517 517 1 32 40 (564) (12) (576)
    (by decide) (by decide) (by decide) (RRow517part1) (by decide)
theorem RRow517 : checkR 517 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow517part0]
  decide
theorem ARow517part1 : blocks rTable aTable 517 485 44 = (217 : Int) := by
  exact blocks_piece rTable aTable 517 485 44 11 518 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 517 474 518 (by decide)) (by decide)
theorem ARow517part0 : blocks rTable aTable 517 517 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 517 517 2 32 44 (-204) (217) (13)
    (by decide) (by decide) (by decide) (ARow517part1) (by decide)
theorem ARow517 : checkA 517 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (517 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow517part0]
  decide
theorem RRow518part1 : blocks chiPrefix (fun q => (q : Int)) 518 486 40 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 518 486 40 12 519 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 518 474 519 (by decide)) (by decide)
theorem RRow518part0 : blocks chiPrefix (fun q => (q : Int)) 518 518 1 = (576 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 518 518 1 32 40 (563) (13) (576)
    (by decide) (by decide) (by decide) (RRow518part1) (by decide)
theorem RRow518 : checkR 518 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow518part0]
  decide
theorem ARow518part1 : blocks rTable aTable 518 486 44 = (217 : Int) := by
  exact blocks_piece rTable aTable 518 486 44 11 519 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 518 475 519 (by decide)) (by decide)
theorem ARow518part0 : blocks rTable aTable 518 518 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 518 518 2 32 44 (-204) (217) (13)
    (by decide) (by decide) (by decide) (ARow518part1) (by decide)
theorem ARow518 : checkA 518 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (518 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow518part0]
  decide
theorem RRow519part1 : blocks chiPrefix (fun q => (q : Int)) 519 487 40 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 519 487 40 12 520 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 519 475 520 (by decide)) (by decide)
theorem RRow519part0 : blocks chiPrefix (fun q => (q : Int)) 519 519 1 = (576 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 519 519 1 32 40 (565) (11) (576)
    (by decide) (by decide) (by decide) (RRow519part1) (by decide)
theorem RRow519 : checkR 519 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow519part0]
  decide
theorem ARow519part1 : blocks rTable aTable 519 487 44 = (217 : Int) := by
  exact blocks_piece rTable aTable 519 487 44 11 520 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 519 476 520 (by decide)) (by decide)
theorem ARow519part0 : blocks rTable aTable 519 519 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 519 519 2 32 44 (-204) (217) (13)
    (by decide) (by decide) (by decide) (ARow519part1) (by decide)
theorem ARow519 : checkA 519 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (519 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow519part0]
  decide
theorem RRow520part1 : blocks chiPrefix (fun q => (q : Int)) 520 488 41 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 520 488 41 12 521 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 520 476 521 (by decide)) (by decide)
theorem RRow520part0 : blocks chiPrefix (fun q => (q : Int)) 520 520 1 = (576 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 520 520 1 32 41 (564) (12) (576)
    (by decide) (by decide) (by decide) (RRow520part1) (by decide)
theorem RRow520 : checkR 520 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow520part0]
  decide
theorem ARow520part1 : blocks rTable aTable 520 488 44 = (217 : Int) := by
  exact blocks_piece rTable aTable 520 488 44 11 521 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 520 477 521 (by decide)) (by decide)
theorem ARow520part0 : blocks rTable aTable 520 520 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 520 520 2 32 44 (-204) (217) (13)
    (by decide) (by decide) (by decide) (ARow520part1) (by decide)
theorem ARow520 : checkA 520 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (520 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow520part0]
  decide
theorem RRow521part1 : blocks chiPrefix (fun q => (q : Int)) 521 489 41 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 521 489 41 12 522 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 521 477 522 (by decide)) (by decide)
theorem RRow521part0 : blocks chiPrefix (fun q => (q : Int)) 521 521 1 = (578 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 521 521 1 32 41 (565) (13) (578)
    (by decide) (by decide) (by decide) (RRow521part1) (by decide)
theorem RRow521 : checkR 521 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow521part0]
  decide
theorem ARow521part1 : blocks rTable aTable 521 489 44 = (219 : Int) := by
  exact blocks_piece rTable aTable 521 489 44 11 522 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 521 478 522 (by decide)) (by decide)
theorem ARow521part0 : blocks rTable aTable 521 521 2 = (15 : Int) := by
  exact blocks_piece rTable aTable 521 521 2 32 44 (-204) (219) (15)
    (by decide) (by decide) (by decide) (ARow521part1) (by decide)
theorem ARow521 : checkA 521 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (521 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow521part0]
  decide
theorem RRow522part1 : blocks chiPrefix (fun q => (q : Int)) 522 490 41 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 522 490 41 12 523 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 522 478 523 (by decide)) (by decide)
theorem RRow522part0 : blocks chiPrefix (fun q => (q : Int)) 522 522 1 = (578 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 522 522 1 32 41 (567) (11) (578)
    (by decide) (by decide) (by decide) (RRow522part1) (by decide)
theorem RRow522 : checkR 522 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow522part0]
  decide
theorem ARow522part1 : blocks rTable aTable 522 490 44 = (219 : Int) := by
  exact blocks_piece rTable aTable 522 490 44 11 523 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 522 479 523 (by decide)) (by decide)
theorem ARow522part0 : blocks rTable aTable 522 522 2 = (15 : Int) := by
  exact blocks_piece rTable aTable 522 522 2 32 44 (-204) (219) (15)
    (by decide) (by decide) (by decide) (ARow522part1) (by decide)
theorem ARow522 : checkA 522 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (522 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow522part0]
  decide
theorem RRow523part1 : blocks chiPrefix (fun q => (q : Int)) 523 491 41 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 523 491 41 12 524 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 523 479 524 (by decide)) (by decide)
theorem RRow523part0 : blocks chiPrefix (fun q => (q : Int)) 523 523 1 = (580 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 523 523 1 32 41 (568) (12) (580)
    (by decide) (by decide) (by decide) (RRow523part1) (by decide)
theorem RRow523 : checkR 523 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow523part0]
  decide
theorem ARow523part1 : blocks rTable aTable 523 491 44 = (221 : Int) := by
  exact blocks_piece rTable aTable 523 491 44 11 524 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 523 480 524 (by decide)) (by decide)
theorem ARow523part0 : blocks rTable aTable 523 523 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 523 523 2 32 44 (-204) (221) (17)
    (by decide) (by decide) (by decide) (ARow523part1) (by decide)
theorem ARow523 : checkA 523 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (523 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow523part0]
  decide
theorem RRow524part1 : blocks chiPrefix (fun q => (q : Int)) 524 492 41 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 524 492 41 12 525 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 524 480 525 (by decide)) (by decide)
theorem RRow524part0 : blocks chiPrefix (fun q => (q : Int)) 524 524 1 = (582 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 524 524 1 32 41 (569) (13) (582)
    (by decide) (by decide) (by decide) (RRow524part1) (by decide)
theorem RRow524 : checkR 524 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow524part0]
  decide
theorem ARow524part1 : blocks rTable aTable 524 492 44 = (223 : Int) := by
  exact blocks_piece rTable aTable 524 492 44 11 525 (223) (0) (223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 524 481 525 (by decide)) (by decide)
theorem ARow524part0 : blocks rTable aTable 524 524 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 524 524 2 32 44 (-204) (223) (19)
    (by decide) (by decide) (by decide) (ARow524part1) (by decide)
theorem ARow524 : checkA 524 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (524 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow524part0]
  decide
theorem RRow525part1 : blocks chiPrefix (fun q => (q : Int)) 525 493 41 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 525 493 41 12 526 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 525 481 526 (by decide)) (by decide)
theorem RRow525part0 : blocks chiPrefix (fun q => (q : Int)) 525 525 1 = (582 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 525 525 1 32 41 (569) (13) (582)
    (by decide) (by decide) (by decide) (RRow525part1) (by decide)
theorem RRow525 : checkR 525 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow525part0]
  decide
theorem ARow525part1 : blocks rTable aTable 525 493 44 = (223 : Int) := by
  exact blocks_piece rTable aTable 525 493 44 11 526 (223) (0) (223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 525 482 526 (by decide)) (by decide)
theorem ARow525part0 : blocks rTable aTable 525 525 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 525 525 2 32 44 (-204) (223) (19)
    (by decide) (by decide) (by decide) (ARow525part1) (by decide)
theorem ARow525 : checkA 525 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (525 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow525part0]
  decide
theorem RRow526part1 : blocks chiPrefix (fun q => (q : Int)) 526 494 41 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 526 494 41 12 527 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 526 482 527 (by decide)) (by decide)
theorem RRow526part0 : blocks chiPrefix (fun q => (q : Int)) 526 526 1 = (582 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 526 526 1 32 41 (570) (12) (582)
    (by decide) (by decide) (by decide) (RRow526part1) (by decide)
theorem RRow526 : checkR 526 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow526part0]
  decide
theorem ARow526part1 : blocks rTable aTable 526 494 44 = (223 : Int) := by
  exact blocks_piece rTable aTable 526 494 44 11 527 (223) (0) (223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 526 483 527 (by decide)) (by decide)
theorem ARow526part0 : blocks rTable aTable 526 526 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 526 526 2 32 44 (-204) (223) (19)
    (by decide) (by decide) (by decide) (ARow526part1) (by decide)
theorem ARow526 : checkA 526 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (526 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow526part0]
  decide
theorem RRow527part1 : blocks chiPrefix (fun q => (q : Int)) 527 495 41 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 527 495 41 12 528 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 527 483 528 (by decide)) (by decide)
theorem RRow527part0 : blocks chiPrefix (fun q => (q : Int)) 527 527 1 = (582 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 527 527 1 32 41 (571) (11) (582)
    (by decide) (by decide) (by decide) (RRow527part1) (by decide)
theorem RRow527 : checkR 527 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow527part0]
  decide
theorem ARow527part1 : blocks rTable aTable 527 495 44 = (223 : Int) := by
  exact blocks_piece rTable aTable 527 495 44 11 528 (223) (0) (223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 527 484 528 (by decide)) (by decide)
theorem ARow527part0 : blocks rTable aTable 527 527 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 527 527 2 32 44 (-204) (223) (19)
    (by decide) (by decide) (by decide) (ARow527part1) (by decide)
theorem ARow527 : checkA 527 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (527 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow527part0]
  decide
theorem RRow528part1 : blocks chiPrefix (fun q => (q : Int)) 528 496 41 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 528 496 41 12 529 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 528 484 529 (by decide)) (by decide)
theorem RRow528part0 : blocks chiPrefix (fun q => (q : Int)) 528 528 1 = (586 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 528 528 1 32 41 (575) (11) (586)
    (by decide) (by decide) (by decide) (RRow528part1) (by decide)
theorem RRow528 : checkR 528 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow528part0]
  decide
theorem ARow528part1 : blocks rTable aTable 528 496 45 = (217 : Int) := by
  exact blocks_piece rTable aTable 528 496 45 11 529 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 528 485 529 (by decide)) (by decide)
theorem ARow528part0 : blocks rTable aTable 528 528 2 = (15 : Int) := by
  exact blocks_piece rTable aTable 528 528 2 32 45 (-202) (217) (15)
    (by decide) (by decide) (by decide) (ARow528part1) (by decide)
theorem ARow528 : checkA 528 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (528 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow528part0]
  decide
theorem RRow529part1 : blocks chiPrefix (fun q => (q : Int)) 529 497 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 529 497 38 13 530 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 529 484 530 (by decide)) (by decide)
theorem RRow529part0 : blocks chiPrefix (fun q => (q : Int)) 529 529 1 = (587 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 529 529 1 32 38 (588) (-1) (587)
    (by decide) (by decide) (by decide) (RRow529part1) (by decide)
theorem RRow529 : checkR 529 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow529part0]
  decide
theorem ARow529part1 : blocks rTable aTable 529 497 41 = (212 : Int) := by
  exact blocks_piece rTable aTable 529 497 41 12 530 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 529 485 530 (by decide)) (by decide)
theorem ARow529part0 : blocks rTable aTable 529 529 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 529 529 2 32 41 (-196) (212) (16)
    (by decide) (by decide) (by decide) (ARow529part1) (by decide)
theorem ARow529 : checkA 529 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (529 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow529part0]
  decide
theorem RRow530part1 : blocks chiPrefix (fun q => (q : Int)) 530 498 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 530 498 38 13 531 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 530 485 531 (by decide)) (by decide)
theorem RRow530part0 : blocks chiPrefix (fun q => (q : Int)) 530 530 1 = (587 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 530 530 1 32 38 (588) (-1) (587)
    (by decide) (by decide) (by decide) (RRow530part1) (by decide)
theorem RRow530 : checkR 530 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow530part0]
  decide
theorem ARow530part1 : blocks rTable aTable 530 498 41 = (212 : Int) := by
  exact blocks_piece rTable aTable 530 498 41 12 531 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 530 486 531 (by decide)) (by decide)
theorem ARow530part0 : blocks rTable aTable 530 530 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 530 530 2 32 41 (-196) (212) (16)
    (by decide) (by decide) (by decide) (ARow530part1) (by decide)
theorem ARow530 : checkA 530 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (530 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow530part0]
  decide
theorem RRow531part1 : blocks chiPrefix (fun q => (q : Int)) 531 499 38 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 531 499 38 13 532 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 531 486 532 (by decide)) (by decide)
theorem RRow531part0 : blocks chiPrefix (fun q => (q : Int)) 531 531 1 = (593 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 531 531 1 32 38 (591) (2) (593)
    (by decide) (by decide) (by decide) (RRow531part1) (by decide)
theorem RRow531 : checkR 531 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow531part0]
  decide
theorem ARow531part1 : blocks rTable aTable 531 499 41 = (216 : Int) := by
  exact blocks_piece rTable aTable 531 499 41 12 532 (216) (0) (216)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 531 487 532 (by decide)) (by decide)
theorem ARow531part0 : blocks rTable aTable 531 531 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 531 531 2 32 41 (-194) (216) (22)
    (by decide) (by decide) (by decide) (ARow531part1) (by decide)
theorem ARow531 : checkA 531 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (531 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow531part0]
  decide
theorem RRow532part1 : blocks chiPrefix (fun q => (q : Int)) 532 500 39 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 532 500 39 13 533 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 532 487 533 (by decide)) (by decide)
theorem RRow532part0 : blocks chiPrefix (fun q => (q : Int)) 532 532 1 = (593 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 532 532 1 32 39 (592) (1) (593)
    (by decide) (by decide) (by decide) (RRow532part1) (by decide)
theorem RRow532 : checkR 532 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow532part0]
  decide
theorem ARow532part1 : blocks rTable aTable 532 500 41 = (216 : Int) := by
  exact blocks_piece rTable aTable 532 500 41 12 533 (216) (0) (216)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 532 488 533 (by decide)) (by decide)
theorem ARow532part0 : blocks rTable aTable 532 532 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 532 532 2 32 41 (-194) (216) (22)
    (by decide) (by decide) (by decide) (ARow532part1) (by decide)
theorem ARow532 : checkA 532 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (532 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow532part0]
  decide
theorem RRow533part1 : blocks chiPrefix (fun q => (q : Int)) 533 501 39 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 533 501 39 13 534 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 533 488 534 (by decide)) (by decide)
theorem RRow533part0 : blocks chiPrefix (fun q => (q : Int)) 533 533 1 = (593 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 533 533 1 32 39 (592) (1) (593)
    (by decide) (by decide) (by decide) (RRow533part1) (by decide)
theorem RRow533 : checkR 533 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow533part0]
  decide
theorem ARow533part1 : blocks rTable aTable 533 501 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 533 501 42 12 534 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 533 489 534 (by decide)) (by decide)
theorem ARow533part0 : blocks rTable aTable 533 533 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 533 533 2 32 42 (-196) (218) (22)
    (by decide) (by decide) (by decide) (ARow533part1) (by decide)
theorem ARow533 : checkA 533 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (533 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow533part0]
  decide
theorem RRow534part1 : blocks chiPrefix (fun q => (q : Int)) 534 502 39 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 534 502 39 13 535 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 534 489 535 (by decide)) (by decide)
theorem RRow534part0 : blocks chiPrefix (fun q => (q : Int)) 534 534 1 = (597 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 534 534 1 32 39 (594) (3) (597)
    (by decide) (by decide) (by decide) (RRow534part1) (by decide)
theorem RRow534 : checkR 534 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow534part0]
  decide
theorem ARow534part1 : blocks rTable aTable 534 502 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 534 502 42 12 535 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 534 490 535 (by decide)) (by decide)
theorem ARow534part0 : blocks rTable aTable 534 534 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 534 534 2 32 42 (-192) (218) (26)
    (by decide) (by decide) (by decide) (ARow534part1) (by decide)
theorem ARow534 : checkA 534 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (534 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow534part0]
  decide
theorem RRow535part1 : blocks chiPrefix (fun q => (q : Int)) 535 503 39 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 535 503 39 13 536 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 535 490 536 (by decide)) (by decide)
theorem RRow535part0 : blocks chiPrefix (fun q => (q : Int)) 535 535 1 = (597 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 535 535 1 32 39 (594) (3) (597)
    (by decide) (by decide) (by decide) (RRow535part1) (by decide)
theorem RRow535 : checkR 535 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow535part0]
  decide
theorem ARow535part1 : blocks rTable aTable 535 503 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 535 503 42 12 536 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 535 491 536 (by decide)) (by decide)
theorem ARow535part0 : blocks rTable aTable 535 535 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 535 535 2 32 42 (-192) (218) (26)
    (by decide) (by decide) (by decide) (ARow535part1) (by decide)
theorem ARow535 : checkA 535 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (535 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow535part0]
  decide
theorem RRow536part1 : blocks chiPrefix (fun q => (q : Int)) 536 504 39 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 536 504 39 13 537 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 536 491 537 (by decide)) (by decide)
theorem RRow536part0 : blocks chiPrefix (fun q => (q : Int)) 536 536 1 = (599 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 536 536 1 32 39 (595) (4) (599)
    (by decide) (by decide) (by decide) (RRow536part1) (by decide)
theorem RRow536 : checkR 536 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow536part0]
  decide
theorem ARow536part1 : blocks rTable aTable 536 504 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 536 504 42 12 537 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 536 492 537 (by decide)) (by decide)
theorem ARow536part0 : blocks rTable aTable 536 536 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 536 536 2 32 42 (-194) (218) (24)
    (by decide) (by decide) (by decide) (ARow536part1) (by decide)
theorem ARow536 : checkA 536 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (536 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow536part0]
  decide
theorem RRow537part1 : blocks chiPrefix (fun q => (q : Int)) 537 505 39 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 537 505 39 13 538 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 537 492 538 (by decide)) (by decide)
theorem RRow537part0 : blocks chiPrefix (fun q => (q : Int)) 537 537 1 = (603 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 537 537 1 32 39 (597) (6) (603)
    (by decide) (by decide) (by decide) (RRow537part1) (by decide)
theorem RRow537 : checkR 537 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow537part0]
  decide
theorem ARow537part1 : blocks rTable aTable 537 505 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 537 505 42 12 538 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 537 493 538 (by decide)) (by decide)
theorem ARow537part0 : blocks rTable aTable 537 537 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 537 537 2 32 42 (-198) (218) (20)
    (by decide) (by decide) (by decide) (ARow537part1) (by decide)
theorem ARow537 : checkA 537 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (537 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow537part0]
  decide
theorem RRow538part1 : blocks chiPrefix (fun q => (q : Int)) 538 506 39 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 538 506 39 13 539 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 538 493 539 (by decide)) (by decide)
theorem RRow538part0 : blocks chiPrefix (fun q => (q : Int)) 538 538 1 = (603 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 538 538 1 32 39 (598) (5) (603)
    (by decide) (by decide) (by decide) (RRow538part1) (by decide)
theorem RRow538 : checkR 538 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow538part0]
  decide
theorem ARow538part1 : blocks rTable aTable 538 506 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 538 506 42 12 539 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 538 494 539 (by decide)) (by decide)
theorem ARow538part0 : blocks rTable aTable 538 538 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 538 538 2 32 42 (-198) (218) (20)
    (by decide) (by decide) (by decide) (ARow538part1) (by decide)
theorem ARow538 : checkA 538 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (538 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow538part0]
  decide
theorem RRow539part1 : blocks chiPrefix (fun q => (q : Int)) 539 507 39 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 539 507 39 13 540 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 539 494 540 (by decide)) (by decide)
theorem RRow539part0 : blocks chiPrefix (fun q => (q : Int)) 539 539 1 = (605 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 539 539 1 32 39 (599) (6) (605)
    (by decide) (by decide) (by decide) (RRow539part1) (by decide)
theorem RRow539 : checkR 539 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow539part0]
  decide
theorem ARow539part1 : blocks rTable aTable 539 507 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 539 507 42 12 540 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 539 495 540 (by decide)) (by decide)
theorem ARow539part0 : blocks rTable aTable 539 539 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 539 539 2 32 42 (-200) (218) (18)
    (by decide) (by decide) (by decide) (ARow539part1) (by decide)
theorem ARow539 : checkA 539 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (539 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow539part0]
  decide
theorem RRow540part1 : blocks chiPrefix (fun q => (q : Int)) 540 508 39 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 540 508 39 13 541 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 540 495 541 (by decide)) (by decide)
theorem RRow540part0 : blocks chiPrefix (fun q => (q : Int)) 540 540 1 = (605 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 540 540 1 32 39 (601) (4) (605)
    (by decide) (by decide) (by decide) (RRow540part1) (by decide)
theorem RRow540 : checkR 540 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow540part0]
  decide
theorem ARow540part1 : blocks rTable aTable 540 508 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 540 508 42 12 541 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 540 496 541 (by decide)) (by decide)
theorem ARow540part0 : blocks rTable aTable 540 540 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 540 540 2 32 42 (-200) (218) (18)
    (by decide) (by decide) (by decide) (ARow540part1) (by decide)
theorem ARow540 : checkA 540 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (540 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow540part0]
  decide
theorem RRow541part1 : blocks chiPrefix (fun q => (q : Int)) 541 509 39 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 541 509 39 13 542 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 541 496 542 (by decide)) (by decide)
theorem RRow541part0 : blocks chiPrefix (fun q => (q : Int)) 541 541 1 = (605 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 541 541 1 32 39 (602) (3) (605)
    (by decide) (by decide) (by decide) (RRow541part1) (by decide)
theorem RRow541 : checkR 541 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow541part0]
  decide
theorem ARow541part1 : blocks rTable aTable 541 509 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 541 509 42 12 542 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 541 497 542 (by decide)) (by decide)
theorem ARow541part0 : blocks rTable aTable 541 541 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 541 541 2 32 42 (-200) (218) (18)
    (by decide) (by decide) (by decide) (ARow541part1) (by decide)
theorem ARow541 : checkA 541 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (541 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow541part0]
  decide
theorem RRow542part1 : blocks chiPrefix (fun q => (q : Int)) 542 510 39 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 542 510 39 13 543 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 542 497 543 (by decide)) (by decide)
theorem RRow542part0 : blocks chiPrefix (fun q => (q : Int)) 542 542 1 = (605 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 542 542 1 32 39 (603) (2) (605)
    (by decide) (by decide) (by decide) (RRow542part1) (by decide)
theorem RRow542 : checkR 542 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow542part0]
  decide
theorem ARow542part1 : blocks rTable aTable 542 510 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 542 510 42 12 543 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 542 498 543 (by decide)) (by decide)
theorem ARow542part0 : blocks rTable aTable 542 542 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 542 542 2 32 42 (-200) (218) (18)
    (by decide) (by decide) (by decide) (ARow542part1) (by decide)
theorem ARow542 : checkA 542 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (542 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow542part0]
  decide
theorem RRow543part1 : blocks chiPrefix (fun q => (q : Int)) 543 511 39 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 543 511 39 13 544 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 543 498 544 (by decide)) (by decide)
theorem RRow543part0 : blocks chiPrefix (fun q => (q : Int)) 543 543 1 = (605 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 543 543 1 32 39 (605) (0) (605)
    (by decide) (by decide) (by decide) (RRow543part1) (by decide)
theorem RRow543 : checkR 543 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow543part0]
  decide
theorem ARow543part1 : blocks rTable aTable 543 511 42 = (218 : Int) := by
  exact blocks_piece rTable aTable 543 511 42 12 544 (218) (0) (218)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 543 499 544 (by decide)) (by decide)
theorem ARow543part0 : blocks rTable aTable 543 543 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 543 543 2 32 42 (-200) (218) (18)
    (by decide) (by decide) (by decide) (ARow543part1) (by decide)
theorem ARow543 : checkA 543 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (543 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow543part0]
  decide
theorem RLow16 : (List.range' 512 32).all checkR = true := by
  change (checkR 512 && checkR 513 && checkR 514 && checkR 515 && checkR 516 && checkR 517 && checkR 518 && checkR 519 && checkR 520 && checkR 521 && checkR 522 && checkR 523 && checkR 524 && checkR 525 && checkR 526 && checkR 527 && checkR 528 && checkR 529 && checkR 530 && checkR 531 && checkR 532 && checkR 533 && checkR 534 && checkR 535 && checkR 536 && checkR 537 && checkR 538 && checkR 539 && checkR 540 && checkR 541 && checkR 542 && checkR 543 && true) = true
  simp only [RRow512, RRow513, RRow514, RRow515, RRow516, RRow517, RRow518, RRow519, RRow520, RRow521, RRow522, RRow523, RRow524, RRow525, RRow526, RRow527, RRow528, RRow529, RRow530, RRow531, RRow532, RRow533, RRow534, RRow535, RRow536, RRow537, RRow538, RRow539, RRow540, RRow541, RRow542, RRow543, Bool.true_and]
theorem ALow16 : (List.range' 512 32).all checkA = true := by
  change (checkA 512 && checkA 513 && checkA 514 && checkA 515 && checkA 516 && checkA 517 && checkA 518 && checkA 519 && checkA 520 && checkA 521 && checkA 522 && checkA 523 && checkA 524 && checkA 525 && checkA 526 && checkA 527 && checkA 528 && checkA 529 && checkA 530 && checkA 531 && checkA 532 && checkA 533 && checkA 534 && checkA 535 && checkA 536 && checkA 537 && checkA 538 && checkA 539 && checkA 540 && checkA 541 && checkA 542 && checkA 543 && true) = true
  simp only [ARow512, ARow513, ARow514, ARow515, ARow516, ARow517, ARow518, ARow519, ARow520, ARow521, ARow522, ARow523, ARow524, ARow525, ARow526, ARow527, ARow528, ARow529, ARow530, ARow531, ARow532, ARow533, ARow534, ARow535, ARow536, ARow537, ARow538, ARow539, ARow540, ARow541, ARow542, ARow543, Bool.true_and]
end SunIdealNumeric

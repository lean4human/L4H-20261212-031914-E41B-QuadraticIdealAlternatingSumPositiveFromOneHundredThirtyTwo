import IdealNumericParts
namespace SunIdealNumeric
theorem RRow576part1 : blocks chiPrefix (fun q => (q : Int)) 576 544 37 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 576 544 37 15 577 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 576 529 577 (by decide)) (by decide)
theorem RRow576part0 : blocks chiPrefix (fun q => (q : Int)) 576 576 1 = (636 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 576 576 1 32 37 (656) (-20) (636)
    (by decide) (by decide) (by decide) (RRow576part1) (by decide)
theorem RRow576 : checkR 576 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow576part0]
  decide
theorem ARow576part1 : blocks rTable aTable 576 544 39 = (217 : Int) := by
  exact blocks_piece rTable aTable 576 544 39 14 577 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 576 530 577 (by decide)) (by decide)
theorem ARow576part0 : blocks rTable aTable 576 576 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 576 576 2 32 39 (-184) (217) (33)
    (by decide) (by decide) (by decide) (ARow576part1) (by decide)
theorem ARow576 : checkA 576 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (576 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow576part0]
  decide
theorem RRow577part1 : blocks chiPrefix (fun q => (q : Int)) 577 545 37 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 577 545 37 15 578 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 577 530 578 (by decide)) (by decide)
theorem RRow577part0 : blocks chiPrefix (fun q => (q : Int)) 577 577 1 = (638 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 577 577 1 32 37 (657) (-19) (638)
    (by decide) (by decide) (by decide) (RRow577part1) (by decide)
theorem RRow577 : checkR 577 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow577part0]
  decide
theorem ARow577part1 : blocks rTable aTable 577 545 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 577 545 39 14 578 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 577 531 578 (by decide)) (by decide)
theorem ARow577part0 : blocks rTable aTable 577 577 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 577 577 2 32 39 (-184) (219) (35)
    (by decide) (by decide) (by decide) (ARow577part1) (by decide)
theorem ARow577 : checkA 577 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (577 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow577part0]
  decide
theorem RRow578part1 : blocks chiPrefix (fun q => (q : Int)) 578 546 37 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 578 546 37 15 579 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 578 531 579 (by decide)) (by decide)
theorem RRow578part0 : blocks chiPrefix (fun q => (q : Int)) 578 578 1 = (641 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 578 578 1 32 37 (659) (-18) (641)
    (by decide) (by decide) (by decide) (RRow578part1) (by decide)
theorem RRow578 : checkR 578 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow578part0]
  decide
theorem ARow578part1 : blocks rTable aTable 578 546 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 578 546 39 14 579 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 578 532 579 (by decide)) (by decide)
theorem ARow578part0 : blocks rTable aTable 578 578 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 578 578 2 32 39 (-181) (219) (38)
    (by decide) (by decide) (by decide) (ARow578part1) (by decide)
theorem ARow578 : checkA 578 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (578 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow578part0]
  decide
theorem RRow579part1 : blocks chiPrefix (fun q => (q : Int)) 579 547 37 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 579 547 37 15 580 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 579 532 580 (by decide)) (by decide)
theorem RRow579part0 : blocks chiPrefix (fun q => (q : Int)) 579 579 1 = (645 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 579 579 1 32 37 (661) (-16) (645)
    (by decide) (by decide) (by decide) (RRow579part1) (by decide)
theorem RRow579 : checkR 579 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow579part0]
  decide
theorem ARow579part1 : blocks rTable aTable 579 547 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 579 547 39 14 580 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 579 533 580 (by decide)) (by decide)
theorem ARow579part0 : blocks rTable aTable 579 579 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 579 579 2 32 39 (-185) (219) (34)
    (by decide) (by decide) (by decide) (ARow579part1) (by decide)
theorem ARow579 : checkA 579 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (579 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow579part0]
  decide
theorem RRow580part1 : blocks chiPrefix (fun q => (q : Int)) 580 548 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 580 548 37 15 581 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 580 533 581 (by decide)) (by decide)
theorem RRow580part0 : blocks chiPrefix (fun q => (q : Int)) 580 580 1 = (645 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 580 580 1 32 37 (660) (-15) (645)
    (by decide) (by decide) (by decide) (RRow580part1) (by decide)
theorem RRow580 : checkR 580 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow580part0]
  decide
theorem ARow580part1 : blocks rTable aTable 580 548 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 580 548 39 14 581 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 580 534 581 (by decide)) (by decide)
theorem ARow580part0 : blocks rTable aTable 580 580 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 580 580 2 32 39 (-185) (219) (34)
    (by decide) (by decide) (by decide) (ARow580part1) (by decide)
theorem ARow580 : checkA 580 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (580 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow580part0]
  decide
theorem RRow581part1 : blocks chiPrefix (fun q => (q : Int)) 581 549 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 581 549 37 15 582 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 581 534 582 (by decide)) (by decide)
theorem RRow581part0 : blocks chiPrefix (fun q => (q : Int)) 581 581 1 = (645 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 581 581 1 32 37 (660) (-15) (645)
    (by decide) (by decide) (by decide) (RRow581part1) (by decide)
theorem RRow581 : checkR 581 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow581part0]
  decide
theorem ARow581part1 : blocks rTable aTable 581 549 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 581 549 39 14 582 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 581 535 582 (by decide)) (by decide)
theorem ARow581part0 : blocks rTable aTable 581 581 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 581 581 2 32 39 (-185) (219) (34)
    (by decide) (by decide) (by decide) (ARow581part1) (by decide)
theorem ARow581 : checkA 581 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (581 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow581part0]
  decide
theorem RRow582part1 : blocks chiPrefix (fun q => (q : Int)) 582 550 37 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 582 550 37 15 583 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 582 535 583 (by decide)) (by decide)
theorem RRow582part0 : blocks chiPrefix (fun q => (q : Int)) 582 582 1 = (649 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 582 582 1 32 37 (662) (-13) (649)
    (by decide) (by decide) (by decide) (RRow582part1) (by decide)
theorem RRow582 : checkR 582 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow582part0]
  decide
theorem ARow582part1 : blocks rTable aTable 582 550 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 582 550 39 14 583 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 582 536 583 (by decide)) (by decide)
theorem ARow582part0 : blocks rTable aTable 582 582 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 582 582 2 32 39 (-181) (219) (38)
    (by decide) (by decide) (by decide) (ARow582part1) (by decide)
theorem ARow582 : checkA 582 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (582 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow582part0]
  decide
theorem RRow583part1 : blocks chiPrefix (fun q => (q : Int)) 583 551 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 583 551 37 15 584 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 583 536 584 (by decide)) (by decide)
theorem RRow583part0 : blocks chiPrefix (fun q => (q : Int)) 583 583 1 = (649 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 583 583 1 32 37 (664) (-15) (649)
    (by decide) (by decide) (by decide) (RRow583part1) (by decide)
theorem RRow583 : checkR 583 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow583part0]
  decide
theorem ARow583part1 : blocks rTable aTable 583 551 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 583 551 39 14 584 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 583 537 584 (by decide)) (by decide)
theorem ARow583part0 : blocks rTable aTable 583 583 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 583 583 2 32 39 (-181) (219) (38)
    (by decide) (by decide) (by decide) (ARow583part1) (by decide)
theorem ARow583 : checkA 583 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (583 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow583part0]
  decide
theorem RRow584part1 : blocks chiPrefix (fun q => (q : Int)) 584 552 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 584 552 37 15 585 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 584 537 585 (by decide)) (by decide)
theorem RRow584part0 : blocks chiPrefix (fun q => (q : Int)) 584 584 1 = (651 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 584 584 1 32 37 (665) (-14) (651)
    (by decide) (by decide) (by decide) (RRow584part1) (by decide)
theorem RRow584 : checkR 584 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow584part0]
  decide
theorem ARow584part1 : blocks rTable aTable 584 552 39 = (219 : Int) := by
  exact blocks_piece rTable aTable 584 552 39 14 585 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 584 538 585 (by decide)) (by decide)
theorem ARow584part0 : blocks rTable aTable 584 584 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 584 584 2 32 39 (-183) (219) (36)
    (by decide) (by decide) (by decide) (ARow584part1) (by decide)
theorem ARow584 : checkA 584 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (584 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow584part0]
  decide
theorem RRow585part1 : blocks chiPrefix (fun q => (q : Int)) 585 553 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 585 553 37 15 586 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 585 538 586 (by decide)) (by decide)
theorem RRow585part0 : blocks chiPrefix (fun q => (q : Int)) 585 585 1 = (651 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 585 585 1 32 37 (665) (-14) (651)
    (by decide) (by decide) (by decide) (RRow585part1) (by decide)
theorem RRow585 : checkR 585 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow585part0]
  decide
theorem ARow585part1 : blocks rTable aTable 585 553 40 = (219 : Int) := by
  exact blocks_piece rTable aTable 585 553 40 14 586 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 585 539 586 (by decide)) (by decide)
theorem ARow585part0 : blocks rTable aTable 585 585 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 585 585 2 32 40 (-183) (219) (36)
    (by decide) (by decide) (by decide) (ARow585part1) (by decide)
theorem ARow585 : checkA 585 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (585 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow585part0]
  decide
theorem RRow586part1 : blocks chiPrefix (fun q => (q : Int)) 586 554 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 586 554 37 15 587 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 586 539 587 (by decide)) (by decide)
theorem RRow586part0 : blocks chiPrefix (fun q => (q : Int)) 586 586 1 = (651 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 586 586 1 32 37 (666) (-15) (651)
    (by decide) (by decide) (by decide) (RRow586part1) (by decide)
theorem RRow586 : checkR 586 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow586part0]
  decide
theorem ARow586part1 : blocks rTable aTable 586 554 40 = (219 : Int) := by
  exact blocks_piece rTable aTable 586 554 40 14 587 (219) (0) (219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 586 540 587 (by decide)) (by decide)
theorem ARow586part0 : blocks rTable aTable 586 586 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 586 586 2 32 40 (-183) (219) (36)
    (by decide) (by decide) (by decide) (ARow586part1) (by decide)
theorem ARow586 : checkA 586 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (586 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow586part0]
  decide
theorem RRow587part1 : blocks chiPrefix (fun q => (q : Int)) 587 555 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 587 555 37 15 588 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 587 540 588 (by decide)) (by decide)
theorem RRow587part0 : blocks chiPrefix (fun q => (q : Int)) 587 587 1 = (653 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 587 587 1 32 37 (667) (-14) (653)
    (by decide) (by decide) (by decide) (RRow587part1) (by decide)
theorem RRow587 : checkR 587 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow587part0]
  decide
theorem ARow587part1 : blocks rTable aTable 587 555 40 = (221 : Int) := by
  exact blocks_piece rTable aTable 587 555 40 14 588 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 587 541 588 (by decide)) (by decide)
theorem ARow587part0 : blocks rTable aTable 587 587 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 587 587 2 32 40 (-183) (221) (38)
    (by decide) (by decide) (by decide) (ARow587part1) (by decide)
theorem ARow587 : checkA 587 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (587 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow587part0]
  decide
theorem RRow588part1 : blocks chiPrefix (fun q => (q : Int)) 588 556 37 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 588 556 37 15 589 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 588 541 589 (by decide)) (by decide)
theorem RRow588part0 : blocks chiPrefix (fun q => (q : Int)) 588 588 1 = (655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 588 588 1 32 37 (667) (-12) (655)
    (by decide) (by decide) (by decide) (RRow588part1) (by decide)
theorem RRow588 : checkR 588 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow588part0]
  decide
theorem ARow588part1 : blocks rTable aTable 588 556 40 = (221 : Int) := by
  exact blocks_piece rTable aTable 588 556 40 14 589 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 588 542 589 (by decide)) (by decide)
theorem ARow588part0 : blocks rTable aTable 588 588 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 588 588 2 32 40 (-185) (221) (36)
    (by decide) (by decide) (by decide) (ARow588part1) (by decide)
theorem ARow588 : checkA 588 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (588 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow588part0]
  decide
theorem RRow589part1 : blocks chiPrefix (fun q => (q : Int)) 589 557 37 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 589 557 37 15 590 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 589 542 590 (by decide)) (by decide)
theorem RRow589part0 : blocks chiPrefix (fun q => (q : Int)) 589 589 1 = (655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 589 589 1 32 37 (668) (-13) (655)
    (by decide) (by decide) (by decide) (RRow589part1) (by decide)
theorem RRow589 : checkR 589 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow589part0]
  decide
theorem ARow589part1 : blocks rTable aTable 589 557 40 = (221 : Int) := by
  exact blocks_piece rTable aTable 589 557 40 14 590 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 589 543 590 (by decide)) (by decide)
theorem ARow589part0 : blocks rTable aTable 589 589 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 589 589 2 32 40 (-185) (221) (36)
    (by decide) (by decide) (by decide) (ARow589part1) (by decide)
theorem ARow589 : checkA 589 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (589 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow589part0]
  decide
theorem RRow590part1 : blocks chiPrefix (fun q => (q : Int)) 590 558 37 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 590 558 37 15 591 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 590 543 591 (by decide)) (by decide)
theorem RRow590part0 : blocks chiPrefix (fun q => (q : Int)) 590 590 1 = (655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 590 590 1 32 37 (668) (-13) (655)
    (by decide) (by decide) (by decide) (RRow590part1) (by decide)
theorem RRow590 : checkR 590 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow590part0]
  decide
theorem ARow590part1 : blocks rTable aTable 590 558 40 = (221 : Int) := by
  exact blocks_piece rTable aTable 590 558 40 14 591 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 590 544 591 (by decide)) (by decide)
theorem ARow590part0 : blocks rTable aTable 590 590 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 590 590 2 32 40 (-185) (221) (36)
    (by decide) (by decide) (by decide) (ARow590part1) (by decide)
theorem ARow590 : checkA 590 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (590 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow590part0]
  decide
theorem RRow591part1 : blocks chiPrefix (fun q => (q : Int)) 591 559 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 591 559 37 15 592 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 591 544 592 (by decide)) (by decide)
theorem RRow591part0 : blocks chiPrefix (fun q => (q : Int)) 591 591 1 = (655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 591 591 1 32 37 (670) (-15) (655)
    (by decide) (by decide) (by decide) (RRow591part1) (by decide)
theorem RRow591 : checkR 591 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow591part0]
  decide
theorem ARow591part1 : blocks rTable aTable 591 559 40 = (221 : Int) := by
  exact blocks_piece rTable aTable 591 559 40 14 592 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 591 545 592 (by decide)) (by decide)
theorem ARow591part0 : blocks rTable aTable 591 591 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 591 591 2 32 40 (-185) (221) (36)
    (by decide) (by decide) (by decide) (ARow591part1) (by decide)
theorem ARow591 : checkA 591 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (591 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow591part0]
  decide
theorem RRow592part1 : blocks chiPrefix (fun q => (q : Int)) 592 560 38 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 592 560 38 15 593 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 592 545 593 (by decide)) (by decide)
theorem RRow592part0 : blocks chiPrefix (fun q => (q : Int)) 592 592 1 = (655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 592 592 1 32 38 (655) (0) (655)
    (by decide) (by decide) (by decide) (RRow592part1) (by decide)
theorem RRow592 : checkR 592 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow592part0]
  decide
theorem ARow592part1 : blocks rTable aTable 592 560 40 = (221 : Int) := by
  exact blocks_piece rTable aTable 592 560 40 14 593 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 592 546 593 (by decide)) (by decide)
theorem ARow592part0 : blocks rTable aTable 592 592 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 592 592 2 32 40 (-185) (221) (36)
    (by decide) (by decide) (by decide) (ARow592part1) (by decide)
theorem ARow592 : checkA 592 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (592 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow592part0]
  decide
theorem RRow593part1 : blocks chiPrefix (fun q => (q : Int)) 593 561 38 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 593 561 38 15 594 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 593 546 594 (by decide)) (by decide)
theorem RRow593part0 : blocks chiPrefix (fun q => (q : Int)) 593 593 1 = (657 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 593 593 1 32 38 (656) (1) (657)
    (by decide) (by decide) (by decide) (RRow593part1) (by decide)
theorem RRow593 : checkR 593 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow593part0]
  decide
theorem ARow593part1 : blocks rTable aTable 593 561 40 = (223 : Int) := by
  exact blocks_piece rTable aTable 593 561 40 14 594 (223) (0) (223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 593 547 594 (by decide)) (by decide)
theorem ARow593part0 : blocks rTable aTable 593 593 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 593 593 2 32 40 (-185) (223) (38)
    (by decide) (by decide) (by decide) (ARow593part1) (by decide)
theorem ARow593 : checkA 593 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (593 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow593part0]
  decide
theorem RRow594part1 : blocks chiPrefix (fun q => (q : Int)) 594 562 38 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 594 562 38 15 595 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 594 547 595 (by decide)) (by decide)
theorem RRow594part0 : blocks chiPrefix (fun q => (q : Int)) 594 594 1 = (665 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 594 594 1 32 38 (662) (3) (665)
    (by decide) (by decide) (by decide) (RRow594part1) (by decide)
theorem RRow594 : checkR 594 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow594part0]
  decide
theorem ARow594part1 : blocks rTable aTable 594 562 40 = (227 : Int) := by
  exact blocks_piece rTable aTable 594 562 40 14 595 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 594 548 595 (by decide)) (by decide)
theorem ARow594part0 : blocks rTable aTable 594 594 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 594 594 2 32 40 (-181) (227) (46)
    (by decide) (by decide) (by decide) (ARow594part1) (by decide)
theorem ARow594 : checkA 594 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (594 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow594part0]
  decide
theorem RRow595part1 : blocks chiPrefix (fun q => (q : Int)) 595 563 38 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 595 563 38 15 596 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 595 548 596 (by decide)) (by decide)
theorem RRow595part0 : blocks chiPrefix (fun q => (q : Int)) 595 595 1 = (665 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 595 595 1 32 38 (663) (2) (665)
    (by decide) (by decide) (by decide) (RRow595part1) (by decide)
theorem RRow595 : checkR 595 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow595part0]
  decide
theorem ARow595part1 : blocks rTable aTable 595 563 40 = (227 : Int) := by
  exact blocks_piece rTable aTable 595 563 40 14 596 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 595 549 596 (by decide)) (by decide)
theorem ARow595part0 : blocks rTable aTable 595 595 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 595 595 2 32 40 (-181) (227) (46)
    (by decide) (by decide) (by decide) (ARow595part1) (by decide)
theorem ARow595 : checkA 595 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (595 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow595part0]
  decide
theorem RRow596part1 : blocks chiPrefix (fun q => (q : Int)) 596 564 38 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 596 564 38 15 597 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 596 549 597 (by decide)) (by decide)
theorem RRow596part0 : blocks chiPrefix (fun q => (q : Int)) 596 596 1 = (665 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 596 596 1 32 38 (664) (1) (665)
    (by decide) (by decide) (by decide) (RRow596part1) (by decide)
theorem RRow596 : checkR 596 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow596part0]
  decide
theorem ARow596part1 : blocks rTable aTable 596 564 40 = (227 : Int) := by
  exact blocks_piece rTable aTable 596 564 40 14 597 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 596 550 597 (by decide)) (by decide)
theorem ARow596part0 : blocks rTable aTable 596 596 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 596 596 2 32 40 (-181) (227) (46)
    (by decide) (by decide) (by decide) (ARow596part1) (by decide)
theorem ARow596 : checkA 596 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (596 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow596part0]
  decide
theorem RRow597part1 : blocks chiPrefix (fun q => (q : Int)) 597 565 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 597 565 38 15 598 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 597 550 598 (by decide)) (by decide)
theorem RRow597part0 : blocks chiPrefix (fun q => (q : Int)) 597 597 1 = (665 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 597 597 1 32 38 (666) (-1) (665)
    (by decide) (by decide) (by decide) (RRow597part1) (by decide)
theorem RRow597 : checkR 597 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow597part0]
  decide
theorem ARow597part1 : blocks rTable aTable 597 565 40 = (227 : Int) := by
  exact blocks_piece rTable aTable 597 565 40 14 598 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 597 551 598 (by decide)) (by decide)
theorem ARow597part0 : blocks rTable aTable 597 597 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 597 597 2 32 40 (-181) (227) (46)
    (by decide) (by decide) (by decide) (ARow597part1) (by decide)
theorem ARow597 : checkA 597 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (597 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow597part0]
  decide
theorem RRow598part1 : blocks chiPrefix (fun q => (q : Int)) 598 566 38 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 598 566 38 15 599 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 598 551 599 (by decide)) (by decide)
theorem RRow598part0 : blocks chiPrefix (fun q => (q : Int)) 598 598 1 = (665 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 598 598 1 32 38 (665) (0) (665)
    (by decide) (by decide) (by decide) (RRow598part1) (by decide)
theorem RRow598 : checkR 598 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow598part0]
  decide
theorem ARow598part1 : blocks rTable aTable 598 566 40 = (227 : Int) := by
  exact blocks_piece rTable aTable 598 566 40 14 599 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 598 552 599 (by decide)) (by decide)
theorem ARow598part0 : blocks rTable aTable 598 598 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 598 598 2 32 40 (-181) (227) (46)
    (by decide) (by decide) (by decide) (ARow598part1) (by decide)
theorem ARow598 : checkA 598 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (598 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow598part0]
  decide
theorem RRow599part1 : blocks chiPrefix (fun q => (q : Int)) 599 567 38 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 599 567 38 15 600 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 599 552 600 (by decide)) (by decide)
theorem RRow599part0 : blocks chiPrefix (fun q => (q : Int)) 599 599 1 = (665 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 599 599 1 32 38 (666) (-1) (665)
    (by decide) (by decide) (by decide) (RRow599part1) (by decide)
theorem RRow599 : checkR 599 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow599part0]
  decide
theorem ARow599part1 : blocks rTable aTable 599 567 40 = (227 : Int) := by
  exact blocks_piece rTable aTable 599 567 40 14 600 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 599 553 600 (by decide)) (by decide)
theorem ARow599part0 : blocks rTable aTable 599 599 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 599 599 2 32 40 (-181) (227) (46)
    (by decide) (by decide) (by decide) (ARow599part1) (by decide)
theorem ARow599 : checkA 599 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (599 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow599part0]
  decide
theorem RRow600part1 : blocks chiPrefix (fun q => (q : Int)) 600 568 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 600 568 36 16 601 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 600 552 601 (by decide)) (by decide)
theorem RRow600part0 : blocks chiPrefix (fun q => (q : Int)) 600 600 1 = (667 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 600 600 1 32 36 (683) (-16) (667)
    (by decide) (by decide) (by decide) (RRow600part1) (by decide)
theorem RRow600 : checkR 600 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow600part0]
  decide
theorem ARow600part1 : blocks rTable aTable 600 568 38 = (223 : Int) := by
  exact blocks_piece rTable aTable 600 568 38 15 601 (223) (0) (223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 600 553 601 (by decide)) (by decide)
theorem ARow600part0 : blocks rTable aTable 600 600 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 600 600 2 32 38 (-175) (223) (48)
    (by decide) (by decide) (by decide) (ARow600part1) (by decide)
theorem ARow600 : checkA 600 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (600 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow600part0]
  decide
theorem RRow601part1 : blocks chiPrefix (fun q => (q : Int)) 601 569 36 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 601 569 36 16 602 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 601 553 602 (by decide)) (by decide)
theorem RRow601part0 : blocks chiPrefix (fun q => (q : Int)) 601 601 1 = (669 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 601 601 1 32 36 (684) (-15) (669)
    (by decide) (by decide) (by decide) (RRow601part1) (by decide)
theorem RRow601 : checkR 601 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow601part0]
  decide
theorem ARow601part1 : blocks rTable aTable 601 569 38 = (225 : Int) := by
  exact blocks_piece rTable aTable 601 569 38 15 602 (225) (0) (225)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 601 554 602 (by decide)) (by decide)
theorem ARow601part0 : blocks rTable aTable 601 601 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 601 601 2 32 38 (-175) (225) (50)
    (by decide) (by decide) (by decide) (ARow601part1) (by decide)
theorem ARow601 : checkA 601 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (601 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow601part0]
  decide
theorem RRow602part1 : blocks chiPrefix (fun q => (q : Int)) 602 570 36 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 602 570 36 16 603 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 602 554 603 (by decide)) (by decide)
theorem RRow602part0 : blocks chiPrefix (fun q => (q : Int)) 602 602 1 = (669 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 602 602 1 32 36 (684) (-15) (669)
    (by decide) (by decide) (by decide) (RRow602part1) (by decide)
theorem RRow602 : checkR 602 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow602part0]
  decide
theorem ARow602part1 : blocks rTable aTable 602 570 38 = (225 : Int) := by
  exact blocks_piece rTable aTable 602 570 38 15 603 (225) (0) (225)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 602 555 603 (by decide)) (by decide)
theorem ARow602part0 : blocks rTable aTable 602 602 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 602 602 2 32 38 (-175) (225) (50)
    (by decide) (by decide) (by decide) (ARow602part1) (by decide)
theorem ARow602 : checkA 602 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (602 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow602part0]
  decide
theorem RRow603part1 : blocks chiPrefix (fun q => (q : Int)) 603 571 36 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 603 571 36 16 604 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 603 555 604 (by decide)) (by decide)
theorem RRow603part0 : blocks chiPrefix (fun q => (q : Int)) 603 603 1 = (675 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 603 603 1 32 36 (687) (-12) (675)
    (by decide) (by decide) (by decide) (RRow603part1) (by decide)
theorem RRow603 : checkR 603 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow603part0]
  decide
theorem ARow603part1 : blocks rTable aTable 603 571 38 = (229 : Int) := by
  exact blocks_piece rTable aTable 603 571 38 15 604 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 603 556 604 (by decide)) (by decide)
theorem ARow603part0 : blocks rTable aTable 603 603 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 603 603 2 32 38 (-173) (229) (56)
    (by decide) (by decide) (by decide) (ARow603part1) (by decide)
theorem ARow603 : checkA 603 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (603 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow603part0]
  decide
theorem RRow604part1 : blocks chiPrefix (fun q => (q : Int)) 604 572 36 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 604 572 36 16 605 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 604 556 605 (by decide)) (by decide)
theorem RRow604part0 : blocks chiPrefix (fun q => (q : Int)) 604 604 1 = (675 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 604 604 1 32 36 (688) (-13) (675)
    (by decide) (by decide) (by decide) (RRow604part1) (by decide)
theorem RRow604 : checkR 604 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow604part0]
  decide
theorem ARow604part1 : blocks rTable aTable 604 572 38 = (229 : Int) := by
  exact blocks_piece rTable aTable 604 572 38 15 605 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 604 557 605 (by decide)) (by decide)
theorem ARow604part0 : blocks rTable aTable 604 604 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 604 604 2 32 38 (-173) (229) (56)
    (by decide) (by decide) (by decide) (ARow604part1) (by decide)
theorem ARow604 : checkA 604 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (604 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow604part0]
  decide
theorem RRow605part1 : blocks chiPrefix (fun q => (q : Int)) 605 573 36 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 605 573 36 16 606 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 605 557 606 (by decide)) (by decide)
theorem RRow605part0 : blocks chiPrefix (fun q => (q : Int)) 605 605 1 = (675 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 605 605 1 32 36 (689) (-14) (675)
    (by decide) (by decide) (by decide) (RRow605part1) (by decide)
theorem RRow605 : checkR 605 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow605part0]
  decide
theorem ARow605part1 : blocks rTable aTable 605 573 38 = (229 : Int) := by
  exact blocks_piece rTable aTable 605 573 38 15 606 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 605 558 606 (by decide)) (by decide)
theorem ARow605part0 : blocks rTable aTable 605 605 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 605 605 2 32 38 (-173) (229) (56)
    (by decide) (by decide) (by decide) (ARow605part1) (by decide)
theorem ARow605 : checkA 605 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (605 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow605part0]
  decide
theorem RRow606part1 : blocks chiPrefix (fun q => (q : Int)) 606 574 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 606 574 36 16 607 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 606 558 607 (by decide)) (by decide)
theorem RRow606part0 : blocks chiPrefix (fun q => (q : Int)) 606 606 1 = (675 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 606 606 1 32 36 (691) (-16) (675)
    (by decide) (by decide) (by decide) (RRow606part1) (by decide)
theorem RRow606 : checkR 606 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow606part0]
  decide
theorem ARow606part1 : blocks rTable aTable 606 574 38 = (229 : Int) := by
  exact blocks_piece rTable aTable 606 574 38 15 607 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 606 559 607 (by decide)) (by decide)
theorem ARow606part0 : blocks rTable aTable 606 606 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 606 606 2 32 38 (-173) (229) (56)
    (by decide) (by decide) (by decide) (ARow606part1) (by decide)
theorem ARow606 : checkA 606 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (606 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow606part0]
  decide
theorem RRow607part1 : blocks chiPrefix (fun q => (q : Int)) 607 575 36 = (-17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 607 575 36 16 608 (-17) (0) (-17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 607 559 608 (by decide)) (by decide)
theorem RRow607part0 : blocks chiPrefix (fun q => (q : Int)) 607 607 1 = (675 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 607 607 1 32 36 (692) (-17) (675)
    (by decide) (by decide) (by decide) (RRow607part1) (by decide)
theorem RRow607 : checkR 607 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow607part0]
  decide
theorem ARow607part1 : blocks rTable aTable 607 575 38 = (229 : Int) := by
  exact blocks_piece rTable aTable 607 575 38 15 608 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 607 560 608 (by decide)) (by decide)
theorem ARow607part0 : blocks rTable aTable 607 607 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 607 607 2 32 38 (-173) (229) (56)
    (by decide) (by decide) (by decide) (ARow607part1) (by decide)
theorem ARow607 : checkA 607 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (607 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow607part0]
  decide
theorem RLow18single0 : (List.range' 576 1).all checkR = true := by
  change (checkR 576 && true) = true
  simp only [RRow576, Bool.true_and]
theorem RLow18prefix0 : (List.range' 576 1).all checkR = true := by
  exact RLow18single0
theorem RLow18single1 : (List.range' 577 1).all checkR = true := by
  change (checkR 577 && true) = true
  simp only [RRow577, Bool.true_and]
theorem RLow18prefix1 : (List.range' 576 2).all checkR = true := by
  exact range_all_combine checkR 576 1 1 RLow18prefix0 RLow18single1
theorem RLow18single2 : (List.range' 578 1).all checkR = true := by
  change (checkR 578 && true) = true
  simp only [RRow578, Bool.true_and]
theorem RLow18prefix2 : (List.range' 576 3).all checkR = true := by
  exact range_all_combine checkR 576 2 1 RLow18prefix1 RLow18single2
theorem RLow18single3 : (List.range' 579 1).all checkR = true := by
  change (checkR 579 && true) = true
  simp only [RRow579, Bool.true_and]
theorem RLow18prefix3 : (List.range' 576 4).all checkR = true := by
  exact range_all_combine checkR 576 3 1 RLow18prefix2 RLow18single3
theorem RLow18single4 : (List.range' 580 1).all checkR = true := by
  change (checkR 580 && true) = true
  simp only [RRow580, Bool.true_and]
theorem RLow18prefix4 : (List.range' 576 5).all checkR = true := by
  exact range_all_combine checkR 576 4 1 RLow18prefix3 RLow18single4
theorem RLow18single5 : (List.range' 581 1).all checkR = true := by
  change (checkR 581 && true) = true
  simp only [RRow581, Bool.true_and]
theorem RLow18prefix5 : (List.range' 576 6).all checkR = true := by
  exact range_all_combine checkR 576 5 1 RLow18prefix4 RLow18single5
theorem RLow18single6 : (List.range' 582 1).all checkR = true := by
  change (checkR 582 && true) = true
  simp only [RRow582, Bool.true_and]
theorem RLow18prefix6 : (List.range' 576 7).all checkR = true := by
  exact range_all_combine checkR 576 6 1 RLow18prefix5 RLow18single6
theorem RLow18single7 : (List.range' 583 1).all checkR = true := by
  change (checkR 583 && true) = true
  simp only [RRow583, Bool.true_and]
theorem RLow18prefix7 : (List.range' 576 8).all checkR = true := by
  exact range_all_combine checkR 576 7 1 RLow18prefix6 RLow18single7
theorem RLow18single8 : (List.range' 584 1).all checkR = true := by
  change (checkR 584 && true) = true
  simp only [RRow584, Bool.true_and]
theorem RLow18prefix8 : (List.range' 576 9).all checkR = true := by
  exact range_all_combine checkR 576 8 1 RLow18prefix7 RLow18single8
theorem RLow18single9 : (List.range' 585 1).all checkR = true := by
  change (checkR 585 && true) = true
  simp only [RRow585, Bool.true_and]
theorem RLow18prefix9 : (List.range' 576 10).all checkR = true := by
  exact range_all_combine checkR 576 9 1 RLow18prefix8 RLow18single9
theorem RLow18single10 : (List.range' 586 1).all checkR = true := by
  change (checkR 586 && true) = true
  simp only [RRow586, Bool.true_and]
theorem RLow18prefix10 : (List.range' 576 11).all checkR = true := by
  exact range_all_combine checkR 576 10 1 RLow18prefix9 RLow18single10
theorem RLow18single11 : (List.range' 587 1).all checkR = true := by
  change (checkR 587 && true) = true
  simp only [RRow587, Bool.true_and]
theorem RLow18prefix11 : (List.range' 576 12).all checkR = true := by
  exact range_all_combine checkR 576 11 1 RLow18prefix10 RLow18single11
theorem RLow18single12 : (List.range' 588 1).all checkR = true := by
  change (checkR 588 && true) = true
  simp only [RRow588, Bool.true_and]
theorem RLow18prefix12 : (List.range' 576 13).all checkR = true := by
  exact range_all_combine checkR 576 12 1 RLow18prefix11 RLow18single12
theorem RLow18single13 : (List.range' 589 1).all checkR = true := by
  change (checkR 589 && true) = true
  simp only [RRow589, Bool.true_and]
theorem RLow18prefix13 : (List.range' 576 14).all checkR = true := by
  exact range_all_combine checkR 576 13 1 RLow18prefix12 RLow18single13
theorem RLow18single14 : (List.range' 590 1).all checkR = true := by
  change (checkR 590 && true) = true
  simp only [RRow590, Bool.true_and]
theorem RLow18prefix14 : (List.range' 576 15).all checkR = true := by
  exact range_all_combine checkR 576 14 1 RLow18prefix13 RLow18single14
theorem RLow18single15 : (List.range' 591 1).all checkR = true := by
  change (checkR 591 && true) = true
  simp only [RRow591, Bool.true_and]
theorem RLow18prefix15 : (List.range' 576 16).all checkR = true := by
  exact range_all_combine checkR 576 15 1 RLow18prefix14 RLow18single15
theorem RLow18single16 : (List.range' 592 1).all checkR = true := by
  change (checkR 592 && true) = true
  simp only [RRow592, Bool.true_and]
theorem RLow18prefix16 : (List.range' 576 17).all checkR = true := by
  exact range_all_combine checkR 576 16 1 RLow18prefix15 RLow18single16
theorem RLow18single17 : (List.range' 593 1).all checkR = true := by
  change (checkR 593 && true) = true
  simp only [RRow593, Bool.true_and]
theorem RLow18prefix17 : (List.range' 576 18).all checkR = true := by
  exact range_all_combine checkR 576 17 1 RLow18prefix16 RLow18single17
theorem RLow18single18 : (List.range' 594 1).all checkR = true := by
  change (checkR 594 && true) = true
  simp only [RRow594, Bool.true_and]
theorem RLow18prefix18 : (List.range' 576 19).all checkR = true := by
  exact range_all_combine checkR 576 18 1 RLow18prefix17 RLow18single18
theorem RLow18single19 : (List.range' 595 1).all checkR = true := by
  change (checkR 595 && true) = true
  simp only [RRow595, Bool.true_and]
theorem RLow18prefix19 : (List.range' 576 20).all checkR = true := by
  exact range_all_combine checkR 576 19 1 RLow18prefix18 RLow18single19
theorem RLow18single20 : (List.range' 596 1).all checkR = true := by
  change (checkR 596 && true) = true
  simp only [RRow596, Bool.true_and]
theorem RLow18prefix20 : (List.range' 576 21).all checkR = true := by
  exact range_all_combine checkR 576 20 1 RLow18prefix19 RLow18single20
theorem RLow18single21 : (List.range' 597 1).all checkR = true := by
  change (checkR 597 && true) = true
  simp only [RRow597, Bool.true_and]
theorem RLow18prefix21 : (List.range' 576 22).all checkR = true := by
  exact range_all_combine checkR 576 21 1 RLow18prefix20 RLow18single21
theorem RLow18single22 : (List.range' 598 1).all checkR = true := by
  change (checkR 598 && true) = true
  simp only [RRow598, Bool.true_and]
theorem RLow18prefix22 : (List.range' 576 23).all checkR = true := by
  exact range_all_combine checkR 576 22 1 RLow18prefix21 RLow18single22
theorem RLow18single23 : (List.range' 599 1).all checkR = true := by
  change (checkR 599 && true) = true
  simp only [RRow599, Bool.true_and]
theorem RLow18prefix23 : (List.range' 576 24).all checkR = true := by
  exact range_all_combine checkR 576 23 1 RLow18prefix22 RLow18single23
theorem RLow18single24 : (List.range' 600 1).all checkR = true := by
  change (checkR 600 && true) = true
  simp only [RRow600, Bool.true_and]
theorem RLow18prefix24 : (List.range' 576 25).all checkR = true := by
  exact range_all_combine checkR 576 24 1 RLow18prefix23 RLow18single24
theorem RLow18single25 : (List.range' 601 1).all checkR = true := by
  change (checkR 601 && true) = true
  simp only [RRow601, Bool.true_and]
theorem RLow18prefix25 : (List.range' 576 26).all checkR = true := by
  exact range_all_combine checkR 576 25 1 RLow18prefix24 RLow18single25
theorem RLow18single26 : (List.range' 602 1).all checkR = true := by
  change (checkR 602 && true) = true
  simp only [RRow602, Bool.true_and]
theorem RLow18prefix26 : (List.range' 576 27).all checkR = true := by
  exact range_all_combine checkR 576 26 1 RLow18prefix25 RLow18single26
theorem RLow18single27 : (List.range' 603 1).all checkR = true := by
  change (checkR 603 && true) = true
  simp only [RRow603, Bool.true_and]
theorem RLow18prefix27 : (List.range' 576 28).all checkR = true := by
  exact range_all_combine checkR 576 27 1 RLow18prefix26 RLow18single27
theorem RLow18single28 : (List.range' 604 1).all checkR = true := by
  change (checkR 604 && true) = true
  simp only [RRow604, Bool.true_and]
theorem RLow18prefix28 : (List.range' 576 29).all checkR = true := by
  exact range_all_combine checkR 576 28 1 RLow18prefix27 RLow18single28
theorem RLow18single29 : (List.range' 605 1).all checkR = true := by
  change (checkR 605 && true) = true
  simp only [RRow605, Bool.true_and]
theorem RLow18prefix29 : (List.range' 576 30).all checkR = true := by
  exact range_all_combine checkR 576 29 1 RLow18prefix28 RLow18single29
theorem RLow18single30 : (List.range' 606 1).all checkR = true := by
  change (checkR 606 && true) = true
  simp only [RRow606, Bool.true_and]
theorem RLow18prefix30 : (List.range' 576 31).all checkR = true := by
  exact range_all_combine checkR 576 30 1 RLow18prefix29 RLow18single30
theorem RLow18single31 : (List.range' 607 1).all checkR = true := by
  change (checkR 607 && true) = true
  simp only [RRow607, Bool.true_and]
theorem RLow18prefix31 : (List.range' 576 32).all checkR = true := by
  exact range_all_combine checkR 576 31 1 RLow18prefix30 RLow18single31
theorem RLow18 : (List.range' 576 32).all checkR = true := RLow18prefix31
theorem ALow18single0 : (List.range' 576 1).all checkA = true := by
  change (checkA 576 && true) = true
  simp only [ARow576, Bool.true_and]
theorem ALow18prefix0 : (List.range' 576 1).all checkA = true := by
  exact ALow18single0
theorem ALow18single1 : (List.range' 577 1).all checkA = true := by
  change (checkA 577 && true) = true
  simp only [ARow577, Bool.true_and]
theorem ALow18prefix1 : (List.range' 576 2).all checkA = true := by
  exact range_all_combine checkA 576 1 1 ALow18prefix0 ALow18single1
theorem ALow18single2 : (List.range' 578 1).all checkA = true := by
  change (checkA 578 && true) = true
  simp only [ARow578, Bool.true_and]
theorem ALow18prefix2 : (List.range' 576 3).all checkA = true := by
  exact range_all_combine checkA 576 2 1 ALow18prefix1 ALow18single2
theorem ALow18single3 : (List.range' 579 1).all checkA = true := by
  change (checkA 579 && true) = true
  simp only [ARow579, Bool.true_and]
theorem ALow18prefix3 : (List.range' 576 4).all checkA = true := by
  exact range_all_combine checkA 576 3 1 ALow18prefix2 ALow18single3
theorem ALow18single4 : (List.range' 580 1).all checkA = true := by
  change (checkA 580 && true) = true
  simp only [ARow580, Bool.true_and]
theorem ALow18prefix4 : (List.range' 576 5).all checkA = true := by
  exact range_all_combine checkA 576 4 1 ALow18prefix3 ALow18single4
theorem ALow18single5 : (List.range' 581 1).all checkA = true := by
  change (checkA 581 && true) = true
  simp only [ARow581, Bool.true_and]
theorem ALow18prefix5 : (List.range' 576 6).all checkA = true := by
  exact range_all_combine checkA 576 5 1 ALow18prefix4 ALow18single5
theorem ALow18single6 : (List.range' 582 1).all checkA = true := by
  change (checkA 582 && true) = true
  simp only [ARow582, Bool.true_and]
theorem ALow18prefix6 : (List.range' 576 7).all checkA = true := by
  exact range_all_combine checkA 576 6 1 ALow18prefix5 ALow18single6
theorem ALow18single7 : (List.range' 583 1).all checkA = true := by
  change (checkA 583 && true) = true
  simp only [ARow583, Bool.true_and]
theorem ALow18prefix7 : (List.range' 576 8).all checkA = true := by
  exact range_all_combine checkA 576 7 1 ALow18prefix6 ALow18single7
theorem ALow18single8 : (List.range' 584 1).all checkA = true := by
  change (checkA 584 && true) = true
  simp only [ARow584, Bool.true_and]
theorem ALow18prefix8 : (List.range' 576 9).all checkA = true := by
  exact range_all_combine checkA 576 8 1 ALow18prefix7 ALow18single8
theorem ALow18single9 : (List.range' 585 1).all checkA = true := by
  change (checkA 585 && true) = true
  simp only [ARow585, Bool.true_and]
theorem ALow18prefix9 : (List.range' 576 10).all checkA = true := by
  exact range_all_combine checkA 576 9 1 ALow18prefix8 ALow18single9
theorem ALow18single10 : (List.range' 586 1).all checkA = true := by
  change (checkA 586 && true) = true
  simp only [ARow586, Bool.true_and]
theorem ALow18prefix10 : (List.range' 576 11).all checkA = true := by
  exact range_all_combine checkA 576 10 1 ALow18prefix9 ALow18single10
theorem ALow18single11 : (List.range' 587 1).all checkA = true := by
  change (checkA 587 && true) = true
  simp only [ARow587, Bool.true_and]
theorem ALow18prefix11 : (List.range' 576 12).all checkA = true := by
  exact range_all_combine checkA 576 11 1 ALow18prefix10 ALow18single11
theorem ALow18single12 : (List.range' 588 1).all checkA = true := by
  change (checkA 588 && true) = true
  simp only [ARow588, Bool.true_and]
theorem ALow18prefix12 : (List.range' 576 13).all checkA = true := by
  exact range_all_combine checkA 576 12 1 ALow18prefix11 ALow18single12
theorem ALow18single13 : (List.range' 589 1).all checkA = true := by
  change (checkA 589 && true) = true
  simp only [ARow589, Bool.true_and]
theorem ALow18prefix13 : (List.range' 576 14).all checkA = true := by
  exact range_all_combine checkA 576 13 1 ALow18prefix12 ALow18single13
theorem ALow18single14 : (List.range' 590 1).all checkA = true := by
  change (checkA 590 && true) = true
  simp only [ARow590, Bool.true_and]
theorem ALow18prefix14 : (List.range' 576 15).all checkA = true := by
  exact range_all_combine checkA 576 14 1 ALow18prefix13 ALow18single14
theorem ALow18single15 : (List.range' 591 1).all checkA = true := by
  change (checkA 591 && true) = true
  simp only [ARow591, Bool.true_and]
theorem ALow18prefix15 : (List.range' 576 16).all checkA = true := by
  exact range_all_combine checkA 576 15 1 ALow18prefix14 ALow18single15
theorem ALow18single16 : (List.range' 592 1).all checkA = true := by
  change (checkA 592 && true) = true
  simp only [ARow592, Bool.true_and]
theorem ALow18prefix16 : (List.range' 576 17).all checkA = true := by
  exact range_all_combine checkA 576 16 1 ALow18prefix15 ALow18single16
theorem ALow18single17 : (List.range' 593 1).all checkA = true := by
  change (checkA 593 && true) = true
  simp only [ARow593, Bool.true_and]
theorem ALow18prefix17 : (List.range' 576 18).all checkA = true := by
  exact range_all_combine checkA 576 17 1 ALow18prefix16 ALow18single17
theorem ALow18single18 : (List.range' 594 1).all checkA = true := by
  change (checkA 594 && true) = true
  simp only [ARow594, Bool.true_and]
theorem ALow18prefix18 : (List.range' 576 19).all checkA = true := by
  exact range_all_combine checkA 576 18 1 ALow18prefix17 ALow18single18
theorem ALow18single19 : (List.range' 595 1).all checkA = true := by
  change (checkA 595 && true) = true
  simp only [ARow595, Bool.true_and]
theorem ALow18prefix19 : (List.range' 576 20).all checkA = true := by
  exact range_all_combine checkA 576 19 1 ALow18prefix18 ALow18single19
theorem ALow18single20 : (List.range' 596 1).all checkA = true := by
  change (checkA 596 && true) = true
  simp only [ARow596, Bool.true_and]
theorem ALow18prefix20 : (List.range' 576 21).all checkA = true := by
  exact range_all_combine checkA 576 20 1 ALow18prefix19 ALow18single20
theorem ALow18single21 : (List.range' 597 1).all checkA = true := by
  change (checkA 597 && true) = true
  simp only [ARow597, Bool.true_and]
theorem ALow18prefix21 : (List.range' 576 22).all checkA = true := by
  exact range_all_combine checkA 576 21 1 ALow18prefix20 ALow18single21
theorem ALow18single22 : (List.range' 598 1).all checkA = true := by
  change (checkA 598 && true) = true
  simp only [ARow598, Bool.true_and]
theorem ALow18prefix22 : (List.range' 576 23).all checkA = true := by
  exact range_all_combine checkA 576 22 1 ALow18prefix21 ALow18single22
theorem ALow18single23 : (List.range' 599 1).all checkA = true := by
  change (checkA 599 && true) = true
  simp only [ARow599, Bool.true_and]
theorem ALow18prefix23 : (List.range' 576 24).all checkA = true := by
  exact range_all_combine checkA 576 23 1 ALow18prefix22 ALow18single23
theorem ALow18single24 : (List.range' 600 1).all checkA = true := by
  change (checkA 600 && true) = true
  simp only [ARow600, Bool.true_and]
theorem ALow18prefix24 : (List.range' 576 25).all checkA = true := by
  exact range_all_combine checkA 576 24 1 ALow18prefix23 ALow18single24
theorem ALow18single25 : (List.range' 601 1).all checkA = true := by
  change (checkA 601 && true) = true
  simp only [ARow601, Bool.true_and]
theorem ALow18prefix25 : (List.range' 576 26).all checkA = true := by
  exact range_all_combine checkA 576 25 1 ALow18prefix24 ALow18single25
theorem ALow18single26 : (List.range' 602 1).all checkA = true := by
  change (checkA 602 && true) = true
  simp only [ARow602, Bool.true_and]
theorem ALow18prefix26 : (List.range' 576 27).all checkA = true := by
  exact range_all_combine checkA 576 26 1 ALow18prefix25 ALow18single26
theorem ALow18single27 : (List.range' 603 1).all checkA = true := by
  change (checkA 603 && true) = true
  simp only [ARow603, Bool.true_and]
theorem ALow18prefix27 : (List.range' 576 28).all checkA = true := by
  exact range_all_combine checkA 576 27 1 ALow18prefix26 ALow18single27
theorem ALow18single28 : (List.range' 604 1).all checkA = true := by
  change (checkA 604 && true) = true
  simp only [ARow604, Bool.true_and]
theorem ALow18prefix28 : (List.range' 576 29).all checkA = true := by
  exact range_all_combine checkA 576 28 1 ALow18prefix27 ALow18single28
theorem ALow18single29 : (List.range' 605 1).all checkA = true := by
  change (checkA 605 && true) = true
  simp only [ARow605, Bool.true_and]
theorem ALow18prefix29 : (List.range' 576 30).all checkA = true := by
  exact range_all_combine checkA 576 29 1 ALow18prefix28 ALow18single29
theorem ALow18single30 : (List.range' 606 1).all checkA = true := by
  change (checkA 606 && true) = true
  simp only [ARow606, Bool.true_and]
theorem ALow18prefix30 : (List.range' 576 31).all checkA = true := by
  exact range_all_combine checkA 576 30 1 ALow18prefix29 ALow18single30
theorem ALow18single31 : (List.range' 607 1).all checkA = true := by
  change (checkA 607 && true) = true
  simp only [ARow607, Bool.true_and]
theorem ALow18prefix31 : (List.range' 576 32).all checkA = true := by
  exact range_all_combine checkA 576 31 1 ALow18prefix30 ALow18single31
theorem ALow18 : (List.range' 576 32).all checkA = true := ALow18prefix31
end SunIdealNumeric

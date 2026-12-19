import IdealNumericParts
namespace SunIdealNumeric
theorem RRow608part1 : blocks chiPrefix (fun q => (q : Int)) 608 576 36 = (-17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 608 576 36 16 609 (-17) (0) (-17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 608 560 609 (by decide)) (by decide)
theorem RRow608part0 : blocks chiPrefix (fun q => (q : Int)) 608 608 1 = (677 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 608 608 1 32 36 (694) (-17) (677)
    (by decide) (by decide) (by decide) (RRow608part1) (by decide)
theorem RRow608 : checkR 608 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow608part0]
  decide
theorem ARow608part1 : blocks rTable aTable 608 576 39 = (231 : Int) := by
  exact blocks_piece rTable aTable 608 576 39 15 609 (231) (0) (231)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 608 561 609 (by decide)) (by decide)
theorem ARow608part0 : blocks rTable aTable 608 608 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 608 608 2 32 39 (-177) (231) (54)
    (by decide) (by decide) (by decide) (ARow608part1) (by decide)
theorem ARow608 : checkA 608 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (608 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow608part0]
  decide
theorem RRow609part1 : blocks chiPrefix (fun q => (q : Int)) 609 577 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 609 577 36 16 610 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 609 561 610 (by decide)) (by decide)
theorem RRow609part0 : blocks chiPrefix (fun q => (q : Int)) 609 609 1 = (677 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 609 609 1 32 36 (693) (-16) (677)
    (by decide) (by decide) (by decide) (RRow609part1) (by decide)
theorem RRow609 : checkR 609 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow609part0]
  decide
theorem ARow609part1 : blocks rTable aTable 609 577 39 = (231 : Int) := by
  exact blocks_piece rTable aTable 609 577 39 15 610 (231) (0) (231)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 609 562 610 (by decide)) (by decide)
theorem ARow609part0 : blocks rTable aTable 609 609 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 609 609 2 32 39 (-177) (231) (54)
    (by decide) (by decide) (by decide) (ARow609part1) (by decide)
theorem ARow609 : checkA 609 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (609 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow609part0]
  decide
theorem RRow610part1 : blocks chiPrefix (fun q => (q : Int)) 610 578 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 610 578 36 16 611 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 610 562 611 (by decide)) (by decide)
theorem RRow610part0 : blocks chiPrefix (fun q => (q : Int)) 610 610 1 = (677 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 610 610 1 32 36 (693) (-16) (677)
    (by decide) (by decide) (by decide) (RRow610part1) (by decide)
theorem RRow610 : checkR 610 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow610part0]
  decide
theorem ARow610part1 : blocks rTable aTable 610 578 39 = (231 : Int) := by
  exact blocks_piece rTable aTable 610 578 39 15 611 (231) (0) (231)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 610 563 611 (by decide)) (by decide)
theorem ARow610part0 : blocks rTable aTable 610 610 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 610 610 2 32 39 (-177) (231) (54)
    (by decide) (by decide) (by decide) (ARow610part1) (by decide)
theorem ARow610 : checkA 610 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (610 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow610part0]
  decide
theorem RRow611part1 : blocks chiPrefix (fun q => (q : Int)) 611 579 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 611 579 36 16 612 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 611 563 612 (by decide)) (by decide)
theorem RRow611part0 : blocks chiPrefix (fun q => (q : Int)) 611 611 1 = (677 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 611 611 1 32 36 (693) (-16) (677)
    (by decide) (by decide) (by decide) (RRow611part1) (by decide)
theorem RRow611 : checkR 611 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow611part0]
  decide
theorem ARow611part1 : blocks rTable aTable 611 579 39 = (231 : Int) := by
  exact blocks_piece rTable aTable 611 579 39 15 612 (231) (0) (231)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 611 564 612 (by decide)) (by decide)
theorem ARow611part0 : blocks rTable aTable 611 611 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 611 611 2 32 39 (-177) (231) (54)
    (by decide) (by decide) (by decide) (ARow611part1) (by decide)
theorem ARow611 : checkA 611 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (611 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow611part0]
  decide
theorem RRow612part1 : blocks chiPrefix (fun q => (q : Int)) 612 580 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 612 580 37 16 613 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 612 564 613 (by decide)) (by decide)
theorem RRow612part0 : blocks chiPrefix (fun q => (q : Int)) 612 612 1 = (683 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 612 612 1 32 37 (697) (-14) (683)
    (by decide) (by decide) (by decide) (RRow612part1) (by decide)
theorem RRow612 : checkR 612 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow612part0]
  decide
theorem ARow612part1 : blocks rTable aTable 612 580 39 = (235 : Int) := by
  exact blocks_piece rTable aTable 612 580 39 15 613 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 612 565 613 (by decide)) (by decide)
theorem ARow612part0 : blocks rTable aTable 612 612 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 612 612 2 32 39 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow612part1) (by decide)
theorem ARow612 : checkA 612 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (612 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow612part0]
  decide
theorem RRow613part1 : blocks chiPrefix (fun q => (q : Int)) 613 581 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 613 581 37 16 614 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 613 565 614 (by decide)) (by decide)
theorem RRow613part0 : blocks chiPrefix (fun q => (q : Int)) 613 613 1 = (683 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 613 613 1 32 37 (698) (-15) (683)
    (by decide) (by decide) (by decide) (RRow613part1) (by decide)
theorem RRow613 : checkR 613 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow613part0]
  decide
theorem ARow613part1 : blocks rTable aTable 613 581 39 = (235 : Int) := by
  exact blocks_piece rTable aTable 613 581 39 15 614 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 613 566 614 (by decide)) (by decide)
theorem ARow613part0 : blocks rTable aTable 613 613 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 613 613 2 32 39 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow613part1) (by decide)
theorem ARow613 : checkA 613 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (613 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow613part0]
  decide
theorem RRow614part1 : blocks chiPrefix (fun q => (q : Int)) 614 582 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 614 582 37 16 615 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 614 566 615 (by decide)) (by decide)
theorem RRow614part0 : blocks chiPrefix (fun q => (q : Int)) 614 614 1 = (685 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 614 614 1 32 37 (699) (-14) (685)
    (by decide) (by decide) (by decide) (RRow614part1) (by decide)
theorem RRow614 : checkR 614 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow614part0]
  decide
theorem ARow614part1 : blocks rTable aTable 614 582 39 = (235 : Int) := by
  exact blocks_piece rTable aTable 614 582 39 15 615 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 614 567 615 (by decide)) (by decide)
theorem ARow614part0 : blocks rTable aTable 614 614 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 614 614 2 32 39 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow614part1) (by decide)
theorem ARow614 : checkA 614 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (614 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow614part0]
  decide
theorem RRow615part1 : blocks chiPrefix (fun q => (q : Int)) 615 583 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 615 583 37 16 616 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 615 567 616 (by decide)) (by decide)
theorem RRow615part0 : blocks chiPrefix (fun q => (q : Int)) 615 615 1 = (685 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 615 615 1 32 37 (699) (-14) (685)
    (by decide) (by decide) (by decide) (RRow615part1) (by decide)
theorem RRow615 : checkR 615 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow615part0]
  decide
theorem ARow615part1 : blocks rTable aTable 615 583 39 = (235 : Int) := by
  exact blocks_piece rTable aTable 615 583 39 15 616 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 615 568 616 (by decide)) (by decide)
theorem ARow615part0 : blocks rTable aTable 615 615 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 615 615 2 32 39 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow615part1) (by decide)
theorem ARow615 : checkA 615 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (615 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow615part0]
  decide
theorem RRow616part1 : blocks chiPrefix (fun q => (q : Int)) 616 584 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 616 584 37 16 617 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 616 568 617 (by decide)) (by decide)
theorem RRow616part0 : blocks chiPrefix (fun q => (q : Int)) 616 616 1 = (685 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 616 616 1 32 37 (700) (-15) (685)
    (by decide) (by decide) (by decide) (RRow616part1) (by decide)
theorem RRow616 : checkR 616 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow616part0]
  decide
theorem ARow616part1 : blocks rTable aTable 616 584 39 = (235 : Int) := by
  exact blocks_piece rTable aTable 616 584 39 15 617 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 616 569 617 (by decide)) (by decide)
theorem ARow616part0 : blocks rTable aTable 616 616 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 616 616 2 32 39 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow616part1) (by decide)
theorem ARow616 : checkA 616 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (616 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow616part0]
  decide
theorem RRow617part1 : blocks chiPrefix (fun q => (q : Int)) 617 585 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 617 585 37 16 618 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 617 569 618 (by decide)) (by decide)
theorem RRow617part0 : blocks chiPrefix (fun q => (q : Int)) 617 617 1 = (687 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 617 617 1 32 37 (701) (-14) (687)
    (by decide) (by decide) (by decide) (RRow617part1) (by decide)
theorem RRow617 : checkR 617 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow617part0]
  decide
theorem ARow617part1 : blocks rTable aTable 617 585 39 = (237 : Int) := by
  exact blocks_piece rTable aTable 617 585 39 15 618 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 617 570 618 (by decide)) (by decide)
theorem ARow617part0 : blocks rTable aTable 617 617 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 617 617 2 32 39 (-177) (237) (60)
    (by decide) (by decide) (by decide) (ARow617part1) (by decide)
theorem ARow617 : checkA 617 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (617 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow617part0]
  decide
theorem RRow618part1 : blocks chiPrefix (fun q => (q : Int)) 618 586 37 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 618 586 37 16 619 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 618 570 619 (by decide)) (by decide)
theorem RRow618part0 : blocks chiPrefix (fun q => (q : Int)) 618 618 1 = (687 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 618 618 1 32 37 (703) (-16) (687)
    (by decide) (by decide) (by decide) (RRow618part1) (by decide)
theorem RRow618 : checkR 618 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow618part0]
  decide
theorem ARow618part1 : blocks rTable aTable 618 586 39 = (237 : Int) := by
  exact blocks_piece rTable aTable 618 586 39 15 619 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 618 571 619 (by decide)) (by decide)
theorem ARow618part0 : blocks rTable aTable 618 618 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 618 618 2 32 39 (-177) (237) (60)
    (by decide) (by decide) (by decide) (ARow618part1) (by decide)
theorem ARow618 : checkA 618 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (618 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow618part0]
  decide
theorem RRow619part1 : blocks chiPrefix (fun q => (q : Int)) 619 587 37 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 619 587 37 16 620 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 619 571 620 (by decide)) (by decide)
theorem RRow619part0 : blocks chiPrefix (fun q => (q : Int)) 619 619 1 = (689 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 619 619 1 32 37 (704) (-15) (689)
    (by decide) (by decide) (by decide) (RRow619part1) (by decide)
theorem RRow619 : checkR 619 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow619part0]
  decide
theorem ARow619part1 : blocks rTable aTable 619 587 39 = (239 : Int) := by
  exact blocks_piece rTable aTable 619 587 39 15 620 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 619 572 620 (by decide)) (by decide)
theorem ARow619part0 : blocks rTable aTable 619 619 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 619 619 2 32 39 (-177) (239) (62)
    (by decide) (by decide) (by decide) (ARow619part1) (by decide)
theorem ARow619 : checkA 619 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (619 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow619part0]
  decide
theorem RRow620part1 : blocks chiPrefix (fun q => (q : Int)) 620 588 37 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 620 588 37 16 621 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 620 572 621 (by decide)) (by decide)
theorem RRow620part0 : blocks chiPrefix (fun q => (q : Int)) 620 620 1 = (689 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 620 620 1 32 37 (703) (-14) (689)
    (by decide) (by decide) (by decide) (RRow620part1) (by decide)
theorem RRow620 : checkR 620 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow620part0]
  decide
theorem ARow620part1 : blocks rTable aTable 620 588 39 = (239 : Int) := by
  exact blocks_piece rTable aTable 620 588 39 15 621 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 620 573 621 (by decide)) (by decide)
theorem ARow620part0 : blocks rTable aTable 620 620 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 620 620 2 32 39 (-177) (239) (62)
    (by decide) (by decide) (by decide) (ARow620part1) (by decide)
theorem ARow620 : checkA 620 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (620 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow620part0]
  decide
theorem RRow621part1 : blocks chiPrefix (fun q => (q : Int)) 621 589 37 = (-17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 621 589 37 16 622 (-17) (0) (-17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 621 573 622 (by decide)) (by decide)
theorem RRow621part0 : blocks chiPrefix (fun q => (q : Int)) 621 621 1 = (689 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 621 621 1 32 37 (706) (-17) (689)
    (by decide) (by decide) (by decide) (RRow621part1) (by decide)
theorem RRow621 : checkR 621 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow621part0]
  decide
theorem ARow621part1 : blocks rTable aTable 621 589 39 = (239 : Int) := by
  exact blocks_piece rTable aTable 621 589 39 15 622 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 621 574 622 (by decide)) (by decide)
theorem ARow621part0 : blocks rTable aTable 621 621 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 621 621 2 32 39 (-177) (239) (62)
    (by decide) (by decide) (by decide) (ARow621part1) (by decide)
theorem ARow621 : checkA 621 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (621 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow621part0]
  decide
theorem RRow622part1 : blocks chiPrefix (fun q => (q : Int)) 622 590 37 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 622 590 37 16 623 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 622 574 623 (by decide)) (by decide)
theorem RRow622part0 : blocks chiPrefix (fun q => (q : Int)) 622 622 1 = (689 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 622 622 1 32 37 (707) (-18) (689)
    (by decide) (by decide) (by decide) (RRow622part1) (by decide)
theorem RRow622 : checkR 622 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow622part0]
  decide
theorem ARow622part1 : blocks rTable aTable 622 590 39 = (239 : Int) := by
  exact blocks_piece rTable aTable 622 590 39 15 623 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 622 575 623 (by decide)) (by decide)
theorem ARow622part0 : blocks rTable aTable 622 622 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 622 622 2 32 39 (-177) (239) (62)
    (by decide) (by decide) (by decide) (ARow622part1) (by decide)
theorem ARow622 : checkA 622 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (622 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow622part0]
  decide
theorem RRow623part1 : blocks chiPrefix (fun q => (q : Int)) 623 591 37 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 623 591 37 16 624 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 623 575 624 (by decide)) (by decide)
theorem RRow623part0 : blocks chiPrefix (fun q => (q : Int)) 623 623 1 = (689 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 623 623 1 32 37 (707) (-18) (689)
    (by decide) (by decide) (by decide) (RRow623part1) (by decide)
theorem RRow623 : checkR 623 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow623part0]
  decide
theorem ARow623part1 : blocks rTable aTable 623 591 39 = (239 : Int) := by
  exact blocks_piece rTable aTable 623 591 39 15 624 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 623 576 624 (by decide)) (by decide)
theorem ARow623part0 : blocks rTable aTable 623 623 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 623 623 2 32 39 (-177) (239) (62)
    (by decide) (by decide) (by decide) (ARow623part1) (by decide)
theorem ARow623 : checkA 623 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (623 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow623part0]
  decide
theorem RRow624part1 : blocks chiPrefix (fun q => (q : Int)) 624 592 37 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 624 592 37 16 625 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 624 576 625 (by decide)) (by decide)
theorem RRow624part0 : blocks chiPrefix (fun q => (q : Int)) 624 624 1 = (689 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 624 624 1 32 37 (708) (-19) (689)
    (by decide) (by decide) (by decide) (RRow624part1) (by decide)
theorem RRow624 : checkR 624 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow624part0]
  decide
theorem ARow624part1 : blocks rTable aTable 624 592 40 = (239 : Int) := by
  exact blocks_piece rTable aTable 624 592 40 15 625 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 624 577 625 (by decide)) (by decide)
theorem ARow624part0 : blocks rTable aTable 624 624 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 624 624 2 32 40 (-177) (239) (62)
    (by decide) (by decide) (by decide) (ARow624part1) (by decide)
theorem ARow624 : checkA 624 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (624 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow624part0]
  decide
theorem RRow625part1 : blocks chiPrefix (fun q => (q : Int)) 625 593 35 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 625 593 35 17 626 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 625 576 626 (by decide)) (by decide)
theorem RRow625part0 : blocks chiPrefix (fun q => (q : Int)) 625 625 1 = (690 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 625 625 1 32 35 (692) (-2) (690)
    (by decide) (by decide) (by decide) (RRow625part1) (by decide)
theorem RRow625 : checkR 625 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow625part0]
  decide
theorem ARow625part1 : blocks rTable aTable 625 593 37 = (240 : Int) := by
  exact blocks_piece rTable aTable 625 593 37 16 626 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 625 577 626 (by decide)) (by decide)
theorem ARow625part0 : blocks rTable aTable 625 625 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 625 625 2 32 37 (-178) (240) (62)
    (by decide) (by decide) (by decide) (ARow625part1) (by decide)
theorem ARow625 : checkA 625 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (625 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow625part0]
  decide
theorem RRow626part1 : blocks chiPrefix (fun q => (q : Int)) 626 594 35 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 626 594 35 17 627 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 626 577 627 (by decide)) (by decide)
theorem RRow626part0 : blocks chiPrefix (fun q => (q : Int)) 626 626 1 = (692 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 626 626 1 32 35 (693) (-1) (692)
    (by decide) (by decide) (by decide) (RRow626part1) (by decide)
theorem RRow626 : checkR 626 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow626part0]
  decide
theorem ARow626part1 : blocks rTable aTable 626 594 37 = (240 : Int) := by
  exact blocks_piece rTable aTable 626 594 37 16 627 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 626 578 627 (by decide)) (by decide)
theorem ARow626part0 : blocks rTable aTable 626 626 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 626 626 2 32 37 (-180) (240) (60)
    (by decide) (by decide) (by decide) (ARow626part1) (by decide)
theorem ARow626 : checkA 626 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (626 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow626part0]
  decide
theorem RRow627part1 : blocks chiPrefix (fun q => (q : Int)) 627 595 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 627 595 35 17 628 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 627 578 628 (by decide)) (by decide)
theorem RRow627part0 : blocks chiPrefix (fun q => (q : Int)) 627 627 1 = (700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 627 627 1 32 35 (698) (2) (700)
    (by decide) (by decide) (by decide) (RRow627part1) (by decide)
theorem RRow627 : checkR 627 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow627part0]
  decide
theorem ARow627part1 : blocks rTable aTable 627 595 37 = (232 : Int) := by
  exact blocks_piece rTable aTable 627 595 37 16 628 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 627 579 628 (by decide)) (by decide)
theorem ARow627part0 : blocks rTable aTable 627 627 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 627 627 2 32 37 (-164) (232) (68)
    (by decide) (by decide) (by decide) (ARow627part1) (by decide)
theorem ARow627 : checkA 627 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (627 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow627part0]
  decide
theorem RRow628part1 : blocks chiPrefix (fun q => (q : Int)) 628 596 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 628 596 35 17 629 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 628 579 629 (by decide)) (by decide)
theorem RRow628part0 : blocks chiPrefix (fun q => (q : Int)) 628 628 1 = (700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 628 628 1 32 35 (699) (1) (700)
    (by decide) (by decide) (by decide) (RRow628part1) (by decide)
theorem RRow628 : checkR 628 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow628part0]
  decide
theorem ARow628part1 : blocks rTable aTable 628 596 37 = (232 : Int) := by
  exact blocks_piece rTable aTable 628 596 37 16 629 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 628 580 629 (by decide)) (by decide)
theorem ARow628part0 : blocks rTable aTable 628 628 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 628 628 2 32 37 (-164) (232) (68)
    (by decide) (by decide) (by decide) (ARow628part1) (by decide)
theorem ARow628 : checkA 628 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (628 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow628part0]
  decide
theorem RRow629part1 : blocks chiPrefix (fun q => (q : Int)) 629 597 35 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 629 597 35 17 630 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 629 580 630 (by decide)) (by decide)
theorem RRow629part0 : blocks chiPrefix (fun q => (q : Int)) 629 629 1 = (700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 629 629 1 32 35 (701) (-1) (700)
    (by decide) (by decide) (by decide) (RRow629part1) (by decide)
theorem RRow629 : checkR 629 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow629part0]
  decide
theorem ARow629part1 : blocks rTable aTable 629 597 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 629 597 38 16 630 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 629 581 630 (by decide)) (by decide)
theorem ARow629part0 : blocks rTable aTable 629 629 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 629 629 2 32 38 (-164) (232) (68)
    (by decide) (by decide) (by decide) (ARow629part1) (by decide)
theorem ARow629 : checkA 629 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (629 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow629part0]
  decide
theorem RRow630part1 : blocks chiPrefix (fun q => (q : Int)) 630 598 36 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 630 598 36 17 631 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 630 581 631 (by decide)) (by decide)
theorem RRow630part0 : blocks chiPrefix (fun q => (q : Int)) 630 630 1 = (700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 630 630 1 32 36 (718) (-18) (700)
    (by decide) (by decide) (by decide) (RRow630part1) (by decide)
theorem RRow630 : checkR 630 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow630part0]
  decide
theorem ARow630part1 : blocks rTable aTable 630 598 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 630 598 38 16 631 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 630 582 631 (by decide)) (by decide)
theorem ARow630part0 : blocks rTable aTable 630 630 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 630 630 2 32 38 (-164) (232) (68)
    (by decide) (by decide) (by decide) (ARow630part1) (by decide)
theorem ARow630 : checkA 630 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (630 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow630part0]
  decide
theorem RRow631part1 : blocks chiPrefix (fun q => (q : Int)) 631 599 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 631 599 36 17 632 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 631 582 632 (by decide)) (by decide)
theorem RRow631part0 : blocks chiPrefix (fun q => (q : Int)) 631 631 1 = (700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 631 631 1 32 36 (719) (-19) (700)
    (by decide) (by decide) (by decide) (RRow631part1) (by decide)
theorem RRow631 : checkR 631 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow631part0]
  decide
theorem ARow631part1 : blocks rTable aTable 631 599 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 631 599 38 16 632 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 631 583 632 (by decide)) (by decide)
theorem ARow631part0 : blocks rTable aTable 631 631 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 631 631 2 32 38 (-164) (232) (68)
    (by decide) (by decide) (by decide) (ARow631part1) (by decide)
theorem ARow631 : checkA 631 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (631 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow631part0]
  decide
theorem RRow632part1 : blocks chiPrefix (fun q => (q : Int)) 632 600 36 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 632 600 36 17 633 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 632 583 633 (by decide)) (by decide)
theorem RRow632part0 : blocks chiPrefix (fun q => (q : Int)) 632 632 1 = (700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 632 632 1 32 36 (720) (-20) (700)
    (by decide) (by decide) (by decide) (RRow632part1) (by decide)
theorem RRow632 : checkR 632 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow632part0]
  decide
theorem ARow632part1 : blocks rTable aTable 632 600 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 632 600 38 16 633 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 632 584 633 (by decide)) (by decide)
theorem ARow632part0 : blocks rTable aTable 632 632 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 632 632 2 32 38 (-164) (232) (68)
    (by decide) (by decide) (by decide) (ARow632part1) (by decide)
theorem ARow632 : checkA 632 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (632 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow632part0]
  decide
theorem RRow633part1 : blocks chiPrefix (fun q => (q : Int)) 633 601 36 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 633 601 36 17 634 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 633 584 634 (by decide)) (by decide)
theorem RRow633part0 : blocks chiPrefix (fun q => (q : Int)) 633 633 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 633 633 1 32 36 (722) (-18) (704)
    (by decide) (by decide) (by decide) (RRow633part1) (by decide)
theorem RRow633 : checkR 633 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow633part0]
  decide
theorem ARow633part1 : blocks rTable aTable 633 601 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 633 601 38 16 634 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 633 585 634 (by decide)) (by decide)
theorem ARow633part0 : blocks rTable aTable 633 633 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 633 633 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow633part1) (by decide)
theorem ARow633 : checkA 633 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (633 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow633part0]
  decide
theorem RRow634part1 : blocks chiPrefix (fun q => (q : Int)) 634 602 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 634 602 36 17 635 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 634 585 635 (by decide)) (by decide)
theorem RRow634part0 : blocks chiPrefix (fun q => (q : Int)) 634 634 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 634 634 1 32 36 (723) (-19) (704)
    (by decide) (by decide) (by decide) (RRow634part1) (by decide)
theorem RRow634 : checkR 634 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow634part0]
  decide
theorem ARow634part1 : blocks rTable aTable 634 602 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 634 602 38 16 635 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 634 586 635 (by decide)) (by decide)
theorem ARow634part0 : blocks rTable aTable 634 634 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 634 634 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow634part1) (by decide)
theorem ARow634 : checkA 634 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (634 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow634part0]
  decide
theorem RRow635part1 : blocks chiPrefix (fun q => (q : Int)) 635 603 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 635 603 36 17 636 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 635 586 636 (by decide)) (by decide)
theorem RRow635part0 : blocks chiPrefix (fun q => (q : Int)) 635 635 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 635 635 1 32 36 (723) (-19) (704)
    (by decide) (by decide) (by decide) (RRow635part1) (by decide)
theorem RRow635 : checkR 635 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow635part0]
  decide
theorem ARow635part1 : blocks rTable aTable 635 603 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 635 603 38 16 636 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 635 587 636 (by decide)) (by decide)
theorem ARow635part0 : blocks rTable aTable 635 635 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 635 635 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow635part1) (by decide)
theorem ARow635 : checkA 635 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (635 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow635part0]
  decide
theorem RRow636part1 : blocks chiPrefix (fun q => (q : Int)) 636 604 36 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 636 604 36 17 637 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 636 587 637 (by decide)) (by decide)
theorem RRow636part0 : blocks chiPrefix (fun q => (q : Int)) 636 636 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 636 636 1 32 36 (725) (-21) (704)
    (by decide) (by decide) (by decide) (RRow636part1) (by decide)
theorem RRow636 : checkR 636 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow636part0]
  decide
theorem ARow636part1 : blocks rTable aTable 636 604 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 636 604 38 16 637 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 636 588 637 (by decide)) (by decide)
theorem ARow636part0 : blocks rTable aTable 636 636 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 636 636 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow636part1) (by decide)
theorem ARow636 : checkA 636 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (636 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow636part0]
  decide
theorem RRow637part1 : blocks chiPrefix (fun q => (q : Int)) 637 605 36 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 637 605 36 17 638 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 637 588 638 (by decide)) (by decide)
theorem RRow637part0 : blocks chiPrefix (fun q => (q : Int)) 637 637 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 637 637 1 32 36 (724) (-20) (704)
    (by decide) (by decide) (by decide) (RRow637part1) (by decide)
theorem RRow637 : checkR 637 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow637part0]
  decide
theorem ARow637part1 : blocks rTable aTable 637 605 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 637 605 38 16 638 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 637 589 638 (by decide)) (by decide)
theorem ARow637part0 : blocks rTable aTable 637 637 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 637 637 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow637part1) (by decide)
theorem ARow637 : checkA 637 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (637 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow637part0]
  decide
theorem RRow638part1 : blocks chiPrefix (fun q => (q : Int)) 638 606 36 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 638 606 36 17 639 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 638 589 639 (by decide)) (by decide)
theorem RRow638part0 : blocks chiPrefix (fun q => (q : Int)) 638 638 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 638 638 1 32 36 (725) (-21) (704)
    (by decide) (by decide) (by decide) (RRow638part1) (by decide)
theorem RRow638 : checkR 638 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow638part0]
  decide
theorem ARow638part1 : blocks rTable aTable 638 606 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 638 606 38 16 639 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 638 590 639 (by decide)) (by decide)
theorem ARow638part0 : blocks rTable aTable 638 638 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 638 638 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow638part1) (by decide)
theorem ARow638 : checkA 638 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (638 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow638part0]
  decide
theorem RRow639part1 : blocks chiPrefix (fun q => (q : Int)) 639 607 36 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 639 607 36 17 640 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 639 590 640 (by decide)) (by decide)
theorem RRow639part0 : blocks chiPrefix (fun q => (q : Int)) 639 639 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 639 639 1 32 36 (728) (-24) (704)
    (by decide) (by decide) (by decide) (RRow639part1) (by decide)
theorem RRow639 : checkR 639 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow639part0]
  decide
theorem ARow639part1 : blocks rTable aTable 639 607 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 639 607 38 16 640 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 639 591 640 (by decide)) (by decide)
theorem ARow639part0 : blocks rTable aTable 639 639 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 639 639 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow639part1) (by decide)
theorem ARow639 : checkA 639 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (639 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow639part0]
  decide
theorem RLow19single0 : (List.range' 608 1).all checkR = true := by
  change (checkR 608 && true) = true
  simp only [RRow608, Bool.true_and]
theorem RLow19prefix0 : (List.range' 608 1).all checkR = true := by
  exact RLow19single0
theorem RLow19single1 : (List.range' 609 1).all checkR = true := by
  change (checkR 609 && true) = true
  simp only [RRow609, Bool.true_and]
theorem RLow19prefix1 : (List.range' 608 2).all checkR = true := by
  exact range_all_combine checkR 608 1 1 RLow19prefix0 RLow19single1
theorem RLow19single2 : (List.range' 610 1).all checkR = true := by
  change (checkR 610 && true) = true
  simp only [RRow610, Bool.true_and]
theorem RLow19prefix2 : (List.range' 608 3).all checkR = true := by
  exact range_all_combine checkR 608 2 1 RLow19prefix1 RLow19single2
theorem RLow19single3 : (List.range' 611 1).all checkR = true := by
  change (checkR 611 && true) = true
  simp only [RRow611, Bool.true_and]
theorem RLow19prefix3 : (List.range' 608 4).all checkR = true := by
  exact range_all_combine checkR 608 3 1 RLow19prefix2 RLow19single3
theorem RLow19single4 : (List.range' 612 1).all checkR = true := by
  change (checkR 612 && true) = true
  simp only [RRow612, Bool.true_and]
theorem RLow19prefix4 : (List.range' 608 5).all checkR = true := by
  exact range_all_combine checkR 608 4 1 RLow19prefix3 RLow19single4
theorem RLow19single5 : (List.range' 613 1).all checkR = true := by
  change (checkR 613 && true) = true
  simp only [RRow613, Bool.true_and]
theorem RLow19prefix5 : (List.range' 608 6).all checkR = true := by
  exact range_all_combine checkR 608 5 1 RLow19prefix4 RLow19single5
theorem RLow19single6 : (List.range' 614 1).all checkR = true := by
  change (checkR 614 && true) = true
  simp only [RRow614, Bool.true_and]
theorem RLow19prefix6 : (List.range' 608 7).all checkR = true := by
  exact range_all_combine checkR 608 6 1 RLow19prefix5 RLow19single6
theorem RLow19single7 : (List.range' 615 1).all checkR = true := by
  change (checkR 615 && true) = true
  simp only [RRow615, Bool.true_and]
theorem RLow19prefix7 : (List.range' 608 8).all checkR = true := by
  exact range_all_combine checkR 608 7 1 RLow19prefix6 RLow19single7
theorem RLow19single8 : (List.range' 616 1).all checkR = true := by
  change (checkR 616 && true) = true
  simp only [RRow616, Bool.true_and]
theorem RLow19prefix8 : (List.range' 608 9).all checkR = true := by
  exact range_all_combine checkR 608 8 1 RLow19prefix7 RLow19single8
theorem RLow19single9 : (List.range' 617 1).all checkR = true := by
  change (checkR 617 && true) = true
  simp only [RRow617, Bool.true_and]
theorem RLow19prefix9 : (List.range' 608 10).all checkR = true := by
  exact range_all_combine checkR 608 9 1 RLow19prefix8 RLow19single9
theorem RLow19single10 : (List.range' 618 1).all checkR = true := by
  change (checkR 618 && true) = true
  simp only [RRow618, Bool.true_and]
theorem RLow19prefix10 : (List.range' 608 11).all checkR = true := by
  exact range_all_combine checkR 608 10 1 RLow19prefix9 RLow19single10
theorem RLow19single11 : (List.range' 619 1).all checkR = true := by
  change (checkR 619 && true) = true
  simp only [RRow619, Bool.true_and]
theorem RLow19prefix11 : (List.range' 608 12).all checkR = true := by
  exact range_all_combine checkR 608 11 1 RLow19prefix10 RLow19single11
theorem RLow19single12 : (List.range' 620 1).all checkR = true := by
  change (checkR 620 && true) = true
  simp only [RRow620, Bool.true_and]
theorem RLow19prefix12 : (List.range' 608 13).all checkR = true := by
  exact range_all_combine checkR 608 12 1 RLow19prefix11 RLow19single12
theorem RLow19single13 : (List.range' 621 1).all checkR = true := by
  change (checkR 621 && true) = true
  simp only [RRow621, Bool.true_and]
theorem RLow19prefix13 : (List.range' 608 14).all checkR = true := by
  exact range_all_combine checkR 608 13 1 RLow19prefix12 RLow19single13
theorem RLow19single14 : (List.range' 622 1).all checkR = true := by
  change (checkR 622 && true) = true
  simp only [RRow622, Bool.true_and]
theorem RLow19prefix14 : (List.range' 608 15).all checkR = true := by
  exact range_all_combine checkR 608 14 1 RLow19prefix13 RLow19single14
theorem RLow19single15 : (List.range' 623 1).all checkR = true := by
  change (checkR 623 && true) = true
  simp only [RRow623, Bool.true_and]
theorem RLow19prefix15 : (List.range' 608 16).all checkR = true := by
  exact range_all_combine checkR 608 15 1 RLow19prefix14 RLow19single15
theorem RLow19single16 : (List.range' 624 1).all checkR = true := by
  change (checkR 624 && true) = true
  simp only [RRow624, Bool.true_and]
theorem RLow19prefix16 : (List.range' 608 17).all checkR = true := by
  exact range_all_combine checkR 608 16 1 RLow19prefix15 RLow19single16
theorem RLow19single17 : (List.range' 625 1).all checkR = true := by
  change (checkR 625 && true) = true
  simp only [RRow625, Bool.true_and]
theorem RLow19prefix17 : (List.range' 608 18).all checkR = true := by
  exact range_all_combine checkR 608 17 1 RLow19prefix16 RLow19single17
theorem RLow19single18 : (List.range' 626 1).all checkR = true := by
  change (checkR 626 && true) = true
  simp only [RRow626, Bool.true_and]
theorem RLow19prefix18 : (List.range' 608 19).all checkR = true := by
  exact range_all_combine checkR 608 18 1 RLow19prefix17 RLow19single18
theorem RLow19single19 : (List.range' 627 1).all checkR = true := by
  change (checkR 627 && true) = true
  simp only [RRow627, Bool.true_and]
theorem RLow19prefix19 : (List.range' 608 20).all checkR = true := by
  exact range_all_combine checkR 608 19 1 RLow19prefix18 RLow19single19
theorem RLow19single20 : (List.range' 628 1).all checkR = true := by
  change (checkR 628 && true) = true
  simp only [RRow628, Bool.true_and]
theorem RLow19prefix20 : (List.range' 608 21).all checkR = true := by
  exact range_all_combine checkR 608 20 1 RLow19prefix19 RLow19single20
theorem RLow19single21 : (List.range' 629 1).all checkR = true := by
  change (checkR 629 && true) = true
  simp only [RRow629, Bool.true_and]
theorem RLow19prefix21 : (List.range' 608 22).all checkR = true := by
  exact range_all_combine checkR 608 21 1 RLow19prefix20 RLow19single21
theorem RLow19single22 : (List.range' 630 1).all checkR = true := by
  change (checkR 630 && true) = true
  simp only [RRow630, Bool.true_and]
theorem RLow19prefix22 : (List.range' 608 23).all checkR = true := by
  exact range_all_combine checkR 608 22 1 RLow19prefix21 RLow19single22
theorem RLow19single23 : (List.range' 631 1).all checkR = true := by
  change (checkR 631 && true) = true
  simp only [RRow631, Bool.true_and]
theorem RLow19prefix23 : (List.range' 608 24).all checkR = true := by
  exact range_all_combine checkR 608 23 1 RLow19prefix22 RLow19single23
theorem RLow19single24 : (List.range' 632 1).all checkR = true := by
  change (checkR 632 && true) = true
  simp only [RRow632, Bool.true_and]
theorem RLow19prefix24 : (List.range' 608 25).all checkR = true := by
  exact range_all_combine checkR 608 24 1 RLow19prefix23 RLow19single24
theorem RLow19single25 : (List.range' 633 1).all checkR = true := by
  change (checkR 633 && true) = true
  simp only [RRow633, Bool.true_and]
theorem RLow19prefix25 : (List.range' 608 26).all checkR = true := by
  exact range_all_combine checkR 608 25 1 RLow19prefix24 RLow19single25
theorem RLow19single26 : (List.range' 634 1).all checkR = true := by
  change (checkR 634 && true) = true
  simp only [RRow634, Bool.true_and]
theorem RLow19prefix26 : (List.range' 608 27).all checkR = true := by
  exact range_all_combine checkR 608 26 1 RLow19prefix25 RLow19single26
theorem RLow19single27 : (List.range' 635 1).all checkR = true := by
  change (checkR 635 && true) = true
  simp only [RRow635, Bool.true_and]
theorem RLow19prefix27 : (List.range' 608 28).all checkR = true := by
  exact range_all_combine checkR 608 27 1 RLow19prefix26 RLow19single27
theorem RLow19single28 : (List.range' 636 1).all checkR = true := by
  change (checkR 636 && true) = true
  simp only [RRow636, Bool.true_and]
theorem RLow19prefix28 : (List.range' 608 29).all checkR = true := by
  exact range_all_combine checkR 608 28 1 RLow19prefix27 RLow19single28
theorem RLow19single29 : (List.range' 637 1).all checkR = true := by
  change (checkR 637 && true) = true
  simp only [RRow637, Bool.true_and]
theorem RLow19prefix29 : (List.range' 608 30).all checkR = true := by
  exact range_all_combine checkR 608 29 1 RLow19prefix28 RLow19single29
theorem RLow19single30 : (List.range' 638 1).all checkR = true := by
  change (checkR 638 && true) = true
  simp only [RRow638, Bool.true_and]
theorem RLow19prefix30 : (List.range' 608 31).all checkR = true := by
  exact range_all_combine checkR 608 30 1 RLow19prefix29 RLow19single30
theorem RLow19single31 : (List.range' 639 1).all checkR = true := by
  change (checkR 639 && true) = true
  simp only [RRow639, Bool.true_and]
theorem RLow19prefix31 : (List.range' 608 32).all checkR = true := by
  exact range_all_combine checkR 608 31 1 RLow19prefix30 RLow19single31
theorem RLow19 : (List.range' 608 32).all checkR = true := RLow19prefix31
theorem ALow19single0 : (List.range' 608 1).all checkA = true := by
  change (checkA 608 && true) = true
  simp only [ARow608, Bool.true_and]
theorem ALow19prefix0 : (List.range' 608 1).all checkA = true := by
  exact ALow19single0
theorem ALow19single1 : (List.range' 609 1).all checkA = true := by
  change (checkA 609 && true) = true
  simp only [ARow609, Bool.true_and]
theorem ALow19prefix1 : (List.range' 608 2).all checkA = true := by
  exact range_all_combine checkA 608 1 1 ALow19prefix0 ALow19single1
theorem ALow19single2 : (List.range' 610 1).all checkA = true := by
  change (checkA 610 && true) = true
  simp only [ARow610, Bool.true_and]
theorem ALow19prefix2 : (List.range' 608 3).all checkA = true := by
  exact range_all_combine checkA 608 2 1 ALow19prefix1 ALow19single2
theorem ALow19single3 : (List.range' 611 1).all checkA = true := by
  change (checkA 611 && true) = true
  simp only [ARow611, Bool.true_and]
theorem ALow19prefix3 : (List.range' 608 4).all checkA = true := by
  exact range_all_combine checkA 608 3 1 ALow19prefix2 ALow19single3
theorem ALow19single4 : (List.range' 612 1).all checkA = true := by
  change (checkA 612 && true) = true
  simp only [ARow612, Bool.true_and]
theorem ALow19prefix4 : (List.range' 608 5).all checkA = true := by
  exact range_all_combine checkA 608 4 1 ALow19prefix3 ALow19single4
theorem ALow19single5 : (List.range' 613 1).all checkA = true := by
  change (checkA 613 && true) = true
  simp only [ARow613, Bool.true_and]
theorem ALow19prefix5 : (List.range' 608 6).all checkA = true := by
  exact range_all_combine checkA 608 5 1 ALow19prefix4 ALow19single5
theorem ALow19single6 : (List.range' 614 1).all checkA = true := by
  change (checkA 614 && true) = true
  simp only [ARow614, Bool.true_and]
theorem ALow19prefix6 : (List.range' 608 7).all checkA = true := by
  exact range_all_combine checkA 608 6 1 ALow19prefix5 ALow19single6
theorem ALow19single7 : (List.range' 615 1).all checkA = true := by
  change (checkA 615 && true) = true
  simp only [ARow615, Bool.true_and]
theorem ALow19prefix7 : (List.range' 608 8).all checkA = true := by
  exact range_all_combine checkA 608 7 1 ALow19prefix6 ALow19single7
theorem ALow19single8 : (List.range' 616 1).all checkA = true := by
  change (checkA 616 && true) = true
  simp only [ARow616, Bool.true_and]
theorem ALow19prefix8 : (List.range' 608 9).all checkA = true := by
  exact range_all_combine checkA 608 8 1 ALow19prefix7 ALow19single8
theorem ALow19single9 : (List.range' 617 1).all checkA = true := by
  change (checkA 617 && true) = true
  simp only [ARow617, Bool.true_and]
theorem ALow19prefix9 : (List.range' 608 10).all checkA = true := by
  exact range_all_combine checkA 608 9 1 ALow19prefix8 ALow19single9
theorem ALow19single10 : (List.range' 618 1).all checkA = true := by
  change (checkA 618 && true) = true
  simp only [ARow618, Bool.true_and]
theorem ALow19prefix10 : (List.range' 608 11).all checkA = true := by
  exact range_all_combine checkA 608 10 1 ALow19prefix9 ALow19single10
theorem ALow19single11 : (List.range' 619 1).all checkA = true := by
  change (checkA 619 && true) = true
  simp only [ARow619, Bool.true_and]
theorem ALow19prefix11 : (List.range' 608 12).all checkA = true := by
  exact range_all_combine checkA 608 11 1 ALow19prefix10 ALow19single11
theorem ALow19single12 : (List.range' 620 1).all checkA = true := by
  change (checkA 620 && true) = true
  simp only [ARow620, Bool.true_and]
theorem ALow19prefix12 : (List.range' 608 13).all checkA = true := by
  exact range_all_combine checkA 608 12 1 ALow19prefix11 ALow19single12
theorem ALow19single13 : (List.range' 621 1).all checkA = true := by
  change (checkA 621 && true) = true
  simp only [ARow621, Bool.true_and]
theorem ALow19prefix13 : (List.range' 608 14).all checkA = true := by
  exact range_all_combine checkA 608 13 1 ALow19prefix12 ALow19single13
theorem ALow19single14 : (List.range' 622 1).all checkA = true := by
  change (checkA 622 && true) = true
  simp only [ARow622, Bool.true_and]
theorem ALow19prefix14 : (List.range' 608 15).all checkA = true := by
  exact range_all_combine checkA 608 14 1 ALow19prefix13 ALow19single14
theorem ALow19single15 : (List.range' 623 1).all checkA = true := by
  change (checkA 623 && true) = true
  simp only [ARow623, Bool.true_and]
theorem ALow19prefix15 : (List.range' 608 16).all checkA = true := by
  exact range_all_combine checkA 608 15 1 ALow19prefix14 ALow19single15
theorem ALow19single16 : (List.range' 624 1).all checkA = true := by
  change (checkA 624 && true) = true
  simp only [ARow624, Bool.true_and]
theorem ALow19prefix16 : (List.range' 608 17).all checkA = true := by
  exact range_all_combine checkA 608 16 1 ALow19prefix15 ALow19single16
theorem ALow19single17 : (List.range' 625 1).all checkA = true := by
  change (checkA 625 && true) = true
  simp only [ARow625, Bool.true_and]
theorem ALow19prefix17 : (List.range' 608 18).all checkA = true := by
  exact range_all_combine checkA 608 17 1 ALow19prefix16 ALow19single17
theorem ALow19single18 : (List.range' 626 1).all checkA = true := by
  change (checkA 626 && true) = true
  simp only [ARow626, Bool.true_and]
theorem ALow19prefix18 : (List.range' 608 19).all checkA = true := by
  exact range_all_combine checkA 608 18 1 ALow19prefix17 ALow19single18
theorem ALow19single19 : (List.range' 627 1).all checkA = true := by
  change (checkA 627 && true) = true
  simp only [ARow627, Bool.true_and]
theorem ALow19prefix19 : (List.range' 608 20).all checkA = true := by
  exact range_all_combine checkA 608 19 1 ALow19prefix18 ALow19single19
theorem ALow19single20 : (List.range' 628 1).all checkA = true := by
  change (checkA 628 && true) = true
  simp only [ARow628, Bool.true_and]
theorem ALow19prefix20 : (List.range' 608 21).all checkA = true := by
  exact range_all_combine checkA 608 20 1 ALow19prefix19 ALow19single20
theorem ALow19single21 : (List.range' 629 1).all checkA = true := by
  change (checkA 629 && true) = true
  simp only [ARow629, Bool.true_and]
theorem ALow19prefix21 : (List.range' 608 22).all checkA = true := by
  exact range_all_combine checkA 608 21 1 ALow19prefix20 ALow19single21
theorem ALow19single22 : (List.range' 630 1).all checkA = true := by
  change (checkA 630 && true) = true
  simp only [ARow630, Bool.true_and]
theorem ALow19prefix22 : (List.range' 608 23).all checkA = true := by
  exact range_all_combine checkA 608 22 1 ALow19prefix21 ALow19single22
theorem ALow19single23 : (List.range' 631 1).all checkA = true := by
  change (checkA 631 && true) = true
  simp only [ARow631, Bool.true_and]
theorem ALow19prefix23 : (List.range' 608 24).all checkA = true := by
  exact range_all_combine checkA 608 23 1 ALow19prefix22 ALow19single23
theorem ALow19single24 : (List.range' 632 1).all checkA = true := by
  change (checkA 632 && true) = true
  simp only [ARow632, Bool.true_and]
theorem ALow19prefix24 : (List.range' 608 25).all checkA = true := by
  exact range_all_combine checkA 608 24 1 ALow19prefix23 ALow19single24
theorem ALow19single25 : (List.range' 633 1).all checkA = true := by
  change (checkA 633 && true) = true
  simp only [ARow633, Bool.true_and]
theorem ALow19prefix25 : (List.range' 608 26).all checkA = true := by
  exact range_all_combine checkA 608 25 1 ALow19prefix24 ALow19single25
theorem ALow19single26 : (List.range' 634 1).all checkA = true := by
  change (checkA 634 && true) = true
  simp only [ARow634, Bool.true_and]
theorem ALow19prefix26 : (List.range' 608 27).all checkA = true := by
  exact range_all_combine checkA 608 26 1 ALow19prefix25 ALow19single26
theorem ALow19single27 : (List.range' 635 1).all checkA = true := by
  change (checkA 635 && true) = true
  simp only [ARow635, Bool.true_and]
theorem ALow19prefix27 : (List.range' 608 28).all checkA = true := by
  exact range_all_combine checkA 608 27 1 ALow19prefix26 ALow19single27
theorem ALow19single28 : (List.range' 636 1).all checkA = true := by
  change (checkA 636 && true) = true
  simp only [ARow636, Bool.true_and]
theorem ALow19prefix28 : (List.range' 608 29).all checkA = true := by
  exact range_all_combine checkA 608 28 1 ALow19prefix27 ALow19single28
theorem ALow19single29 : (List.range' 637 1).all checkA = true := by
  change (checkA 637 && true) = true
  simp only [ARow637, Bool.true_and]
theorem ALow19prefix29 : (List.range' 608 30).all checkA = true := by
  exact range_all_combine checkA 608 29 1 ALow19prefix28 ALow19single29
theorem ALow19single30 : (List.range' 638 1).all checkA = true := by
  change (checkA 638 && true) = true
  simp only [ARow638, Bool.true_and]
theorem ALow19prefix30 : (List.range' 608 31).all checkA = true := by
  exact range_all_combine checkA 608 30 1 ALow19prefix29 ALow19single30
theorem ALow19single31 : (List.range' 639 1).all checkA = true := by
  change (checkA 639 && true) = true
  simp only [ARow639, Bool.true_and]
theorem ALow19prefix31 : (List.range' 608 32).all checkA = true := by
  exact range_all_combine checkA 608 31 1 ALow19prefix30 ALow19single31
theorem ALow19 : (List.range' 608 32).all checkA = true := ALow19prefix31
end SunIdealNumeric

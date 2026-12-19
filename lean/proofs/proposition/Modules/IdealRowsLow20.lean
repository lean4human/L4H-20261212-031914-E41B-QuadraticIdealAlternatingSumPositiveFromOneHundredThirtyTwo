import IdealNumericParts
namespace SunIdealNumeric
theorem RRow640part1 : blocks chiPrefix (fun q => (q : Int)) 640 608 36 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 640 608 36 17 641 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 640 591 641 (by decide)) (by decide)
theorem RRow640part0 : blocks chiPrefix (fun q => (q : Int)) 640 640 1 = (704 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 640 640 1 32 36 (728) (-24) (704)
    (by decide) (by decide) (by decide) (RRow640part1) (by decide)
theorem RRow640 : checkR 640 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow640part0]
  decide
theorem ARow640part1 : blocks rTable aTable 640 608 38 = (232 : Int) := by
  exact blocks_piece rTable aTable 640 608 38 16 641 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 640 592 641 (by decide)) (by decide)
theorem ARow640part0 : blocks rTable aTable 640 640 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 640 640 2 32 38 (-168) (232) (64)
    (by decide) (by decide) (by decide) (ARow640part1) (by decide)
theorem ARow640 : checkA 640 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (640 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow640part0]
  decide
theorem RRow641part1 : blocks chiPrefix (fun q => (q : Int)) 641 609 36 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 641 609 36 17 642 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 641 592 642 (by decide)) (by decide)
theorem RRow641part0 : blocks chiPrefix (fun q => (q : Int)) 641 641 1 = (706 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 641 641 1 32 36 (729) (-23) (706)
    (by decide) (by decide) (by decide) (RRow641part1) (by decide)
theorem RRow641 : checkR 641 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow641part0]
  decide
theorem ARow641part1 : blocks rTable aTable 641 609 38 = (234 : Int) := by
  exact blocks_piece rTable aTable 641 609 38 16 642 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 641 593 642 (by decide)) (by decide)
theorem ARow641part0 : blocks rTable aTable 641 641 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 641 641 2 32 38 (-168) (234) (66)
    (by decide) (by decide) (by decide) (ARow641part1) (by decide)
theorem ARow641 : checkA 641 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (641 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow641part0]
  decide
theorem RRow642part1 : blocks chiPrefix (fun q => (q : Int)) 642 610 36 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 642 610 36 17 643 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 642 593 643 (by decide)) (by decide)
theorem RRow642part0 : blocks chiPrefix (fun q => (q : Int)) 642 642 1 = (710 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 642 642 1 32 36 (731) (-21) (710)
    (by decide) (by decide) (by decide) (RRow642part1) (by decide)
theorem RRow642 : checkR 642 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow642part0]
  decide
theorem ARow642part1 : blocks rTable aTable 642 610 38 = (234 : Int) := by
  exact blocks_piece rTable aTable 642 610 38 16 643 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 642 594 643 (by decide)) (by decide)
theorem ARow642part0 : blocks rTable aTable 642 642 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 642 642 2 32 38 (-164) (234) (70)
    (by decide) (by decide) (by decide) (ARow642part1) (by decide)
theorem ARow642 : checkA 642 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (642 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow642part0]
  decide
theorem RRow643part1 : blocks chiPrefix (fun q => (q : Int)) 643 611 36 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 643 611 36 17 644 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 643 594 644 (by decide)) (by decide)
theorem RRow643part0 : blocks chiPrefix (fun q => (q : Int)) 643 643 1 = (712 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 643 643 1 32 36 (732) (-20) (712)
    (by decide) (by decide) (by decide) (RRow643part1) (by decide)
theorem RRow643 : checkR 643 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow643part0]
  decide
theorem ARow643part1 : blocks rTable aTable 643 611 38 = (236 : Int) := by
  exact blocks_piece rTable aTable 643 611 38 16 644 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 643 595 644 (by decide)) (by decide)
theorem ARow643part0 : blocks rTable aTable 643 643 2 = (72 : Int) := by
  exact blocks_piece rTable aTable 643 643 2 32 38 (-164) (236) (72)
    (by decide) (by decide) (by decide) (ARow643part1) (by decide)
theorem ARow643 : checkA 643 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (643 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow643part0]
  decide
theorem RRow644part1 : blocks chiPrefix (fun q => (q : Int)) 644 612 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 644 612 36 17 645 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 644 595 645 (by decide)) (by decide)
theorem RRow644part0 : blocks chiPrefix (fun q => (q : Int)) 644 644 1 = (712 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 644 644 1 32 36 (731) (-19) (712)
    (by decide) (by decide) (by decide) (RRow644part1) (by decide)
theorem RRow644 : checkR 644 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow644part0]
  decide
theorem ARow644part1 : blocks rTable aTable 644 612 38 = (236 : Int) := by
  exact blocks_piece rTable aTable 644 612 38 16 645 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 644 596 645 (by decide)) (by decide)
theorem ARow644part0 : blocks rTable aTable 644 644 2 = (72 : Int) := by
  exact blocks_piece rTable aTable 644 644 2 32 38 (-164) (236) (72)
    (by decide) (by decide) (by decide) (ARow644part1) (by decide)
theorem ARow644 : checkA 644 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (644 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow644part0]
  decide
theorem RRow645part1 : blocks chiPrefix (fun q => (q : Int)) 645 613 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 645 613 36 17 646 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 645 596 646 (by decide)) (by decide)
theorem RRow645part0 : blocks chiPrefix (fun q => (q : Int)) 645 645 1 = (712 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 645 645 1 32 36 (731) (-19) (712)
    (by decide) (by decide) (by decide) (RRow645part1) (by decide)
theorem RRow645 : checkR 645 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow645part0]
  decide
theorem ARow645part1 : blocks rTable aTable 645 613 38 = (236 : Int) := by
  exact blocks_piece rTable aTable 645 613 38 16 646 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 645 597 646 (by decide)) (by decide)
theorem ARow645part0 : blocks rTable aTable 645 645 2 = (72 : Int) := by
  exact blocks_piece rTable aTable 645 645 2 32 38 (-164) (236) (72)
    (by decide) (by decide) (by decide) (ARow645part1) (by decide)
theorem ARow645 : checkA 645 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (645 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow645part0]
  decide
theorem RRow646part1 : blocks chiPrefix (fun q => (q : Int)) 646 614 36 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 646 614 36 17 647 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 646 597 647 (by decide)) (by decide)
theorem RRow646part0 : blocks chiPrefix (fun q => (q : Int)) 646 646 1 = (716 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 646 646 1 32 36 (734) (-18) (716)
    (by decide) (by decide) (by decide) (RRow646part1) (by decide)
theorem RRow646 : checkR 646 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow646part0]
  decide
theorem ARow646part1 : blocks rTable aTable 646 614 39 = (236 : Int) := by
  exact blocks_piece rTable aTable 646 614 39 16 647 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 646 598 647 (by decide)) (by decide)
theorem ARow646part0 : blocks rTable aTable 646 646 2 = (76 : Int) := by
  exact blocks_piece rTable aTable 646 646 2 32 39 (-160) (236) (76)
    (by decide) (by decide) (by decide) (ARow646part1) (by decide)
theorem ARow646 : checkA 646 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (646 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow646part0]
  decide
theorem RRow647part1 : blocks chiPrefix (fun q => (q : Int)) 647 615 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 647 615 36 17 648 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 647 598 648 (by decide)) (by decide)
theorem RRow647part0 : blocks chiPrefix (fun q => (q : Int)) 647 647 1 = (716 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 647 647 1 32 36 (735) (-19) (716)
    (by decide) (by decide) (by decide) (RRow647part1) (by decide)
theorem RRow647 : checkR 647 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow647part0]
  decide
theorem ARow647part1 : blocks rTable aTable 647 615 39 = (236 : Int) := by
  exact blocks_piece rTable aTable 647 615 39 16 648 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 647 599 648 (by decide)) (by decide)
theorem ARow647part0 : blocks rTable aTable 647 647 2 = (76 : Int) := by
  exact blocks_piece rTable aTable 647 647 2 32 39 (-160) (236) (76)
    (by decide) (by decide) (by decide) (ARow647part1) (by decide)
theorem ARow647 : checkA 647 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (647 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow647part0]
  decide
theorem RRow648part1 : blocks chiPrefix (fun q => (q : Int)) 648 616 37 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 648 616 37 17 649 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 648 599 649 (by decide)) (by decide)
theorem RRow648part0 : blocks chiPrefix (fun q => (q : Int)) 648 648 1 = (721 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 648 648 1 32 37 (739) (-18) (721)
    (by decide) (by decide) (by decide) (RRow648part1) (by decide)
theorem RRow648 : checkR 648 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow648part0]
  decide
theorem ARow648part1 : blocks rTable aTable 648 616 39 = (237 : Int) := by
  exact blocks_piece rTable aTable 648 616 39 16 649 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 648 600 649 (by decide)) (by decide)
theorem ARow648part0 : blocks rTable aTable 648 648 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 648 648 2 32 39 (-156) (237) (81)
    (by decide) (by decide) (by decide) (ARow648part1) (by decide)
theorem ARow648 : checkA 648 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (648 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow648part0]
  decide
theorem RRow649part1 : blocks chiPrefix (fun q => (q : Int)) 649 617 37 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 649 617 37 17 650 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 649 600 650 (by decide)) (by decide)
theorem RRow649part0 : blocks chiPrefix (fun q => (q : Int)) 649 649 1 = (725 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 649 649 1 32 37 (741) (-16) (725)
    (by decide) (by decide) (by decide) (RRow649part1) (by decide)
theorem RRow649 : checkR 649 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow649part0]
  decide
theorem ARow649part1 : blocks rTable aTable 649 617 39 = (237 : Int) := by
  exact blocks_piece rTable aTable 649 617 39 16 650 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 649 601 650 (by decide)) (by decide)
theorem ARow649part0 : blocks rTable aTable 649 649 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 649 649 2 32 39 (-160) (237) (77)
    (by decide) (by decide) (by decide) (ARow649part1) (by decide)
theorem ARow649 : checkA 649 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (649 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow649part0]
  decide
theorem RRow650part1 : blocks chiPrefix (fun q => (q : Int)) 650 618 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 650 618 35 18 651 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 650 600 651 (by decide)) (by decide)
theorem RRow650part0 : blocks chiPrefix (fun q => (q : Int)) 650 650 1 = (725 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 650 650 1 32 35 (723) (2) (725)
    (by decide) (by decide) (by decide) (RRow650part1) (by decide)
theorem RRow650 : checkR 650 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow650part0]
  decide
theorem ARow650part1 : blocks rTable aTable 650 618 37 = (233 : Int) := by
  exact blocks_piece rTable aTable 650 618 37 17 651 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 650 601 651 (by decide)) (by decide)
theorem ARow650part0 : blocks rTable aTable 650 650 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 650 650 2 32 37 (-156) (233) (77)
    (by decide) (by decide) (by decide) (ARow650part1) (by decide)
theorem ARow650 : checkA 650 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (650 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow650part0]
  decide
theorem RRow651part1 : blocks chiPrefix (fun q => (q : Int)) 651 619 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 651 619 35 18 652 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 651 601 652 (by decide)) (by decide)
theorem RRow651part0 : blocks chiPrefix (fun q => (q : Int)) 651 651 1 = (725 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 651 651 1 32 35 (722) (3) (725)
    (by decide) (by decide) (by decide) (RRow651part1) (by decide)
theorem RRow651 : checkR 651 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow651part0]
  decide
theorem ARow651part1 : blocks rTable aTable 651 619 37 = (233 : Int) := by
  exact blocks_piece rTable aTable 651 619 37 17 652 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 651 602 652 (by decide)) (by decide)
theorem ARow651part0 : blocks rTable aTable 651 651 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 651 651 2 32 37 (-156) (233) (77)
    (by decide) (by decide) (by decide) (ARow651part1) (by decide)
theorem ARow651 : checkA 651 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (651 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow651part0]
  decide
theorem RRow652part1 : blocks chiPrefix (fun q => (q : Int)) 652 620 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 652 620 35 18 653 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 652 602 653 (by decide)) (by decide)
theorem RRow652part0 : blocks chiPrefix (fun q => (q : Int)) 652 652 1 = (727 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 652 652 1 32 35 (723) (4) (727)
    (by decide) (by decide) (by decide) (RRow652part1) (by decide)
theorem RRow652 : checkR 652 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow652part0]
  decide
theorem ARow652part1 : blocks rTable aTable 652 620 37 = (235 : Int) := by
  exact blocks_piece rTable aTable 652 620 37 17 653 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 652 603 653 (by decide)) (by decide)
theorem ARow652part0 : blocks rTable aTable 652 652 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 652 652 2 32 37 (-156) (235) (79)
    (by decide) (by decide) (by decide) (ARow652part1) (by decide)
theorem ARow652 : checkA 652 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (652 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow652part0]
  decide
theorem RRow653part1 : blocks chiPrefix (fun q => (q : Int)) 653 621 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 653 621 35 18 654 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 653 603 654 (by decide)) (by decide)
theorem RRow653part0 : blocks chiPrefix (fun q => (q : Int)) 653 653 1 = (727 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 653 653 1 32 35 (724) (3) (727)
    (by decide) (by decide) (by decide) (RRow653part1) (by decide)
theorem RRow653 : checkR 653 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow653part0]
  decide
theorem ARow653part1 : blocks rTable aTable 653 621 37 = (235 : Int) := by
  exact blocks_piece rTable aTable 653 621 37 17 654 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 653 604 654 (by decide)) (by decide)
theorem ARow653part0 : blocks rTable aTable 653 653 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 653 653 2 32 37 (-156) (235) (79)
    (by decide) (by decide) (by decide) (ARow653part1) (by decide)
theorem ARow653 : checkA 653 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (653 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow653part0]
  decide
theorem RRow654part1 : blocks chiPrefix (fun q => (q : Int)) 654 622 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 654 622 35 18 655 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 654 604 655 (by decide)) (by decide)
theorem RRow654part0 : blocks chiPrefix (fun q => (q : Int)) 654 654 1 = (727 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 654 654 1 32 35 (726) (1) (727)
    (by decide) (by decide) (by decide) (RRow654part1) (by decide)
theorem RRow654 : checkR 654 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow654part0]
  decide
theorem ARow654part1 : blocks rTable aTable 654 622 37 = (235 : Int) := by
  exact blocks_piece rTable aTable 654 622 37 17 655 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 654 605 655 (by decide)) (by decide)
theorem ARow654part0 : blocks rTable aTable 654 654 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 654 654 2 32 37 (-156) (235) (79)
    (by decide) (by decide) (by decide) (ARow654part1) (by decide)
theorem ARow654 : checkA 654 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (654 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow654part0]
  decide
theorem RRow655part1 : blocks chiPrefix (fun q => (q : Int)) 655 623 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 655 623 35 18 656 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 655 605 656 (by decide)) (by decide)
theorem RRow655part0 : blocks chiPrefix (fun q => (q : Int)) 655 655 1 = (727 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 655 655 1 32 35 (726) (1) (727)
    (by decide) (by decide) (by decide) (RRow655part1) (by decide)
theorem RRow655 : checkR 655 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow655part0]
  decide
theorem ARow655part1 : blocks rTable aTable 655 623 37 = (235 : Int) := by
  exact blocks_piece rTable aTable 655 623 37 17 656 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 655 606 656 (by decide)) (by decide)
theorem ARow655part0 : blocks rTable aTable 655 655 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 655 655 2 32 37 (-156) (235) (79)
    (by decide) (by decide) (by decide) (ARow655part1) (by decide)
theorem ARow655 : checkA 655 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (655 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow655part0]
  decide
theorem RRow656part1 : blocks chiPrefix (fun q => (q : Int)) 656 624 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 656 624 35 18 657 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 656 606 657 (by decide)) (by decide)
theorem RRow656part0 : blocks chiPrefix (fun q => (q : Int)) 656 656 1 = (729 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 656 656 1 32 35 (727) (2) (729)
    (by decide) (by decide) (by decide) (RRow656part1) (by decide)
theorem RRow656 : checkR 656 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow656part0]
  decide
theorem ARow656part1 : blocks rTable aTable 656 624 37 = (237 : Int) := by
  exact blocks_piece rTable aTable 656 624 37 17 657 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 656 607 657 (by decide)) (by decide)
theorem ARow656part0 : blocks rTable aTable 656 656 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 656 656 2 32 37 (-156) (237) (81)
    (by decide) (by decide) (by decide) (ARow656part1) (by decide)
theorem ARow656 : checkA 656 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (656 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow656part0]
  decide
theorem RRow657part1 : blocks chiPrefix (fun q => (q : Int)) 657 625 35 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 657 625 35 18 658 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 657 607 658 (by decide)) (by decide)
theorem RRow657part0 : blocks chiPrefix (fun q => (q : Int)) 657 657 1 = (735 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 657 657 1 32 35 (730) (5) (735)
    (by decide) (by decide) (by decide) (RRow657part1) (by decide)
theorem RRow657 : checkR 657 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow657part0]
  decide
theorem ARow657part1 : blocks rTable aTable 657 625 37 = (241 : Int) := by
  exact blocks_piece rTable aTable 657 625 37 17 658 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 657 608 658 (by decide)) (by decide)
theorem ARow657part0 : blocks rTable aTable 657 657 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 657 657 2 32 37 (-154) (241) (87)
    (by decide) (by decide) (by decide) (ARow657part1) (by decide)
theorem ARow657 : checkA 657 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (657 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow657part0]
  decide
theorem RRow658part1 : blocks chiPrefix (fun q => (q : Int)) 658 626 35 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 658 626 35 18 659 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 658 608 659 (by decide)) (by decide)
theorem RRow658part0 : blocks chiPrefix (fun q => (q : Int)) 658 658 1 = (735 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 658 658 1 32 35 (730) (5) (735)
    (by decide) (by decide) (by decide) (RRow658part1) (by decide)
theorem RRow658 : checkR 658 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow658part0]
  decide
theorem ARow658part1 : blocks rTable aTable 658 626 37 = (241 : Int) := by
  exact blocks_piece rTable aTable 658 626 37 17 659 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 658 609 659 (by decide)) (by decide)
theorem ARow658part0 : blocks rTable aTable 658 658 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 658 658 2 32 37 (-154) (241) (87)
    (by decide) (by decide) (by decide) (ARow658part1) (by decide)
theorem ARow658 : checkA 658 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (658 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow658part0]
  decide
theorem RRow659part1 : blocks chiPrefix (fun q => (q : Int)) 659 627 35 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 659 627 35 18 660 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 659 609 660 (by decide)) (by decide)
theorem RRow659part0 : blocks chiPrefix (fun q => (q : Int)) 659 659 1 = (737 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 659 659 1 32 35 (731) (6) (737)
    (by decide) (by decide) (by decide) (RRow659part1) (by decide)
theorem RRow659 : checkR 659 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow659part0]
  decide
theorem ARow659part1 : blocks rTable aTable 659 627 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 659 627 37 17 660 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 659 610 660 (by decide)) (by decide)
theorem ARow659part0 : blocks rTable aTable 659 659 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 659 659 2 32 37 (-154) (243) (89)
    (by decide) (by decide) (by decide) (ARow659part1) (by decide)
theorem ARow659 : checkA 659 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (659 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow659part0]
  decide
theorem RRow660part1 : blocks chiPrefix (fun q => (q : Int)) 660 628 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 660 628 35 18 661 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 660 610 661 (by decide)) (by decide)
theorem RRow660part0 : blocks chiPrefix (fun q => (q : Int)) 660 660 1 = (737 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 660 660 1 32 35 (733) (4) (737)
    (by decide) (by decide) (by decide) (RRow660part1) (by decide)
theorem RRow660 : checkR 660 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow660part0]
  decide
theorem ARow660part1 : blocks rTable aTable 660 628 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 660 628 37 17 661 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 660 611 661 (by decide)) (by decide)
theorem ARow660part0 : blocks rTable aTable 660 660 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 660 660 2 32 37 (-154) (243) (89)
    (by decide) (by decide) (by decide) (ARow660part1) (by decide)
theorem ARow660 : checkA 660 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (660 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow660part0]
  decide
theorem RRow661part1 : blocks chiPrefix (fun q => (q : Int)) 661 629 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 661 629 35 18 662 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 661 611 662 (by decide)) (by decide)
theorem RRow661part0 : blocks chiPrefix (fun q => (q : Int)) 661 661 1 = (737 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 661 661 1 32 35 (734) (3) (737)
    (by decide) (by decide) (by decide) (RRow661part1) (by decide)
theorem RRow661 : checkR 661 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow661part0]
  decide
theorem ARow661part1 : blocks rTable aTable 661 629 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 661 629 37 17 662 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 661 612 662 (by decide)) (by decide)
theorem ARow661part0 : blocks rTable aTable 661 661 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 661 661 2 32 37 (-154) (243) (89)
    (by decide) (by decide) (by decide) (ARow661part1) (by decide)
theorem ARow661 : checkA 661 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (661 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow661part0]
  decide
theorem RRow662part1 : blocks chiPrefix (fun q => (q : Int)) 662 630 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 662 630 35 18 663 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 662 612 663 (by decide)) (by decide)
theorem RRow662part0 : blocks chiPrefix (fun q => (q : Int)) 662 662 1 = (739 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 662 662 1 32 35 (735) (4) (739)
    (by decide) (by decide) (by decide) (RRow662part1) (by decide)
theorem RRow662 : checkR 662 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow662part0]
  decide
theorem ARow662part1 : blocks rTable aTable 662 630 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 662 630 37 17 663 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 662 613 663 (by decide)) (by decide)
theorem ARow662part0 : blocks rTable aTable 662 662 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 662 662 2 32 37 (-156) (243) (87)
    (by decide) (by decide) (by decide) (ARow662part1) (by decide)
theorem ARow662 : checkA 662 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (662 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow662part0]
  decide
theorem RRow663part1 : blocks chiPrefix (fun q => (q : Int)) 663 631 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 663 631 35 18 664 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 663 613 664 (by decide)) (by decide)
theorem RRow663part0 : blocks chiPrefix (fun q => (q : Int)) 663 663 1 = (739 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 663 663 1 32 35 (737) (2) (739)
    (by decide) (by decide) (by decide) (RRow663part1) (by decide)
theorem RRow663 : checkR 663 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow663part0]
  decide
theorem ARow663part1 : blocks rTable aTable 663 631 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 663 631 37 17 664 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 663 614 664 (by decide)) (by decide)
theorem ARow663part0 : blocks rTable aTable 663 663 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 663 663 2 32 37 (-156) (243) (87)
    (by decide) (by decide) (by decide) (ARow663part1) (by decide)
theorem ARow663 : checkA 663 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (663 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow663part0]
  decide
theorem RRow664part1 : blocks chiPrefix (fun q => (q : Int)) 664 632 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 664 632 35 18 665 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 664 614 665 (by decide)) (by decide)
theorem RRow664part0 : blocks chiPrefix (fun q => (q : Int)) 664 664 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 664 664 1 32 35 (738) (3) (741)
    (by decide) (by decide) (by decide) (RRow664part1) (by decide)
theorem RRow664 : checkR 664 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow664part0]
  decide
theorem ARow664part1 : blocks rTable aTable 664 632 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 664 632 37 17 665 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 664 615 665 (by decide)) (by decide)
theorem ARow664part0 : blocks rTable aTable 664 664 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 664 664 2 32 37 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow664part1) (by decide)
theorem ARow664 : checkA 664 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (664 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow664part0]
  decide
theorem RRow665part1 : blocks chiPrefix (fun q => (q : Int)) 665 633 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 665 633 36 18 666 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 665 615 666 (by decide)) (by decide)
theorem RRow665part0 : blocks chiPrefix (fun q => (q : Int)) 665 665 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 665 665 1 32 36 (757) (-16) (741)
    (by decide) (by decide) (by decide) (RRow665part1) (by decide)
theorem RRow665 : checkR 665 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow665part0]
  decide
theorem ARow665part1 : blocks rTable aTable 665 633 37 = (243 : Int) := by
  exact blocks_piece rTable aTable 665 633 37 17 666 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 665 616 666 (by decide)) (by decide)
theorem ARow665part0 : blocks rTable aTable 665 665 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 665 665 2 32 37 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow665part1) (by decide)
theorem ARow665 : checkA 665 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (665 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow665part0]
  decide
theorem RRow666part1 : blocks chiPrefix (fun q => (q : Int)) 666 634 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 666 634 36 18 667 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 666 616 667 (by decide)) (by decide)
theorem RRow666part0 : blocks chiPrefix (fun q => (q : Int)) 666 666 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 666 666 1 32 36 (760) (-19) (741)
    (by decide) (by decide) (by decide) (RRow666part1) (by decide)
theorem RRow666 : checkR 666 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow666part0]
  decide
theorem ARow666part1 : blocks rTable aTable 666 634 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 666 634 38 17 667 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 666 617 667 (by decide)) (by decide)
theorem ARow666part0 : blocks rTable aTable 666 666 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 666 666 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow666part1) (by decide)
theorem ARow666 : checkA 666 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (666 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow666part0]
  decide
theorem RRow667part1 : blocks chiPrefix (fun q => (q : Int)) 667 635 36 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 667 635 36 18 668 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 667 617 668 (by decide)) (by decide)
theorem RRow667part0 : blocks chiPrefix (fun q => (q : Int)) 667 667 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 667 667 1 32 36 (759) (-18) (741)
    (by decide) (by decide) (by decide) (RRow667part1) (by decide)
theorem RRow667 : checkR 667 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow667part0]
  decide
theorem ARow667part1 : blocks rTable aTable 667 635 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 667 635 38 17 668 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 667 618 668 (by decide)) (by decide)
theorem ARow667part0 : blocks rTable aTable 667 667 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 667 667 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow667part1) (by decide)
theorem ARow667 : checkA 667 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (667 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow667part0]
  decide
theorem RRow668part1 : blocks chiPrefix (fun q => (q : Int)) 668 636 36 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 668 636 36 18 669 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 668 618 669 (by decide)) (by decide)
theorem RRow668part0 : blocks chiPrefix (fun q => (q : Int)) 668 668 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 668 668 1 32 36 (760) (-19) (741)
    (by decide) (by decide) (by decide) (RRow668part1) (by decide)
theorem RRow668 : checkR 668 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow668part0]
  decide
theorem ARow668part1 : blocks rTable aTable 668 636 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 668 636 38 17 669 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 668 619 669 (by decide)) (by decide)
theorem ARow668part0 : blocks rTable aTable 668 668 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 668 668 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow668part1) (by decide)
theorem ARow668 : checkA 668 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (668 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow668part0]
  decide
theorem RRow669part1 : blocks chiPrefix (fun q => (q : Int)) 669 637 36 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 669 637 36 18 670 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 669 619 670 (by decide)) (by decide)
theorem RRow669part0 : blocks chiPrefix (fun q => (q : Int)) 669 669 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 669 669 1 32 36 (762) (-21) (741)
    (by decide) (by decide) (by decide) (RRow669part1) (by decide)
theorem RRow669 : checkR 669 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow669part0]
  decide
theorem ARow669part1 : blocks rTable aTable 669 637 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 669 637 38 17 670 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 669 620 670 (by decide)) (by decide)
theorem ARow669part0 : blocks rTable aTable 669 669 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 669 669 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow669part1) (by decide)
theorem ARow669 : checkA 669 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (669 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow669part0]
  decide
theorem RRow670part1 : blocks chiPrefix (fun q => (q : Int)) 670 638 36 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 670 638 36 18 671 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 670 620 671 (by decide)) (by decide)
theorem RRow670part0 : blocks chiPrefix (fun q => (q : Int)) 670 670 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 670 670 1 32 36 (762) (-21) (741)
    (by decide) (by decide) (by decide) (RRow670part1) (by decide)
theorem RRow670 : checkR 670 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow670part0]
  decide
theorem ARow670part1 : blocks rTable aTable 670 638 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 670 638 38 17 671 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 670 621 671 (by decide)) (by decide)
theorem ARow670part0 : blocks rTable aTable 670 670 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 670 670 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow670part1) (by decide)
theorem ARow670 : checkA 670 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (670 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow670part0]
  decide
theorem RRow671part1 : blocks chiPrefix (fun q => (q : Int)) 671 639 36 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 671 639 36 18 672 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 671 621 672 (by decide)) (by decide)
theorem RRow671part0 : blocks chiPrefix (fun q => (q : Int)) 671 671 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 671 671 1 32 36 (764) (-23) (741)
    (by decide) (by decide) (by decide) (RRow671part1) (by decide)
theorem RRow671 : checkR 671 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow671part0]
  decide
theorem ARow671part1 : blocks rTable aTable 671 639 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 671 639 38 17 672 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 671 622 672 (by decide)) (by decide)
theorem ARow671part0 : blocks rTable aTable 671 671 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 671 671 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow671part1) (by decide)
theorem ARow671 : checkA 671 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (671 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow671part0]
  decide
theorem RLow20single0 : (List.range' 640 1).all checkR = true := by
  change (checkR 640 && true) = true
  simp only [RRow640, Bool.true_and]
theorem RLow20prefix0 : (List.range' 640 1).all checkR = true := by
  exact RLow20single0
theorem RLow20single1 : (List.range' 641 1).all checkR = true := by
  change (checkR 641 && true) = true
  simp only [RRow641, Bool.true_and]
theorem RLow20prefix1 : (List.range' 640 2).all checkR = true := by
  exact range_all_combine checkR 640 1 1 RLow20prefix0 RLow20single1
theorem RLow20single2 : (List.range' 642 1).all checkR = true := by
  change (checkR 642 && true) = true
  simp only [RRow642, Bool.true_and]
theorem RLow20prefix2 : (List.range' 640 3).all checkR = true := by
  exact range_all_combine checkR 640 2 1 RLow20prefix1 RLow20single2
theorem RLow20single3 : (List.range' 643 1).all checkR = true := by
  change (checkR 643 && true) = true
  simp only [RRow643, Bool.true_and]
theorem RLow20prefix3 : (List.range' 640 4).all checkR = true := by
  exact range_all_combine checkR 640 3 1 RLow20prefix2 RLow20single3
theorem RLow20single4 : (List.range' 644 1).all checkR = true := by
  change (checkR 644 && true) = true
  simp only [RRow644, Bool.true_and]
theorem RLow20prefix4 : (List.range' 640 5).all checkR = true := by
  exact range_all_combine checkR 640 4 1 RLow20prefix3 RLow20single4
theorem RLow20single5 : (List.range' 645 1).all checkR = true := by
  change (checkR 645 && true) = true
  simp only [RRow645, Bool.true_and]
theorem RLow20prefix5 : (List.range' 640 6).all checkR = true := by
  exact range_all_combine checkR 640 5 1 RLow20prefix4 RLow20single5
theorem RLow20single6 : (List.range' 646 1).all checkR = true := by
  change (checkR 646 && true) = true
  simp only [RRow646, Bool.true_and]
theorem RLow20prefix6 : (List.range' 640 7).all checkR = true := by
  exact range_all_combine checkR 640 6 1 RLow20prefix5 RLow20single6
theorem RLow20single7 : (List.range' 647 1).all checkR = true := by
  change (checkR 647 && true) = true
  simp only [RRow647, Bool.true_and]
theorem RLow20prefix7 : (List.range' 640 8).all checkR = true := by
  exact range_all_combine checkR 640 7 1 RLow20prefix6 RLow20single7
theorem RLow20single8 : (List.range' 648 1).all checkR = true := by
  change (checkR 648 && true) = true
  simp only [RRow648, Bool.true_and]
theorem RLow20prefix8 : (List.range' 640 9).all checkR = true := by
  exact range_all_combine checkR 640 8 1 RLow20prefix7 RLow20single8
theorem RLow20single9 : (List.range' 649 1).all checkR = true := by
  change (checkR 649 && true) = true
  simp only [RRow649, Bool.true_and]
theorem RLow20prefix9 : (List.range' 640 10).all checkR = true := by
  exact range_all_combine checkR 640 9 1 RLow20prefix8 RLow20single9
theorem RLow20single10 : (List.range' 650 1).all checkR = true := by
  change (checkR 650 && true) = true
  simp only [RRow650, Bool.true_and]
theorem RLow20prefix10 : (List.range' 640 11).all checkR = true := by
  exact range_all_combine checkR 640 10 1 RLow20prefix9 RLow20single10
theorem RLow20single11 : (List.range' 651 1).all checkR = true := by
  change (checkR 651 && true) = true
  simp only [RRow651, Bool.true_and]
theorem RLow20prefix11 : (List.range' 640 12).all checkR = true := by
  exact range_all_combine checkR 640 11 1 RLow20prefix10 RLow20single11
theorem RLow20single12 : (List.range' 652 1).all checkR = true := by
  change (checkR 652 && true) = true
  simp only [RRow652, Bool.true_and]
theorem RLow20prefix12 : (List.range' 640 13).all checkR = true := by
  exact range_all_combine checkR 640 12 1 RLow20prefix11 RLow20single12
theorem RLow20single13 : (List.range' 653 1).all checkR = true := by
  change (checkR 653 && true) = true
  simp only [RRow653, Bool.true_and]
theorem RLow20prefix13 : (List.range' 640 14).all checkR = true := by
  exact range_all_combine checkR 640 13 1 RLow20prefix12 RLow20single13
theorem RLow20single14 : (List.range' 654 1).all checkR = true := by
  change (checkR 654 && true) = true
  simp only [RRow654, Bool.true_and]
theorem RLow20prefix14 : (List.range' 640 15).all checkR = true := by
  exact range_all_combine checkR 640 14 1 RLow20prefix13 RLow20single14
theorem RLow20single15 : (List.range' 655 1).all checkR = true := by
  change (checkR 655 && true) = true
  simp only [RRow655, Bool.true_and]
theorem RLow20prefix15 : (List.range' 640 16).all checkR = true := by
  exact range_all_combine checkR 640 15 1 RLow20prefix14 RLow20single15
theorem RLow20single16 : (List.range' 656 1).all checkR = true := by
  change (checkR 656 && true) = true
  simp only [RRow656, Bool.true_and]
theorem RLow20prefix16 : (List.range' 640 17).all checkR = true := by
  exact range_all_combine checkR 640 16 1 RLow20prefix15 RLow20single16
theorem RLow20single17 : (List.range' 657 1).all checkR = true := by
  change (checkR 657 && true) = true
  simp only [RRow657, Bool.true_and]
theorem RLow20prefix17 : (List.range' 640 18).all checkR = true := by
  exact range_all_combine checkR 640 17 1 RLow20prefix16 RLow20single17
theorem RLow20single18 : (List.range' 658 1).all checkR = true := by
  change (checkR 658 && true) = true
  simp only [RRow658, Bool.true_and]
theorem RLow20prefix18 : (List.range' 640 19).all checkR = true := by
  exact range_all_combine checkR 640 18 1 RLow20prefix17 RLow20single18
theorem RLow20single19 : (List.range' 659 1).all checkR = true := by
  change (checkR 659 && true) = true
  simp only [RRow659, Bool.true_and]
theorem RLow20prefix19 : (List.range' 640 20).all checkR = true := by
  exact range_all_combine checkR 640 19 1 RLow20prefix18 RLow20single19
theorem RLow20single20 : (List.range' 660 1).all checkR = true := by
  change (checkR 660 && true) = true
  simp only [RRow660, Bool.true_and]
theorem RLow20prefix20 : (List.range' 640 21).all checkR = true := by
  exact range_all_combine checkR 640 20 1 RLow20prefix19 RLow20single20
theorem RLow20single21 : (List.range' 661 1).all checkR = true := by
  change (checkR 661 && true) = true
  simp only [RRow661, Bool.true_and]
theorem RLow20prefix21 : (List.range' 640 22).all checkR = true := by
  exact range_all_combine checkR 640 21 1 RLow20prefix20 RLow20single21
theorem RLow20single22 : (List.range' 662 1).all checkR = true := by
  change (checkR 662 && true) = true
  simp only [RRow662, Bool.true_and]
theorem RLow20prefix22 : (List.range' 640 23).all checkR = true := by
  exact range_all_combine checkR 640 22 1 RLow20prefix21 RLow20single22
theorem RLow20single23 : (List.range' 663 1).all checkR = true := by
  change (checkR 663 && true) = true
  simp only [RRow663, Bool.true_and]
theorem RLow20prefix23 : (List.range' 640 24).all checkR = true := by
  exact range_all_combine checkR 640 23 1 RLow20prefix22 RLow20single23
theorem RLow20single24 : (List.range' 664 1).all checkR = true := by
  change (checkR 664 && true) = true
  simp only [RRow664, Bool.true_and]
theorem RLow20prefix24 : (List.range' 640 25).all checkR = true := by
  exact range_all_combine checkR 640 24 1 RLow20prefix23 RLow20single24
theorem RLow20single25 : (List.range' 665 1).all checkR = true := by
  change (checkR 665 && true) = true
  simp only [RRow665, Bool.true_and]
theorem RLow20prefix25 : (List.range' 640 26).all checkR = true := by
  exact range_all_combine checkR 640 25 1 RLow20prefix24 RLow20single25
theorem RLow20single26 : (List.range' 666 1).all checkR = true := by
  change (checkR 666 && true) = true
  simp only [RRow666, Bool.true_and]
theorem RLow20prefix26 : (List.range' 640 27).all checkR = true := by
  exact range_all_combine checkR 640 26 1 RLow20prefix25 RLow20single26
theorem RLow20single27 : (List.range' 667 1).all checkR = true := by
  change (checkR 667 && true) = true
  simp only [RRow667, Bool.true_and]
theorem RLow20prefix27 : (List.range' 640 28).all checkR = true := by
  exact range_all_combine checkR 640 27 1 RLow20prefix26 RLow20single27
theorem RLow20single28 : (List.range' 668 1).all checkR = true := by
  change (checkR 668 && true) = true
  simp only [RRow668, Bool.true_and]
theorem RLow20prefix28 : (List.range' 640 29).all checkR = true := by
  exact range_all_combine checkR 640 28 1 RLow20prefix27 RLow20single28
theorem RLow20single29 : (List.range' 669 1).all checkR = true := by
  change (checkR 669 && true) = true
  simp only [RRow669, Bool.true_and]
theorem RLow20prefix29 : (List.range' 640 30).all checkR = true := by
  exact range_all_combine checkR 640 29 1 RLow20prefix28 RLow20single29
theorem RLow20single30 : (List.range' 670 1).all checkR = true := by
  change (checkR 670 && true) = true
  simp only [RRow670, Bool.true_and]
theorem RLow20prefix30 : (List.range' 640 31).all checkR = true := by
  exact range_all_combine checkR 640 30 1 RLow20prefix29 RLow20single30
theorem RLow20single31 : (List.range' 671 1).all checkR = true := by
  change (checkR 671 && true) = true
  simp only [RRow671, Bool.true_and]
theorem RLow20prefix31 : (List.range' 640 32).all checkR = true := by
  exact range_all_combine checkR 640 31 1 RLow20prefix30 RLow20single31
theorem RLow20 : (List.range' 640 32).all checkR = true := RLow20prefix31
theorem ALow20single0 : (List.range' 640 1).all checkA = true := by
  change (checkA 640 && true) = true
  simp only [ARow640, Bool.true_and]
theorem ALow20prefix0 : (List.range' 640 1).all checkA = true := by
  exact ALow20single0
theorem ALow20single1 : (List.range' 641 1).all checkA = true := by
  change (checkA 641 && true) = true
  simp only [ARow641, Bool.true_and]
theorem ALow20prefix1 : (List.range' 640 2).all checkA = true := by
  exact range_all_combine checkA 640 1 1 ALow20prefix0 ALow20single1
theorem ALow20single2 : (List.range' 642 1).all checkA = true := by
  change (checkA 642 && true) = true
  simp only [ARow642, Bool.true_and]
theorem ALow20prefix2 : (List.range' 640 3).all checkA = true := by
  exact range_all_combine checkA 640 2 1 ALow20prefix1 ALow20single2
theorem ALow20single3 : (List.range' 643 1).all checkA = true := by
  change (checkA 643 && true) = true
  simp only [ARow643, Bool.true_and]
theorem ALow20prefix3 : (List.range' 640 4).all checkA = true := by
  exact range_all_combine checkA 640 3 1 ALow20prefix2 ALow20single3
theorem ALow20single4 : (List.range' 644 1).all checkA = true := by
  change (checkA 644 && true) = true
  simp only [ARow644, Bool.true_and]
theorem ALow20prefix4 : (List.range' 640 5).all checkA = true := by
  exact range_all_combine checkA 640 4 1 ALow20prefix3 ALow20single4
theorem ALow20single5 : (List.range' 645 1).all checkA = true := by
  change (checkA 645 && true) = true
  simp only [ARow645, Bool.true_and]
theorem ALow20prefix5 : (List.range' 640 6).all checkA = true := by
  exact range_all_combine checkA 640 5 1 ALow20prefix4 ALow20single5
theorem ALow20single6 : (List.range' 646 1).all checkA = true := by
  change (checkA 646 && true) = true
  simp only [ARow646, Bool.true_and]
theorem ALow20prefix6 : (List.range' 640 7).all checkA = true := by
  exact range_all_combine checkA 640 6 1 ALow20prefix5 ALow20single6
theorem ALow20single7 : (List.range' 647 1).all checkA = true := by
  change (checkA 647 && true) = true
  simp only [ARow647, Bool.true_and]
theorem ALow20prefix7 : (List.range' 640 8).all checkA = true := by
  exact range_all_combine checkA 640 7 1 ALow20prefix6 ALow20single7
theorem ALow20single8 : (List.range' 648 1).all checkA = true := by
  change (checkA 648 && true) = true
  simp only [ARow648, Bool.true_and]
theorem ALow20prefix8 : (List.range' 640 9).all checkA = true := by
  exact range_all_combine checkA 640 8 1 ALow20prefix7 ALow20single8
theorem ALow20single9 : (List.range' 649 1).all checkA = true := by
  change (checkA 649 && true) = true
  simp only [ARow649, Bool.true_and]
theorem ALow20prefix9 : (List.range' 640 10).all checkA = true := by
  exact range_all_combine checkA 640 9 1 ALow20prefix8 ALow20single9
theorem ALow20single10 : (List.range' 650 1).all checkA = true := by
  change (checkA 650 && true) = true
  simp only [ARow650, Bool.true_and]
theorem ALow20prefix10 : (List.range' 640 11).all checkA = true := by
  exact range_all_combine checkA 640 10 1 ALow20prefix9 ALow20single10
theorem ALow20single11 : (List.range' 651 1).all checkA = true := by
  change (checkA 651 && true) = true
  simp only [ARow651, Bool.true_and]
theorem ALow20prefix11 : (List.range' 640 12).all checkA = true := by
  exact range_all_combine checkA 640 11 1 ALow20prefix10 ALow20single11
theorem ALow20single12 : (List.range' 652 1).all checkA = true := by
  change (checkA 652 && true) = true
  simp only [ARow652, Bool.true_and]
theorem ALow20prefix12 : (List.range' 640 13).all checkA = true := by
  exact range_all_combine checkA 640 12 1 ALow20prefix11 ALow20single12
theorem ALow20single13 : (List.range' 653 1).all checkA = true := by
  change (checkA 653 && true) = true
  simp only [ARow653, Bool.true_and]
theorem ALow20prefix13 : (List.range' 640 14).all checkA = true := by
  exact range_all_combine checkA 640 13 1 ALow20prefix12 ALow20single13
theorem ALow20single14 : (List.range' 654 1).all checkA = true := by
  change (checkA 654 && true) = true
  simp only [ARow654, Bool.true_and]
theorem ALow20prefix14 : (List.range' 640 15).all checkA = true := by
  exact range_all_combine checkA 640 14 1 ALow20prefix13 ALow20single14
theorem ALow20single15 : (List.range' 655 1).all checkA = true := by
  change (checkA 655 && true) = true
  simp only [ARow655, Bool.true_and]
theorem ALow20prefix15 : (List.range' 640 16).all checkA = true := by
  exact range_all_combine checkA 640 15 1 ALow20prefix14 ALow20single15
theorem ALow20single16 : (List.range' 656 1).all checkA = true := by
  change (checkA 656 && true) = true
  simp only [ARow656, Bool.true_and]
theorem ALow20prefix16 : (List.range' 640 17).all checkA = true := by
  exact range_all_combine checkA 640 16 1 ALow20prefix15 ALow20single16
theorem ALow20single17 : (List.range' 657 1).all checkA = true := by
  change (checkA 657 && true) = true
  simp only [ARow657, Bool.true_and]
theorem ALow20prefix17 : (List.range' 640 18).all checkA = true := by
  exact range_all_combine checkA 640 17 1 ALow20prefix16 ALow20single17
theorem ALow20single18 : (List.range' 658 1).all checkA = true := by
  change (checkA 658 && true) = true
  simp only [ARow658, Bool.true_and]
theorem ALow20prefix18 : (List.range' 640 19).all checkA = true := by
  exact range_all_combine checkA 640 18 1 ALow20prefix17 ALow20single18
theorem ALow20single19 : (List.range' 659 1).all checkA = true := by
  change (checkA 659 && true) = true
  simp only [ARow659, Bool.true_and]
theorem ALow20prefix19 : (List.range' 640 20).all checkA = true := by
  exact range_all_combine checkA 640 19 1 ALow20prefix18 ALow20single19
theorem ALow20single20 : (List.range' 660 1).all checkA = true := by
  change (checkA 660 && true) = true
  simp only [ARow660, Bool.true_and]
theorem ALow20prefix20 : (List.range' 640 21).all checkA = true := by
  exact range_all_combine checkA 640 20 1 ALow20prefix19 ALow20single20
theorem ALow20single21 : (List.range' 661 1).all checkA = true := by
  change (checkA 661 && true) = true
  simp only [ARow661, Bool.true_and]
theorem ALow20prefix21 : (List.range' 640 22).all checkA = true := by
  exact range_all_combine checkA 640 21 1 ALow20prefix20 ALow20single21
theorem ALow20single22 : (List.range' 662 1).all checkA = true := by
  change (checkA 662 && true) = true
  simp only [ARow662, Bool.true_and]
theorem ALow20prefix22 : (List.range' 640 23).all checkA = true := by
  exact range_all_combine checkA 640 22 1 ALow20prefix21 ALow20single22
theorem ALow20single23 : (List.range' 663 1).all checkA = true := by
  change (checkA 663 && true) = true
  simp only [ARow663, Bool.true_and]
theorem ALow20prefix23 : (List.range' 640 24).all checkA = true := by
  exact range_all_combine checkA 640 23 1 ALow20prefix22 ALow20single23
theorem ALow20single24 : (List.range' 664 1).all checkA = true := by
  change (checkA 664 && true) = true
  simp only [ARow664, Bool.true_and]
theorem ALow20prefix24 : (List.range' 640 25).all checkA = true := by
  exact range_all_combine checkA 640 24 1 ALow20prefix23 ALow20single24
theorem ALow20single25 : (List.range' 665 1).all checkA = true := by
  change (checkA 665 && true) = true
  simp only [ARow665, Bool.true_and]
theorem ALow20prefix25 : (List.range' 640 26).all checkA = true := by
  exact range_all_combine checkA 640 25 1 ALow20prefix24 ALow20single25
theorem ALow20single26 : (List.range' 666 1).all checkA = true := by
  change (checkA 666 && true) = true
  simp only [ARow666, Bool.true_and]
theorem ALow20prefix26 : (List.range' 640 27).all checkA = true := by
  exact range_all_combine checkA 640 26 1 ALow20prefix25 ALow20single26
theorem ALow20single27 : (List.range' 667 1).all checkA = true := by
  change (checkA 667 && true) = true
  simp only [ARow667, Bool.true_and]
theorem ALow20prefix27 : (List.range' 640 28).all checkA = true := by
  exact range_all_combine checkA 640 27 1 ALow20prefix26 ALow20single27
theorem ALow20single28 : (List.range' 668 1).all checkA = true := by
  change (checkA 668 && true) = true
  simp only [ARow668, Bool.true_and]
theorem ALow20prefix28 : (List.range' 640 29).all checkA = true := by
  exact range_all_combine checkA 640 28 1 ALow20prefix27 ALow20single28
theorem ALow20single29 : (List.range' 669 1).all checkA = true := by
  change (checkA 669 && true) = true
  simp only [ARow669, Bool.true_and]
theorem ALow20prefix29 : (List.range' 640 30).all checkA = true := by
  exact range_all_combine checkA 640 29 1 ALow20prefix28 ALow20single29
theorem ALow20single30 : (List.range' 670 1).all checkA = true := by
  change (checkA 670 && true) = true
  simp only [ARow670, Bool.true_and]
theorem ALow20prefix30 : (List.range' 640 31).all checkA = true := by
  exact range_all_combine checkA 640 30 1 ALow20prefix29 ALow20single30
theorem ALow20single31 : (List.range' 671 1).all checkA = true := by
  change (checkA 671 && true) = true
  simp only [ARow671, Bool.true_and]
theorem ALow20prefix31 : (List.range' 640 32).all checkA = true := by
  exact range_all_combine checkA 640 31 1 ALow20prefix30 ALow20single31
theorem ALow20 : (List.range' 640 32).all checkA = true := ALow20prefix31
end SunIdealNumeric

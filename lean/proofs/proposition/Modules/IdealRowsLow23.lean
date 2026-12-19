import IdealNumericParts
namespace SunIdealNumeric
theorem RRow736part1 : blocks chiPrefix (fun q => (q : Int)) 736 704 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 736 704 34 21 737 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 736 683 737 (by decide)) (by decide)
theorem RRow736part0 : blocks chiPrefix (fun q => (q : Int)) 736 736 1 = (816 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 736 736 1 32 34 (815) (1) (816)
    (by decide) (by decide) (by decide) (RRow736part1) (by decide)
theorem RRow736 : checkR 736 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow736part0]
  decide
theorem ARow736part1 : blocks rTable aTable 736 704 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 736 704 36 20 737 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 736 684 737 (by decide)) (by decide)
theorem ARow736part0 : blocks rTable aTable 736 736 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 736 736 2 32 36 (-167) (233) (66)
    (by decide) (by decide) (by decide) (ARow736part1) (by decide)
theorem ARow736 : checkA 736 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (736 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow736part0]
  decide
theorem RRow737part1 : blocks chiPrefix (fun q => (q : Int)) 737 705 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 737 705 34 21 738 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 737 684 738 (by decide)) (by decide)
theorem RRow737part0 : blocks chiPrefix (fun q => (q : Int)) 737 737 1 = (820 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 737 737 1 32 34 (817) (3) (820)
    (by decide) (by decide) (by decide) (RRow737part1) (by decide)
theorem RRow737 : checkR 737 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow737part0]
  decide
theorem ARow737part1 : blocks rTable aTable 737 705 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 737 705 36 20 738 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 737 685 738 (by decide)) (by decide)
theorem ARow737part0 : blocks rTable aTable 737 737 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 737 737 2 32 36 (-171) (233) (62)
    (by decide) (by decide) (by decide) (ARow737part1) (by decide)
theorem ARow737 : checkA 737 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (737 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow737part0]
  decide
theorem RRow738part1 : blocks chiPrefix (fun q => (q : Int)) 738 706 34 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 738 706 34 21 739 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 738 685 739 (by decide)) (by decide)
theorem RRow738part0 : blocks chiPrefix (fun q => (q : Int)) 738 738 1 = (826 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 738 738 1 32 34 (820) (6) (826)
    (by decide) (by decide) (by decide) (RRow738part1) (by decide)
theorem RRow738 : checkR 738 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow738part0]
  decide
theorem ARow738part1 : blocks rTable aTable 738 706 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 738 706 36 20 739 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 738 686 739 (by decide)) (by decide)
theorem ARow738part0 : blocks rTable aTable 738 738 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 738 738 2 32 36 (-177) (233) (56)
    (by decide) (by decide) (by decide) (ARow738part1) (by decide)
theorem ARow738 : checkA 738 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (738 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow738part0]
  decide
theorem RRow739part1 : blocks chiPrefix (fun q => (q : Int)) 739 707 34 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 739 707 34 21 740 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 739 686 740 (by decide)) (by decide)
theorem RRow739part0 : blocks chiPrefix (fun q => (q : Int)) 739 739 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 739 739 1 32 34 (821) (7) (828)
    (by decide) (by decide) (by decide) (RRow739part1) (by decide)
theorem RRow739 : checkR 739 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow739part0]
  decide
theorem ARow739part1 : blocks rTable aTable 739 707 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 739 707 36 20 740 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 739 687 740 (by decide)) (by decide)
theorem ARow739part0 : blocks rTable aTable 739 739 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 739 739 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow739part1) (by decide)
theorem ARow739 : checkA 739 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (739 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow739part0]
  decide
theorem RRow740part1 : blocks chiPrefix (fun q => (q : Int)) 740 708 34 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 740 708 34 21 741 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 740 687 741 (by decide)) (by decide)
theorem RRow740part0 : blocks chiPrefix (fun q => (q : Int)) 740 740 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 740 740 1 32 34 (821) (7) (828)
    (by decide) (by decide) (by decide) (RRow740part1) (by decide)
theorem RRow740 : checkR 740 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow740part0]
  decide
theorem ARow740part1 : blocks rTable aTable 740 708 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 740 708 36 20 741 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 740 688 741 (by decide)) (by decide)
theorem ARow740part0 : blocks rTable aTable 740 740 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 740 740 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow740part1) (by decide)
theorem ARow740 : checkA 740 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (740 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow740part0]
  decide
theorem RRow741part1 : blocks chiPrefix (fun q => (q : Int)) 741 709 34 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 741 709 34 21 742 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 741 688 742 (by decide)) (by decide)
theorem RRow741part0 : blocks chiPrefix (fun q => (q : Int)) 741 741 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 741 741 1 32 34 (823) (5) (828)
    (by decide) (by decide) (by decide) (RRow741part1) (by decide)
theorem RRow741 : checkR 741 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow741part0]
  decide
theorem ARow741part1 : blocks rTable aTable 741 709 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 741 709 36 20 742 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 741 689 742 (by decide)) (by decide)
theorem ARow741part0 : blocks rTable aTable 741 741 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 741 741 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow741part1) (by decide)
theorem ARow741 : checkA 741 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (741 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow741part0]
  decide
theorem RRow742part1 : blocks chiPrefix (fun q => (q : Int)) 742 710 34 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 742 710 34 21 743 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 742 689 743 (by decide)) (by decide)
theorem RRow742part0 : blocks chiPrefix (fun q => (q : Int)) 742 742 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 742 742 1 32 34 (823) (5) (828)
    (by decide) (by decide) (by decide) (RRow742part1) (by decide)
theorem RRow742 : checkR 742 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow742part0]
  decide
theorem ARow742part1 : blocks rTable aTable 742 710 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 742 710 36 20 743 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 742 690 743 (by decide)) (by decide)
theorem ARow742part0 : blocks rTable aTable 742 742 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 742 742 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow742part1) (by decide)
theorem ARow742 : checkA 742 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (742 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow742part0]
  decide
theorem RRow743part1 : blocks chiPrefix (fun q => (q : Int)) 743 711 34 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 743 711 34 21 744 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 743 690 744 (by decide)) (by decide)
theorem RRow743part0 : blocks chiPrefix (fun q => (q : Int)) 743 743 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 743 743 1 32 34 (824) (4) (828)
    (by decide) (by decide) (by decide) (RRow743part1) (by decide)
theorem RRow743 : checkR 743 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow743part0]
  decide
theorem ARow743part1 : blocks rTable aTable 743 711 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 743 711 36 20 744 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 743 691 744 (by decide)) (by decide)
theorem ARow743part0 : blocks rTable aTable 743 743 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 743 743 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow743part1) (by decide)
theorem ARow743 : checkA 743 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (743 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow743part0]
  decide
theorem RRow744part1 : blocks chiPrefix (fun q => (q : Int)) 744 712 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 744 712 34 21 745 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 744 691 745 (by decide)) (by decide)
theorem RRow744part0 : blocks chiPrefix (fun q => (q : Int)) 744 744 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 744 744 1 32 34 (825) (3) (828)
    (by decide) (by decide) (by decide) (RRow744part1) (by decide)
theorem RRow744 : checkR 744 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow744part0]
  decide
theorem ARow744part1 : blocks rTable aTable 744 712 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 744 712 36 20 745 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 744 692 745 (by decide)) (by decide)
theorem ARow744part0 : blocks rTable aTable 744 744 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 744 744 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow744part1) (by decide)
theorem ARow744 : checkA 744 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (744 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow744part0]
  decide
theorem RRow745part1 : blocks chiPrefix (fun q => (q : Int)) 745 713 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 745 713 34 21 746 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 745 692 746 (by decide)) (by decide)
theorem RRow745part0 : blocks chiPrefix (fun q => (q : Int)) 745 745 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 745 745 1 32 34 (825) (3) (828)
    (by decide) (by decide) (by decide) (RRow745part1) (by decide)
theorem RRow745 : checkR 745 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow745part0]
  decide
theorem ARow745part1 : blocks rTable aTable 745 713 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 745 713 36 20 746 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 745 693 746 (by decide)) (by decide)
theorem ARow745part0 : blocks rTable aTable 745 745 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 745 745 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow745part1) (by decide)
theorem ARow745 : checkA 745 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (745 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow745part0]
  decide
theorem RRow746part1 : blocks chiPrefix (fun q => (q : Int)) 746 714 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 746 714 34 21 747 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 746 693 747 (by decide)) (by decide)
theorem RRow746part0 : blocks chiPrefix (fun q => (q : Int)) 746 746 1 = (828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 746 746 1 32 34 (826) (2) (828)
    (by decide) (by decide) (by decide) (RRow746part1) (by decide)
theorem RRow746 : checkR 746 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow746part0]
  decide
theorem ARow746part1 : blocks rTable aTable 746 714 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 746 714 36 20 747 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 746 694 747 (by decide)) (by decide)
theorem ARow746part0 : blocks rTable aTable 746 746 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 746 746 2 32 36 (-177) (235) (58)
    (by decide) (by decide) (by decide) (ARow746part1) (by decide)
theorem ARow746 : checkA 746 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (746 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow746part0]
  decide
theorem RRow747part1 : blocks chiPrefix (fun q => (q : Int)) 747 715 34 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 747 715 34 21 748 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 747 694 748 (by decide)) (by decide)
theorem RRow747part0 : blocks chiPrefix (fun q => (q : Int)) 747 747 1 = (834 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 747 747 1 32 34 (829) (5) (834)
    (by decide) (by decide) (by decide) (RRow747part1) (by decide)
theorem RRow747 : checkR 747 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow747part0]
  decide
theorem ARow747part1 : blocks rTable aTable 747 715 36 = (239 : Int) := by
  exact blocks_piece rTable aTable 747 715 36 20 748 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 747 695 748 (by decide)) (by decide)
theorem ARow747part0 : blocks rTable aTable 747 747 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 747 747 2 32 36 (-175) (239) (64)
    (by decide) (by decide) (by decide) (ARow747part1) (by decide)
theorem ARow747 : checkA 747 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (747 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow747part0]
  decide
theorem RRow748part1 : blocks chiPrefix (fun q => (q : Int)) 748 716 35 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 748 716 35 21 749 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 748 695 749 (by decide)) (by decide)
theorem RRow748part0 : blocks chiPrefix (fun q => (q : Int)) 748 748 1 = (838 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 748 748 1 32 35 (832) (6) (838)
    (by decide) (by decide) (by decide) (RRow748part1) (by decide)
theorem RRow748 : checkR 748 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow748part0]
  decide
theorem ARow748part1 : blocks rTable aTable 748 716 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 748 716 36 20 749 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 748 696 749 (by decide)) (by decide)
theorem ARow748part0 : blocks rTable aTable 748 748 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 748 748 2 32 36 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow748part1) (by decide)
theorem ARow748 : checkA 748 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (748 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow748part0]
  decide
theorem RRow749part1 : blocks chiPrefix (fun q => (q : Int)) 749 717 35 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 749 717 35 21 750 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 749 696 750 (by decide)) (by decide)
theorem RRow749part0 : blocks chiPrefix (fun q => (q : Int)) 749 749 1 = (838 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 749 749 1 32 35 (832) (6) (838)
    (by decide) (by decide) (by decide) (RRow749part1) (by decide)
theorem RRow749 : checkR 749 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow749part0]
  decide
theorem ARow749part1 : blocks rTable aTable 749 717 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 749 717 36 20 750 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 749 697 750 (by decide)) (by decide)
theorem ARow749part0 : blocks rTable aTable 749 749 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 749 749 2 32 36 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow749part1) (by decide)
theorem ARow749 : checkA 749 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (749 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow749part0]
  decide
theorem RRow750part1 : blocks chiPrefix (fun q => (q : Int)) 750 718 35 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 750 718 35 21 751 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 750 697 751 (by decide)) (by decide)
theorem RRow750part0 : blocks chiPrefix (fun q => (q : Int)) 750 750 1 = (838 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 750 750 1 32 35 (833) (5) (838)
    (by decide) (by decide) (by decide) (RRow750part1) (by decide)
theorem RRow750 : checkR 750 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow750part0]
  decide
theorem ARow750part1 : blocks rTable aTable 750 718 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 750 718 36 20 751 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 750 698 751 (by decide)) (by decide)
theorem ARow750part0 : blocks rTable aTable 750 750 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 750 750 2 32 36 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow750part1) (by decide)
theorem ARow750 : checkA 750 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (750 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow750part0]
  decide
theorem RRow751part1 : blocks chiPrefix (fun q => (q : Int)) 751 719 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 751 719 35 21 752 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 751 698 752 (by decide)) (by decide)
theorem RRow751part0 : blocks chiPrefix (fun q => (q : Int)) 751 751 1 = (838 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 751 751 1 32 35 (834) (4) (838)
    (by decide) (by decide) (by decide) (RRow751part1) (by decide)
theorem RRow751 : checkR 751 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow751part0]
  decide
theorem ARow751part1 : blocks rTable aTable 751 719 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 751 719 36 20 752 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 751 699 752 (by decide)) (by decide)
theorem ARow751part0 : blocks rTable aTable 751 751 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 751 751 2 32 36 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow751part1) (by decide)
theorem ARow751 : checkA 751 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (751 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow751part0]
  decide
theorem RRow752part1 : blocks chiPrefix (fun q => (q : Int)) 752 720 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 752 720 35 21 753 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 752 699 753 (by decide)) (by decide)
theorem RRow752part0 : blocks chiPrefix (fun q => (q : Int)) 752 752 1 = (838 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 752 752 1 32 35 (835) (3) (838)
    (by decide) (by decide) (by decide) (RRow752part1) (by decide)
theorem RRow752 : checkR 752 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow752part0]
  decide
theorem ARow752part1 : blocks rTable aTable 752 720 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 752 720 36 20 753 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 752 700 753 (by decide)) (by decide)
theorem ARow752part0 : blocks rTable aTable 752 752 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 752 752 2 32 36 (-175) (235) (60)
    (by decide) (by decide) (by decide) (ARow752part1) (by decide)
theorem ARow752 : checkA 752 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (752 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow752part0]
  decide
theorem RRow753part1 : blocks chiPrefix (fun q => (q : Int)) 753 721 35 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 753 721 35 21 754 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 753 700 754 (by decide)) (by decide)
theorem RRow753part0 : blocks chiPrefix (fun q => (q : Int)) 753 753 1 = (842 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 753 753 1 32 35 (837) (5) (842)
    (by decide) (by decide) (by decide) (RRow753part1) (by decide)
theorem RRow753 : checkR 753 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow753part0]
  decide
theorem ARow753part1 : blocks rTable aTable 753 721 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 753 721 36 20 754 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 753 701 754 (by decide)) (by decide)
theorem ARow753part0 : blocks rTable aTable 753 753 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 753 753 2 32 36 (-179) (235) (56)
    (by decide) (by decide) (by decide) (ARow753part1) (by decide)
theorem ARow753 : checkA 753 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (753 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow753part0]
  decide
theorem RRow754part1 : blocks chiPrefix (fun q => (q : Int)) 754 722 35 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 754 722 35 21 755 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 754 701 755 (by decide)) (by decide)
theorem RRow754part0 : blocks chiPrefix (fun q => (q : Int)) 754 754 1 = (842 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 754 754 1 32 35 (836) (6) (842)
    (by decide) (by decide) (by decide) (RRow754part1) (by decide)
theorem RRow754 : checkR 754 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow754part0]
  decide
theorem ARow754part1 : blocks rTable aTable 754 722 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 754 722 36 20 755 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 754 702 755 (by decide)) (by decide)
theorem ARow754part0 : blocks rTable aTable 754 754 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 754 754 2 32 36 (-179) (235) (56)
    (by decide) (by decide) (by decide) (ARow754part1) (by decide)
theorem ARow754 : checkA 754 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (754 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow754part0]
  decide
theorem RRow755part1 : blocks chiPrefix (fun q => (q : Int)) 755 723 35 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 755 723 35 21 756 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 755 702 756 (by decide)) (by decide)
theorem RRow755part0 : blocks chiPrefix (fun q => (q : Int)) 755 755 1 = (842 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 755 755 1 32 35 (836) (6) (842)
    (by decide) (by decide) (by decide) (RRow755part1) (by decide)
theorem RRow755 : checkR 755 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow755part0]
  decide
theorem ARow755part1 : blocks rTable aTable 755 723 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 755 723 36 20 756 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 755 703 756 (by decide)) (by decide)
theorem ARow755part0 : blocks rTable aTable 755 755 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 755 755 2 32 36 (-179) (235) (56)
    (by decide) (by decide) (by decide) (ARow755part1) (by decide)
theorem ARow755 : checkA 755 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (755 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow755part0]
  decide
theorem RRow756part1 : blocks chiPrefix (fun q => (q : Int)) 756 724 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 756 724 33 22 757 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 756 702 757 (by decide)) (by decide)
theorem RRow756part0 : blocks chiPrefix (fun q => (q : Int)) 756 756 1 = (842 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 756 756 1 32 33 (816) (26) (842)
    (by decide) (by decide) (by decide) (RRow756part1) (by decide)
theorem RRow756 : checkR 756 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow756part0]
  decide
theorem ARow756part1 : blocks rTable aTable 756 724 35 = (235 : Int) := by
  exact blocks_piece rTable aTable 756 724 35 21 757 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 756 703 757 (by decide)) (by decide)
theorem ARow756part0 : blocks rTable aTable 756 756 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 756 756 2 32 35 (-179) (235) (56)
    (by decide) (by decide) (by decide) (ARow756part1) (by decide)
theorem ARow756 : checkA 756 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (756 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow756part0]
  decide
theorem RRow757part1 : blocks chiPrefix (fun q => (q : Int)) 757 725 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 757 725 33 22 758 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 757 703 758 (by decide)) (by decide)
theorem RRow757part0 : blocks chiPrefix (fun q => (q : Int)) 757 757 1 = (842 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 757 757 1 32 33 (817) (25) (842)
    (by decide) (by decide) (by decide) (RRow757part1) (by decide)
theorem RRow757 : checkR 757 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow757part0]
  decide
theorem ARow757part1 : blocks rTable aTable 757 725 35 = (235 : Int) := by
  exact blocks_piece rTable aTable 757 725 35 21 758 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 757 704 758 (by decide)) (by decide)
theorem ARow757part0 : blocks rTable aTable 757 757 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 757 757 2 32 35 (-179) (235) (56)
    (by decide) (by decide) (by decide) (ARow757part1) (by decide)
theorem ARow757 : checkA 757 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (757 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow757part0]
  decide
theorem RRow758part1 : blocks chiPrefix (fun q => (q : Int)) 758 726 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 758 726 33 22 759 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 758 704 759 (by decide)) (by decide)
theorem RRow758part0 : blocks chiPrefix (fun q => (q : Int)) 758 758 1 = (844 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 758 758 1 32 33 (818) (26) (844)
    (by decide) (by decide) (by decide) (RRow758part1) (by decide)
theorem RRow758 : checkR 758 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow758part0]
  decide
theorem ARow758part1 : blocks rTable aTable 758 726 35 = (235 : Int) := by
  exact blocks_piece rTable aTable 758 726 35 21 759 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 758 705 759 (by decide)) (by decide)
theorem ARow758part0 : blocks rTable aTable 758 758 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 758 758 2 32 35 (-181) (235) (54)
    (by decide) (by decide) (by decide) (ARow758part1) (by decide)
theorem ARow758 : checkA 758 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (758 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow758part0]
  decide
theorem RRow759part1 : blocks chiPrefix (fun q => (q : Int)) 759 727 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 759 727 34 22 760 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 759 705 760 (by decide)) (by decide)
theorem RRow759part0 : blocks chiPrefix (fun q => (q : Int)) 759 759 1 = (844 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 759 759 1 32 34 (843) (1) (844)
    (by decide) (by decide) (by decide) (RRow759part1) (by decide)
theorem RRow759 : checkR 759 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow759part0]
  decide
theorem ARow759part1 : blocks rTable aTable 759 727 35 = (235 : Int) := by
  exact blocks_piece rTable aTable 759 727 35 21 760 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 759 706 760 (by decide)) (by decide)
theorem ARow759part0 : blocks rTable aTable 759 759 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 759 759 2 32 35 (-181) (235) (54)
    (by decide) (by decide) (by decide) (ARow759part1) (by decide)
theorem ARow759 : checkA 759 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (759 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow759part0]
  decide
theorem RRow760part1 : blocks chiPrefix (fun q => (q : Int)) 760 728 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 760 728 34 22 761 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 760 706 761 (by decide)) (by decide)
theorem RRow760part0 : blocks chiPrefix (fun q => (q : Int)) 760 760 1 = (844 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 760 760 1 32 34 (844) (0) (844)
    (by decide) (by decide) (by decide) (RRow760part1) (by decide)
theorem RRow760 : checkR 760 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow760part0]
  decide
theorem ARow760part1 : blocks rTable aTable 760 728 35 = (235 : Int) := by
  exact blocks_piece rTable aTable 760 728 35 21 761 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 760 707 761 (by decide)) (by decide)
theorem ARow760part0 : blocks rTable aTable 760 760 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 760 760 2 32 35 (-181) (235) (54)
    (by decide) (by decide) (by decide) (ARow760part1) (by decide)
theorem ARow760 : checkA 760 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (760 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow760part0]
  decide
theorem RRow761part1 : blocks chiPrefix (fun q => (q : Int)) 761 729 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 761 729 34 22 762 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 761 707 762 (by decide)) (by decide)
theorem RRow761part0 : blocks chiPrefix (fun q => (q : Int)) 761 761 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 761 761 1 32 34 (845) (1) (846)
    (by decide) (by decide) (by decide) (RRow761part1) (by decide)
theorem RRow761 : checkR 761 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow761part0]
  decide
theorem ARow761part1 : blocks rTable aTable 761 729 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 761 729 35 21 762 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 761 708 762 (by decide)) (by decide)
theorem ARow761part0 : blocks rTable aTable 761 761 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 761 761 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow761part1) (by decide)
theorem ARow761 : checkA 761 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (761 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow761part0]
  decide
theorem RRow762part1 : blocks chiPrefix (fun q => (q : Int)) 762 730 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 762 730 34 22 763 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 762 708 763 (by decide)) (by decide)
theorem RRow762part0 : blocks chiPrefix (fun q => (q : Int)) 762 762 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 762 762 1 32 34 (847) (-1) (846)
    (by decide) (by decide) (by decide) (RRow762part1) (by decide)
theorem RRow762 : checkR 762 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow762part0]
  decide
theorem ARow762part1 : blocks rTable aTable 762 730 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 762 730 35 21 763 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 762 709 763 (by decide)) (by decide)
theorem ARow762part0 : blocks rTable aTable 762 762 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 762 762 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow762part1) (by decide)
theorem ARow762 : checkA 762 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (762 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow762part0]
  decide
theorem RRow763part1 : blocks chiPrefix (fun q => (q : Int)) 763 731 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 763 731 34 22 764 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 763 709 764 (by decide)) (by decide)
theorem RRow763part0 : blocks chiPrefix (fun q => (q : Int)) 763 763 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 763 763 1 32 34 (847) (-1) (846)
    (by decide) (by decide) (by decide) (RRow763part1) (by decide)
theorem RRow763 : checkR 763 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow763part0]
  decide
theorem ARow763part1 : blocks rTable aTable 763 731 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 763 731 35 21 764 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 763 710 764 (by decide)) (by decide)
theorem ARow763part0 : blocks rTable aTable 763 763 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 763 763 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow763part1) (by decide)
theorem ARow763 : checkA 763 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (763 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow763part0]
  decide
theorem RRow764part1 : blocks chiPrefix (fun q => (q : Int)) 764 732 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 764 732 34 22 765 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 764 710 765 (by decide)) (by decide)
theorem RRow764part0 : blocks chiPrefix (fun q => (q : Int)) 764 764 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 764 764 1 32 34 (848) (-2) (846)
    (by decide) (by decide) (by decide) (RRow764part1) (by decide)
theorem RRow764 : checkR 764 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow764part0]
  decide
theorem ARow764part1 : blocks rTable aTable 764 732 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 764 732 35 21 765 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 764 711 765 (by decide)) (by decide)
theorem ARow764part0 : blocks rTable aTable 764 764 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 764 764 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow764part1) (by decide)
theorem ARow764 : checkA 764 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (764 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow764part0]
  decide
theorem RRow765part1 : blocks chiPrefix (fun q => (q : Int)) 765 733 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 765 733 34 22 766 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 765 711 766 (by decide)) (by decide)
theorem RRow765part0 : blocks chiPrefix (fun q => (q : Int)) 765 765 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 765 765 1 32 34 (850) (-4) (846)
    (by decide) (by decide) (by decide) (RRow765part1) (by decide)
theorem RRow765 : checkR 765 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow765part0]
  decide
theorem ARow765part1 : blocks rTable aTable 765 733 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 765 733 35 21 766 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 765 712 766 (by decide)) (by decide)
theorem ARow765part0 : blocks rTable aTable 765 765 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 765 765 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow765part1) (by decide)
theorem ARow765 : checkA 765 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (765 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow765part0]
  decide
theorem RRow766part1 : blocks chiPrefix (fun q => (q : Int)) 766 734 34 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 766 734 34 22 767 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 766 712 767 (by decide)) (by decide)
theorem RRow766part0 : blocks chiPrefix (fun q => (q : Int)) 766 766 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 766 766 1 32 34 (851) (-5) (846)
    (by decide) (by decide) (by decide) (RRow766part1) (by decide)
theorem RRow766 : checkR 766 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow766part0]
  decide
theorem ARow766part1 : blocks rTable aTable 766 734 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 766 734 35 21 767 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 766 713 767 (by decide)) (by decide)
theorem ARow766part0 : blocks rTable aTable 766 766 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 766 766 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow766part1) (by decide)
theorem ARow766 : checkA 766 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (766 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow766part0]
  decide
theorem RRow767part1 : blocks chiPrefix (fun q => (q : Int)) 767 735 34 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 767 735 34 22 768 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 767 713 768 (by decide)) (by decide)
theorem RRow767part0 : blocks chiPrefix (fun q => (q : Int)) 767 767 1 = (846 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 767 767 1 32 34 (851) (-5) (846)
    (by decide) (by decide) (by decide) (RRow767part1) (by decide)
theorem RRow767 : checkR 767 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow767part0]
  decide
theorem ARow767part1 : blocks rTable aTable 767 735 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 767 735 35 21 768 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 767 714 768 (by decide)) (by decide)
theorem ARow767part0 : blocks rTable aTable 767 767 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 767 767 2 32 35 (-181) (237) (56)
    (by decide) (by decide) (by decide) (ARow767part1) (by decide)
theorem ARow767 : checkA 767 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (767 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow767part0]
  decide
theorem RLow23single0 : (List.range' 736 1).all checkR = true := by
  change (checkR 736 && true) = true
  simp only [RRow736, Bool.true_and]
theorem RLow23prefix0 : (List.range' 736 1).all checkR = true := by
  exact RLow23single0
theorem RLow23single1 : (List.range' 737 1).all checkR = true := by
  change (checkR 737 && true) = true
  simp only [RRow737, Bool.true_and]
theorem RLow23prefix1 : (List.range' 736 2).all checkR = true := by
  exact range_all_combine checkR 736 1 1 RLow23prefix0 RLow23single1
theorem RLow23single2 : (List.range' 738 1).all checkR = true := by
  change (checkR 738 && true) = true
  simp only [RRow738, Bool.true_and]
theorem RLow23prefix2 : (List.range' 736 3).all checkR = true := by
  exact range_all_combine checkR 736 2 1 RLow23prefix1 RLow23single2
theorem RLow23single3 : (List.range' 739 1).all checkR = true := by
  change (checkR 739 && true) = true
  simp only [RRow739, Bool.true_and]
theorem RLow23prefix3 : (List.range' 736 4).all checkR = true := by
  exact range_all_combine checkR 736 3 1 RLow23prefix2 RLow23single3
theorem RLow23single4 : (List.range' 740 1).all checkR = true := by
  change (checkR 740 && true) = true
  simp only [RRow740, Bool.true_and]
theorem RLow23prefix4 : (List.range' 736 5).all checkR = true := by
  exact range_all_combine checkR 736 4 1 RLow23prefix3 RLow23single4
theorem RLow23single5 : (List.range' 741 1).all checkR = true := by
  change (checkR 741 && true) = true
  simp only [RRow741, Bool.true_and]
theorem RLow23prefix5 : (List.range' 736 6).all checkR = true := by
  exact range_all_combine checkR 736 5 1 RLow23prefix4 RLow23single5
theorem RLow23single6 : (List.range' 742 1).all checkR = true := by
  change (checkR 742 && true) = true
  simp only [RRow742, Bool.true_and]
theorem RLow23prefix6 : (List.range' 736 7).all checkR = true := by
  exact range_all_combine checkR 736 6 1 RLow23prefix5 RLow23single6
theorem RLow23single7 : (List.range' 743 1).all checkR = true := by
  change (checkR 743 && true) = true
  simp only [RRow743, Bool.true_and]
theorem RLow23prefix7 : (List.range' 736 8).all checkR = true := by
  exact range_all_combine checkR 736 7 1 RLow23prefix6 RLow23single7
theorem RLow23single8 : (List.range' 744 1).all checkR = true := by
  change (checkR 744 && true) = true
  simp only [RRow744, Bool.true_and]
theorem RLow23prefix8 : (List.range' 736 9).all checkR = true := by
  exact range_all_combine checkR 736 8 1 RLow23prefix7 RLow23single8
theorem RLow23single9 : (List.range' 745 1).all checkR = true := by
  change (checkR 745 && true) = true
  simp only [RRow745, Bool.true_and]
theorem RLow23prefix9 : (List.range' 736 10).all checkR = true := by
  exact range_all_combine checkR 736 9 1 RLow23prefix8 RLow23single9
theorem RLow23single10 : (List.range' 746 1).all checkR = true := by
  change (checkR 746 && true) = true
  simp only [RRow746, Bool.true_and]
theorem RLow23prefix10 : (List.range' 736 11).all checkR = true := by
  exact range_all_combine checkR 736 10 1 RLow23prefix9 RLow23single10
theorem RLow23single11 : (List.range' 747 1).all checkR = true := by
  change (checkR 747 && true) = true
  simp only [RRow747, Bool.true_and]
theorem RLow23prefix11 : (List.range' 736 12).all checkR = true := by
  exact range_all_combine checkR 736 11 1 RLow23prefix10 RLow23single11
theorem RLow23single12 : (List.range' 748 1).all checkR = true := by
  change (checkR 748 && true) = true
  simp only [RRow748, Bool.true_and]
theorem RLow23prefix12 : (List.range' 736 13).all checkR = true := by
  exact range_all_combine checkR 736 12 1 RLow23prefix11 RLow23single12
theorem RLow23single13 : (List.range' 749 1).all checkR = true := by
  change (checkR 749 && true) = true
  simp only [RRow749, Bool.true_and]
theorem RLow23prefix13 : (List.range' 736 14).all checkR = true := by
  exact range_all_combine checkR 736 13 1 RLow23prefix12 RLow23single13
theorem RLow23single14 : (List.range' 750 1).all checkR = true := by
  change (checkR 750 && true) = true
  simp only [RRow750, Bool.true_and]
theorem RLow23prefix14 : (List.range' 736 15).all checkR = true := by
  exact range_all_combine checkR 736 14 1 RLow23prefix13 RLow23single14
theorem RLow23single15 : (List.range' 751 1).all checkR = true := by
  change (checkR 751 && true) = true
  simp only [RRow751, Bool.true_and]
theorem RLow23prefix15 : (List.range' 736 16).all checkR = true := by
  exact range_all_combine checkR 736 15 1 RLow23prefix14 RLow23single15
theorem RLow23single16 : (List.range' 752 1).all checkR = true := by
  change (checkR 752 && true) = true
  simp only [RRow752, Bool.true_and]
theorem RLow23prefix16 : (List.range' 736 17).all checkR = true := by
  exact range_all_combine checkR 736 16 1 RLow23prefix15 RLow23single16
theorem RLow23single17 : (List.range' 753 1).all checkR = true := by
  change (checkR 753 && true) = true
  simp only [RRow753, Bool.true_and]
theorem RLow23prefix17 : (List.range' 736 18).all checkR = true := by
  exact range_all_combine checkR 736 17 1 RLow23prefix16 RLow23single17
theorem RLow23single18 : (List.range' 754 1).all checkR = true := by
  change (checkR 754 && true) = true
  simp only [RRow754, Bool.true_and]
theorem RLow23prefix18 : (List.range' 736 19).all checkR = true := by
  exact range_all_combine checkR 736 18 1 RLow23prefix17 RLow23single18
theorem RLow23single19 : (List.range' 755 1).all checkR = true := by
  change (checkR 755 && true) = true
  simp only [RRow755, Bool.true_and]
theorem RLow23prefix19 : (List.range' 736 20).all checkR = true := by
  exact range_all_combine checkR 736 19 1 RLow23prefix18 RLow23single19
theorem RLow23single20 : (List.range' 756 1).all checkR = true := by
  change (checkR 756 && true) = true
  simp only [RRow756, Bool.true_and]
theorem RLow23prefix20 : (List.range' 736 21).all checkR = true := by
  exact range_all_combine checkR 736 20 1 RLow23prefix19 RLow23single20
theorem RLow23single21 : (List.range' 757 1).all checkR = true := by
  change (checkR 757 && true) = true
  simp only [RRow757, Bool.true_and]
theorem RLow23prefix21 : (List.range' 736 22).all checkR = true := by
  exact range_all_combine checkR 736 21 1 RLow23prefix20 RLow23single21
theorem RLow23single22 : (List.range' 758 1).all checkR = true := by
  change (checkR 758 && true) = true
  simp only [RRow758, Bool.true_and]
theorem RLow23prefix22 : (List.range' 736 23).all checkR = true := by
  exact range_all_combine checkR 736 22 1 RLow23prefix21 RLow23single22
theorem RLow23single23 : (List.range' 759 1).all checkR = true := by
  change (checkR 759 && true) = true
  simp only [RRow759, Bool.true_and]
theorem RLow23prefix23 : (List.range' 736 24).all checkR = true := by
  exact range_all_combine checkR 736 23 1 RLow23prefix22 RLow23single23
theorem RLow23single24 : (List.range' 760 1).all checkR = true := by
  change (checkR 760 && true) = true
  simp only [RRow760, Bool.true_and]
theorem RLow23prefix24 : (List.range' 736 25).all checkR = true := by
  exact range_all_combine checkR 736 24 1 RLow23prefix23 RLow23single24
theorem RLow23single25 : (List.range' 761 1).all checkR = true := by
  change (checkR 761 && true) = true
  simp only [RRow761, Bool.true_and]
theorem RLow23prefix25 : (List.range' 736 26).all checkR = true := by
  exact range_all_combine checkR 736 25 1 RLow23prefix24 RLow23single25
theorem RLow23single26 : (List.range' 762 1).all checkR = true := by
  change (checkR 762 && true) = true
  simp only [RRow762, Bool.true_and]
theorem RLow23prefix26 : (List.range' 736 27).all checkR = true := by
  exact range_all_combine checkR 736 26 1 RLow23prefix25 RLow23single26
theorem RLow23single27 : (List.range' 763 1).all checkR = true := by
  change (checkR 763 && true) = true
  simp only [RRow763, Bool.true_and]
theorem RLow23prefix27 : (List.range' 736 28).all checkR = true := by
  exact range_all_combine checkR 736 27 1 RLow23prefix26 RLow23single27
theorem RLow23single28 : (List.range' 764 1).all checkR = true := by
  change (checkR 764 && true) = true
  simp only [RRow764, Bool.true_and]
theorem RLow23prefix28 : (List.range' 736 29).all checkR = true := by
  exact range_all_combine checkR 736 28 1 RLow23prefix27 RLow23single28
theorem RLow23single29 : (List.range' 765 1).all checkR = true := by
  change (checkR 765 && true) = true
  simp only [RRow765, Bool.true_and]
theorem RLow23prefix29 : (List.range' 736 30).all checkR = true := by
  exact range_all_combine checkR 736 29 1 RLow23prefix28 RLow23single29
theorem RLow23single30 : (List.range' 766 1).all checkR = true := by
  change (checkR 766 && true) = true
  simp only [RRow766, Bool.true_and]
theorem RLow23prefix30 : (List.range' 736 31).all checkR = true := by
  exact range_all_combine checkR 736 30 1 RLow23prefix29 RLow23single30
theorem RLow23single31 : (List.range' 767 1).all checkR = true := by
  change (checkR 767 && true) = true
  simp only [RRow767, Bool.true_and]
theorem RLow23prefix31 : (List.range' 736 32).all checkR = true := by
  exact range_all_combine checkR 736 31 1 RLow23prefix30 RLow23single31
theorem RLow23 : (List.range' 736 32).all checkR = true := RLow23prefix31
theorem ALow23single0 : (List.range' 736 1).all checkA = true := by
  change (checkA 736 && true) = true
  simp only [ARow736, Bool.true_and]
theorem ALow23prefix0 : (List.range' 736 1).all checkA = true := by
  exact ALow23single0
theorem ALow23single1 : (List.range' 737 1).all checkA = true := by
  change (checkA 737 && true) = true
  simp only [ARow737, Bool.true_and]
theorem ALow23prefix1 : (List.range' 736 2).all checkA = true := by
  exact range_all_combine checkA 736 1 1 ALow23prefix0 ALow23single1
theorem ALow23single2 : (List.range' 738 1).all checkA = true := by
  change (checkA 738 && true) = true
  simp only [ARow738, Bool.true_and]
theorem ALow23prefix2 : (List.range' 736 3).all checkA = true := by
  exact range_all_combine checkA 736 2 1 ALow23prefix1 ALow23single2
theorem ALow23single3 : (List.range' 739 1).all checkA = true := by
  change (checkA 739 && true) = true
  simp only [ARow739, Bool.true_and]
theorem ALow23prefix3 : (List.range' 736 4).all checkA = true := by
  exact range_all_combine checkA 736 3 1 ALow23prefix2 ALow23single3
theorem ALow23single4 : (List.range' 740 1).all checkA = true := by
  change (checkA 740 && true) = true
  simp only [ARow740, Bool.true_and]
theorem ALow23prefix4 : (List.range' 736 5).all checkA = true := by
  exact range_all_combine checkA 736 4 1 ALow23prefix3 ALow23single4
theorem ALow23single5 : (List.range' 741 1).all checkA = true := by
  change (checkA 741 && true) = true
  simp only [ARow741, Bool.true_and]
theorem ALow23prefix5 : (List.range' 736 6).all checkA = true := by
  exact range_all_combine checkA 736 5 1 ALow23prefix4 ALow23single5
theorem ALow23single6 : (List.range' 742 1).all checkA = true := by
  change (checkA 742 && true) = true
  simp only [ARow742, Bool.true_and]
theorem ALow23prefix6 : (List.range' 736 7).all checkA = true := by
  exact range_all_combine checkA 736 6 1 ALow23prefix5 ALow23single6
theorem ALow23single7 : (List.range' 743 1).all checkA = true := by
  change (checkA 743 && true) = true
  simp only [ARow743, Bool.true_and]
theorem ALow23prefix7 : (List.range' 736 8).all checkA = true := by
  exact range_all_combine checkA 736 7 1 ALow23prefix6 ALow23single7
theorem ALow23single8 : (List.range' 744 1).all checkA = true := by
  change (checkA 744 && true) = true
  simp only [ARow744, Bool.true_and]
theorem ALow23prefix8 : (List.range' 736 9).all checkA = true := by
  exact range_all_combine checkA 736 8 1 ALow23prefix7 ALow23single8
theorem ALow23single9 : (List.range' 745 1).all checkA = true := by
  change (checkA 745 && true) = true
  simp only [ARow745, Bool.true_and]
theorem ALow23prefix9 : (List.range' 736 10).all checkA = true := by
  exact range_all_combine checkA 736 9 1 ALow23prefix8 ALow23single9
theorem ALow23single10 : (List.range' 746 1).all checkA = true := by
  change (checkA 746 && true) = true
  simp only [ARow746, Bool.true_and]
theorem ALow23prefix10 : (List.range' 736 11).all checkA = true := by
  exact range_all_combine checkA 736 10 1 ALow23prefix9 ALow23single10
theorem ALow23single11 : (List.range' 747 1).all checkA = true := by
  change (checkA 747 && true) = true
  simp only [ARow747, Bool.true_and]
theorem ALow23prefix11 : (List.range' 736 12).all checkA = true := by
  exact range_all_combine checkA 736 11 1 ALow23prefix10 ALow23single11
theorem ALow23single12 : (List.range' 748 1).all checkA = true := by
  change (checkA 748 && true) = true
  simp only [ARow748, Bool.true_and]
theorem ALow23prefix12 : (List.range' 736 13).all checkA = true := by
  exact range_all_combine checkA 736 12 1 ALow23prefix11 ALow23single12
theorem ALow23single13 : (List.range' 749 1).all checkA = true := by
  change (checkA 749 && true) = true
  simp only [ARow749, Bool.true_and]
theorem ALow23prefix13 : (List.range' 736 14).all checkA = true := by
  exact range_all_combine checkA 736 13 1 ALow23prefix12 ALow23single13
theorem ALow23single14 : (List.range' 750 1).all checkA = true := by
  change (checkA 750 && true) = true
  simp only [ARow750, Bool.true_and]
theorem ALow23prefix14 : (List.range' 736 15).all checkA = true := by
  exact range_all_combine checkA 736 14 1 ALow23prefix13 ALow23single14
theorem ALow23single15 : (List.range' 751 1).all checkA = true := by
  change (checkA 751 && true) = true
  simp only [ARow751, Bool.true_and]
theorem ALow23prefix15 : (List.range' 736 16).all checkA = true := by
  exact range_all_combine checkA 736 15 1 ALow23prefix14 ALow23single15
theorem ALow23single16 : (List.range' 752 1).all checkA = true := by
  change (checkA 752 && true) = true
  simp only [ARow752, Bool.true_and]
theorem ALow23prefix16 : (List.range' 736 17).all checkA = true := by
  exact range_all_combine checkA 736 16 1 ALow23prefix15 ALow23single16
theorem ALow23single17 : (List.range' 753 1).all checkA = true := by
  change (checkA 753 && true) = true
  simp only [ARow753, Bool.true_and]
theorem ALow23prefix17 : (List.range' 736 18).all checkA = true := by
  exact range_all_combine checkA 736 17 1 ALow23prefix16 ALow23single17
theorem ALow23single18 : (List.range' 754 1).all checkA = true := by
  change (checkA 754 && true) = true
  simp only [ARow754, Bool.true_and]
theorem ALow23prefix18 : (List.range' 736 19).all checkA = true := by
  exact range_all_combine checkA 736 18 1 ALow23prefix17 ALow23single18
theorem ALow23single19 : (List.range' 755 1).all checkA = true := by
  change (checkA 755 && true) = true
  simp only [ARow755, Bool.true_and]
theorem ALow23prefix19 : (List.range' 736 20).all checkA = true := by
  exact range_all_combine checkA 736 19 1 ALow23prefix18 ALow23single19
theorem ALow23single20 : (List.range' 756 1).all checkA = true := by
  change (checkA 756 && true) = true
  simp only [ARow756, Bool.true_and]
theorem ALow23prefix20 : (List.range' 736 21).all checkA = true := by
  exact range_all_combine checkA 736 20 1 ALow23prefix19 ALow23single20
theorem ALow23single21 : (List.range' 757 1).all checkA = true := by
  change (checkA 757 && true) = true
  simp only [ARow757, Bool.true_and]
theorem ALow23prefix21 : (List.range' 736 22).all checkA = true := by
  exact range_all_combine checkA 736 21 1 ALow23prefix20 ALow23single21
theorem ALow23single22 : (List.range' 758 1).all checkA = true := by
  change (checkA 758 && true) = true
  simp only [ARow758, Bool.true_and]
theorem ALow23prefix22 : (List.range' 736 23).all checkA = true := by
  exact range_all_combine checkA 736 22 1 ALow23prefix21 ALow23single22
theorem ALow23single23 : (List.range' 759 1).all checkA = true := by
  change (checkA 759 && true) = true
  simp only [ARow759, Bool.true_and]
theorem ALow23prefix23 : (List.range' 736 24).all checkA = true := by
  exact range_all_combine checkA 736 23 1 ALow23prefix22 ALow23single23
theorem ALow23single24 : (List.range' 760 1).all checkA = true := by
  change (checkA 760 && true) = true
  simp only [ARow760, Bool.true_and]
theorem ALow23prefix24 : (List.range' 736 25).all checkA = true := by
  exact range_all_combine checkA 736 24 1 ALow23prefix23 ALow23single24
theorem ALow23single25 : (List.range' 761 1).all checkA = true := by
  change (checkA 761 && true) = true
  simp only [ARow761, Bool.true_and]
theorem ALow23prefix25 : (List.range' 736 26).all checkA = true := by
  exact range_all_combine checkA 736 25 1 ALow23prefix24 ALow23single25
theorem ALow23single26 : (List.range' 762 1).all checkA = true := by
  change (checkA 762 && true) = true
  simp only [ARow762, Bool.true_and]
theorem ALow23prefix26 : (List.range' 736 27).all checkA = true := by
  exact range_all_combine checkA 736 26 1 ALow23prefix25 ALow23single26
theorem ALow23single27 : (List.range' 763 1).all checkA = true := by
  change (checkA 763 && true) = true
  simp only [ARow763, Bool.true_and]
theorem ALow23prefix27 : (List.range' 736 28).all checkA = true := by
  exact range_all_combine checkA 736 27 1 ALow23prefix26 ALow23single27
theorem ALow23single28 : (List.range' 764 1).all checkA = true := by
  change (checkA 764 && true) = true
  simp only [ARow764, Bool.true_and]
theorem ALow23prefix28 : (List.range' 736 29).all checkA = true := by
  exact range_all_combine checkA 736 28 1 ALow23prefix27 ALow23single28
theorem ALow23single29 : (List.range' 765 1).all checkA = true := by
  change (checkA 765 && true) = true
  simp only [ARow765, Bool.true_and]
theorem ALow23prefix29 : (List.range' 736 30).all checkA = true := by
  exact range_all_combine checkA 736 29 1 ALow23prefix28 ALow23single29
theorem ALow23single30 : (List.range' 766 1).all checkA = true := by
  change (checkA 766 && true) = true
  simp only [ARow766, Bool.true_and]
theorem ALow23prefix30 : (List.range' 736 31).all checkA = true := by
  exact range_all_combine checkA 736 30 1 ALow23prefix29 ALow23single30
theorem ALow23single31 : (List.range' 767 1).all checkA = true := by
  change (checkA 767 && true) = true
  simp only [ARow767, Bool.true_and]
theorem ALow23prefix31 : (List.range' 736 32).all checkA = true := by
  exact range_all_combine checkA 736 31 1 ALow23prefix30 ALow23single31
theorem ALow23 : (List.range' 736 32).all checkA = true := ALow23prefix31
end SunIdealNumeric

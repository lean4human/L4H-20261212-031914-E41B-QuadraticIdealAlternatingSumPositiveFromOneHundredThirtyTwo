import IdealNumericParts
namespace SunIdealNumeric
theorem RRow768part1 : blocks chiPrefix (fun q => (q : Int)) 768 736 34 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 768 736 34 22 769 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 768 714 769 (by decide)) (by decide)
theorem RRow768part0 : blocks chiPrefix (fun q => (q : Int)) 768 768 1 = (848 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 768 768 1 32 34 (853) (-5) (848)
    (by decide) (by decide) (by decide) (RRow768part1) (by decide)
theorem RRow768 : checkR 768 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow768part0]
  decide
theorem ARow768part1 : blocks rTable aTable 768 736 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 768 736 35 21 769 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 768 715 769 (by decide)) (by decide)
theorem ARow768part0 : blocks rTable aTable 768 768 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 768 768 2 32 35 (-179) (237) (58)
    (by decide) (by decide) (by decide) (ARow768part1) (by decide)
theorem ARow768 : checkA 768 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (768 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow768part0]
  decide
theorem RRow769part1 : blocks chiPrefix (fun q => (q : Int)) 769 737 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 769 737 34 22 770 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 769 715 770 (by decide)) (by decide)
theorem RRow769part0 : blocks chiPrefix (fun q => (q : Int)) 769 769 1 = (850 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 769 769 1 32 34 (854) (-4) (850)
    (by decide) (by decide) (by decide) (RRow769part1) (by decide)
theorem RRow769 : checkR 769 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow769part0]
  decide
theorem ARow769part1 : blocks rTable aTable 769 737 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 769 737 35 21 770 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 769 716 770 (by decide)) (by decide)
theorem ARow769part0 : blocks rTable aTable 769 769 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 769 769 2 32 35 (-179) (239) (60)
    (by decide) (by decide) (by decide) (ARow769part1) (by decide)
theorem ARow769 : checkA 769 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (769 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow769part0]
  decide
theorem RRow770part1 : blocks chiPrefix (fun q => (q : Int)) 770 738 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 770 738 34 22 771 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 770 716 771 (by decide)) (by decide)
theorem RRow770part0 : blocks chiPrefix (fun q => (q : Int)) 770 770 1 = (850 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 770 770 1 32 34 (854) (-4) (850)
    (by decide) (by decide) (by decide) (RRow770part1) (by decide)
theorem RRow770 : checkR 770 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow770part0]
  decide
theorem ARow770part1 : blocks rTable aTable 770 738 36 = (239 : Int) := by
  exact blocks_piece rTable aTable 770 738 36 21 771 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 770 717 771 (by decide)) (by decide)
theorem ARow770part0 : blocks rTable aTable 770 770 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 770 770 2 32 36 (-179) (239) (60)
    (by decide) (by decide) (by decide) (ARow770part1) (by decide)
theorem ARow770 : checkA 770 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (770 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow770part0]
  decide
theorem RRow771part1 : blocks chiPrefix (fun q => (q : Int)) 771 739 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 771 739 34 22 772 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 771 717 772 (by decide)) (by decide)
theorem RRow771part0 : blocks chiPrefix (fun q => (q : Int)) 771 771 1 = (854 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 771 771 1 32 34 (856) (-2) (854)
    (by decide) (by decide) (by decide) (RRow771part1) (by decide)
theorem RRow771 : checkR 771 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow771part0]
  decide
theorem ARow771part1 : blocks rTable aTable 771 739 36 = (239 : Int) := by
  exact blocks_piece rTable aTable 771 739 36 21 772 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 771 718 772 (by decide)) (by decide)
theorem ARow771part0 : blocks rTable aTable 771 771 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 771 771 2 32 36 (-183) (239) (56)
    (by decide) (by decide) (by decide) (ARow771part1) (by decide)
theorem ARow771 : checkA 771 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (771 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow771part0]
  decide
theorem RRow772part1 : blocks chiPrefix (fun q => (q : Int)) 772 740 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 772 740 34 22 773 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 772 718 773 (by decide)) (by decide)
theorem RRow772part0 : blocks chiPrefix (fun q => (q : Int)) 772 772 1 = (856 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 772 772 1 32 34 (857) (-1) (856)
    (by decide) (by decide) (by decide) (RRow772part1) (by decide)
theorem RRow772 : checkR 772 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow772part0]
  decide
theorem ARow772part1 : blocks rTable aTable 772 740 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 772 740 36 21 773 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 772 719 773 (by decide)) (by decide)
theorem ARow772part0 : blocks rTable aTable 772 772 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 772 772 2 32 36 (-183) (241) (58)
    (by decide) (by decide) (by decide) (ARow772part1) (by decide)
theorem ARow772 : checkA 772 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (772 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow772part0]
  decide
theorem RRow773part1 : blocks chiPrefix (fun q => (q : Int)) 773 741 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 773 741 34 22 774 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 773 719 774 (by decide)) (by decide)
theorem RRow773part0 : blocks chiPrefix (fun q => (q : Int)) 773 773 1 = (856 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 773 773 1 32 34 (858) (-2) (856)
    (by decide) (by decide) (by decide) (RRow773part1) (by decide)
theorem RRow773 : checkR 773 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow773part0]
  decide
theorem ARow773part1 : blocks rTable aTable 773 741 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 773 741 36 21 774 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 773 720 774 (by decide)) (by decide)
theorem ARow773part0 : blocks rTable aTable 773 773 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 773 773 2 32 36 (-183) (241) (58)
    (by decide) (by decide) (by decide) (ARow773part1) (by decide)
theorem ARow773 : checkA 773 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (773 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow773part0]
  decide
theorem RRow774part1 : blocks chiPrefix (fun q => (q : Int)) 774 742 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 774 742 34 22 775 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 774 720 775 (by decide)) (by decide)
theorem RRow774part0 : blocks chiPrefix (fun q => (q : Int)) 774 774 1 = (862 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 774 774 1 32 34 (861) (1) (862)
    (by decide) (by decide) (by decide) (RRow774part1) (by decide)
theorem RRow774 : checkR 774 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow774part0]
  decide
theorem ARow774part1 : blocks rTable aTable 774 742 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 774 742 36 21 775 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 774 721 775 (by decide)) (by decide)
theorem ARow774part0 : blocks rTable aTable 774 774 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 774 774 2 32 36 (-189) (241) (52)
    (by decide) (by decide) (by decide) (ARow774part1) (by decide)
theorem ARow774 : checkA 774 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (774 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow774part0]
  decide
theorem RRow775part1 : blocks chiPrefix (fun q => (q : Int)) 775 743 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 775 743 34 22 776 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 775 721 776 (by decide)) (by decide)
theorem RRow775part0 : blocks chiPrefix (fun q => (q : Int)) 775 775 1 = (862 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 775 775 1 32 34 (861) (1) (862)
    (by decide) (by decide) (by decide) (RRow775part1) (by decide)
theorem RRow775 : checkR 775 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow775part0]
  decide
theorem ARow775part1 : blocks rTable aTable 775 743 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 775 743 36 21 776 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 775 722 776 (by decide)) (by decide)
theorem ARow775part0 : blocks rTable aTable 775 775 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 775 775 2 32 36 (-189) (241) (52)
    (by decide) (by decide) (by decide) (ARow775part1) (by decide)
theorem ARow775 : checkA 775 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (775 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow775part0]
  decide
theorem RRow776part1 : blocks chiPrefix (fun q => (q : Int)) 776 744 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 776 744 34 22 777 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 776 722 777 (by decide)) (by decide)
theorem RRow776part0 : blocks chiPrefix (fun q => (q : Int)) 776 776 1 = (864 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 776 776 1 32 34 (862) (2) (864)
    (by decide) (by decide) (by decide) (RRow776part1) (by decide)
theorem RRow776 : checkR 776 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow776part0]
  decide
theorem ARow776part1 : blocks rTable aTable 776 744 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 776 744 36 21 777 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 776 723 777 (by decide)) (by decide)
theorem ARow776part0 : blocks rTable aTable 776 776 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 776 776 2 32 36 (-191) (241) (50)
    (by decide) (by decide) (by decide) (ARow776part1) (by decide)
theorem ARow776 : checkA 776 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (776 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow776part0]
  decide
theorem RRow777part1 : blocks chiPrefix (fun q => (q : Int)) 777 745 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 777 745 34 22 778 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 777 723 778 (by decide)) (by decide)
theorem RRow777part0 : blocks chiPrefix (fun q => (q : Int)) 777 777 1 = (864 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 777 777 1 32 34 (862) (2) (864)
    (by decide) (by decide) (by decide) (RRow777part1) (by decide)
theorem RRow777 : checkR 777 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow777part0]
  decide
theorem ARow777part1 : blocks rTable aTable 777 745 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 777 745 36 21 778 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 777 724 778 (by decide)) (by decide)
theorem ARow777part0 : blocks rTable aTable 777 777 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 777 777 2 32 36 (-191) (241) (50)
    (by decide) (by decide) (by decide) (ARow777part1) (by decide)
theorem ARow777 : checkA 777 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (777 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow777part0]
  decide
theorem RRow778part1 : blocks chiPrefix (fun q => (q : Int)) 778 746 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 778 746 34 22 779 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 778 724 779 (by decide)) (by decide)
theorem RRow778part0 : blocks chiPrefix (fun q => (q : Int)) 778 778 1 = (864 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 778 778 1 32 34 (863) (1) (864)
    (by decide) (by decide) (by decide) (RRow778part1) (by decide)
theorem RRow778 : checkR 778 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow778part0]
  decide
theorem ARow778part1 : blocks rTable aTable 778 746 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 778 746 36 21 779 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 778 725 779 (by decide)) (by decide)
theorem ARow778part0 : blocks rTable aTable 778 778 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 778 778 2 32 36 (-191) (241) (50)
    (by decide) (by decide) (by decide) (ARow778part1) (by decide)
theorem ARow778 : checkA 778 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (778 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow778part0]
  decide
theorem RRow779part1 : blocks chiPrefix (fun q => (q : Int)) 779 747 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 779 747 34 22 780 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 779 725 780 (by decide)) (by decide)
theorem RRow779part0 : blocks chiPrefix (fun q => (q : Int)) 779 779 1 = (868 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 779 779 1 32 34 (865) (3) (868)
    (by decide) (by decide) (by decide) (RRow779part1) (by decide)
theorem RRow779 : checkR 779 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow779part0]
  decide
theorem ARow779part1 : blocks rTable aTable 779 747 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 779 747 36 21 780 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 779 726 780 (by decide)) (by decide)
theorem ARow779part0 : blocks rTable aTable 779 779 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 779 779 2 32 36 (-195) (241) (46)
    (by decide) (by decide) (by decide) (ARow779part1) (by decide)
theorem ARow779 : checkA 779 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (779 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow779part0]
  decide
theorem RRow780part1 : blocks chiPrefix (fun q => (q : Int)) 780 748 34 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 780 748 34 22 781 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 780 726 781 (by decide)) (by decide)
theorem RRow780part0 : blocks chiPrefix (fun q => (q : Int)) 780 780 1 = (868 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 780 780 1 32 34 (864) (4) (868)
    (by decide) (by decide) (by decide) (RRow780part1) (by decide)
theorem RRow780 : checkR 780 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow780part0]
  decide
theorem ARow780part1 : blocks rTable aTable 780 748 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 780 748 36 21 781 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 780 727 781 (by decide)) (by decide)
theorem ARow780part0 : blocks rTable aTable 780 780 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 780 780 2 32 36 (-195) (241) (46)
    (by decide) (by decide) (by decide) (ARow780part1) (by decide)
theorem ARow780 : checkA 780 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (780 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow780part0]
  decide
theorem RRow781part1 : blocks chiPrefix (fun q => (q : Int)) 781 749 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 781 749 34 22 782 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 781 727 782 (by decide)) (by decide)
theorem RRow781part0 : blocks chiPrefix (fun q => (q : Int)) 781 781 1 = (868 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 781 781 1 32 34 (866) (2) (868)
    (by decide) (by decide) (by decide) (RRow781part1) (by decide)
theorem RRow781 : checkR 781 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow781part0]
  decide
theorem ARow781part1 : blocks rTable aTable 781 749 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 781 749 36 21 782 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 781 728 782 (by decide)) (by decide)
theorem ARow781part0 : blocks rTable aTable 781 781 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 781 781 2 32 36 (-195) (241) (46)
    (by decide) (by decide) (by decide) (ARow781part1) (by decide)
theorem ARow781 : checkA 781 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (781 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow781part0]
  decide
theorem RRow782part1 : blocks chiPrefix (fun q => (q : Int)) 782 750 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 782 750 35 22 783 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 782 728 783 (by decide)) (by decide)
theorem RRow782part0 : blocks chiPrefix (fun q => (q : Int)) 782 782 1 = (868 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 782 782 1 32 35 (867) (1) (868)
    (by decide) (by decide) (by decide) (RRow782part1) (by decide)
theorem RRow782 : checkR 782 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow782part0]
  decide
theorem ARow782part1 : blocks rTable aTable 782 750 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 782 750 36 21 783 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 782 729 783 (by decide)) (by decide)
theorem ARow782part0 : blocks rTable aTable 782 782 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 782 782 2 32 36 (-195) (241) (46)
    (by decide) (by decide) (by decide) (ARow782part1) (by decide)
theorem ARow782 : checkA 782 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (782 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow782part0]
  decide
theorem RRow783part1 : blocks chiPrefix (fun q => (q : Int)) 783 751 35 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 783 751 35 22 784 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 783 729 784 (by decide)) (by decide)
theorem RRow783part0 : blocks chiPrefix (fun q => (q : Int)) 783 783 1 = (868 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 783 783 1 32 35 (870) (-2) (868)
    (by decide) (by decide) (by decide) (RRow783part1) (by decide)
theorem RRow783 : checkR 783 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow783part0]
  decide
theorem ARow783part1 : blocks rTable aTable 783 751 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 783 751 36 21 784 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 783 730 784 (by decide)) (by decide)
theorem ARow783part0 : blocks rTable aTable 783 783 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 783 783 2 32 36 (-195) (241) (46)
    (by decide) (by decide) (by decide) (ARow783part1) (by decide)
theorem ARow783 : checkA 783 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (783 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow783part0]
  decide
theorem RRow784part1 : blocks chiPrefix (fun q => (q : Int)) 784 752 33 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 784 752 33 23 785 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 784 729 785 (by decide)) (by decide)
theorem RRow784part0 : blocks chiPrefix (fun q => (q : Int)) 784 784 1 = (869 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 784 784 1 32 33 (847) (22) (869)
    (by decide) (by decide) (by decide) (RRow784part1) (by decide)
theorem RRow784 : checkR 784 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow784part0]
  decide
theorem ARow784part1 : blocks rTable aTable 784 752 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 784 752 35 22 785 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 784 730 785 (by decide)) (by decide)
theorem ARow784part0 : blocks rTable aTable 784 784 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 784 784 2 32 35 (-195) (242) (47)
    (by decide) (by decide) (by decide) (ARow784part1) (by decide)
theorem ARow784 : checkA 784 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (784 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow784part0]
  decide
theorem RRow785part1 : blocks chiPrefix (fun q => (q : Int)) 785 753 33 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 785 753 33 23 786 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 785 730 786 (by decide)) (by decide)
theorem RRow785part0 : blocks chiPrefix (fun q => (q : Int)) 785 785 1 = (869 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 785 785 1 32 33 (847) (22) (869)
    (by decide) (by decide) (by decide) (RRow785part1) (by decide)
theorem RRow785 : checkR 785 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow785part0]
  decide
theorem ARow785part1 : blocks rTable aTable 785 753 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 785 753 35 22 786 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 785 731 786 (by decide)) (by decide)
theorem ARow785part0 : blocks rTable aTable 785 785 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 785 785 2 32 35 (-195) (242) (47)
    (by decide) (by decide) (by decide) (ARow785part1) (by decide)
theorem ARow785 : checkA 785 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (785 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow785part0]
  decide
theorem RRow786part1 : blocks chiPrefix (fun q => (q : Int)) 786 754 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 786 754 33 23 787 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 786 731 787 (by decide)) (by decide)
theorem RRow786part0 : blocks chiPrefix (fun q => (q : Int)) 786 786 1 = (873 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 786 786 1 32 33 (849) (24) (873)
    (by decide) (by decide) (by decide) (RRow786part1) (by decide)
theorem RRow786 : checkR 786 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow786part0]
  decide
theorem ARow786part1 : blocks rTable aTable 786 754 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 786 754 35 22 787 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 786 732 787 (by decide)) (by decide)
theorem ARow786part0 : blocks rTable aTable 786 786 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 786 786 2 32 35 (-191) (242) (51)
    (by decide) (by decide) (by decide) (ARow786part1) (by decide)
theorem ARow786 : checkA 786 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (786 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow786part0]
  decide
theorem RRow787part1 : blocks chiPrefix (fun q => (q : Int)) 787 755 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 787 755 33 23 788 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 787 732 788 (by decide)) (by decide)
theorem RRow787part0 : blocks chiPrefix (fun q => (q : Int)) 787 787 1 = (875 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 787 787 1 32 33 (850) (25) (875)
    (by decide) (by decide) (by decide) (RRow787part1) (by decide)
theorem RRow787 : checkR 787 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow787part0]
  decide
theorem ARow787part1 : blocks rTable aTable 787 755 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 787 755 35 22 788 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 787 733 788 (by decide)) (by decide)
theorem ARow787part0 : blocks rTable aTable 787 787 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 787 787 2 32 35 (-191) (244) (53)
    (by decide) (by decide) (by decide) (ARow787part1) (by decide)
theorem ARow787 : checkA 787 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (787 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow787part0]
  decide
theorem RRow788part1 : blocks chiPrefix (fun q => (q : Int)) 788 756 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 788 756 33 23 789 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 788 733 789 (by decide)) (by decide)
theorem RRow788part0 : blocks chiPrefix (fun q => (q : Int)) 788 788 1 = (875 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 788 788 1 32 33 (851) (24) (875)
    (by decide) (by decide) (by decide) (RRow788part1) (by decide)
theorem RRow788 : checkR 788 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow788part0]
  decide
theorem ARow788part1 : blocks rTable aTable 788 756 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 788 756 35 22 789 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 788 734 789 (by decide)) (by decide)
theorem ARow788part0 : blocks rTable aTable 788 788 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 788 788 2 32 35 (-191) (244) (53)
    (by decide) (by decide) (by decide) (ARow788part1) (by decide)
theorem ARow788 : checkA 788 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (788 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow788part0]
  decide
theorem RRow789part1 : blocks chiPrefix (fun q => (q : Int)) 789 757 33 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 789 757 33 23 790 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 789 734 790 (by decide)) (by decide)
theorem RRow789part0 : blocks chiPrefix (fun q => (q : Int)) 789 789 1 = (875 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 789 789 1 32 33 (853) (22) (875)
    (by decide) (by decide) (by decide) (RRow789part1) (by decide)
theorem RRow789 : checkR 789 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow789part0]
  decide
theorem ARow789part1 : blocks rTable aTable 789 757 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 789 757 35 22 790 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 789 735 790 (by decide)) (by decide)
theorem ARow789part0 : blocks rTable aTable 789 789 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 789 789 2 32 35 (-191) (244) (53)
    (by decide) (by decide) (by decide) (ARow789part1) (by decide)
theorem ARow789 : checkA 789 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (789 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow789part0]
  decide
theorem RRow790part1 : blocks chiPrefix (fun q => (q : Int)) 790 758 33 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 790 758 33 23 791 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 790 735 791 (by decide)) (by decide)
theorem RRow790part0 : blocks chiPrefix (fun q => (q : Int)) 790 790 1 = (875 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 790 790 1 32 33 (853) (22) (875)
    (by decide) (by decide) (by decide) (RRow790part1) (by decide)
theorem RRow790 : checkR 790 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow790part0]
  decide
theorem ARow790part1 : blocks rTable aTable 790 758 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 790 758 35 22 791 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 790 736 791 (by decide)) (by decide)
theorem ARow790part0 : blocks rTable aTable 790 790 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 790 790 2 32 35 (-191) (244) (53)
    (by decide) (by decide) (by decide) (ARow790part1) (by decide)
theorem ARow790 : checkA 790 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (790 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow790part0]
  decide
theorem RRow791part1 : blocks chiPrefix (fun q => (q : Int)) 791 759 33 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 791 759 33 23 792 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 791 736 792 (by decide)) (by decide)
theorem RRow791part0 : blocks chiPrefix (fun q => (q : Int)) 791 791 1 = (875 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 791 791 1 32 33 (853) (22) (875)
    (by decide) (by decide) (by decide) (RRow791part1) (by decide)
theorem RRow791 : checkR 791 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow791part0]
  decide
theorem ARow791part1 : blocks rTable aTable 791 759 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 791 759 35 22 792 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 791 737 792 (by decide)) (by decide)
theorem ARow791part0 : blocks rTable aTable 791 791 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 791 791 2 32 35 (-191) (244) (53)
    (by decide) (by decide) (by decide) (ARow791part1) (by decide)
theorem ARow791 : checkA 791 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (791 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow791part0]
  decide
theorem RRow792part1 : blocks chiPrefix (fun q => (q : Int)) 792 760 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 792 760 34 23 793 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 792 737 793 (by decide)) (by decide)
theorem RRow792part0 : blocks chiPrefix (fun q => (q : Int)) 792 792 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 792 792 1 32 34 (881) (0) (881)
    (by decide) (by decide) (by decide) (RRow792part1) (by decide)
theorem RRow792 : checkR 792 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow792part0]
  decide
theorem ARow792part1 : blocks rTable aTable 792 760 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 792 760 35 22 793 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 792 738 793 (by decide)) (by decide)
theorem ARow792part0 : blocks rTable aTable 792 792 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 792 792 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow792part1) (by decide)
theorem ARow792 : checkA 792 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (792 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow792part0]
  decide
theorem RRow793part1 : blocks chiPrefix (fun q => (q : Int)) 793 761 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 793 761 34 23 794 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 793 738 794 (by decide)) (by decide)
theorem RRow793part0 : blocks chiPrefix (fun q => (q : Int)) 793 793 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 793 793 1 32 34 (881) (0) (881)
    (by decide) (by decide) (by decide) (RRow793part1) (by decide)
theorem RRow793 : checkR 793 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow793part0]
  decide
theorem ARow793part1 : blocks rTable aTable 793 761 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 793 761 35 22 794 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 793 739 794 (by decide)) (by decide)
theorem ARow793part0 : blocks rTable aTable 793 793 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 793 793 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow793part1) (by decide)
theorem ARow793 : checkA 793 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (793 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow793part0]
  decide
theorem RRow794part1 : blocks chiPrefix (fun q => (q : Int)) 794 762 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 794 762 34 23 795 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 794 739 795 (by decide)) (by decide)
theorem RRow794part0 : blocks chiPrefix (fun q => (q : Int)) 794 794 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 794 794 1 32 34 (882) (-1) (881)
    (by decide) (by decide) (by decide) (RRow794part1) (by decide)
theorem RRow794 : checkR 794 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow794part0]
  decide
theorem ARow794part1 : blocks rTable aTable 794 762 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 794 762 35 22 795 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 794 740 795 (by decide)) (by decide)
theorem ARow794part0 : blocks rTable aTable 794 794 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 794 794 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow794part1) (by decide)
theorem ARow794 : checkA 794 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (794 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow794part0]
  decide
theorem RRow795part1 : blocks chiPrefix (fun q => (q : Int)) 795 763 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 795 763 34 23 796 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 795 740 796 (by decide)) (by decide)
theorem RRow795part0 : blocks chiPrefix (fun q => (q : Int)) 795 795 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 795 795 1 32 34 (882) (-1) (881)
    (by decide) (by decide) (by decide) (RRow795part1) (by decide)
theorem RRow795 : checkR 795 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow795part0]
  decide
theorem ARow795part1 : blocks rTable aTable 795 763 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 795 763 35 22 796 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 795 741 796 (by decide)) (by decide)
theorem ARow795part0 : blocks rTable aTable 795 795 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 795 795 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow795part1) (by decide)
theorem ARow795 : checkA 795 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (795 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow795part0]
  decide
theorem RRow796part1 : blocks chiPrefix (fun q => (q : Int)) 796 764 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 796 764 34 23 797 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 796 741 797 (by decide)) (by decide)
theorem RRow796part0 : blocks chiPrefix (fun q => (q : Int)) 796 796 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 796 796 1 32 34 (883) (-2) (881)
    (by decide) (by decide) (by decide) (RRow796part1) (by decide)
theorem RRow796 : checkR 796 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow796part0]
  decide
theorem ARow796part1 : blocks rTable aTable 796 764 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 796 764 35 22 797 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 796 742 797 (by decide)) (by decide)
theorem ARow796part0 : blocks rTable aTable 796 796 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 796 796 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow796part1) (by decide)
theorem ARow796 : checkA 796 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (796 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow796part0]
  decide
theorem RRow797part1 : blocks chiPrefix (fun q => (q : Int)) 797 765 34 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 797 765 34 23 798 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 797 742 798 (by decide)) (by decide)
theorem RRow797part0 : blocks chiPrefix (fun q => (q : Int)) 797 797 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 797 797 1 32 34 (884) (-3) (881)
    (by decide) (by decide) (by decide) (RRow797part1) (by decide)
theorem RRow797 : checkR 797 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow797part0]
  decide
theorem ARow797part1 : blocks rTable aTable 797 765 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 797 765 35 22 798 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 797 743 798 (by decide)) (by decide)
theorem ARow797part0 : blocks rTable aTable 797 797 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 797 797 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow797part1) (by decide)
theorem ARow797 : checkA 797 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (797 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow797part0]
  decide
theorem RRow798part1 : blocks chiPrefix (fun q => (q : Int)) 798 766 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 798 766 34 23 799 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 798 743 799 (by decide)) (by decide)
theorem RRow798part0 : blocks chiPrefix (fun q => (q : Int)) 798 798 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 798 798 1 32 34 (885) (-4) (881)
    (by decide) (by decide) (by decide) (RRow798part1) (by decide)
theorem RRow798 : checkR 798 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow798part0]
  decide
theorem ARow798part1 : blocks rTable aTable 798 766 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 798 766 35 22 799 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 798 744 799 (by decide)) (by decide)
theorem ARow798part0 : blocks rTable aTable 798 798 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 798 798 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow798part1) (by decide)
theorem ARow798 : checkA 798 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (798 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow798part0]
  decide
theorem RRow799part1 : blocks chiPrefix (fun q => (q : Int)) 799 767 34 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 799 767 34 23 800 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 799 744 800 (by decide)) (by decide)
theorem RRow799part0 : blocks chiPrefix (fun q => (q : Int)) 799 799 1 = (881 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 799 799 1 32 34 (887) (-6) (881)
    (by decide) (by decide) (by decide) (RRow799part1) (by decide)
theorem RRow799 : checkR 799 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow799part0]
  decide
theorem ARow799part1 : blocks rTable aTable 799 767 35 = (236 : Int) := by
  exact blocks_piece rTable aTable 799 767 35 22 800 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 799 745 800 (by decide)) (by decide)
theorem ARow799part0 : blocks rTable aTable 799 799 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 799 799 2 32 35 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow799part1) (by decide)
theorem ARow799 : checkA 799 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (799 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow799part0]
  decide
theorem RLow24single0 : (List.range' 768 1).all checkR = true := by
  change (checkR 768 && true) = true
  simp only [RRow768, Bool.true_and]
theorem RLow24prefix0 : (List.range' 768 1).all checkR = true := by
  exact RLow24single0
theorem RLow24single1 : (List.range' 769 1).all checkR = true := by
  change (checkR 769 && true) = true
  simp only [RRow769, Bool.true_and]
theorem RLow24prefix1 : (List.range' 768 2).all checkR = true := by
  exact range_all_combine checkR 768 1 1 RLow24prefix0 RLow24single1
theorem RLow24single2 : (List.range' 770 1).all checkR = true := by
  change (checkR 770 && true) = true
  simp only [RRow770, Bool.true_and]
theorem RLow24prefix2 : (List.range' 768 3).all checkR = true := by
  exact range_all_combine checkR 768 2 1 RLow24prefix1 RLow24single2
theorem RLow24single3 : (List.range' 771 1).all checkR = true := by
  change (checkR 771 && true) = true
  simp only [RRow771, Bool.true_and]
theorem RLow24prefix3 : (List.range' 768 4).all checkR = true := by
  exact range_all_combine checkR 768 3 1 RLow24prefix2 RLow24single3
theorem RLow24single4 : (List.range' 772 1).all checkR = true := by
  change (checkR 772 && true) = true
  simp only [RRow772, Bool.true_and]
theorem RLow24prefix4 : (List.range' 768 5).all checkR = true := by
  exact range_all_combine checkR 768 4 1 RLow24prefix3 RLow24single4
theorem RLow24single5 : (List.range' 773 1).all checkR = true := by
  change (checkR 773 && true) = true
  simp only [RRow773, Bool.true_and]
theorem RLow24prefix5 : (List.range' 768 6).all checkR = true := by
  exact range_all_combine checkR 768 5 1 RLow24prefix4 RLow24single5
theorem RLow24single6 : (List.range' 774 1).all checkR = true := by
  change (checkR 774 && true) = true
  simp only [RRow774, Bool.true_and]
theorem RLow24prefix6 : (List.range' 768 7).all checkR = true := by
  exact range_all_combine checkR 768 6 1 RLow24prefix5 RLow24single6
theorem RLow24single7 : (List.range' 775 1).all checkR = true := by
  change (checkR 775 && true) = true
  simp only [RRow775, Bool.true_and]
theorem RLow24prefix7 : (List.range' 768 8).all checkR = true := by
  exact range_all_combine checkR 768 7 1 RLow24prefix6 RLow24single7
theorem RLow24single8 : (List.range' 776 1).all checkR = true := by
  change (checkR 776 && true) = true
  simp only [RRow776, Bool.true_and]
theorem RLow24prefix8 : (List.range' 768 9).all checkR = true := by
  exact range_all_combine checkR 768 8 1 RLow24prefix7 RLow24single8
theorem RLow24single9 : (List.range' 777 1).all checkR = true := by
  change (checkR 777 && true) = true
  simp only [RRow777, Bool.true_and]
theorem RLow24prefix9 : (List.range' 768 10).all checkR = true := by
  exact range_all_combine checkR 768 9 1 RLow24prefix8 RLow24single9
theorem RLow24single10 : (List.range' 778 1).all checkR = true := by
  change (checkR 778 && true) = true
  simp only [RRow778, Bool.true_and]
theorem RLow24prefix10 : (List.range' 768 11).all checkR = true := by
  exact range_all_combine checkR 768 10 1 RLow24prefix9 RLow24single10
theorem RLow24single11 : (List.range' 779 1).all checkR = true := by
  change (checkR 779 && true) = true
  simp only [RRow779, Bool.true_and]
theorem RLow24prefix11 : (List.range' 768 12).all checkR = true := by
  exact range_all_combine checkR 768 11 1 RLow24prefix10 RLow24single11
theorem RLow24single12 : (List.range' 780 1).all checkR = true := by
  change (checkR 780 && true) = true
  simp only [RRow780, Bool.true_and]
theorem RLow24prefix12 : (List.range' 768 13).all checkR = true := by
  exact range_all_combine checkR 768 12 1 RLow24prefix11 RLow24single12
theorem RLow24single13 : (List.range' 781 1).all checkR = true := by
  change (checkR 781 && true) = true
  simp only [RRow781, Bool.true_and]
theorem RLow24prefix13 : (List.range' 768 14).all checkR = true := by
  exact range_all_combine checkR 768 13 1 RLow24prefix12 RLow24single13
theorem RLow24single14 : (List.range' 782 1).all checkR = true := by
  change (checkR 782 && true) = true
  simp only [RRow782, Bool.true_and]
theorem RLow24prefix14 : (List.range' 768 15).all checkR = true := by
  exact range_all_combine checkR 768 14 1 RLow24prefix13 RLow24single14
theorem RLow24single15 : (List.range' 783 1).all checkR = true := by
  change (checkR 783 && true) = true
  simp only [RRow783, Bool.true_and]
theorem RLow24prefix15 : (List.range' 768 16).all checkR = true := by
  exact range_all_combine checkR 768 15 1 RLow24prefix14 RLow24single15
theorem RLow24single16 : (List.range' 784 1).all checkR = true := by
  change (checkR 784 && true) = true
  simp only [RRow784, Bool.true_and]
theorem RLow24prefix16 : (List.range' 768 17).all checkR = true := by
  exact range_all_combine checkR 768 16 1 RLow24prefix15 RLow24single16
theorem RLow24single17 : (List.range' 785 1).all checkR = true := by
  change (checkR 785 && true) = true
  simp only [RRow785, Bool.true_and]
theorem RLow24prefix17 : (List.range' 768 18).all checkR = true := by
  exact range_all_combine checkR 768 17 1 RLow24prefix16 RLow24single17
theorem RLow24single18 : (List.range' 786 1).all checkR = true := by
  change (checkR 786 && true) = true
  simp only [RRow786, Bool.true_and]
theorem RLow24prefix18 : (List.range' 768 19).all checkR = true := by
  exact range_all_combine checkR 768 18 1 RLow24prefix17 RLow24single18
theorem RLow24single19 : (List.range' 787 1).all checkR = true := by
  change (checkR 787 && true) = true
  simp only [RRow787, Bool.true_and]
theorem RLow24prefix19 : (List.range' 768 20).all checkR = true := by
  exact range_all_combine checkR 768 19 1 RLow24prefix18 RLow24single19
theorem RLow24single20 : (List.range' 788 1).all checkR = true := by
  change (checkR 788 && true) = true
  simp only [RRow788, Bool.true_and]
theorem RLow24prefix20 : (List.range' 768 21).all checkR = true := by
  exact range_all_combine checkR 768 20 1 RLow24prefix19 RLow24single20
theorem RLow24single21 : (List.range' 789 1).all checkR = true := by
  change (checkR 789 && true) = true
  simp only [RRow789, Bool.true_and]
theorem RLow24prefix21 : (List.range' 768 22).all checkR = true := by
  exact range_all_combine checkR 768 21 1 RLow24prefix20 RLow24single21
theorem RLow24single22 : (List.range' 790 1).all checkR = true := by
  change (checkR 790 && true) = true
  simp only [RRow790, Bool.true_and]
theorem RLow24prefix22 : (List.range' 768 23).all checkR = true := by
  exact range_all_combine checkR 768 22 1 RLow24prefix21 RLow24single22
theorem RLow24single23 : (List.range' 791 1).all checkR = true := by
  change (checkR 791 && true) = true
  simp only [RRow791, Bool.true_and]
theorem RLow24prefix23 : (List.range' 768 24).all checkR = true := by
  exact range_all_combine checkR 768 23 1 RLow24prefix22 RLow24single23
theorem RLow24single24 : (List.range' 792 1).all checkR = true := by
  change (checkR 792 && true) = true
  simp only [RRow792, Bool.true_and]
theorem RLow24prefix24 : (List.range' 768 25).all checkR = true := by
  exact range_all_combine checkR 768 24 1 RLow24prefix23 RLow24single24
theorem RLow24single25 : (List.range' 793 1).all checkR = true := by
  change (checkR 793 && true) = true
  simp only [RRow793, Bool.true_and]
theorem RLow24prefix25 : (List.range' 768 26).all checkR = true := by
  exact range_all_combine checkR 768 25 1 RLow24prefix24 RLow24single25
theorem RLow24single26 : (List.range' 794 1).all checkR = true := by
  change (checkR 794 && true) = true
  simp only [RRow794, Bool.true_and]
theorem RLow24prefix26 : (List.range' 768 27).all checkR = true := by
  exact range_all_combine checkR 768 26 1 RLow24prefix25 RLow24single26
theorem RLow24single27 : (List.range' 795 1).all checkR = true := by
  change (checkR 795 && true) = true
  simp only [RRow795, Bool.true_and]
theorem RLow24prefix27 : (List.range' 768 28).all checkR = true := by
  exact range_all_combine checkR 768 27 1 RLow24prefix26 RLow24single27
theorem RLow24single28 : (List.range' 796 1).all checkR = true := by
  change (checkR 796 && true) = true
  simp only [RRow796, Bool.true_and]
theorem RLow24prefix28 : (List.range' 768 29).all checkR = true := by
  exact range_all_combine checkR 768 28 1 RLow24prefix27 RLow24single28
theorem RLow24single29 : (List.range' 797 1).all checkR = true := by
  change (checkR 797 && true) = true
  simp only [RRow797, Bool.true_and]
theorem RLow24prefix29 : (List.range' 768 30).all checkR = true := by
  exact range_all_combine checkR 768 29 1 RLow24prefix28 RLow24single29
theorem RLow24single30 : (List.range' 798 1).all checkR = true := by
  change (checkR 798 && true) = true
  simp only [RRow798, Bool.true_and]
theorem RLow24prefix30 : (List.range' 768 31).all checkR = true := by
  exact range_all_combine checkR 768 30 1 RLow24prefix29 RLow24single30
theorem RLow24single31 : (List.range' 799 1).all checkR = true := by
  change (checkR 799 && true) = true
  simp only [RRow799, Bool.true_and]
theorem RLow24prefix31 : (List.range' 768 32).all checkR = true := by
  exact range_all_combine checkR 768 31 1 RLow24prefix30 RLow24single31
theorem RLow24 : (List.range' 768 32).all checkR = true := RLow24prefix31
theorem ALow24single0 : (List.range' 768 1).all checkA = true := by
  change (checkA 768 && true) = true
  simp only [ARow768, Bool.true_and]
theorem ALow24prefix0 : (List.range' 768 1).all checkA = true := by
  exact ALow24single0
theorem ALow24single1 : (List.range' 769 1).all checkA = true := by
  change (checkA 769 && true) = true
  simp only [ARow769, Bool.true_and]
theorem ALow24prefix1 : (List.range' 768 2).all checkA = true := by
  exact range_all_combine checkA 768 1 1 ALow24prefix0 ALow24single1
theorem ALow24single2 : (List.range' 770 1).all checkA = true := by
  change (checkA 770 && true) = true
  simp only [ARow770, Bool.true_and]
theorem ALow24prefix2 : (List.range' 768 3).all checkA = true := by
  exact range_all_combine checkA 768 2 1 ALow24prefix1 ALow24single2
theorem ALow24single3 : (List.range' 771 1).all checkA = true := by
  change (checkA 771 && true) = true
  simp only [ARow771, Bool.true_and]
theorem ALow24prefix3 : (List.range' 768 4).all checkA = true := by
  exact range_all_combine checkA 768 3 1 ALow24prefix2 ALow24single3
theorem ALow24single4 : (List.range' 772 1).all checkA = true := by
  change (checkA 772 && true) = true
  simp only [ARow772, Bool.true_and]
theorem ALow24prefix4 : (List.range' 768 5).all checkA = true := by
  exact range_all_combine checkA 768 4 1 ALow24prefix3 ALow24single4
theorem ALow24single5 : (List.range' 773 1).all checkA = true := by
  change (checkA 773 && true) = true
  simp only [ARow773, Bool.true_and]
theorem ALow24prefix5 : (List.range' 768 6).all checkA = true := by
  exact range_all_combine checkA 768 5 1 ALow24prefix4 ALow24single5
theorem ALow24single6 : (List.range' 774 1).all checkA = true := by
  change (checkA 774 && true) = true
  simp only [ARow774, Bool.true_and]
theorem ALow24prefix6 : (List.range' 768 7).all checkA = true := by
  exact range_all_combine checkA 768 6 1 ALow24prefix5 ALow24single6
theorem ALow24single7 : (List.range' 775 1).all checkA = true := by
  change (checkA 775 && true) = true
  simp only [ARow775, Bool.true_and]
theorem ALow24prefix7 : (List.range' 768 8).all checkA = true := by
  exact range_all_combine checkA 768 7 1 ALow24prefix6 ALow24single7
theorem ALow24single8 : (List.range' 776 1).all checkA = true := by
  change (checkA 776 && true) = true
  simp only [ARow776, Bool.true_and]
theorem ALow24prefix8 : (List.range' 768 9).all checkA = true := by
  exact range_all_combine checkA 768 8 1 ALow24prefix7 ALow24single8
theorem ALow24single9 : (List.range' 777 1).all checkA = true := by
  change (checkA 777 && true) = true
  simp only [ARow777, Bool.true_and]
theorem ALow24prefix9 : (List.range' 768 10).all checkA = true := by
  exact range_all_combine checkA 768 9 1 ALow24prefix8 ALow24single9
theorem ALow24single10 : (List.range' 778 1).all checkA = true := by
  change (checkA 778 && true) = true
  simp only [ARow778, Bool.true_and]
theorem ALow24prefix10 : (List.range' 768 11).all checkA = true := by
  exact range_all_combine checkA 768 10 1 ALow24prefix9 ALow24single10
theorem ALow24single11 : (List.range' 779 1).all checkA = true := by
  change (checkA 779 && true) = true
  simp only [ARow779, Bool.true_and]
theorem ALow24prefix11 : (List.range' 768 12).all checkA = true := by
  exact range_all_combine checkA 768 11 1 ALow24prefix10 ALow24single11
theorem ALow24single12 : (List.range' 780 1).all checkA = true := by
  change (checkA 780 && true) = true
  simp only [ARow780, Bool.true_and]
theorem ALow24prefix12 : (List.range' 768 13).all checkA = true := by
  exact range_all_combine checkA 768 12 1 ALow24prefix11 ALow24single12
theorem ALow24single13 : (List.range' 781 1).all checkA = true := by
  change (checkA 781 && true) = true
  simp only [ARow781, Bool.true_and]
theorem ALow24prefix13 : (List.range' 768 14).all checkA = true := by
  exact range_all_combine checkA 768 13 1 ALow24prefix12 ALow24single13
theorem ALow24single14 : (List.range' 782 1).all checkA = true := by
  change (checkA 782 && true) = true
  simp only [ARow782, Bool.true_and]
theorem ALow24prefix14 : (List.range' 768 15).all checkA = true := by
  exact range_all_combine checkA 768 14 1 ALow24prefix13 ALow24single14
theorem ALow24single15 : (List.range' 783 1).all checkA = true := by
  change (checkA 783 && true) = true
  simp only [ARow783, Bool.true_and]
theorem ALow24prefix15 : (List.range' 768 16).all checkA = true := by
  exact range_all_combine checkA 768 15 1 ALow24prefix14 ALow24single15
theorem ALow24single16 : (List.range' 784 1).all checkA = true := by
  change (checkA 784 && true) = true
  simp only [ARow784, Bool.true_and]
theorem ALow24prefix16 : (List.range' 768 17).all checkA = true := by
  exact range_all_combine checkA 768 16 1 ALow24prefix15 ALow24single16
theorem ALow24single17 : (List.range' 785 1).all checkA = true := by
  change (checkA 785 && true) = true
  simp only [ARow785, Bool.true_and]
theorem ALow24prefix17 : (List.range' 768 18).all checkA = true := by
  exact range_all_combine checkA 768 17 1 ALow24prefix16 ALow24single17
theorem ALow24single18 : (List.range' 786 1).all checkA = true := by
  change (checkA 786 && true) = true
  simp only [ARow786, Bool.true_and]
theorem ALow24prefix18 : (List.range' 768 19).all checkA = true := by
  exact range_all_combine checkA 768 18 1 ALow24prefix17 ALow24single18
theorem ALow24single19 : (List.range' 787 1).all checkA = true := by
  change (checkA 787 && true) = true
  simp only [ARow787, Bool.true_and]
theorem ALow24prefix19 : (List.range' 768 20).all checkA = true := by
  exact range_all_combine checkA 768 19 1 ALow24prefix18 ALow24single19
theorem ALow24single20 : (List.range' 788 1).all checkA = true := by
  change (checkA 788 && true) = true
  simp only [ARow788, Bool.true_and]
theorem ALow24prefix20 : (List.range' 768 21).all checkA = true := by
  exact range_all_combine checkA 768 20 1 ALow24prefix19 ALow24single20
theorem ALow24single21 : (List.range' 789 1).all checkA = true := by
  change (checkA 789 && true) = true
  simp only [ARow789, Bool.true_and]
theorem ALow24prefix21 : (List.range' 768 22).all checkA = true := by
  exact range_all_combine checkA 768 21 1 ALow24prefix20 ALow24single21
theorem ALow24single22 : (List.range' 790 1).all checkA = true := by
  change (checkA 790 && true) = true
  simp only [ARow790, Bool.true_and]
theorem ALow24prefix22 : (List.range' 768 23).all checkA = true := by
  exact range_all_combine checkA 768 22 1 ALow24prefix21 ALow24single22
theorem ALow24single23 : (List.range' 791 1).all checkA = true := by
  change (checkA 791 && true) = true
  simp only [ARow791, Bool.true_and]
theorem ALow24prefix23 : (List.range' 768 24).all checkA = true := by
  exact range_all_combine checkA 768 23 1 ALow24prefix22 ALow24single23
theorem ALow24single24 : (List.range' 792 1).all checkA = true := by
  change (checkA 792 && true) = true
  simp only [ARow792, Bool.true_and]
theorem ALow24prefix24 : (List.range' 768 25).all checkA = true := by
  exact range_all_combine checkA 768 24 1 ALow24prefix23 ALow24single24
theorem ALow24single25 : (List.range' 793 1).all checkA = true := by
  change (checkA 793 && true) = true
  simp only [ARow793, Bool.true_and]
theorem ALow24prefix25 : (List.range' 768 26).all checkA = true := by
  exact range_all_combine checkA 768 25 1 ALow24prefix24 ALow24single25
theorem ALow24single26 : (List.range' 794 1).all checkA = true := by
  change (checkA 794 && true) = true
  simp only [ARow794, Bool.true_and]
theorem ALow24prefix26 : (List.range' 768 27).all checkA = true := by
  exact range_all_combine checkA 768 26 1 ALow24prefix25 ALow24single26
theorem ALow24single27 : (List.range' 795 1).all checkA = true := by
  change (checkA 795 && true) = true
  simp only [ARow795, Bool.true_and]
theorem ALow24prefix27 : (List.range' 768 28).all checkA = true := by
  exact range_all_combine checkA 768 27 1 ALow24prefix26 ALow24single27
theorem ALow24single28 : (List.range' 796 1).all checkA = true := by
  change (checkA 796 && true) = true
  simp only [ARow796, Bool.true_and]
theorem ALow24prefix28 : (List.range' 768 29).all checkA = true := by
  exact range_all_combine checkA 768 28 1 ALow24prefix27 ALow24single28
theorem ALow24single29 : (List.range' 797 1).all checkA = true := by
  change (checkA 797 && true) = true
  simp only [ARow797, Bool.true_and]
theorem ALow24prefix29 : (List.range' 768 30).all checkA = true := by
  exact range_all_combine checkA 768 29 1 ALow24prefix28 ALow24single29
theorem ALow24single30 : (List.range' 798 1).all checkA = true := by
  change (checkA 798 && true) = true
  simp only [ARow798, Bool.true_and]
theorem ALow24prefix30 : (List.range' 768 31).all checkA = true := by
  exact range_all_combine checkA 768 30 1 ALow24prefix29 ALow24single30
theorem ALow24single31 : (List.range' 799 1).all checkA = true := by
  change (checkA 799 && true) = true
  simp only [ARow799, Bool.true_and]
theorem ALow24prefix31 : (List.range' 768 32).all checkA = true := by
  exact range_all_combine checkA 768 31 1 ALow24prefix30 ALow24single31
theorem ALow24 : (List.range' 768 32).all checkA = true := ALow24prefix31
end SunIdealNumeric

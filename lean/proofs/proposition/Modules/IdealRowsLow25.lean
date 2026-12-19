import IdealNumericParts
namespace SunIdealNumeric
theorem RRow800part1 : blocks chiPrefix (fun q => (q : Int)) 800 768 34 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 800 768 34 23 801 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 800 745 801 (by decide)) (by decide)
theorem RRow800part0 : blocks chiPrefix (fun q => (q : Int)) 800 800 1 = (882 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 800 800 1 32 34 (888) (-6) (882)
    (by decide) (by decide) (by decide) (RRow800part1) (by decide)
theorem RRow800 : checkR 800 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow800part0]
  decide
theorem ARow800part1 : blocks rTable aTable 800 768 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 800 768 35 22 801 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 800 746 801 (by decide)) (by decide)
theorem ARow800part0 : blocks rTable aTable 800 800 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 800 800 2 32 35 (-191) (237) (46)
    (by decide) (by decide) (by decide) (ARow800part1) (by decide)
theorem ARow800 : checkA 800 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (800 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow800part0]
  decide
theorem RRow801part1 : blocks chiPrefix (fun q => (q : Int)) 801 769 34 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 801 769 34 23 802 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 801 746 802 (by decide)) (by decide)
theorem RRow801part0 : blocks chiPrefix (fun q => (q : Int)) 801 801 1 = (888 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 801 801 1 32 34 (891) (-3) (888)
    (by decide) (by decide) (by decide) (RRow801part1) (by decide)
theorem RRow801 : checkR 801 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow801part0]
  decide
theorem ARow801part1 : blocks rTable aTable 801 769 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 801 769 35 22 802 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 801 747 802 (by decide)) (by decide)
theorem ARow801part0 : blocks rTable aTable 801 801 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 801 801 2 32 35 (-189) (241) (52)
    (by decide) (by decide) (by decide) (ARow801part1) (by decide)
theorem ARow801 : checkA 801 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (801 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow801part0]
  decide
theorem RRow802part1 : blocks chiPrefix (fun q => (q : Int)) 802 770 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 802 770 34 23 803 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 802 747 803 (by decide)) (by decide)
theorem RRow802part0 : blocks chiPrefix (fun q => (q : Int)) 802 802 1 = (890 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 802 802 1 32 34 (892) (-2) (890)
    (by decide) (by decide) (by decide) (RRow802part1) (by decide)
theorem RRow802 : checkR 802 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow802part0]
  decide
theorem ARow802part1 : blocks rTable aTable 802 770 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 802 770 35 22 803 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 802 748 803 (by decide)) (by decide)
theorem ARow802part0 : blocks rTable aTable 802 802 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 802 802 2 32 35 (-191) (241) (50)
    (by decide) (by decide) (by decide) (ARow802part1) (by decide)
theorem ARow802 : checkA 802 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (802 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow802part0]
  decide
theorem RRow803part1 : blocks chiPrefix (fun q => (q : Int)) 803 771 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 803 771 34 23 804 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 803 748 804 (by decide)) (by decide)
theorem RRow803part0 : blocks chiPrefix (fun q => (q : Int)) 803 803 1 = (894 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 803 803 1 32 34 (894) (0) (894)
    (by decide) (by decide) (by decide) (RRow803part1) (by decide)
theorem RRow803 : checkR 803 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow803part0]
  decide
theorem ARow803part1 : blocks rTable aTable 803 771 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 803 771 35 22 804 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 803 749 804 (by decide)) (by decide)
theorem ARow803part0 : blocks rTable aTable 803 803 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 803 803 2 32 35 (-195) (241) (46)
    (by decide) (by decide) (by decide) (ARow803part1) (by decide)
theorem ARow803 : checkA 803 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (803 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow803part0]
  decide
theorem RRow804part1 : blocks chiPrefix (fun q => (q : Int)) 804 772 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 804 772 34 23 805 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 804 749 805 (by decide)) (by decide)
theorem RRow804part0 : blocks chiPrefix (fun q => (q : Int)) 804 804 1 = (898 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 804 804 1 32 34 (896) (2) (898)
    (by decide) (by decide) (by decide) (RRow804part1) (by decide)
theorem RRow804 : checkR 804 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow804part0]
  decide
theorem ARow804part1 : blocks rTable aTable 804 772 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 804 772 35 22 805 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 804 750 805 (by decide)) (by decide)
theorem ARow804part0 : blocks rTable aTable 804 804 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 804 804 2 32 35 (-199) (241) (42)
    (by decide) (by decide) (by decide) (ARow804part1) (by decide)
theorem ARow804 : checkA 804 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (804 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow804part0]
  decide
theorem RRow805part1 : blocks chiPrefix (fun q => (q : Int)) 805 773 34 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 805 773 34 23 806 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 805 750 806 (by decide)) (by decide)
theorem RRow805part0 : blocks chiPrefix (fun q => (q : Int)) 805 805 1 = (898 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 805 805 1 32 34 (894) (4) (898)
    (by decide) (by decide) (by decide) (RRow805part1) (by decide)
theorem RRow805 : checkR 805 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow805part0]
  decide
theorem ARow805part1 : blocks rTable aTable 805 773 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 805 773 36 22 806 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 805 751 806 (by decide)) (by decide)
theorem ARow805part0 : blocks rTable aTable 805 805 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 805 805 2 32 36 (-199) (241) (42)
    (by decide) (by decide) (by decide) (ARow805part1) (by decide)
theorem ARow805 : checkA 805 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (805 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow805part0]
  decide
theorem RRow806part1 : blocks chiPrefix (fun q => (q : Int)) 806 774 34 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 806 774 34 23 807 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 806 751 807 (by decide)) (by decide)
theorem RRow806part0 : blocks chiPrefix (fun q => (q : Int)) 806 806 1 = (898 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 806 806 1 32 34 (893) (5) (898)
    (by decide) (by decide) (by decide) (RRow806part1) (by decide)
theorem RRow806 : checkR 806 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow806part0]
  decide
theorem ARow806part1 : blocks rTable aTable 806 774 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 806 774 36 22 807 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 806 752 807 (by decide)) (by decide)
theorem ARow806part0 : blocks rTable aTable 806 806 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 806 806 2 32 36 (-199) (241) (42)
    (by decide) (by decide) (by decide) (ARow806part1) (by decide)
theorem ARow806 : checkA 806 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (806 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow806part0]
  decide
theorem RRow807part1 : blocks chiPrefix (fun q => (q : Int)) 807 775 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 807 775 34 23 808 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 807 752 808 (by decide)) (by decide)
theorem RRow807part0 : blocks chiPrefix (fun q => (q : Int)) 807 807 1 = (898 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 807 807 1 32 34 (895) (3) (898)
    (by decide) (by decide) (by decide) (RRow807part1) (by decide)
theorem RRow807 : checkR 807 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow807part0]
  decide
theorem ARow807part1 : blocks rTable aTable 807 775 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 807 775 36 22 808 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 807 753 808 (by decide)) (by decide)
theorem ARow807part0 : blocks rTable aTable 807 807 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 807 807 2 32 36 (-199) (241) (42)
    (by decide) (by decide) (by decide) (ARow807part1) (by decide)
theorem ARow807 : checkA 807 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (807 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow807part0]
  decide
theorem RRow808part1 : blocks chiPrefix (fun q => (q : Int)) 808 776 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 808 776 34 23 809 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 808 753 809 (by decide)) (by decide)
theorem RRow808part0 : blocks chiPrefix (fun q => (q : Int)) 808 808 1 = (898 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 808 808 1 32 34 (896) (2) (898)
    (by decide) (by decide) (by decide) (RRow808part1) (by decide)
theorem RRow808 : checkR 808 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow808part0]
  decide
theorem ARow808part1 : blocks rTable aTable 808 776 36 = (241 : Int) := by
  exact blocks_piece rTable aTable 808 776 36 22 809 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 808 754 809 (by decide)) (by decide)
theorem ARow808part0 : blocks rTable aTable 808 808 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 808 808 2 32 36 (-199) (241) (42)
    (by decide) (by decide) (by decide) (ARow808part1) (by decide)
theorem ARow808 : checkA 808 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (808 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow808part0]
  decide
theorem RRow809part1 : blocks chiPrefix (fun q => (q : Int)) 809 777 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 809 777 34 23 810 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 809 754 810 (by decide)) (by decide)
theorem RRow809part0 : blocks chiPrefix (fun q => (q : Int)) 809 809 1 = (900 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 809 809 1 32 34 (897) (3) (900)
    (by decide) (by decide) (by decide) (RRow809part1) (by decide)
theorem RRow809 : checkR 809 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow809part0]
  decide
theorem ARow809part1 : blocks rTable aTable 809 777 36 = (243 : Int) := by
  exact blocks_piece rTable aTable 809 777 36 22 810 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 809 755 810 (by decide)) (by decide)
theorem ARow809part0 : blocks rTable aTable 809 809 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 809 809 2 32 36 (-199) (243) (44)
    (by decide) (by decide) (by decide) (ARow809part1) (by decide)
theorem ARow809 : checkA 809 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (809 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow809part0]
  decide
theorem RRow810part1 : blocks chiPrefix (fun q => (q : Int)) 810 778 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 810 778 34 23 811 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 810 755 811 (by decide)) (by decide)
theorem RRow810part0 : blocks chiPrefix (fun q => (q : Int)) 810 810 1 = (900 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 810 810 1 32 34 (899) (1) (900)
    (by decide) (by decide) (by decide) (RRow810part1) (by decide)
theorem RRow810 : checkR 810 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow810part0]
  decide
theorem ARow810part1 : blocks rTable aTable 810 778 36 = (243 : Int) := by
  exact blocks_piece rTable aTable 810 778 36 22 811 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 810 756 811 (by decide)) (by decide)
theorem ARow810part0 : blocks rTable aTable 810 810 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 810 810 2 32 36 (-199) (243) (44)
    (by decide) (by decide) (by decide) (ARow810part1) (by decide)
theorem ARow810 : checkA 810 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (810 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow810part0]
  decide
theorem RRow811part1 : blocks chiPrefix (fun q => (q : Int)) 811 779 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 811 779 34 23 812 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 811 756 812 (by decide)) (by decide)
theorem RRow811part0 : blocks chiPrefix (fun q => (q : Int)) 811 811 1 = (902 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 811 811 1 32 34 (900) (2) (902)
    (by decide) (by decide) (by decide) (RRow811part1) (by decide)
theorem RRow811 : checkR 811 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow811part0]
  decide
theorem ARow811part1 : blocks rTable aTable 811 779 36 = (245 : Int) := by
  exact blocks_piece rTable aTable 811 779 36 22 812 (245) (0) (245)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 811 757 812 (by decide)) (by decide)
theorem ARow811part0 : blocks rTable aTable 811 811 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 811 811 2 32 36 (-199) (245) (46)
    (by decide) (by decide) (by decide) (ARow811part1) (by decide)
theorem ARow811 : checkA 811 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (811 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow811part0]
  decide
theorem RRow812part1 : blocks chiPrefix (fun q => (q : Int)) 812 780 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 812 780 33 24 813 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 812 756 813 (by decide)) (by decide)
theorem RRow812part0 : blocks chiPrefix (fun q => (q : Int)) 812 812 1 = (902 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 812 812 1 32 33 (875) (27) (902)
    (by decide) (by decide) (by decide) (RRow812part1) (by decide)
theorem RRow812 : checkR 812 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow812part0]
  decide
theorem ARow812part1 : blocks rTable aTable 812 780 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 812 780 34 23 813 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 812 757 813 (by decide)) (by decide)
theorem ARow812part0 : blocks rTable aTable 812 812 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 812 812 2 32 34 (-189) (235) (46)
    (by decide) (by decide) (by decide) (ARow812part1) (by decide)
theorem ARow812 : checkA 812 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (812 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow812part0]
  decide
theorem RRow813part1 : blocks chiPrefix (fun q => (q : Int)) 813 781 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 813 781 33 24 814 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 813 757 814 (by decide)) (by decide)
theorem RRow813part0 : blocks chiPrefix (fun q => (q : Int)) 813 813 1 = (902 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 813 813 1 32 33 (877) (25) (902)
    (by decide) (by decide) (by decide) (RRow813part1) (by decide)
theorem RRow813 : checkR 813 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow813part0]
  decide
theorem ARow813part1 : blocks rTable aTable 813 781 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 813 781 34 23 814 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 813 758 814 (by decide)) (by decide)
theorem ARow813part0 : blocks rTable aTable 813 813 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 813 813 2 32 34 (-189) (235) (46)
    (by decide) (by decide) (by decide) (ARow813part1) (by decide)
theorem ARow813 : checkA 813 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (813 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow813part0]
  decide
theorem RRow814part1 : blocks chiPrefix (fun q => (q : Int)) 814 782 33 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 814 782 33 24 815 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 814 758 815 (by decide)) (by decide)
theorem RRow814part0 : blocks chiPrefix (fun q => (q : Int)) 814 814 1 = (902 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 814 814 1 32 33 (879) (23) (902)
    (by decide) (by decide) (by decide) (RRow814part1) (by decide)
theorem RRow814 : checkR 814 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow814part0]
  decide
theorem ARow814part1 : blocks rTable aTable 814 782 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 814 782 34 23 815 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 814 759 815 (by decide)) (by decide)
theorem ARow814part0 : blocks rTable aTable 814 814 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 814 814 2 32 34 (-189) (235) (46)
    (by decide) (by decide) (by decide) (ARow814part1) (by decide)
theorem ARow814 : checkA 814 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (814 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow814part0]
  decide
theorem RRow815part1 : blocks chiPrefix (fun q => (q : Int)) 815 783 33 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 815 783 33 24 816 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 815 759 816 (by decide)) (by decide)
theorem RRow815part0 : blocks chiPrefix (fun q => (q : Int)) 815 815 1 = (902 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 815 815 1 32 33 (879) (23) (902)
    (by decide) (by decide) (by decide) (RRow815part1) (by decide)
theorem RRow815 : checkR 815 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow815part0]
  decide
theorem ARow815part1 : blocks rTable aTable 815 783 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 815 783 34 23 816 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 815 760 816 (by decide)) (by decide)
theorem ARow815part0 : blocks rTable aTable 815 815 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 815 815 2 32 34 (-189) (235) (46)
    (by decide) (by decide) (by decide) (ARow815part1) (by decide)
theorem ARow815 : checkA 815 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (815 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow815part0]
  decide
theorem RRow816part1 : blocks chiPrefix (fun q => (q : Int)) 816 784 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 816 784 33 24 817 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 816 760 817 (by decide)) (by decide)
theorem RRow816part0 : blocks chiPrefix (fun q => (q : Int)) 816 816 1 = (906 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 816 816 1 32 33 (882) (24) (906)
    (by decide) (by decide) (by decide) (RRow816part1) (by decide)
theorem RRow816 : checkR 816 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow816part0]
  decide
theorem ARow816part1 : blocks rTable aTable 816 784 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 816 784 35 23 817 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 816 761 817 (by decide)) (by decide)
theorem ARow816part0 : blocks rTable aTable 816 816 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 816 816 2 32 35 (-199) (241) (42)
    (by decide) (by decide) (by decide) (ARow816part1) (by decide)
theorem ARow816 : checkA 816 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (816 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow816part0]
  decide
theorem RRow817part1 : blocks chiPrefix (fun q => (q : Int)) 817 785 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 817 785 33 24 818 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 817 761 818 (by decide)) (by decide)
theorem RRow817part0 : blocks chiPrefix (fun q => (q : Int)) 817 817 1 = (910 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 817 817 1 32 33 (884) (26) (910)
    (by decide) (by decide) (by decide) (RRow817part1) (by decide)
theorem RRow817 : checkR 817 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow817part0]
  decide
theorem ARow817part1 : blocks rTable aTable 817 785 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 817 785 35 23 818 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 817 762 818 (by decide)) (by decide)
theorem ARow817part0 : blocks rTable aTable 817 817 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 817 817 2 32 35 (-203) (241) (38)
    (by decide) (by decide) (by decide) (ARow817part1) (by decide)
theorem ARow817 : checkA 817 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (817 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow817part0]
  decide
theorem RRow818part1 : blocks chiPrefix (fun q => (q : Int)) 818 786 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 818 786 33 24 819 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 818 762 819 (by decide)) (by decide)
theorem RRow818part0 : blocks chiPrefix (fun q => (q : Int)) 818 818 1 = (912 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 818 818 1 32 33 (885) (27) (912)
    (by decide) (by decide) (by decide) (RRow818part1) (by decide)
theorem RRow818 : checkR 818 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow818part0]
  decide
theorem ARow818part1 : blocks rTable aTable 818 786 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 818 786 35 23 819 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 818 763 819 (by decide)) (by decide)
theorem ARow818part0 : blocks rTable aTable 818 818 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 818 818 2 32 35 (-205) (241) (36)
    (by decide) (by decide) (by decide) (ARow818part1) (by decide)
theorem ARow818 : checkA 818 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (818 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow818part0]
  decide
theorem RRow819part1 : blocks chiPrefix (fun q => (q : Int)) 819 787 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 819 787 33 24 820 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 819 763 820 (by decide)) (by decide)
theorem RRow819part0 : blocks chiPrefix (fun q => (q : Int)) 819 819 1 = (912 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 819 819 1 32 33 (885) (27) (912)
    (by decide) (by decide) (by decide) (RRow819part1) (by decide)
theorem RRow819 : checkR 819 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow819part0]
  decide
theorem ARow819part1 : blocks rTable aTable 819 787 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 819 787 35 23 820 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 819 764 820 (by decide)) (by decide)
theorem ARow819part0 : blocks rTable aTable 819 819 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 819 819 2 32 35 (-205) (241) (36)
    (by decide) (by decide) (by decide) (ARow819part1) (by decide)
theorem ARow819 : checkA 819 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (819 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow819part0]
  decide
theorem RRow820part1 : blocks chiPrefix (fun q => (q : Int)) 820 788 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 820 788 33 24 821 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 820 764 821 (by decide)) (by decide)
theorem RRow820part0 : blocks chiPrefix (fun q => (q : Int)) 820 820 1 = (912 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 820 820 1 32 33 (885) (27) (912)
    (by decide) (by decide) (by decide) (RRow820part1) (by decide)
theorem RRow820 : checkR 820 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow820part0]
  decide
theorem ARow820part1 : blocks rTable aTable 820 788 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 820 788 35 23 821 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 820 765 821 (by decide)) (by decide)
theorem ARow820part0 : blocks rTable aTable 820 820 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 820 820 2 32 35 (-205) (241) (36)
    (by decide) (by decide) (by decide) (ARow820part1) (by decide)
theorem ARow820 : checkA 820 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (820 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow820part0]
  decide
theorem RRow821part1 : blocks chiPrefix (fun q => (q : Int)) 821 789 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 821 789 33 24 822 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 821 765 822 (by decide)) (by decide)
theorem RRow821part0 : blocks chiPrefix (fun q => (q : Int)) 821 821 1 = (912 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 821 821 1 32 33 (886) (26) (912)
    (by decide) (by decide) (by decide) (RRow821part1) (by decide)
theorem RRow821 : checkR 821 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow821part0]
  decide
theorem ARow821part1 : blocks rTable aTable 821 789 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 821 789 35 23 822 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 821 766 822 (by decide)) (by decide)
theorem ARow821part0 : blocks rTable aTable 821 821 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 821 821 2 32 35 (-205) (241) (36)
    (by decide) (by decide) (by decide) (ARow821part1) (by decide)
theorem ARow821 : checkA 821 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (821 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow821part0]
  decide
theorem RRow822part1 : blocks chiPrefix (fun q => (q : Int)) 822 790 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 822 790 33 24 823 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 822 766 823 (by decide)) (by decide)
theorem RRow822part0 : blocks chiPrefix (fun q => (q : Int)) 822 822 1 = (916 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 822 822 1 32 33 (888) (28) (916)
    (by decide) (by decide) (by decide) (RRow822part1) (by decide)
theorem RRow822 : checkR 822 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow822part0]
  decide
theorem ARow822part1 : blocks rTable aTable 822 790 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 822 790 35 23 823 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 822 767 823 (by decide)) (by decide)
theorem ARow822part0 : blocks rTable aTable 822 822 2 = (40 : Int) := by
  exact blocks_piece rTable aTable 822 822 2 32 35 (-201) (241) (40)
    (by decide) (by decide) (by decide) (ARow822part1) (by decide)
theorem ARow822 : checkA 822 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (822 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow822part0]
  decide
theorem RRow823part1 : blocks chiPrefix (fun q => (q : Int)) 823 791 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 823 791 33 24 824 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 823 767 824 (by decide)) (by decide)
theorem RRow823part0 : blocks chiPrefix (fun q => (q : Int)) 823 823 1 = (916 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 823 823 1 32 33 (889) (27) (916)
    (by decide) (by decide) (by decide) (RRow823part1) (by decide)
theorem RRow823 : checkR 823 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow823part0]
  decide
theorem ARow823part1 : blocks rTable aTable 823 791 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 823 791 35 23 824 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 823 768 824 (by decide)) (by decide)
theorem ARow823part0 : blocks rTable aTable 823 823 2 = (40 : Int) := by
  exact blocks_piece rTable aTable 823 823 2 32 35 (-201) (241) (40)
    (by decide) (by decide) (by decide) (ARow823part1) (by decide)
theorem ARow823 : checkA 823 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (823 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow823part0]
  decide
theorem RRow824part1 : blocks chiPrefix (fun q => (q : Int)) 824 792 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 824 792 33 24 825 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 824 768 825 (by decide)) (by decide)
theorem RRow824part0 : blocks chiPrefix (fun q => (q : Int)) 824 824 1 = (916 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 824 824 1 32 33 (890) (26) (916)
    (by decide) (by decide) (by decide) (RRow824part1) (by decide)
theorem RRow824 : checkR 824 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow824part0]
  decide
theorem ARow824part1 : blocks rTable aTable 824 792 35 = (241 : Int) := by
  exact blocks_piece rTable aTable 824 792 35 23 825 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 824 769 825 (by decide)) (by decide)
theorem ARow824part0 : blocks rTable aTable 824 824 2 = (40 : Int) := by
  exact blocks_piece rTable aTable 824 824 2 32 35 (-201) (241) (40)
    (by decide) (by decide) (by decide) (ARow824part1) (by decide)
theorem ARow824 : checkA 824 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (824 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow824part0]
  decide
theorem RRow825part1 : blocks chiPrefix (fun q => (q : Int)) 825 793 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 825 793 34 24 826 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 825 769 826 (by decide)) (by decide)
theorem RRow825part0 : blocks chiPrefix (fun q => (q : Int)) 825 825 1 = (920 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 825 825 1 32 34 (917) (3) (920)
    (by decide) (by decide) (by decide) (RRow825part1) (by decide)
theorem RRow825 : checkR 825 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow825part0]
  decide
theorem ARow825part1 : blocks rTable aTable 825 793 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 825 793 35 23 826 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 825 770 826 (by decide)) (by decide)
theorem ARow825part0 : blocks rTable aTable 825 825 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 825 825 2 32 35 (-193) (237) (44)
    (by decide) (by decide) (by decide) (ARow825part1) (by decide)
theorem ARow825 : checkA 825 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (825 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow825part0]
  decide
theorem RRow826part1 : blocks chiPrefix (fun q => (q : Int)) 826 794 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 826 794 34 24 827 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 826 770 827 (by decide)) (by decide)
theorem RRow826part0 : blocks chiPrefix (fun q => (q : Int)) 826 826 1 = (920 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 826 826 1 32 34 (917) (3) (920)
    (by decide) (by decide) (by decide) (RRow826part1) (by decide)
theorem RRow826 : checkR 826 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow826part0]
  decide
theorem ARow826part1 : blocks rTable aTable 826 794 35 = (237 : Int) := by
  exact blocks_piece rTable aTable 826 794 35 23 827 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 826 771 827 (by decide)) (by decide)
theorem ARow826part0 : blocks rTable aTable 826 826 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 826 826 2 32 35 (-193) (237) (44)
    (by decide) (by decide) (by decide) (ARow826part1) (by decide)
theorem ARow826 : checkA 826 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (826 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow826part0]
  decide
theorem RRow827part1 : blocks chiPrefix (fun q => (q : Int)) 827 795 34 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 827 795 34 24 828 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 827 771 828 (by decide)) (by decide)
theorem RRow827part0 : blocks chiPrefix (fun q => (q : Int)) 827 827 1 = (922 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 827 827 1 32 34 (918) (4) (922)
    (by decide) (by decide) (by decide) (RRow827part1) (by decide)
theorem RRow827 : checkR 827 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow827part0]
  decide
theorem ARow827part1 : blocks rTable aTable 827 795 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 827 795 35 23 828 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 827 772 828 (by decide)) (by decide)
theorem ARow827part0 : blocks rTable aTable 827 827 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 827 827 2 32 35 (-193) (239) (46)
    (by decide) (by decide) (by decide) (ARow827part1) (by decide)
theorem ARow827 : checkA 827 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (827 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow827part0]
  decide
theorem RRow828part1 : blocks chiPrefix (fun q => (q : Int)) 828 796 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 828 796 34 24 829 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 828 772 829 (by decide)) (by decide)
theorem RRow828part0 : blocks chiPrefix (fun q => (q : Int)) 828 828 1 = (922 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 828 828 1 32 34 (920) (2) (922)
    (by decide) (by decide) (by decide) (RRow828part1) (by decide)
theorem RRow828 : checkR 828 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow828part0]
  decide
theorem ARow828part1 : blocks rTable aTable 828 796 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 828 796 35 23 829 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 828 773 829 (by decide)) (by decide)
theorem ARow828part0 : blocks rTable aTable 828 828 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 828 828 2 32 35 (-193) (239) (46)
    (by decide) (by decide) (by decide) (ARow828part1) (by decide)
theorem ARow828 : checkA 828 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (828 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow828part0]
  decide
theorem RRow829part1 : blocks chiPrefix (fun q => (q : Int)) 829 797 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 829 797 34 24 830 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 829 773 830 (by decide)) (by decide)
theorem RRow829part0 : blocks chiPrefix (fun q => (q : Int)) 829 829 1 = (922 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 829 829 1 32 34 (921) (1) (922)
    (by decide) (by decide) (by decide) (RRow829part1) (by decide)
theorem RRow829 : checkR 829 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow829part0]
  decide
theorem ARow829part1 : blocks rTable aTable 829 797 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 829 797 35 23 830 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 829 774 830 (by decide)) (by decide)
theorem ARow829part0 : blocks rTable aTable 829 829 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 829 829 2 32 35 (-193) (239) (46)
    (by decide) (by decide) (by decide) (ARow829part1) (by decide)
theorem ARow829 : checkA 829 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (829 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow829part0]
  decide
theorem RRow830part1 : blocks chiPrefix (fun q => (q : Int)) 830 798 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 830 798 34 24 831 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 830 774 831 (by decide)) (by decide)
theorem RRow830part0 : blocks chiPrefix (fun q => (q : Int)) 830 830 1 = (922 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 830 830 1 32 34 (921) (1) (922)
    (by decide) (by decide) (by decide) (RRow830part1) (by decide)
theorem RRow830 : checkR 830 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow830part0]
  decide
theorem ARow830part1 : blocks rTable aTable 830 798 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 830 798 35 23 831 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 830 775 831 (by decide)) (by decide)
theorem ARow830part0 : blocks rTable aTable 830 830 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 830 830 2 32 35 (-193) (239) (46)
    (by decide) (by decide) (by decide) (ARow830part1) (by decide)
theorem ARow830 : checkA 830 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (830 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow830part0]
  decide
theorem RRow831part1 : blocks chiPrefix (fun q => (q : Int)) 831 799 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 831 799 34 24 832 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 831 775 832 (by decide)) (by decide)
theorem RRow831part0 : blocks chiPrefix (fun q => (q : Int)) 831 831 1 = (922 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 831 831 1 32 34 (923) (-1) (922)
    (by decide) (by decide) (by decide) (RRow831part1) (by decide)
theorem RRow831 : checkR 831 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow831part0]
  decide
theorem ARow831part1 : blocks rTable aTable 831 799 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 831 799 35 23 832 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 831 776 832 (by decide)) (by decide)
theorem ARow831part0 : blocks rTable aTable 831 831 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 831 831 2 32 35 (-193) (239) (46)
    (by decide) (by decide) (by decide) (ARow831part1) (by decide)
theorem ARow831 : checkA 831 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (831 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow831part0]
  decide
theorem RLow25single0 : (List.range' 800 1).all checkR = true := by
  change (checkR 800 && true) = true
  simp only [RRow800, Bool.true_and]
theorem RLow25prefix0 : (List.range' 800 1).all checkR = true := by
  exact RLow25single0
theorem RLow25single1 : (List.range' 801 1).all checkR = true := by
  change (checkR 801 && true) = true
  simp only [RRow801, Bool.true_and]
theorem RLow25prefix1 : (List.range' 800 2).all checkR = true := by
  exact range_all_combine checkR 800 1 1 RLow25prefix0 RLow25single1
theorem RLow25single2 : (List.range' 802 1).all checkR = true := by
  change (checkR 802 && true) = true
  simp only [RRow802, Bool.true_and]
theorem RLow25prefix2 : (List.range' 800 3).all checkR = true := by
  exact range_all_combine checkR 800 2 1 RLow25prefix1 RLow25single2
theorem RLow25single3 : (List.range' 803 1).all checkR = true := by
  change (checkR 803 && true) = true
  simp only [RRow803, Bool.true_and]
theorem RLow25prefix3 : (List.range' 800 4).all checkR = true := by
  exact range_all_combine checkR 800 3 1 RLow25prefix2 RLow25single3
theorem RLow25single4 : (List.range' 804 1).all checkR = true := by
  change (checkR 804 && true) = true
  simp only [RRow804, Bool.true_and]
theorem RLow25prefix4 : (List.range' 800 5).all checkR = true := by
  exact range_all_combine checkR 800 4 1 RLow25prefix3 RLow25single4
theorem RLow25single5 : (List.range' 805 1).all checkR = true := by
  change (checkR 805 && true) = true
  simp only [RRow805, Bool.true_and]
theorem RLow25prefix5 : (List.range' 800 6).all checkR = true := by
  exact range_all_combine checkR 800 5 1 RLow25prefix4 RLow25single5
theorem RLow25single6 : (List.range' 806 1).all checkR = true := by
  change (checkR 806 && true) = true
  simp only [RRow806, Bool.true_and]
theorem RLow25prefix6 : (List.range' 800 7).all checkR = true := by
  exact range_all_combine checkR 800 6 1 RLow25prefix5 RLow25single6
theorem RLow25single7 : (List.range' 807 1).all checkR = true := by
  change (checkR 807 && true) = true
  simp only [RRow807, Bool.true_and]
theorem RLow25prefix7 : (List.range' 800 8).all checkR = true := by
  exact range_all_combine checkR 800 7 1 RLow25prefix6 RLow25single7
theorem RLow25single8 : (List.range' 808 1).all checkR = true := by
  change (checkR 808 && true) = true
  simp only [RRow808, Bool.true_and]
theorem RLow25prefix8 : (List.range' 800 9).all checkR = true := by
  exact range_all_combine checkR 800 8 1 RLow25prefix7 RLow25single8
theorem RLow25single9 : (List.range' 809 1).all checkR = true := by
  change (checkR 809 && true) = true
  simp only [RRow809, Bool.true_and]
theorem RLow25prefix9 : (List.range' 800 10).all checkR = true := by
  exact range_all_combine checkR 800 9 1 RLow25prefix8 RLow25single9
theorem RLow25single10 : (List.range' 810 1).all checkR = true := by
  change (checkR 810 && true) = true
  simp only [RRow810, Bool.true_and]
theorem RLow25prefix10 : (List.range' 800 11).all checkR = true := by
  exact range_all_combine checkR 800 10 1 RLow25prefix9 RLow25single10
theorem RLow25single11 : (List.range' 811 1).all checkR = true := by
  change (checkR 811 && true) = true
  simp only [RRow811, Bool.true_and]
theorem RLow25prefix11 : (List.range' 800 12).all checkR = true := by
  exact range_all_combine checkR 800 11 1 RLow25prefix10 RLow25single11
theorem RLow25single12 : (List.range' 812 1).all checkR = true := by
  change (checkR 812 && true) = true
  simp only [RRow812, Bool.true_and]
theorem RLow25prefix12 : (List.range' 800 13).all checkR = true := by
  exact range_all_combine checkR 800 12 1 RLow25prefix11 RLow25single12
theorem RLow25single13 : (List.range' 813 1).all checkR = true := by
  change (checkR 813 && true) = true
  simp only [RRow813, Bool.true_and]
theorem RLow25prefix13 : (List.range' 800 14).all checkR = true := by
  exact range_all_combine checkR 800 13 1 RLow25prefix12 RLow25single13
theorem RLow25single14 : (List.range' 814 1).all checkR = true := by
  change (checkR 814 && true) = true
  simp only [RRow814, Bool.true_and]
theorem RLow25prefix14 : (List.range' 800 15).all checkR = true := by
  exact range_all_combine checkR 800 14 1 RLow25prefix13 RLow25single14
theorem RLow25single15 : (List.range' 815 1).all checkR = true := by
  change (checkR 815 && true) = true
  simp only [RRow815, Bool.true_and]
theorem RLow25prefix15 : (List.range' 800 16).all checkR = true := by
  exact range_all_combine checkR 800 15 1 RLow25prefix14 RLow25single15
theorem RLow25single16 : (List.range' 816 1).all checkR = true := by
  change (checkR 816 && true) = true
  simp only [RRow816, Bool.true_and]
theorem RLow25prefix16 : (List.range' 800 17).all checkR = true := by
  exact range_all_combine checkR 800 16 1 RLow25prefix15 RLow25single16
theorem RLow25single17 : (List.range' 817 1).all checkR = true := by
  change (checkR 817 && true) = true
  simp only [RRow817, Bool.true_and]
theorem RLow25prefix17 : (List.range' 800 18).all checkR = true := by
  exact range_all_combine checkR 800 17 1 RLow25prefix16 RLow25single17
theorem RLow25single18 : (List.range' 818 1).all checkR = true := by
  change (checkR 818 && true) = true
  simp only [RRow818, Bool.true_and]
theorem RLow25prefix18 : (List.range' 800 19).all checkR = true := by
  exact range_all_combine checkR 800 18 1 RLow25prefix17 RLow25single18
theorem RLow25single19 : (List.range' 819 1).all checkR = true := by
  change (checkR 819 && true) = true
  simp only [RRow819, Bool.true_and]
theorem RLow25prefix19 : (List.range' 800 20).all checkR = true := by
  exact range_all_combine checkR 800 19 1 RLow25prefix18 RLow25single19
theorem RLow25single20 : (List.range' 820 1).all checkR = true := by
  change (checkR 820 && true) = true
  simp only [RRow820, Bool.true_and]
theorem RLow25prefix20 : (List.range' 800 21).all checkR = true := by
  exact range_all_combine checkR 800 20 1 RLow25prefix19 RLow25single20
theorem RLow25single21 : (List.range' 821 1).all checkR = true := by
  change (checkR 821 && true) = true
  simp only [RRow821, Bool.true_and]
theorem RLow25prefix21 : (List.range' 800 22).all checkR = true := by
  exact range_all_combine checkR 800 21 1 RLow25prefix20 RLow25single21
theorem RLow25single22 : (List.range' 822 1).all checkR = true := by
  change (checkR 822 && true) = true
  simp only [RRow822, Bool.true_and]
theorem RLow25prefix22 : (List.range' 800 23).all checkR = true := by
  exact range_all_combine checkR 800 22 1 RLow25prefix21 RLow25single22
theorem RLow25single23 : (List.range' 823 1).all checkR = true := by
  change (checkR 823 && true) = true
  simp only [RRow823, Bool.true_and]
theorem RLow25prefix23 : (List.range' 800 24).all checkR = true := by
  exact range_all_combine checkR 800 23 1 RLow25prefix22 RLow25single23
theorem RLow25single24 : (List.range' 824 1).all checkR = true := by
  change (checkR 824 && true) = true
  simp only [RRow824, Bool.true_and]
theorem RLow25prefix24 : (List.range' 800 25).all checkR = true := by
  exact range_all_combine checkR 800 24 1 RLow25prefix23 RLow25single24
theorem RLow25single25 : (List.range' 825 1).all checkR = true := by
  change (checkR 825 && true) = true
  simp only [RRow825, Bool.true_and]
theorem RLow25prefix25 : (List.range' 800 26).all checkR = true := by
  exact range_all_combine checkR 800 25 1 RLow25prefix24 RLow25single25
theorem RLow25single26 : (List.range' 826 1).all checkR = true := by
  change (checkR 826 && true) = true
  simp only [RRow826, Bool.true_and]
theorem RLow25prefix26 : (List.range' 800 27).all checkR = true := by
  exact range_all_combine checkR 800 26 1 RLow25prefix25 RLow25single26
theorem RLow25single27 : (List.range' 827 1).all checkR = true := by
  change (checkR 827 && true) = true
  simp only [RRow827, Bool.true_and]
theorem RLow25prefix27 : (List.range' 800 28).all checkR = true := by
  exact range_all_combine checkR 800 27 1 RLow25prefix26 RLow25single27
theorem RLow25single28 : (List.range' 828 1).all checkR = true := by
  change (checkR 828 && true) = true
  simp only [RRow828, Bool.true_and]
theorem RLow25prefix28 : (List.range' 800 29).all checkR = true := by
  exact range_all_combine checkR 800 28 1 RLow25prefix27 RLow25single28
theorem RLow25single29 : (List.range' 829 1).all checkR = true := by
  change (checkR 829 && true) = true
  simp only [RRow829, Bool.true_and]
theorem RLow25prefix29 : (List.range' 800 30).all checkR = true := by
  exact range_all_combine checkR 800 29 1 RLow25prefix28 RLow25single29
theorem RLow25single30 : (List.range' 830 1).all checkR = true := by
  change (checkR 830 && true) = true
  simp only [RRow830, Bool.true_and]
theorem RLow25prefix30 : (List.range' 800 31).all checkR = true := by
  exact range_all_combine checkR 800 30 1 RLow25prefix29 RLow25single30
theorem RLow25single31 : (List.range' 831 1).all checkR = true := by
  change (checkR 831 && true) = true
  simp only [RRow831, Bool.true_and]
theorem RLow25prefix31 : (List.range' 800 32).all checkR = true := by
  exact range_all_combine checkR 800 31 1 RLow25prefix30 RLow25single31
theorem RLow25 : (List.range' 800 32).all checkR = true := RLow25prefix31
theorem ALow25single0 : (List.range' 800 1).all checkA = true := by
  change (checkA 800 && true) = true
  simp only [ARow800, Bool.true_and]
theorem ALow25prefix0 : (List.range' 800 1).all checkA = true := by
  exact ALow25single0
theorem ALow25single1 : (List.range' 801 1).all checkA = true := by
  change (checkA 801 && true) = true
  simp only [ARow801, Bool.true_and]
theorem ALow25prefix1 : (List.range' 800 2).all checkA = true := by
  exact range_all_combine checkA 800 1 1 ALow25prefix0 ALow25single1
theorem ALow25single2 : (List.range' 802 1).all checkA = true := by
  change (checkA 802 && true) = true
  simp only [ARow802, Bool.true_and]
theorem ALow25prefix2 : (List.range' 800 3).all checkA = true := by
  exact range_all_combine checkA 800 2 1 ALow25prefix1 ALow25single2
theorem ALow25single3 : (List.range' 803 1).all checkA = true := by
  change (checkA 803 && true) = true
  simp only [ARow803, Bool.true_and]
theorem ALow25prefix3 : (List.range' 800 4).all checkA = true := by
  exact range_all_combine checkA 800 3 1 ALow25prefix2 ALow25single3
theorem ALow25single4 : (List.range' 804 1).all checkA = true := by
  change (checkA 804 && true) = true
  simp only [ARow804, Bool.true_and]
theorem ALow25prefix4 : (List.range' 800 5).all checkA = true := by
  exact range_all_combine checkA 800 4 1 ALow25prefix3 ALow25single4
theorem ALow25single5 : (List.range' 805 1).all checkA = true := by
  change (checkA 805 && true) = true
  simp only [ARow805, Bool.true_and]
theorem ALow25prefix5 : (List.range' 800 6).all checkA = true := by
  exact range_all_combine checkA 800 5 1 ALow25prefix4 ALow25single5
theorem ALow25single6 : (List.range' 806 1).all checkA = true := by
  change (checkA 806 && true) = true
  simp only [ARow806, Bool.true_and]
theorem ALow25prefix6 : (List.range' 800 7).all checkA = true := by
  exact range_all_combine checkA 800 6 1 ALow25prefix5 ALow25single6
theorem ALow25single7 : (List.range' 807 1).all checkA = true := by
  change (checkA 807 && true) = true
  simp only [ARow807, Bool.true_and]
theorem ALow25prefix7 : (List.range' 800 8).all checkA = true := by
  exact range_all_combine checkA 800 7 1 ALow25prefix6 ALow25single7
theorem ALow25single8 : (List.range' 808 1).all checkA = true := by
  change (checkA 808 && true) = true
  simp only [ARow808, Bool.true_and]
theorem ALow25prefix8 : (List.range' 800 9).all checkA = true := by
  exact range_all_combine checkA 800 8 1 ALow25prefix7 ALow25single8
theorem ALow25single9 : (List.range' 809 1).all checkA = true := by
  change (checkA 809 && true) = true
  simp only [ARow809, Bool.true_and]
theorem ALow25prefix9 : (List.range' 800 10).all checkA = true := by
  exact range_all_combine checkA 800 9 1 ALow25prefix8 ALow25single9
theorem ALow25single10 : (List.range' 810 1).all checkA = true := by
  change (checkA 810 && true) = true
  simp only [ARow810, Bool.true_and]
theorem ALow25prefix10 : (List.range' 800 11).all checkA = true := by
  exact range_all_combine checkA 800 10 1 ALow25prefix9 ALow25single10
theorem ALow25single11 : (List.range' 811 1).all checkA = true := by
  change (checkA 811 && true) = true
  simp only [ARow811, Bool.true_and]
theorem ALow25prefix11 : (List.range' 800 12).all checkA = true := by
  exact range_all_combine checkA 800 11 1 ALow25prefix10 ALow25single11
theorem ALow25single12 : (List.range' 812 1).all checkA = true := by
  change (checkA 812 && true) = true
  simp only [ARow812, Bool.true_and]
theorem ALow25prefix12 : (List.range' 800 13).all checkA = true := by
  exact range_all_combine checkA 800 12 1 ALow25prefix11 ALow25single12
theorem ALow25single13 : (List.range' 813 1).all checkA = true := by
  change (checkA 813 && true) = true
  simp only [ARow813, Bool.true_and]
theorem ALow25prefix13 : (List.range' 800 14).all checkA = true := by
  exact range_all_combine checkA 800 13 1 ALow25prefix12 ALow25single13
theorem ALow25single14 : (List.range' 814 1).all checkA = true := by
  change (checkA 814 && true) = true
  simp only [ARow814, Bool.true_and]
theorem ALow25prefix14 : (List.range' 800 15).all checkA = true := by
  exact range_all_combine checkA 800 14 1 ALow25prefix13 ALow25single14
theorem ALow25single15 : (List.range' 815 1).all checkA = true := by
  change (checkA 815 && true) = true
  simp only [ARow815, Bool.true_and]
theorem ALow25prefix15 : (List.range' 800 16).all checkA = true := by
  exact range_all_combine checkA 800 15 1 ALow25prefix14 ALow25single15
theorem ALow25single16 : (List.range' 816 1).all checkA = true := by
  change (checkA 816 && true) = true
  simp only [ARow816, Bool.true_and]
theorem ALow25prefix16 : (List.range' 800 17).all checkA = true := by
  exact range_all_combine checkA 800 16 1 ALow25prefix15 ALow25single16
theorem ALow25single17 : (List.range' 817 1).all checkA = true := by
  change (checkA 817 && true) = true
  simp only [ARow817, Bool.true_and]
theorem ALow25prefix17 : (List.range' 800 18).all checkA = true := by
  exact range_all_combine checkA 800 17 1 ALow25prefix16 ALow25single17
theorem ALow25single18 : (List.range' 818 1).all checkA = true := by
  change (checkA 818 && true) = true
  simp only [ARow818, Bool.true_and]
theorem ALow25prefix18 : (List.range' 800 19).all checkA = true := by
  exact range_all_combine checkA 800 18 1 ALow25prefix17 ALow25single18
theorem ALow25single19 : (List.range' 819 1).all checkA = true := by
  change (checkA 819 && true) = true
  simp only [ARow819, Bool.true_and]
theorem ALow25prefix19 : (List.range' 800 20).all checkA = true := by
  exact range_all_combine checkA 800 19 1 ALow25prefix18 ALow25single19
theorem ALow25single20 : (List.range' 820 1).all checkA = true := by
  change (checkA 820 && true) = true
  simp only [ARow820, Bool.true_and]
theorem ALow25prefix20 : (List.range' 800 21).all checkA = true := by
  exact range_all_combine checkA 800 20 1 ALow25prefix19 ALow25single20
theorem ALow25single21 : (List.range' 821 1).all checkA = true := by
  change (checkA 821 && true) = true
  simp only [ARow821, Bool.true_and]
theorem ALow25prefix21 : (List.range' 800 22).all checkA = true := by
  exact range_all_combine checkA 800 21 1 ALow25prefix20 ALow25single21
theorem ALow25single22 : (List.range' 822 1).all checkA = true := by
  change (checkA 822 && true) = true
  simp only [ARow822, Bool.true_and]
theorem ALow25prefix22 : (List.range' 800 23).all checkA = true := by
  exact range_all_combine checkA 800 22 1 ALow25prefix21 ALow25single22
theorem ALow25single23 : (List.range' 823 1).all checkA = true := by
  change (checkA 823 && true) = true
  simp only [ARow823, Bool.true_and]
theorem ALow25prefix23 : (List.range' 800 24).all checkA = true := by
  exact range_all_combine checkA 800 23 1 ALow25prefix22 ALow25single23
theorem ALow25single24 : (List.range' 824 1).all checkA = true := by
  change (checkA 824 && true) = true
  simp only [ARow824, Bool.true_and]
theorem ALow25prefix24 : (List.range' 800 25).all checkA = true := by
  exact range_all_combine checkA 800 24 1 ALow25prefix23 ALow25single24
theorem ALow25single25 : (List.range' 825 1).all checkA = true := by
  change (checkA 825 && true) = true
  simp only [ARow825, Bool.true_and]
theorem ALow25prefix25 : (List.range' 800 26).all checkA = true := by
  exact range_all_combine checkA 800 25 1 ALow25prefix24 ALow25single25
theorem ALow25single26 : (List.range' 826 1).all checkA = true := by
  change (checkA 826 && true) = true
  simp only [ARow826, Bool.true_and]
theorem ALow25prefix26 : (List.range' 800 27).all checkA = true := by
  exact range_all_combine checkA 800 26 1 ALow25prefix25 ALow25single26
theorem ALow25single27 : (List.range' 827 1).all checkA = true := by
  change (checkA 827 && true) = true
  simp only [ARow827, Bool.true_and]
theorem ALow25prefix27 : (List.range' 800 28).all checkA = true := by
  exact range_all_combine checkA 800 27 1 ALow25prefix26 ALow25single27
theorem ALow25single28 : (List.range' 828 1).all checkA = true := by
  change (checkA 828 && true) = true
  simp only [ARow828, Bool.true_and]
theorem ALow25prefix28 : (List.range' 800 29).all checkA = true := by
  exact range_all_combine checkA 800 28 1 ALow25prefix27 ALow25single28
theorem ALow25single29 : (List.range' 829 1).all checkA = true := by
  change (checkA 829 && true) = true
  simp only [ARow829, Bool.true_and]
theorem ALow25prefix29 : (List.range' 800 30).all checkA = true := by
  exact range_all_combine checkA 800 29 1 ALow25prefix28 ALow25single29
theorem ALow25single30 : (List.range' 830 1).all checkA = true := by
  change (checkA 830 && true) = true
  simp only [ARow830, Bool.true_and]
theorem ALow25prefix30 : (List.range' 800 31).all checkA = true := by
  exact range_all_combine checkA 800 30 1 ALow25prefix29 ALow25single30
theorem ALow25single31 : (List.range' 831 1).all checkA = true := by
  change (checkA 831 && true) = true
  simp only [ARow831, Bool.true_and]
theorem ALow25prefix31 : (List.range' 800 32).all checkA = true := by
  exact range_all_combine checkA 800 31 1 ALow25prefix30 ALow25single31
theorem ALow25 : (List.range' 800 32).all checkA = true := ALow25prefix31
end SunIdealNumeric

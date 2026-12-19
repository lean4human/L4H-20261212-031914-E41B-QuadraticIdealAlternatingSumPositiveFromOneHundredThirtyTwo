import IdealNumericParts
namespace SunIdealNumeric
theorem RRow832part1 : blocks chiPrefix (fun q => (q : Int)) 832 800 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 832 800 34 24 833 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 832 776 833 (by decide)) (by decide)
theorem RRow832part0 : blocks chiPrefix (fun q => (q : Int)) 832 832 1 = (922 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 832 832 1 32 34 (923) (-1) (922)
    (by decide) (by decide) (by decide) (RRow832part1) (by decide)
theorem RRow832 : checkR 832 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow832part0]
  decide
theorem ARow832part1 : blocks rTable aTable 832 800 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 832 800 35 23 833 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 832 777 833 (by decide)) (by decide)
theorem ARow832part0 : blocks rTable aTable 832 832 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 832 832 2 32 35 (-193) (239) (46)
    (by decide) (by decide) (by decide) (ARow832part1) (by decide)
theorem ARow832 : checkA 832 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (832 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow832part0]
  decide
theorem RRow833part1 : blocks chiPrefix (fun q => (q : Int)) 833 801 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 833 801 34 24 834 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 833 777 834 (by decide)) (by decide)
theorem RRow833part0 : blocks chiPrefix (fun q => (q : Int)) 833 833 1 = (924 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 833 833 1 32 34 (924) (0) (924)
    (by decide) (by decide) (by decide) (RRow833part1) (by decide)
theorem RRow833 : checkR 833 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow833part0]
  decide
theorem ARow833part1 : blocks rTable aTable 833 801 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 833 801 35 23 834 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 833 778 834 (by decide)) (by decide)
theorem ARow833part0 : blocks rTable aTable 833 833 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 833 833 2 32 35 (-195) (239) (44)
    (by decide) (by decide) (by decide) (ARow833part1) (by decide)
theorem ARow833 : checkA 833 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (833 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow833part0]
  decide
theorem RRow834part1 : blocks chiPrefix (fun q => (q : Int)) 834 802 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 834 802 34 24 835 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 834 778 835 (by decide)) (by decide)
theorem RRow834part0 : blocks chiPrefix (fun q => (q : Int)) 834 834 1 = (928 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 834 834 1 32 34 (926) (2) (928)
    (by decide) (by decide) (by decide) (RRow834part1) (by decide)
theorem RRow834 : checkR 834 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow834part0]
  decide
theorem ARow834part1 : blocks rTable aTable 834 802 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 834 802 35 23 835 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 834 779 835 (by decide)) (by decide)
theorem ARow834part0 : blocks rTable aTable 834 834 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 834 834 2 32 35 (-191) (239) (48)
    (by decide) (by decide) (by decide) (ARow834part1) (by decide)
theorem ARow834 : checkA 834 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (834 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow834part0]
  decide
theorem RRow835part1 : blocks chiPrefix (fun q => (q : Int)) 835 803 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 835 803 34 24 836 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 835 779 836 (by decide)) (by decide)
theorem RRow835part0 : blocks chiPrefix (fun q => (q : Int)) 835 835 1 = (928 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 835 835 1 32 34 (926) (2) (928)
    (by decide) (by decide) (by decide) (RRow835part1) (by decide)
theorem RRow835 : checkR 835 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow835part0]
  decide
theorem ARow835part1 : blocks rTable aTable 835 803 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 835 803 35 23 836 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 835 780 836 (by decide)) (by decide)
theorem ARow835part0 : blocks rTable aTable 835 835 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 835 835 2 32 35 (-191) (239) (48)
    (by decide) (by decide) (by decide) (ARow835part1) (by decide)
theorem ARow835 : checkA 835 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (835 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow835part0]
  decide
theorem RRow836part1 : blocks chiPrefix (fun q => (q : Int)) 836 804 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 836 804 34 24 837 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 836 780 837 (by decide)) (by decide)
theorem RRow836part0 : blocks chiPrefix (fun q => (q : Int)) 836 836 1 = (932 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 836 836 1 32 34 (929) (3) (932)
    (by decide) (by decide) (by decide) (RRow836part1) (by decide)
theorem RRow836 : checkR 836 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow836part0]
  decide
theorem ARow836part1 : blocks rTable aTable 836 804 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 836 804 35 23 837 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 836 781 837 (by decide)) (by decide)
theorem ARow836part0 : blocks rTable aTable 836 836 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 836 836 2 32 35 (-195) (239) (44)
    (by decide) (by decide) (by decide) (ARow836part1) (by decide)
theorem ARow836 : checkA 836 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (836 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow836part0]
  decide
theorem RRow837part1 : blocks chiPrefix (fun q => (q : Int)) 837 805 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 837 805 34 24 838 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 837 781 838 (by decide)) (by decide)
theorem RRow837part0 : blocks chiPrefix (fun q => (q : Int)) 837 837 1 = (932 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 837 837 1 32 34 (932) (0) (932)
    (by decide) (by decide) (by decide) (RRow837part1) (by decide)
theorem RRow837 : checkR 837 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow837part0]
  decide
theorem ARow837part1 : blocks rTable aTable 837 805 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 837 805 35 23 838 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 837 782 838 (by decide)) (by decide)
theorem ARow837part0 : blocks rTable aTable 837 837 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 837 837 2 32 35 (-195) (239) (44)
    (by decide) (by decide) (by decide) (ARow837part1) (by decide)
theorem ARow837 : checkA 837 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (837 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow837part0]
  decide
theorem RRow838part1 : blocks chiPrefix (fun q => (q : Int)) 838 806 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 838 806 34 24 839 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 838 782 839 (by decide)) (by decide)
theorem RRow838part0 : blocks chiPrefix (fun q => (q : Int)) 838 838 1 = (934 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 838 838 1 32 34 (933) (1) (934)
    (by decide) (by decide) (by decide) (RRow838part1) (by decide)
theorem RRow838 : checkR 838 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow838part0]
  decide
theorem ARow838part1 : blocks rTable aTable 838 806 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 838 806 35 23 839 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 838 783 839 (by decide)) (by decide)
theorem ARow838part0 : blocks rTable aTable 838 838 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 838 838 2 32 35 (-197) (239) (42)
    (by decide) (by decide) (by decide) (ARow838part1) (by decide)
theorem ARow838 : checkA 838 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (838 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow838part0]
  decide
theorem RRow839part1 : blocks chiPrefix (fun q => (q : Int)) 839 807 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 839 807 34 24 840 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 839 783 840 (by decide)) (by decide)
theorem RRow839part0 : blocks chiPrefix (fun q => (q : Int)) 839 839 1 = (934 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 839 839 1 32 34 (934) (0) (934)
    (by decide) (by decide) (by decide) (RRow839part1) (by decide)
theorem RRow839 : checkR 839 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow839part0]
  decide
theorem ARow839part1 : blocks rTable aTable 839 807 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 839 807 35 23 840 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 839 784 840 (by decide)) (by decide)
theorem ARow839part0 : blocks rTable aTable 839 839 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 839 839 2 32 35 (-197) (239) (42)
    (by decide) (by decide) (by decide) (ARow839part1) (by decide)
theorem ARow839 : checkA 839 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (839 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow839part0]
  decide
theorem RRow840part1 : blocks chiPrefix (fun q => (q : Int)) 840 808 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 840 808 34 24 841 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 840 784 841 (by decide)) (by decide)
theorem RRow840part0 : blocks chiPrefix (fun q => (q : Int)) 840 840 1 = (934 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 840 840 1 32 34 (932) (2) (934)
    (by decide) (by decide) (by decide) (RRow840part1) (by decide)
theorem RRow840 : checkR 840 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow840part0]
  decide
theorem ARow840part1 : blocks rTable aTable 840 808 36 = (239 : Int) := by
  exact blocks_piece rTable aTable 840 808 36 23 841 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 840 785 841 (by decide)) (by decide)
theorem ARow840part0 : blocks rTable aTable 840 840 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 840 840 2 32 36 (-197) (239) (42)
    (by decide) (by decide) (by decide) (ARow840part1) (by decide)
theorem ARow840 : checkA 840 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (840 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow840part0]
  decide
theorem RRow841part1 : blocks chiPrefix (fun q => (q : Int)) 841 809 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 841 809 33 25 842 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 841 784 842 (by decide)) (by decide)
theorem RRow841part0 : blocks chiPrefix (fun q => (q : Int)) 841 841 1 = (935 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 841 841 1 32 33 (907) (28) (935)
    (by decide) (by decide) (by decide) (RRow841part1) (by decide)
theorem RRow841 : checkR 841 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow841part0]
  decide
theorem ARow841part1 : blocks rTable aTable 841 809 34 = (234 : Int) := by
  exact blocks_piece rTable aTable 841 809 34 24 842 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 841 785 842 (by decide)) (by decide)
theorem ARow841part0 : blocks rTable aTable 841 841 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 841 841 2 32 34 (-191) (234) (43)
    (by decide) (by decide) (by decide) (ARow841part1) (by decide)
theorem ARow841 : checkA 841 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (841 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow841part0]
  decide
theorem RRow842part1 : blocks chiPrefix (fun q => (q : Int)) 842 810 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 842 810 33 25 843 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 842 785 843 (by decide)) (by decide)
theorem RRow842part0 : blocks chiPrefix (fun q => (q : Int)) 842 842 1 = (935 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 842 842 1 32 33 (908) (27) (935)
    (by decide) (by decide) (by decide) (RRow842part1) (by decide)
theorem RRow842 : checkR 842 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow842part0]
  decide
theorem ARow842part1 : blocks rTable aTable 842 810 34 = (234 : Int) := by
  exact blocks_piece rTable aTable 842 810 34 24 843 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 842 786 843 (by decide)) (by decide)
theorem ARow842part0 : blocks rTable aTable 842 842 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 842 842 2 32 34 (-191) (234) (43)
    (by decide) (by decide) (by decide) (ARow842part1) (by decide)
theorem ARow842 : checkA 842 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (842 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow842part0]
  decide
theorem RRow843part1 : blocks chiPrefix (fun q => (q : Int)) 843 811 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 843 811 33 25 844 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 843 786 844 (by decide)) (by decide)
theorem RRow843part0 : blocks chiPrefix (fun q => (q : Int)) 843 843 1 = (939 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 843 843 1 32 33 (910) (29) (939)
    (by decide) (by decide) (by decide) (RRow843part1) (by decide)
theorem RRow843 : checkR 843 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow843part0]
  decide
theorem ARow843part1 : blocks rTable aTable 843 811 34 = (234 : Int) := by
  exact blocks_piece rTable aTable 843 811 34 24 844 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 843 787 844 (by decide)) (by decide)
theorem ARow843part0 : blocks rTable aTable 843 843 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 843 843 2 32 34 (-195) (234) (39)
    (by decide) (by decide) (by decide) (ARow843part1) (by decide)
theorem ARow843 : checkA 843 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (843 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow843part0]
  decide
theorem RRow844part1 : blocks chiPrefix (fun q => (q : Int)) 844 812 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 844 812 33 25 845 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 844 787 845 (by decide)) (by decide)
theorem RRow844part0 : blocks chiPrefix (fun q => (q : Int)) 844 844 1 = (941 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 844 844 1 32 33 (911) (30) (941)
    (by decide) (by decide) (by decide) (RRow844part1) (by decide)
theorem RRow844 : checkR 844 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow844part0]
  decide
theorem ARow844part1 : blocks rTable aTable 844 812 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 844 812 34 24 845 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 844 788 845 (by decide)) (by decide)
theorem ARow844part0 : blocks rTable aTable 844 844 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 844 844 2 32 34 (-195) (236) (41)
    (by decide) (by decide) (by decide) (ARow844part1) (by decide)
theorem ARow844 : checkA 844 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (844 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow844part0]
  decide
theorem RRow845part1 : blocks chiPrefix (fun q => (q : Int)) 845 813 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 845 813 33 25 846 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 845 788 846 (by decide)) (by decide)
theorem RRow845part0 : blocks chiPrefix (fun q => (q : Int)) 845 845 1 = (941 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 845 845 1 32 33 (910) (31) (941)
    (by decide) (by decide) (by decide) (RRow845part1) (by decide)
theorem RRow845 : checkR 845 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow845part0]
  decide
theorem ARow845part1 : blocks rTable aTable 845 813 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 845 813 34 24 846 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 845 789 846 (by decide)) (by decide)
theorem ARow845part0 : blocks rTable aTable 845 845 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 845 845 2 32 34 (-195) (236) (41)
    (by decide) (by decide) (by decide) (ARow845part1) (by decide)
theorem ARow845 : checkA 845 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (845 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow845part0]
  decide
theorem RRow846part1 : blocks chiPrefix (fun q => (q : Int)) 846 814 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 846 814 33 25 847 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 846 789 847 (by decide)) (by decide)
theorem RRow846part0 : blocks chiPrefix (fun q => (q : Int)) 846 846 1 = (941 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 846 846 1 32 33 (913) (28) (941)
    (by decide) (by decide) (by decide) (RRow846part1) (by decide)
theorem RRow846 : checkR 846 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow846part0]
  decide
theorem ARow846part1 : blocks rTable aTable 846 814 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 846 814 34 24 847 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 846 790 847 (by decide)) (by decide)
theorem ARow846part0 : blocks rTable aTable 846 846 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 846 846 2 32 34 (-195) (236) (41)
    (by decide) (by decide) (by decide) (ARow846part1) (by decide)
theorem ARow846 : checkA 846 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (846 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow846part0]
  decide
theorem RRow847part1 : blocks chiPrefix (fun q => (q : Int)) 847 815 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 847 815 33 25 848 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 847 790 848 (by decide)) (by decide)
theorem RRow847part0 : blocks chiPrefix (fun q => (q : Int)) 847 847 1 = (941 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 847 847 1 32 33 (914) (27) (941)
    (by decide) (by decide) (by decide) (RRow847part1) (by decide)
theorem RRow847 : checkR 847 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow847part0]
  decide
theorem ARow847part1 : blocks rTable aTable 847 815 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 847 815 34 24 848 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 847 791 848 (by decide)) (by decide)
theorem ARow847part0 : blocks rTable aTable 847 847 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 847 847 2 32 34 (-195) (236) (41)
    (by decide) (by decide) (by decide) (ARow847part1) (by decide)
theorem ARow847 : checkA 847 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (847 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow847part0]
  decide
theorem RRow848part1 : blocks chiPrefix (fun q => (q : Int)) 848 816 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 848 816 33 25 849 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 848 791 849 (by decide)) (by decide)
theorem RRow848part0 : blocks chiPrefix (fun q => (q : Int)) 848 848 1 = (941 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 848 848 1 32 33 (915) (26) (941)
    (by decide) (by decide) (by decide) (RRow848part1) (by decide)
theorem RRow848 : checkR 848 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow848part0]
  decide
theorem ARow848part1 : blocks rTable aTable 848 816 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 848 816 34 24 849 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 848 792 849 (by decide)) (by decide)
theorem ARow848part0 : blocks rTable aTable 848 848 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 848 848 2 32 34 (-195) (236) (41)
    (by decide) (by decide) (by decide) (ARow848part1) (by decide)
theorem ARow848 : checkA 848 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (848 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow848part0]
  decide
theorem RRow849part1 : blocks chiPrefix (fun q => (q : Int)) 849 817 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 849 817 33 25 850 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 849 792 850 (by decide)) (by decide)
theorem RRow849part0 : blocks chiPrefix (fun q => (q : Int)) 849 849 1 = (945 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 849 849 1 32 33 (917) (28) (945)
    (by decide) (by decide) (by decide) (RRow849part1) (by decide)
theorem RRow849 : checkR 849 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow849part0]
  decide
theorem ARow849part1 : blocks rTable aTable 849 817 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 849 817 34 24 850 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 849 793 850 (by decide)) (by decide)
theorem ARow849part0 : blocks rTable aTable 849 849 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 849 849 2 32 34 (-199) (236) (37)
    (by decide) (by decide) (by decide) (ARow849part1) (by decide)
theorem ARow849 : checkA 849 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (849 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow849part0]
  decide
theorem RRow850part1 : blocks chiPrefix (fun q => (q : Int)) 850 818 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 850 818 33 25 851 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 850 793 851 (by decide)) (by decide)
theorem RRow850part0 : blocks chiPrefix (fun q => (q : Int)) 850 850 1 = (947 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 850 850 1 32 33 (919) (28) (947)
    (by decide) (by decide) (by decide) (RRow850part1) (by decide)
theorem RRow850 : checkR 850 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow850part0]
  decide
theorem ARow850part1 : blocks rTable aTable 850 818 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 850 818 35 24 851 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 850 794 851 (by decide)) (by decide)
theorem ARow850part0 : blocks rTable aTable 850 850 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 850 850 2 32 35 (-201) (240) (39)
    (by decide) (by decide) (by decide) (ARow850part1) (by decide)
theorem ARow850 : checkA 850 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (850 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow850part0]
  decide
theorem RRow851part1 : blocks chiPrefix (fun q => (q : Int)) 851 819 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 851 819 33 25 852 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 851 794 852 (by decide)) (by decide)
theorem RRow851part0 : blocks chiPrefix (fun q => (q : Int)) 851 851 1 = (947 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 851 851 1 32 33 (919) (28) (947)
    (by decide) (by decide) (by decide) (RRow851part1) (by decide)
theorem RRow851 : checkR 851 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow851part0]
  decide
theorem ARow851part1 : blocks rTable aTable 851 819 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 851 819 35 24 852 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 851 795 852 (by decide)) (by decide)
theorem ARow851part0 : blocks rTable aTable 851 851 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 851 851 2 32 35 (-201) (240) (39)
    (by decide) (by decide) (by decide) (ARow851part1) (by decide)
theorem ARow851 : checkA 851 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (851 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow851part0]
  decide
theorem RRow852part1 : blocks chiPrefix (fun q => (q : Int)) 852 820 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 852 820 33 25 853 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 852 795 853 (by decide)) (by decide)
theorem RRow852part0 : blocks chiPrefix (fun q => (q : Int)) 852 852 1 = (947 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 852 852 1 32 33 (921) (26) (947)
    (by decide) (by decide) (by decide) (RRow852part1) (by decide)
theorem RRow852 : checkR 852 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow852part0]
  decide
theorem ARow852part1 : blocks rTable aTable 852 820 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 852 820 35 24 853 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 852 796 853 (by decide)) (by decide)
theorem ARow852part0 : blocks rTable aTable 852 852 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 852 852 2 32 35 (-201) (240) (39)
    (by decide) (by decide) (by decide) (ARow852part1) (by decide)
theorem ARow852 : checkA 852 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (852 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow852part0]
  decide
theorem RRow853part1 : blocks chiPrefix (fun q => (q : Int)) 853 821 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 853 821 33 25 854 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 853 796 854 (by decide)) (by decide)
theorem RRow853part0 : blocks chiPrefix (fun q => (q : Int)) 853 853 1 = (947 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 853 853 1 32 33 (922) (25) (947)
    (by decide) (by decide) (by decide) (RRow853part1) (by decide)
theorem RRow853 : checkR 853 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow853part0]
  decide
theorem ARow853part1 : blocks rTable aTable 853 821 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 853 821 35 24 854 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 853 797 854 (by decide)) (by decide)
theorem ARow853part0 : blocks rTable aTable 853 853 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 853 853 2 32 35 (-201) (240) (39)
    (by decide) (by decide) (by decide) (ARow853part1) (by decide)
theorem ARow853 : checkA 853 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (853 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow853part0]
  decide
theorem RRow854part1 : blocks chiPrefix (fun q => (q : Int)) 854 822 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 854 822 33 25 855 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 854 797 855 (by decide)) (by decide)
theorem RRow854part0 : blocks chiPrefix (fun q => (q : Int)) 854 854 1 = (947 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 854 854 1 32 33 (922) (25) (947)
    (by decide) (by decide) (by decide) (RRow854part1) (by decide)
theorem RRow854 : checkR 854 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow854part0]
  decide
theorem ARow854part1 : blocks rTable aTable 854 822 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 854 822 35 24 855 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 854 798 855 (by decide)) (by decide)
theorem ARow854part0 : blocks rTable aTable 854 854 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 854 854 2 32 35 (-201) (240) (39)
    (by decide) (by decide) (by decide) (ARow854part1) (by decide)
theorem ARow854 : checkA 854 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (854 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow854part0]
  decide
theorem RRow855part1 : blocks chiPrefix (fun q => (q : Int)) 855 823 33 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 855 823 33 25 856 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 855 798 856 (by decide)) (by decide)
theorem RRow855part0 : blocks chiPrefix (fun q => (q : Int)) 855 855 1 = (947 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 855 855 1 32 33 (924) (23) (947)
    (by decide) (by decide) (by decide) (RRow855part1) (by decide)
theorem RRow855 : checkR 855 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow855part0]
  decide
theorem ARow855part1 : blocks rTable aTable 855 823 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 855 823 35 24 856 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 855 799 856 (by decide)) (by decide)
theorem ARow855part0 : blocks rTable aTable 855 855 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 855 855 2 32 35 (-201) (240) (39)
    (by decide) (by decide) (by decide) (ARow855part1) (by decide)
theorem ARow855 : checkA 855 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (855 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow855part0]
  decide
theorem RRow856part1 : blocks chiPrefix (fun q => (q : Int)) 856 824 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 856 824 33 25 857 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 856 799 857 (by decide)) (by decide)
theorem RRow856part0 : blocks chiPrefix (fun q => (q : Int)) 856 856 1 = (949 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 856 856 1 32 33 (925) (24) (949)
    (by decide) (by decide) (by decide) (RRow856part1) (by decide)
theorem RRow856 : checkR 856 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow856part0]
  decide
theorem ARow856part1 : blocks rTable aTable 856 824 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 856 824 35 24 857 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 856 800 857 (by decide)) (by decide)
theorem ARow856part0 : blocks rTable aTable 856 856 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 856 856 2 32 35 (-203) (240) (37)
    (by decide) (by decide) (by decide) (ARow856part1) (by decide)
theorem ARow856 : checkA 856 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (856 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow856part0]
  decide
theorem RRow857part1 : blocks chiPrefix (fun q => (q : Int)) 857 825 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 857 825 33 25 858 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 857 800 858 (by decide)) (by decide)
theorem RRow857part0 : blocks chiPrefix (fun q => (q : Int)) 857 857 1 = (951 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 857 857 1 32 33 (926) (25) (951)
    (by decide) (by decide) (by decide) (RRow857part1) (by decide)
theorem RRow857 : checkR 857 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow857part0]
  decide
theorem ARow857part1 : blocks rTable aTable 857 825 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 857 825 35 24 858 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 857 801 858 (by decide)) (by decide)
theorem ARow857part0 : blocks rTable aTable 857 857 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 857 857 2 32 35 (-203) (242) (39)
    (by decide) (by decide) (by decide) (ARow857part1) (by decide)
theorem ARow857 : checkA 857 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (857 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow857part0]
  decide
theorem RRow858part1 : blocks chiPrefix (fun q => (q : Int)) 858 826 34 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 858 826 34 25 859 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 858 801 859 (by decide)) (by decide)
theorem RRow858part0 : blocks chiPrefix (fun q => (q : Int)) 858 858 1 = (951 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 858 858 1 32 34 (954) (-3) (951)
    (by decide) (by decide) (by decide) (RRow858part1) (by decide)
theorem RRow858 : checkR 858 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow858part0]
  decide
theorem ARow858part1 : blocks rTable aTable 858 826 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 858 826 35 24 859 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 858 802 859 (by decide)) (by decide)
theorem ARow858part0 : blocks rTable aTable 858 858 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 858 858 2 32 35 (-203) (242) (39)
    (by decide) (by decide) (by decide) (ARow858part1) (by decide)
theorem ARow858 : checkA 858 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (858 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow858part0]
  decide
theorem RRow859part1 : blocks chiPrefix (fun q => (q : Int)) 859 827 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 859 827 34 25 860 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 859 802 860 (by decide)) (by decide)
theorem RRow859part0 : blocks chiPrefix (fun q => (q : Int)) 859 859 1 = (953 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 859 859 1 32 34 (955) (-2) (953)
    (by decide) (by decide) (by decide) (RRow859part1) (by decide)
theorem RRow859 : checkR 859 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow859part0]
  decide
theorem ARow859part1 : blocks rTable aTable 859 827 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 859 827 35 24 860 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 859 803 860 (by decide)) (by decide)
theorem ARow859part0 : blocks rTable aTable 859 859 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 859 859 2 32 35 (-203) (244) (41)
    (by decide) (by decide) (by decide) (ARow859part1) (by decide)
theorem ARow859 : checkA 859 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (859 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow859part0]
  decide
theorem RRow860part1 : blocks chiPrefix (fun q => (q : Int)) 860 828 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 860 828 34 25 861 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 860 803 861 (by decide)) (by decide)
theorem RRow860part0 : blocks chiPrefix (fun q => (q : Int)) 860 860 1 = (953 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 860 860 1 32 34 (955) (-2) (953)
    (by decide) (by decide) (by decide) (RRow860part1) (by decide)
theorem RRow860 : checkR 860 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow860part0]
  decide
theorem ARow860part1 : blocks rTable aTable 860 828 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 860 828 35 24 861 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 860 804 861 (by decide)) (by decide)
theorem ARow860part0 : blocks rTable aTable 860 860 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 860 860 2 32 35 (-203) (244) (41)
    (by decide) (by decide) (by decide) (ARow860part1) (by decide)
theorem ARow860 : checkA 860 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (860 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow860part0]
  decide
theorem RRow861part1 : blocks chiPrefix (fun q => (q : Int)) 861 829 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 861 829 34 25 862 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 861 804 862 (by decide)) (by decide)
theorem RRow861part0 : blocks chiPrefix (fun q => (q : Int)) 861 861 1 = (953 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 861 861 1 32 34 (955) (-2) (953)
    (by decide) (by decide) (by decide) (RRow861part1) (by decide)
theorem RRow861 : checkR 861 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow861part0]
  decide
theorem ARow861part1 : blocks rTable aTable 861 829 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 861 829 35 24 862 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 861 805 862 (by decide)) (by decide)
theorem ARow861part0 : blocks rTable aTable 861 861 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 861 861 2 32 35 (-203) (244) (41)
    (by decide) (by decide) (by decide) (ARow861part1) (by decide)
theorem ARow861 : checkA 861 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (861 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow861part0]
  decide
theorem RRow862part1 : blocks chiPrefix (fun q => (q : Int)) 862 830 34 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 862 830 34 25 863 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 862 805 863 (by decide)) (by decide)
theorem RRow862part0 : blocks chiPrefix (fun q => (q : Int)) 862 862 1 = (953 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 862 862 1 32 34 (956) (-3) (953)
    (by decide) (by decide) (by decide) (RRow862part1) (by decide)
theorem RRow862 : checkR 862 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow862part0]
  decide
theorem ARow862part1 : blocks rTable aTable 862 830 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 862 830 35 24 863 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 862 806 863 (by decide)) (by decide)
theorem ARow862part0 : blocks rTable aTable 862 862 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 862 862 2 32 35 (-203) (244) (41)
    (by decide) (by decide) (by decide) (ARow862part1) (by decide)
theorem ARow862 : checkA 862 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (862 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow862part0]
  decide
theorem RRow863part1 : blocks chiPrefix (fun q => (q : Int)) 863 831 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 863 831 34 25 864 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 863 806 864 (by decide)) (by decide)
theorem RRow863part0 : blocks chiPrefix (fun q => (q : Int)) 863 863 1 = (953 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 863 863 1 32 34 (957) (-4) (953)
    (by decide) (by decide) (by decide) (RRow863part1) (by decide)
theorem RRow863 : checkR 863 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow863part0]
  decide
theorem ARow863part1 : blocks rTable aTable 863 831 35 = (244 : Int) := by
  exact blocks_piece rTable aTable 863 831 35 24 864 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 863 807 864 (by decide)) (by decide)
theorem ARow863part0 : blocks rTable aTable 863 863 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 863 863 2 32 35 (-203) (244) (41)
    (by decide) (by decide) (by decide) (ARow863part1) (by decide)
theorem ARow863 : checkA 863 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (863 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow863part0]
  decide
theorem RLow26single0 : (List.range' 832 1).all checkR = true := by
  change (checkR 832 && true) = true
  simp only [RRow832, Bool.true_and]
theorem RLow26prefix0 : (List.range' 832 1).all checkR = true := by
  exact RLow26single0
theorem RLow26single1 : (List.range' 833 1).all checkR = true := by
  change (checkR 833 && true) = true
  simp only [RRow833, Bool.true_and]
theorem RLow26prefix1 : (List.range' 832 2).all checkR = true := by
  exact range_all_combine checkR 832 1 1 RLow26prefix0 RLow26single1
theorem RLow26single2 : (List.range' 834 1).all checkR = true := by
  change (checkR 834 && true) = true
  simp only [RRow834, Bool.true_and]
theorem RLow26prefix2 : (List.range' 832 3).all checkR = true := by
  exact range_all_combine checkR 832 2 1 RLow26prefix1 RLow26single2
theorem RLow26single3 : (List.range' 835 1).all checkR = true := by
  change (checkR 835 && true) = true
  simp only [RRow835, Bool.true_and]
theorem RLow26prefix3 : (List.range' 832 4).all checkR = true := by
  exact range_all_combine checkR 832 3 1 RLow26prefix2 RLow26single3
theorem RLow26single4 : (List.range' 836 1).all checkR = true := by
  change (checkR 836 && true) = true
  simp only [RRow836, Bool.true_and]
theorem RLow26prefix4 : (List.range' 832 5).all checkR = true := by
  exact range_all_combine checkR 832 4 1 RLow26prefix3 RLow26single4
theorem RLow26single5 : (List.range' 837 1).all checkR = true := by
  change (checkR 837 && true) = true
  simp only [RRow837, Bool.true_and]
theorem RLow26prefix5 : (List.range' 832 6).all checkR = true := by
  exact range_all_combine checkR 832 5 1 RLow26prefix4 RLow26single5
theorem RLow26single6 : (List.range' 838 1).all checkR = true := by
  change (checkR 838 && true) = true
  simp only [RRow838, Bool.true_and]
theorem RLow26prefix6 : (List.range' 832 7).all checkR = true := by
  exact range_all_combine checkR 832 6 1 RLow26prefix5 RLow26single6
theorem RLow26single7 : (List.range' 839 1).all checkR = true := by
  change (checkR 839 && true) = true
  simp only [RRow839, Bool.true_and]
theorem RLow26prefix7 : (List.range' 832 8).all checkR = true := by
  exact range_all_combine checkR 832 7 1 RLow26prefix6 RLow26single7
theorem RLow26single8 : (List.range' 840 1).all checkR = true := by
  change (checkR 840 && true) = true
  simp only [RRow840, Bool.true_and]
theorem RLow26prefix8 : (List.range' 832 9).all checkR = true := by
  exact range_all_combine checkR 832 8 1 RLow26prefix7 RLow26single8
theorem RLow26single9 : (List.range' 841 1).all checkR = true := by
  change (checkR 841 && true) = true
  simp only [RRow841, Bool.true_and]
theorem RLow26prefix9 : (List.range' 832 10).all checkR = true := by
  exact range_all_combine checkR 832 9 1 RLow26prefix8 RLow26single9
theorem RLow26single10 : (List.range' 842 1).all checkR = true := by
  change (checkR 842 && true) = true
  simp only [RRow842, Bool.true_and]
theorem RLow26prefix10 : (List.range' 832 11).all checkR = true := by
  exact range_all_combine checkR 832 10 1 RLow26prefix9 RLow26single10
theorem RLow26single11 : (List.range' 843 1).all checkR = true := by
  change (checkR 843 && true) = true
  simp only [RRow843, Bool.true_and]
theorem RLow26prefix11 : (List.range' 832 12).all checkR = true := by
  exact range_all_combine checkR 832 11 1 RLow26prefix10 RLow26single11
theorem RLow26single12 : (List.range' 844 1).all checkR = true := by
  change (checkR 844 && true) = true
  simp only [RRow844, Bool.true_and]
theorem RLow26prefix12 : (List.range' 832 13).all checkR = true := by
  exact range_all_combine checkR 832 12 1 RLow26prefix11 RLow26single12
theorem RLow26single13 : (List.range' 845 1).all checkR = true := by
  change (checkR 845 && true) = true
  simp only [RRow845, Bool.true_and]
theorem RLow26prefix13 : (List.range' 832 14).all checkR = true := by
  exact range_all_combine checkR 832 13 1 RLow26prefix12 RLow26single13
theorem RLow26single14 : (List.range' 846 1).all checkR = true := by
  change (checkR 846 && true) = true
  simp only [RRow846, Bool.true_and]
theorem RLow26prefix14 : (List.range' 832 15).all checkR = true := by
  exact range_all_combine checkR 832 14 1 RLow26prefix13 RLow26single14
theorem RLow26single15 : (List.range' 847 1).all checkR = true := by
  change (checkR 847 && true) = true
  simp only [RRow847, Bool.true_and]
theorem RLow26prefix15 : (List.range' 832 16).all checkR = true := by
  exact range_all_combine checkR 832 15 1 RLow26prefix14 RLow26single15
theorem RLow26single16 : (List.range' 848 1).all checkR = true := by
  change (checkR 848 && true) = true
  simp only [RRow848, Bool.true_and]
theorem RLow26prefix16 : (List.range' 832 17).all checkR = true := by
  exact range_all_combine checkR 832 16 1 RLow26prefix15 RLow26single16
theorem RLow26single17 : (List.range' 849 1).all checkR = true := by
  change (checkR 849 && true) = true
  simp only [RRow849, Bool.true_and]
theorem RLow26prefix17 : (List.range' 832 18).all checkR = true := by
  exact range_all_combine checkR 832 17 1 RLow26prefix16 RLow26single17
theorem RLow26single18 : (List.range' 850 1).all checkR = true := by
  change (checkR 850 && true) = true
  simp only [RRow850, Bool.true_and]
theorem RLow26prefix18 : (List.range' 832 19).all checkR = true := by
  exact range_all_combine checkR 832 18 1 RLow26prefix17 RLow26single18
theorem RLow26single19 : (List.range' 851 1).all checkR = true := by
  change (checkR 851 && true) = true
  simp only [RRow851, Bool.true_and]
theorem RLow26prefix19 : (List.range' 832 20).all checkR = true := by
  exact range_all_combine checkR 832 19 1 RLow26prefix18 RLow26single19
theorem RLow26single20 : (List.range' 852 1).all checkR = true := by
  change (checkR 852 && true) = true
  simp only [RRow852, Bool.true_and]
theorem RLow26prefix20 : (List.range' 832 21).all checkR = true := by
  exact range_all_combine checkR 832 20 1 RLow26prefix19 RLow26single20
theorem RLow26single21 : (List.range' 853 1).all checkR = true := by
  change (checkR 853 && true) = true
  simp only [RRow853, Bool.true_and]
theorem RLow26prefix21 : (List.range' 832 22).all checkR = true := by
  exact range_all_combine checkR 832 21 1 RLow26prefix20 RLow26single21
theorem RLow26single22 : (List.range' 854 1).all checkR = true := by
  change (checkR 854 && true) = true
  simp only [RRow854, Bool.true_and]
theorem RLow26prefix22 : (List.range' 832 23).all checkR = true := by
  exact range_all_combine checkR 832 22 1 RLow26prefix21 RLow26single22
theorem RLow26single23 : (List.range' 855 1).all checkR = true := by
  change (checkR 855 && true) = true
  simp only [RRow855, Bool.true_and]
theorem RLow26prefix23 : (List.range' 832 24).all checkR = true := by
  exact range_all_combine checkR 832 23 1 RLow26prefix22 RLow26single23
theorem RLow26single24 : (List.range' 856 1).all checkR = true := by
  change (checkR 856 && true) = true
  simp only [RRow856, Bool.true_and]
theorem RLow26prefix24 : (List.range' 832 25).all checkR = true := by
  exact range_all_combine checkR 832 24 1 RLow26prefix23 RLow26single24
theorem RLow26single25 : (List.range' 857 1).all checkR = true := by
  change (checkR 857 && true) = true
  simp only [RRow857, Bool.true_and]
theorem RLow26prefix25 : (List.range' 832 26).all checkR = true := by
  exact range_all_combine checkR 832 25 1 RLow26prefix24 RLow26single25
theorem RLow26single26 : (List.range' 858 1).all checkR = true := by
  change (checkR 858 && true) = true
  simp only [RRow858, Bool.true_and]
theorem RLow26prefix26 : (List.range' 832 27).all checkR = true := by
  exact range_all_combine checkR 832 26 1 RLow26prefix25 RLow26single26
theorem RLow26single27 : (List.range' 859 1).all checkR = true := by
  change (checkR 859 && true) = true
  simp only [RRow859, Bool.true_and]
theorem RLow26prefix27 : (List.range' 832 28).all checkR = true := by
  exact range_all_combine checkR 832 27 1 RLow26prefix26 RLow26single27
theorem RLow26single28 : (List.range' 860 1).all checkR = true := by
  change (checkR 860 && true) = true
  simp only [RRow860, Bool.true_and]
theorem RLow26prefix28 : (List.range' 832 29).all checkR = true := by
  exact range_all_combine checkR 832 28 1 RLow26prefix27 RLow26single28
theorem RLow26single29 : (List.range' 861 1).all checkR = true := by
  change (checkR 861 && true) = true
  simp only [RRow861, Bool.true_and]
theorem RLow26prefix29 : (List.range' 832 30).all checkR = true := by
  exact range_all_combine checkR 832 29 1 RLow26prefix28 RLow26single29
theorem RLow26single30 : (List.range' 862 1).all checkR = true := by
  change (checkR 862 && true) = true
  simp only [RRow862, Bool.true_and]
theorem RLow26prefix30 : (List.range' 832 31).all checkR = true := by
  exact range_all_combine checkR 832 30 1 RLow26prefix29 RLow26single30
theorem RLow26single31 : (List.range' 863 1).all checkR = true := by
  change (checkR 863 && true) = true
  simp only [RRow863, Bool.true_and]
theorem RLow26prefix31 : (List.range' 832 32).all checkR = true := by
  exact range_all_combine checkR 832 31 1 RLow26prefix30 RLow26single31
theorem RLow26 : (List.range' 832 32).all checkR = true := RLow26prefix31
theorem ALow26single0 : (List.range' 832 1).all checkA = true := by
  change (checkA 832 && true) = true
  simp only [ARow832, Bool.true_and]
theorem ALow26prefix0 : (List.range' 832 1).all checkA = true := by
  exact ALow26single0
theorem ALow26single1 : (List.range' 833 1).all checkA = true := by
  change (checkA 833 && true) = true
  simp only [ARow833, Bool.true_and]
theorem ALow26prefix1 : (List.range' 832 2).all checkA = true := by
  exact range_all_combine checkA 832 1 1 ALow26prefix0 ALow26single1
theorem ALow26single2 : (List.range' 834 1).all checkA = true := by
  change (checkA 834 && true) = true
  simp only [ARow834, Bool.true_and]
theorem ALow26prefix2 : (List.range' 832 3).all checkA = true := by
  exact range_all_combine checkA 832 2 1 ALow26prefix1 ALow26single2
theorem ALow26single3 : (List.range' 835 1).all checkA = true := by
  change (checkA 835 && true) = true
  simp only [ARow835, Bool.true_and]
theorem ALow26prefix3 : (List.range' 832 4).all checkA = true := by
  exact range_all_combine checkA 832 3 1 ALow26prefix2 ALow26single3
theorem ALow26single4 : (List.range' 836 1).all checkA = true := by
  change (checkA 836 && true) = true
  simp only [ARow836, Bool.true_and]
theorem ALow26prefix4 : (List.range' 832 5).all checkA = true := by
  exact range_all_combine checkA 832 4 1 ALow26prefix3 ALow26single4
theorem ALow26single5 : (List.range' 837 1).all checkA = true := by
  change (checkA 837 && true) = true
  simp only [ARow837, Bool.true_and]
theorem ALow26prefix5 : (List.range' 832 6).all checkA = true := by
  exact range_all_combine checkA 832 5 1 ALow26prefix4 ALow26single5
theorem ALow26single6 : (List.range' 838 1).all checkA = true := by
  change (checkA 838 && true) = true
  simp only [ARow838, Bool.true_and]
theorem ALow26prefix6 : (List.range' 832 7).all checkA = true := by
  exact range_all_combine checkA 832 6 1 ALow26prefix5 ALow26single6
theorem ALow26single7 : (List.range' 839 1).all checkA = true := by
  change (checkA 839 && true) = true
  simp only [ARow839, Bool.true_and]
theorem ALow26prefix7 : (List.range' 832 8).all checkA = true := by
  exact range_all_combine checkA 832 7 1 ALow26prefix6 ALow26single7
theorem ALow26single8 : (List.range' 840 1).all checkA = true := by
  change (checkA 840 && true) = true
  simp only [ARow840, Bool.true_and]
theorem ALow26prefix8 : (List.range' 832 9).all checkA = true := by
  exact range_all_combine checkA 832 8 1 ALow26prefix7 ALow26single8
theorem ALow26single9 : (List.range' 841 1).all checkA = true := by
  change (checkA 841 && true) = true
  simp only [ARow841, Bool.true_and]
theorem ALow26prefix9 : (List.range' 832 10).all checkA = true := by
  exact range_all_combine checkA 832 9 1 ALow26prefix8 ALow26single9
theorem ALow26single10 : (List.range' 842 1).all checkA = true := by
  change (checkA 842 && true) = true
  simp only [ARow842, Bool.true_and]
theorem ALow26prefix10 : (List.range' 832 11).all checkA = true := by
  exact range_all_combine checkA 832 10 1 ALow26prefix9 ALow26single10
theorem ALow26single11 : (List.range' 843 1).all checkA = true := by
  change (checkA 843 && true) = true
  simp only [ARow843, Bool.true_and]
theorem ALow26prefix11 : (List.range' 832 12).all checkA = true := by
  exact range_all_combine checkA 832 11 1 ALow26prefix10 ALow26single11
theorem ALow26single12 : (List.range' 844 1).all checkA = true := by
  change (checkA 844 && true) = true
  simp only [ARow844, Bool.true_and]
theorem ALow26prefix12 : (List.range' 832 13).all checkA = true := by
  exact range_all_combine checkA 832 12 1 ALow26prefix11 ALow26single12
theorem ALow26single13 : (List.range' 845 1).all checkA = true := by
  change (checkA 845 && true) = true
  simp only [ARow845, Bool.true_and]
theorem ALow26prefix13 : (List.range' 832 14).all checkA = true := by
  exact range_all_combine checkA 832 13 1 ALow26prefix12 ALow26single13
theorem ALow26single14 : (List.range' 846 1).all checkA = true := by
  change (checkA 846 && true) = true
  simp only [ARow846, Bool.true_and]
theorem ALow26prefix14 : (List.range' 832 15).all checkA = true := by
  exact range_all_combine checkA 832 14 1 ALow26prefix13 ALow26single14
theorem ALow26single15 : (List.range' 847 1).all checkA = true := by
  change (checkA 847 && true) = true
  simp only [ARow847, Bool.true_and]
theorem ALow26prefix15 : (List.range' 832 16).all checkA = true := by
  exact range_all_combine checkA 832 15 1 ALow26prefix14 ALow26single15
theorem ALow26single16 : (List.range' 848 1).all checkA = true := by
  change (checkA 848 && true) = true
  simp only [ARow848, Bool.true_and]
theorem ALow26prefix16 : (List.range' 832 17).all checkA = true := by
  exact range_all_combine checkA 832 16 1 ALow26prefix15 ALow26single16
theorem ALow26single17 : (List.range' 849 1).all checkA = true := by
  change (checkA 849 && true) = true
  simp only [ARow849, Bool.true_and]
theorem ALow26prefix17 : (List.range' 832 18).all checkA = true := by
  exact range_all_combine checkA 832 17 1 ALow26prefix16 ALow26single17
theorem ALow26single18 : (List.range' 850 1).all checkA = true := by
  change (checkA 850 && true) = true
  simp only [ARow850, Bool.true_and]
theorem ALow26prefix18 : (List.range' 832 19).all checkA = true := by
  exact range_all_combine checkA 832 18 1 ALow26prefix17 ALow26single18
theorem ALow26single19 : (List.range' 851 1).all checkA = true := by
  change (checkA 851 && true) = true
  simp only [ARow851, Bool.true_and]
theorem ALow26prefix19 : (List.range' 832 20).all checkA = true := by
  exact range_all_combine checkA 832 19 1 ALow26prefix18 ALow26single19
theorem ALow26single20 : (List.range' 852 1).all checkA = true := by
  change (checkA 852 && true) = true
  simp only [ARow852, Bool.true_and]
theorem ALow26prefix20 : (List.range' 832 21).all checkA = true := by
  exact range_all_combine checkA 832 20 1 ALow26prefix19 ALow26single20
theorem ALow26single21 : (List.range' 853 1).all checkA = true := by
  change (checkA 853 && true) = true
  simp only [ARow853, Bool.true_and]
theorem ALow26prefix21 : (List.range' 832 22).all checkA = true := by
  exact range_all_combine checkA 832 21 1 ALow26prefix20 ALow26single21
theorem ALow26single22 : (List.range' 854 1).all checkA = true := by
  change (checkA 854 && true) = true
  simp only [ARow854, Bool.true_and]
theorem ALow26prefix22 : (List.range' 832 23).all checkA = true := by
  exact range_all_combine checkA 832 22 1 ALow26prefix21 ALow26single22
theorem ALow26single23 : (List.range' 855 1).all checkA = true := by
  change (checkA 855 && true) = true
  simp only [ARow855, Bool.true_and]
theorem ALow26prefix23 : (List.range' 832 24).all checkA = true := by
  exact range_all_combine checkA 832 23 1 ALow26prefix22 ALow26single23
theorem ALow26single24 : (List.range' 856 1).all checkA = true := by
  change (checkA 856 && true) = true
  simp only [ARow856, Bool.true_and]
theorem ALow26prefix24 : (List.range' 832 25).all checkA = true := by
  exact range_all_combine checkA 832 24 1 ALow26prefix23 ALow26single24
theorem ALow26single25 : (List.range' 857 1).all checkA = true := by
  change (checkA 857 && true) = true
  simp only [ARow857, Bool.true_and]
theorem ALow26prefix25 : (List.range' 832 26).all checkA = true := by
  exact range_all_combine checkA 832 25 1 ALow26prefix24 ALow26single25
theorem ALow26single26 : (List.range' 858 1).all checkA = true := by
  change (checkA 858 && true) = true
  simp only [ARow858, Bool.true_and]
theorem ALow26prefix26 : (List.range' 832 27).all checkA = true := by
  exact range_all_combine checkA 832 26 1 ALow26prefix25 ALow26single26
theorem ALow26single27 : (List.range' 859 1).all checkA = true := by
  change (checkA 859 && true) = true
  simp only [ARow859, Bool.true_and]
theorem ALow26prefix27 : (List.range' 832 28).all checkA = true := by
  exact range_all_combine checkA 832 27 1 ALow26prefix26 ALow26single27
theorem ALow26single28 : (List.range' 860 1).all checkA = true := by
  change (checkA 860 && true) = true
  simp only [ARow860, Bool.true_and]
theorem ALow26prefix28 : (List.range' 832 29).all checkA = true := by
  exact range_all_combine checkA 832 28 1 ALow26prefix27 ALow26single28
theorem ALow26single29 : (List.range' 861 1).all checkA = true := by
  change (checkA 861 && true) = true
  simp only [ARow861, Bool.true_and]
theorem ALow26prefix29 : (List.range' 832 30).all checkA = true := by
  exact range_all_combine checkA 832 29 1 ALow26prefix28 ALow26single29
theorem ALow26single30 : (List.range' 862 1).all checkA = true := by
  change (checkA 862 && true) = true
  simp only [ARow862, Bool.true_and]
theorem ALow26prefix30 : (List.range' 832 31).all checkA = true := by
  exact range_all_combine checkA 832 30 1 ALow26prefix29 ALow26single30
theorem ALow26single31 : (List.range' 863 1).all checkA = true := by
  change (checkA 863 && true) = true
  simp only [ARow863, Bool.true_and]
theorem ALow26prefix31 : (List.range' 832 32).all checkA = true := by
  exact range_all_combine checkA 832 31 1 ALow26prefix30 ALow26single31
theorem ALow26 : (List.range' 832 32).all checkA = true := ALow26prefix31
end SunIdealNumeric

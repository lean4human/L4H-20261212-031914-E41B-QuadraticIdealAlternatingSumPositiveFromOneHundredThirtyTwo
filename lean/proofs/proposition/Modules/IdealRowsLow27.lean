import IdealNumericParts
namespace SunIdealNumeric
theorem RRow864part1 : blocks chiPrefix (fun q => (q : Int)) 864 832 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 864 832 34 25 865 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 864 807 865 (by decide)) (by decide)
theorem RRow864part0 : blocks chiPrefix (fun q => (q : Int)) 864 864 1 = (957 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 864 864 1 32 34 (961) (-4) (957)
    (by decide) (by decide) (by decide) (RRow864part1) (by decide)
theorem RRow864 : checkR 864 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow864part0]
  decide
theorem ARow864part1 : blocks rTable aTable 864 832 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 864 832 35 24 865 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 864 808 865 (by decide)) (by decide)
theorem ARow864part0 : blocks rTable aTable 864 864 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 864 864 2 32 35 (-211) (248) (37)
    (by decide) (by decide) (by decide) (ARow864part1) (by decide)
theorem ARow864 : checkA 864 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (864 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow864part0]
  decide
theorem RRow865part1 : blocks chiPrefix (fun q => (q : Int)) 865 833 34 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 865 833 34 25 866 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 865 808 866 (by decide)) (by decide)
theorem RRow865part0 : blocks chiPrefix (fun q => (q : Int)) 865 865 1 = (957 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 865 865 1 32 34 (961) (-4) (957)
    (by decide) (by decide) (by decide) (RRow865part1) (by decide)
theorem RRow865 : checkR 865 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow865part0]
  decide
theorem ARow865part1 : blocks rTable aTable 865 833 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 865 833 35 24 866 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 865 809 866 (by decide)) (by decide)
theorem ARow865part0 : blocks rTable aTable 865 865 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 865 865 2 32 35 (-211) (248) (37)
    (by decide) (by decide) (by decide) (ARow865part1) (by decide)
theorem ARow865 : checkA 865 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (865 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow865part0]
  decide
theorem RRow866part1 : blocks chiPrefix (fun q => (q : Int)) 866 834 34 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 866 834 34 25 867 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 866 809 867 (by decide)) (by decide)
theorem RRow866part0 : blocks chiPrefix (fun q => (q : Int)) 866 866 1 = (959 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 866 866 1 32 34 (962) (-3) (959)
    (by decide) (by decide) (by decide) (RRow866part1) (by decide)
theorem RRow866 : checkR 866 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow866part0]
  decide
theorem ARow866part1 : blocks rTable aTable 866 834 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 866 834 35 24 867 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 866 810 867 (by decide)) (by decide)
theorem ARow866part0 : blocks rTable aTable 866 866 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 866 866 2 32 35 (-213) (248) (35)
    (by decide) (by decide) (by decide) (ARow866part1) (by decide)
theorem ARow866 : checkA 866 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (866 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow866part0]
  decide
theorem RRow867part1 : blocks chiPrefix (fun q => (q : Int)) 867 835 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 867 835 34 25 868 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 867 810 868 (by decide)) (by decide)
theorem RRow867part0 : blocks chiPrefix (fun q => (q : Int)) 867 867 1 = (965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 867 867 1 32 34 (965) (0) (965)
    (by decide) (by decide) (by decide) (RRow867part1) (by decide)
theorem RRow867 : checkR 867 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow867part0]
  decide
theorem ARow867part1 : blocks rTable aTable 867 835 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 867 835 35 24 868 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 867 811 868 (by decide)) (by decide)
theorem ARow867part0 : blocks rTable aTable 867 867 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 867 867 2 32 35 (-199) (240) (41)
    (by decide) (by decide) (by decide) (ARow867part1) (by decide)
theorem ARow867 : checkA 867 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (867 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow867part0]
  decide
theorem RRow868part1 : blocks chiPrefix (fun q => (q : Int)) 868 836 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 868 836 34 25 869 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 868 811 869 (by decide)) (by decide)
theorem RRow868part0 : blocks chiPrefix (fun q => (q : Int)) 868 868 1 = (965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 868 868 1 32 34 (964) (1) (965)
    (by decide) (by decide) (by decide) (RRow868part1) (by decide)
theorem RRow868 : checkR 868 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow868part0]
  decide
theorem ARow868part1 : blocks rTable aTable 868 836 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 868 836 35 24 869 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 868 812 869 (by decide)) (by decide)
theorem ARow868part0 : blocks rTable aTable 868 868 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 868 868 2 32 35 (-199) (240) (41)
    (by decide) (by decide) (by decide) (ARow868part1) (by decide)
theorem ARow868 : checkA 868 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (868 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow868part0]
  decide
theorem RRow869part1 : blocks chiPrefix (fun q => (q : Int)) 869 837 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 869 837 34 25 870 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 869 812 870 (by decide)) (by decide)
theorem RRow869part0 : blocks chiPrefix (fun q => (q : Int)) 869 869 1 = (965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 869 869 1 32 34 (966) (-1) (965)
    (by decide) (by decide) (by decide) (RRow869part1) (by decide)
theorem RRow869 : checkR 869 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow869part0]
  decide
theorem ARow869part1 : blocks rTable aTable 869 837 35 = (240 : Int) := by
  exact blocks_piece rTable aTable 869 837 35 24 870 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 869 813 870 (by decide)) (by decide)
theorem ARow869part0 : blocks rTable aTable 869 869 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 869 869 2 32 35 (-199) (240) (41)
    (by decide) (by decide) (by decide) (ARow869part1) (by decide)
theorem ARow869 : checkA 869 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (869 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow869part0]
  decide
theorem RRow870part1 : blocks chiPrefix (fun q => (q : Int)) 870 838 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 870 838 33 26 871 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 870 812 871 (by decide)) (by decide)
theorem RRow870part0 : blocks chiPrefix (fun q => (q : Int)) 870 870 1 = (965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 870 870 1 32 33 (939) (26) (965)
    (by decide) (by decide) (by decide) (RRow870part1) (by decide)
theorem RRow870 : checkR 870 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow870part0]
  decide
theorem ARow870part1 : blocks rTable aTable 870 838 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 870 838 34 25 871 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 870 813 871 (by decide)) (by decide)
theorem ARow870part0 : blocks rTable aTable 870 870 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 870 870 2 32 34 (-191) (232) (41)
    (by decide) (by decide) (by decide) (ARow870part1) (by decide)
theorem ARow870 : checkA 870 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (870 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow870part0]
  decide
theorem RRow871part1 : blocks chiPrefix (fun q => (q : Int)) 871 839 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 871 839 33 26 872 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 871 813 872 (by decide)) (by decide)
theorem RRow871part0 : blocks chiPrefix (fun q => (q : Int)) 871 871 1 = (965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 871 871 1 32 33 (939) (26) (965)
    (by decide) (by decide) (by decide) (RRow871part1) (by decide)
theorem RRow871 : checkR 871 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow871part0]
  decide
theorem ARow871part1 : blocks rTable aTable 871 839 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 871 839 34 25 872 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 871 814 872 (by decide)) (by decide)
theorem ARow871part0 : blocks rTable aTable 871 871 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 871 871 2 32 34 (-191) (232) (41)
    (by decide) (by decide) (by decide) (ARow871part1) (by decide)
theorem ARow871 : checkA 871 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (871 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow871part0]
  decide
theorem RRow872part1 : blocks chiPrefix (fun q => (q : Int)) 872 840 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 872 840 33 26 873 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 872 814 873 (by decide)) (by decide)
theorem RRow872part0 : blocks chiPrefix (fun q => (q : Int)) 872 872 1 = (965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 872 872 1 32 33 (940) (25) (965)
    (by decide) (by decide) (by decide) (RRow872part1) (by decide)
theorem RRow872 : checkR 872 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow872part0]
  decide
theorem ARow872part1 : blocks rTable aTable 872 840 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 872 840 34 25 873 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 872 815 873 (by decide)) (by decide)
theorem ARow872part0 : blocks rTable aTable 872 872 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 872 872 2 32 34 (-191) (232) (41)
    (by decide) (by decide) (by decide) (ARow872part1) (by decide)
theorem ARow872 : checkA 872 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (872 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow872part0]
  decide
theorem RRow873part1 : blocks chiPrefix (fun q => (q : Int)) 873 841 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 873 841 33 26 874 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 873 815 874 (by decide)) (by decide)
theorem RRow873part0 : blocks chiPrefix (fun q => (q : Int)) 873 873 1 = (971 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 873 873 1 32 33 (943) (28) (971)
    (by decide) (by decide) (by decide) (RRow873part1) (by decide)
theorem RRow873 : checkR 873 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow873part0]
  decide
theorem ARow873part1 : blocks rTable aTable 873 841 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 873 841 34 25 874 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 873 816 874 (by decide)) (by decide)
theorem ARow873part0 : blocks rTable aTable 873 873 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 873 873 2 32 34 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow873part1) (by decide)
theorem ARow873 : checkA 873 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (873 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow873part0]
  decide
theorem RRow874part1 : blocks chiPrefix (fun q => (q : Int)) 874 842 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 874 842 33 26 875 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 874 816 875 (by decide)) (by decide)
theorem RRow874part0 : blocks chiPrefix (fun q => (q : Int)) 874 874 1 = (971 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 874 874 1 32 33 (944) (27) (971)
    (by decide) (by decide) (by decide) (RRow874part1) (by decide)
theorem RRow874 : checkR 874 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow874part0]
  decide
theorem ARow874part1 : blocks rTable aTable 874 842 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 874 842 34 25 875 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 874 817 875 (by decide)) (by decide)
theorem ARow874part0 : blocks rTable aTable 874 874 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 874 874 2 32 34 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow874part1) (by decide)
theorem ARow874 : checkA 874 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (874 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow874part0]
  decide
theorem RRow875part1 : blocks chiPrefix (fun q => (q : Int)) 875 843 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 875 843 33 26 876 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 875 817 876 (by decide)) (by decide)
theorem RRow875part0 : blocks chiPrefix (fun q => (q : Int)) 875 875 1 = (971 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 875 875 1 32 33 (944) (27) (971)
    (by decide) (by decide) (by decide) (RRow875part1) (by decide)
theorem RRow875 : checkR 875 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow875part0]
  decide
theorem ARow875part1 : blocks rTable aTable 875 843 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 875 843 34 25 876 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 875 818 876 (by decide)) (by decide)
theorem ARow875part0 : blocks rTable aTable 875 875 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 875 875 2 32 34 (-189) (236) (47)
    (by decide) (by decide) (by decide) (ARow875part1) (by decide)
theorem ARow875 : checkA 875 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (875 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow875part0]
  decide
theorem RRow876part1 : blocks chiPrefix (fun q => (q : Int)) 876 844 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 876 844 33 26 877 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 876 818 877 (by decide)) (by decide)
theorem RRow876part0 : blocks chiPrefix (fun q => (q : Int)) 876 876 1 = (975 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 876 876 1 32 33 (946) (29) (975)
    (by decide) (by decide) (by decide) (RRow876part1) (by decide)
theorem RRow876 : checkR 876 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow876part0]
  decide
theorem ARow876part1 : blocks rTable aTable 876 844 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 876 844 34 25 877 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 876 819 877 (by decide)) (by decide)
theorem ARow876part0 : blocks rTable aTable 876 876 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 876 876 2 32 34 (-193) (236) (43)
    (by decide) (by decide) (by decide) (ARow876part1) (by decide)
theorem ARow876 : checkA 876 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (876 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow876part0]
  decide
theorem RRow877part1 : blocks chiPrefix (fun q => (q : Int)) 877 845 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 877 845 33 26 878 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 877 819 878 (by decide)) (by decide)
theorem RRow877part0 : blocks chiPrefix (fun q => (q : Int)) 877 877 1 = (975 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 877 877 1 32 33 (947) (28) (975)
    (by decide) (by decide) (by decide) (RRow877part1) (by decide)
theorem RRow877 : checkR 877 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow877part0]
  decide
theorem ARow877part1 : blocks rTable aTable 877 845 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 877 845 34 25 878 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 877 820 878 (by decide)) (by decide)
theorem ARow877part0 : blocks rTable aTable 877 877 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 877 877 2 32 34 (-193) (236) (43)
    (by decide) (by decide) (by decide) (ARow877part1) (by decide)
theorem ARow877 : checkA 877 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (877 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow877part0]
  decide
theorem RRow878part1 : blocks chiPrefix (fun q => (q : Int)) 878 846 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 878 846 33 26 879 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 878 820 879 (by decide)) (by decide)
theorem RRow878part0 : blocks chiPrefix (fun q => (q : Int)) 878 878 1 = (975 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 878 878 1 32 33 (948) (27) (975)
    (by decide) (by decide) (by decide) (RRow878part1) (by decide)
theorem RRow878 : checkR 878 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow878part0]
  decide
theorem ARow878part1 : blocks rTable aTable 878 846 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 878 846 34 25 879 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 878 821 879 (by decide)) (by decide)
theorem ARow878part0 : blocks rTable aTable 878 878 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 878 878 2 32 34 (-193) (236) (43)
    (by decide) (by decide) (by decide) (ARow878part1) (by decide)
theorem ARow878 : checkA 878 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (878 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow878part0]
  decide
theorem RRow879part1 : blocks chiPrefix (fun q => (q : Int)) 879 847 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 879 847 33 26 880 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 879 821 880 (by decide)) (by decide)
theorem RRow879part0 : blocks chiPrefix (fun q => (q : Int)) 879 879 1 = (975 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 879 879 1 32 33 (950) (25) (975)
    (by decide) (by decide) (by decide) (RRow879part1) (by decide)
theorem RRow879 : checkR 879 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow879part0]
  decide
theorem ARow879part1 : blocks rTable aTable 879 847 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 879 847 34 25 880 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 879 822 880 (by decide)) (by decide)
theorem ARow879part0 : blocks rTable aTable 879 879 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 879 879 2 32 34 (-193) (236) (43)
    (by decide) (by decide) (by decide) (ARow879part1) (by decide)
theorem ARow879 : checkA 879 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (879 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow879part0]
  decide
theorem RRow880part1 : blocks chiPrefix (fun q => (q : Int)) 880 848 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 880 848 33 26 881 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 880 822 881 (by decide)) (by decide)
theorem RRow880part0 : blocks chiPrefix (fun q => (q : Int)) 880 880 1 = (975 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 880 880 1 32 33 (951) (24) (975)
    (by decide) (by decide) (by decide) (RRow880part1) (by decide)
theorem RRow880 : checkR 880 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow880part0]
  decide
theorem ARow880part1 : blocks rTable aTable 880 848 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 880 848 34 25 881 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 880 823 881 (by decide)) (by decide)
theorem ARow880part0 : blocks rTable aTable 880 880 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 880 880 2 32 34 (-193) (236) (43)
    (by decide) (by decide) (by decide) (ARow880part1) (by decide)
theorem ARow880 : checkA 880 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (880 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow880part0]
  decide
theorem RRow881part1 : blocks chiPrefix (fun q => (q : Int)) 881 849 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 881 849 33 26 882 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 881 823 882 (by decide)) (by decide)
theorem RRow881part0 : blocks chiPrefix (fun q => (q : Int)) 881 881 1 = (977 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 881 881 1 32 33 (952) (25) (977)
    (by decide) (by decide) (by decide) (RRow881part1) (by decide)
theorem RRow881 : checkR 881 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow881part0]
  decide
theorem ARow881part1 : blocks rTable aTable 881 849 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 881 849 34 25 882 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 881 824 882 (by decide)) (by decide)
theorem ARow881part0 : blocks rTable aTable 881 881 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 881 881 2 32 34 (-193) (238) (45)
    (by decide) (by decide) (by decide) (ARow881part1) (by decide)
theorem ARow881 : checkA 881 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (881 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow881part0]
  decide
theorem RRow882part1 : blocks chiPrefix (fun q => (q : Int)) 882 850 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 882 850 33 26 883 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 882 824 883 (by decide)) (by decide)
theorem RRow882part0 : blocks chiPrefix (fun q => (q : Int)) 882 882 1 = (980 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 882 882 1 32 33 (953) (27) (980)
    (by decide) (by decide) (by decide) (RRow882part1) (by decide)
theorem RRow882 : checkR 882 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow882part0]
  decide
theorem ARow882part1 : blocks rTable aTable 882 850 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 882 850 34 25 883 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 882 825 883 (by decide)) (by decide)
theorem ARow882part0 : blocks rTable aTable 882 882 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 882 882 2 32 34 (-196) (238) (42)
    (by decide) (by decide) (by decide) (ARow882part1) (by decide)
theorem ARow882 : checkA 882 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (882 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow882part0]
  decide
theorem RRow883part1 : blocks chiPrefix (fun q => (q : Int)) 883 851 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 883 851 33 26 884 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 883 825 884 (by decide)) (by decide)
theorem RRow883part0 : blocks chiPrefix (fun q => (q : Int)) 883 883 1 = (982 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 883 883 1 32 33 (954) (28) (982)
    (by decide) (by decide) (by decide) (RRow883part1) (by decide)
theorem RRow883 : checkR 883 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow883part0]
  decide
theorem ARow883part1 : blocks rTable aTable 883 851 34 = (240 : Int) := by
  exact blocks_piece rTable aTable 883 851 34 25 884 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 883 826 884 (by decide)) (by decide)
theorem ARow883part0 : blocks rTable aTable 883 883 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 883 883 2 32 34 (-196) (240) (44)
    (by decide) (by decide) (by decide) (ARow883part1) (by decide)
theorem ARow883 : checkA 883 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (883 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow883part0]
  decide
theorem RLow27single0 : (List.range' 864 1).all checkR = true := by
  change (checkR 864 && true) = true
  simp only [RRow864, Bool.true_and]
theorem RLow27prefix0 : (List.range' 864 1).all checkR = true := by
  exact RLow27single0
theorem RLow27single1 : (List.range' 865 1).all checkR = true := by
  change (checkR 865 && true) = true
  simp only [RRow865, Bool.true_and]
theorem RLow27prefix1 : (List.range' 864 2).all checkR = true := by
  exact range_all_combine checkR 864 1 1 RLow27prefix0 RLow27single1
theorem RLow27single2 : (List.range' 866 1).all checkR = true := by
  change (checkR 866 && true) = true
  simp only [RRow866, Bool.true_and]
theorem RLow27prefix2 : (List.range' 864 3).all checkR = true := by
  exact range_all_combine checkR 864 2 1 RLow27prefix1 RLow27single2
theorem RLow27single3 : (List.range' 867 1).all checkR = true := by
  change (checkR 867 && true) = true
  simp only [RRow867, Bool.true_and]
theorem RLow27prefix3 : (List.range' 864 4).all checkR = true := by
  exact range_all_combine checkR 864 3 1 RLow27prefix2 RLow27single3
theorem RLow27single4 : (List.range' 868 1).all checkR = true := by
  change (checkR 868 && true) = true
  simp only [RRow868, Bool.true_and]
theorem RLow27prefix4 : (List.range' 864 5).all checkR = true := by
  exact range_all_combine checkR 864 4 1 RLow27prefix3 RLow27single4
theorem RLow27single5 : (List.range' 869 1).all checkR = true := by
  change (checkR 869 && true) = true
  simp only [RRow869, Bool.true_and]
theorem RLow27prefix5 : (List.range' 864 6).all checkR = true := by
  exact range_all_combine checkR 864 5 1 RLow27prefix4 RLow27single5
theorem RLow27single6 : (List.range' 870 1).all checkR = true := by
  change (checkR 870 && true) = true
  simp only [RRow870, Bool.true_and]
theorem RLow27prefix6 : (List.range' 864 7).all checkR = true := by
  exact range_all_combine checkR 864 6 1 RLow27prefix5 RLow27single6
theorem RLow27single7 : (List.range' 871 1).all checkR = true := by
  change (checkR 871 && true) = true
  simp only [RRow871, Bool.true_and]
theorem RLow27prefix7 : (List.range' 864 8).all checkR = true := by
  exact range_all_combine checkR 864 7 1 RLow27prefix6 RLow27single7
theorem RLow27single8 : (List.range' 872 1).all checkR = true := by
  change (checkR 872 && true) = true
  simp only [RRow872, Bool.true_and]
theorem RLow27prefix8 : (List.range' 864 9).all checkR = true := by
  exact range_all_combine checkR 864 8 1 RLow27prefix7 RLow27single8
theorem RLow27single9 : (List.range' 873 1).all checkR = true := by
  change (checkR 873 && true) = true
  simp only [RRow873, Bool.true_and]
theorem RLow27prefix9 : (List.range' 864 10).all checkR = true := by
  exact range_all_combine checkR 864 9 1 RLow27prefix8 RLow27single9
theorem RLow27single10 : (List.range' 874 1).all checkR = true := by
  change (checkR 874 && true) = true
  simp only [RRow874, Bool.true_and]
theorem RLow27prefix10 : (List.range' 864 11).all checkR = true := by
  exact range_all_combine checkR 864 10 1 RLow27prefix9 RLow27single10
theorem RLow27single11 : (List.range' 875 1).all checkR = true := by
  change (checkR 875 && true) = true
  simp only [RRow875, Bool.true_and]
theorem RLow27prefix11 : (List.range' 864 12).all checkR = true := by
  exact range_all_combine checkR 864 11 1 RLow27prefix10 RLow27single11
theorem RLow27single12 : (List.range' 876 1).all checkR = true := by
  change (checkR 876 && true) = true
  simp only [RRow876, Bool.true_and]
theorem RLow27prefix12 : (List.range' 864 13).all checkR = true := by
  exact range_all_combine checkR 864 12 1 RLow27prefix11 RLow27single12
theorem RLow27single13 : (List.range' 877 1).all checkR = true := by
  change (checkR 877 && true) = true
  simp only [RRow877, Bool.true_and]
theorem RLow27prefix13 : (List.range' 864 14).all checkR = true := by
  exact range_all_combine checkR 864 13 1 RLow27prefix12 RLow27single13
theorem RLow27single14 : (List.range' 878 1).all checkR = true := by
  change (checkR 878 && true) = true
  simp only [RRow878, Bool.true_and]
theorem RLow27prefix14 : (List.range' 864 15).all checkR = true := by
  exact range_all_combine checkR 864 14 1 RLow27prefix13 RLow27single14
theorem RLow27single15 : (List.range' 879 1).all checkR = true := by
  change (checkR 879 && true) = true
  simp only [RRow879, Bool.true_and]
theorem RLow27prefix15 : (List.range' 864 16).all checkR = true := by
  exact range_all_combine checkR 864 15 1 RLow27prefix14 RLow27single15
theorem RLow27single16 : (List.range' 880 1).all checkR = true := by
  change (checkR 880 && true) = true
  simp only [RRow880, Bool.true_and]
theorem RLow27prefix16 : (List.range' 864 17).all checkR = true := by
  exact range_all_combine checkR 864 16 1 RLow27prefix15 RLow27single16
theorem RLow27single17 : (List.range' 881 1).all checkR = true := by
  change (checkR 881 && true) = true
  simp only [RRow881, Bool.true_and]
theorem RLow27prefix17 : (List.range' 864 18).all checkR = true := by
  exact range_all_combine checkR 864 17 1 RLow27prefix16 RLow27single17
theorem RLow27single18 : (List.range' 882 1).all checkR = true := by
  change (checkR 882 && true) = true
  simp only [RRow882, Bool.true_and]
theorem RLow27prefix18 : (List.range' 864 19).all checkR = true := by
  exact range_all_combine checkR 864 18 1 RLow27prefix17 RLow27single18
theorem RLow27single19 : (List.range' 883 1).all checkR = true := by
  change (checkR 883 && true) = true
  simp only [RRow883, Bool.true_and]
theorem RLow27prefix19 : (List.range' 864 20).all checkR = true := by
  exact range_all_combine checkR 864 19 1 RLow27prefix18 RLow27single19
theorem RLow27 : (List.range' 864 20).all checkR = true := RLow27prefix19
theorem ALow27single0 : (List.range' 864 1).all checkA = true := by
  change (checkA 864 && true) = true
  simp only [ARow864, Bool.true_and]
theorem ALow27prefix0 : (List.range' 864 1).all checkA = true := by
  exact ALow27single0
theorem ALow27single1 : (List.range' 865 1).all checkA = true := by
  change (checkA 865 && true) = true
  simp only [ARow865, Bool.true_and]
theorem ALow27prefix1 : (List.range' 864 2).all checkA = true := by
  exact range_all_combine checkA 864 1 1 ALow27prefix0 ALow27single1
theorem ALow27single2 : (List.range' 866 1).all checkA = true := by
  change (checkA 866 && true) = true
  simp only [ARow866, Bool.true_and]
theorem ALow27prefix2 : (List.range' 864 3).all checkA = true := by
  exact range_all_combine checkA 864 2 1 ALow27prefix1 ALow27single2
theorem ALow27single3 : (List.range' 867 1).all checkA = true := by
  change (checkA 867 && true) = true
  simp only [ARow867, Bool.true_and]
theorem ALow27prefix3 : (List.range' 864 4).all checkA = true := by
  exact range_all_combine checkA 864 3 1 ALow27prefix2 ALow27single3
theorem ALow27single4 : (List.range' 868 1).all checkA = true := by
  change (checkA 868 && true) = true
  simp only [ARow868, Bool.true_and]
theorem ALow27prefix4 : (List.range' 864 5).all checkA = true := by
  exact range_all_combine checkA 864 4 1 ALow27prefix3 ALow27single4
theorem ALow27single5 : (List.range' 869 1).all checkA = true := by
  change (checkA 869 && true) = true
  simp only [ARow869, Bool.true_and]
theorem ALow27prefix5 : (List.range' 864 6).all checkA = true := by
  exact range_all_combine checkA 864 5 1 ALow27prefix4 ALow27single5
theorem ALow27single6 : (List.range' 870 1).all checkA = true := by
  change (checkA 870 && true) = true
  simp only [ARow870, Bool.true_and]
theorem ALow27prefix6 : (List.range' 864 7).all checkA = true := by
  exact range_all_combine checkA 864 6 1 ALow27prefix5 ALow27single6
theorem ALow27single7 : (List.range' 871 1).all checkA = true := by
  change (checkA 871 && true) = true
  simp only [ARow871, Bool.true_and]
theorem ALow27prefix7 : (List.range' 864 8).all checkA = true := by
  exact range_all_combine checkA 864 7 1 ALow27prefix6 ALow27single7
theorem ALow27single8 : (List.range' 872 1).all checkA = true := by
  change (checkA 872 && true) = true
  simp only [ARow872, Bool.true_and]
theorem ALow27prefix8 : (List.range' 864 9).all checkA = true := by
  exact range_all_combine checkA 864 8 1 ALow27prefix7 ALow27single8
theorem ALow27single9 : (List.range' 873 1).all checkA = true := by
  change (checkA 873 && true) = true
  simp only [ARow873, Bool.true_and]
theorem ALow27prefix9 : (List.range' 864 10).all checkA = true := by
  exact range_all_combine checkA 864 9 1 ALow27prefix8 ALow27single9
theorem ALow27single10 : (List.range' 874 1).all checkA = true := by
  change (checkA 874 && true) = true
  simp only [ARow874, Bool.true_and]
theorem ALow27prefix10 : (List.range' 864 11).all checkA = true := by
  exact range_all_combine checkA 864 10 1 ALow27prefix9 ALow27single10
theorem ALow27single11 : (List.range' 875 1).all checkA = true := by
  change (checkA 875 && true) = true
  simp only [ARow875, Bool.true_and]
theorem ALow27prefix11 : (List.range' 864 12).all checkA = true := by
  exact range_all_combine checkA 864 11 1 ALow27prefix10 ALow27single11
theorem ALow27single12 : (List.range' 876 1).all checkA = true := by
  change (checkA 876 && true) = true
  simp only [ARow876, Bool.true_and]
theorem ALow27prefix12 : (List.range' 864 13).all checkA = true := by
  exact range_all_combine checkA 864 12 1 ALow27prefix11 ALow27single12
theorem ALow27single13 : (List.range' 877 1).all checkA = true := by
  change (checkA 877 && true) = true
  simp only [ARow877, Bool.true_and]
theorem ALow27prefix13 : (List.range' 864 14).all checkA = true := by
  exact range_all_combine checkA 864 13 1 ALow27prefix12 ALow27single13
theorem ALow27single14 : (List.range' 878 1).all checkA = true := by
  change (checkA 878 && true) = true
  simp only [ARow878, Bool.true_and]
theorem ALow27prefix14 : (List.range' 864 15).all checkA = true := by
  exact range_all_combine checkA 864 14 1 ALow27prefix13 ALow27single14
theorem ALow27single15 : (List.range' 879 1).all checkA = true := by
  change (checkA 879 && true) = true
  simp only [ARow879, Bool.true_and]
theorem ALow27prefix15 : (List.range' 864 16).all checkA = true := by
  exact range_all_combine checkA 864 15 1 ALow27prefix14 ALow27single15
theorem ALow27single16 : (List.range' 880 1).all checkA = true := by
  change (checkA 880 && true) = true
  simp only [ARow880, Bool.true_and]
theorem ALow27prefix16 : (List.range' 864 17).all checkA = true := by
  exact range_all_combine checkA 864 16 1 ALow27prefix15 ALow27single16
theorem ALow27single17 : (List.range' 881 1).all checkA = true := by
  change (checkA 881 && true) = true
  simp only [ARow881, Bool.true_and]
theorem ALow27prefix17 : (List.range' 864 18).all checkA = true := by
  exact range_all_combine checkA 864 17 1 ALow27prefix16 ALow27single17
theorem ALow27single18 : (List.range' 882 1).all checkA = true := by
  change (checkA 882 && true) = true
  simp only [ARow882, Bool.true_and]
theorem ALow27prefix18 : (List.range' 864 19).all checkA = true := by
  exact range_all_combine checkA 864 18 1 ALow27prefix17 ALow27single18
theorem ALow27single19 : (List.range' 883 1).all checkA = true := by
  change (checkA 883 && true) = true
  simp only [ARow883, Bool.true_and]
theorem ALow27prefix19 : (List.range' 864 20).all checkA = true := by
  exact range_all_combine checkA 864 19 1 ALow27prefix18 ALow27single19
theorem ALow27 : (List.range' 864 20).all checkA = true := ALow27prefix19
end SunIdealNumeric

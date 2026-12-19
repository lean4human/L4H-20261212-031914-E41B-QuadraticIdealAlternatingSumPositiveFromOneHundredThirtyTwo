import IdealNumericParts
namespace SunIdealNumeric
theorem RRow935part1 : blocks chiPrefix (fun q => (q : Int)) 935 903 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 935 903 33 28 936 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 935 875 936 (by decide)) (by decide)
theorem RRow935part0 : blocks chiPrefix (fun q => (q : Int)) 935 935 1 = (1039 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 935 935 1 32 33 (1010) (29) (1039)
    (by decide) (by decide) (by decide) (RRow935part1) (by decide)
theorem RRow935 : checkR 935 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow935part0]
  decide
theorem ARow935part1 : blocks rTable aTable 935 903 34 = (230 : Int) := by
  exact blocks_piece rTable aTable 935 903 34 27 936 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 935 876 936 (by decide)) (by decide)
theorem ARow935part0 : blocks rTable aTable 935 935 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 935 935 2 32 34 (-177) (230) (53)
    (by decide) (by decide) (by decide) (ARow935part1) (by decide)
theorem ARow935 : checkA 935 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (935 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow935part0]
  decide
theorem RRow934part1 : blocks chiPrefix (fun q => (q : Int)) 934 902 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 934 902 33 28 935 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 934 874 935 (by decide)) (by decide)
theorem RRow934part0 : blocks chiPrefix (fun q => (q : Int)) 934 934 1 = (1039 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 934 934 1 32 33 (1008) (31) (1039)
    (by decide) (by decide) (by decide) (RRow934part1) (by decide)
theorem RRow934 : checkR 934 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow934part0]
  decide
theorem ARow934part1 : blocks rTable aTable 934 902 34 = (230 : Int) := by
  exact blocks_piece rTable aTable 934 902 34 27 935 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 934 875 935 (by decide)) (by decide)
theorem ARow934part0 : blocks rTable aTable 934 934 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 934 934 2 32 34 (-177) (230) (53)
    (by decide) (by decide) (by decide) (ARow934part1) (by decide)
theorem ARow934 : checkA 934 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (934 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow934part0]
  decide
theorem RRow933part1 : blocks chiPrefix (fun q => (q : Int)) 933 901 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 933 901 33 28 934 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 933 873 934 (by decide)) (by decide)
theorem RRow933part0 : blocks chiPrefix (fun q => (q : Int)) 933 933 1 = (1037 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 933 933 1 32 33 (1007) (30) (1037)
    (by decide) (by decide) (by decide) (RRow933part1) (by decide)
theorem RRow933 : checkR 933 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow933part0]
  decide
theorem ARow933part1 : blocks rTable aTable 933 901 34 = (230 : Int) := by
  exact blocks_piece rTable aTable 933 901 34 27 934 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 933 874 934 (by decide)) (by decide)
theorem ARow933part0 : blocks rTable aTable 933 933 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 933 933 2 32 34 (-175) (230) (55)
    (by decide) (by decide) (by decide) (ARow933part1) (by decide)
theorem ARow933 : checkA 933 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (933 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow933part0]
  decide
theorem RRow932part1 : blocks chiPrefix (fun q => (q : Int)) 932 900 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 932 900 33 28 933 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 932 872 933 (by decide)) (by decide)
theorem RRow932part0 : blocks chiPrefix (fun q => (q : Int)) 932 932 1 = (1037 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 932 932 1 32 33 (1005) (32) (1037)
    (by decide) (by decide) (by decide) (RRow932part1) (by decide)
theorem RRow932 : checkR 932 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow932part0]
  decide
theorem ARow932part1 : blocks rTable aTable 932 900 34 = (230 : Int) := by
  exact blocks_piece rTable aTable 932 900 34 27 933 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 932 873 933 (by decide)) (by decide)
theorem ARow932part0 : blocks rTable aTable 932 932 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 932 932 2 32 34 (-175) (230) (55)
    (by decide) (by decide) (by decide) (ARow932part1) (by decide)
theorem ARow932 : checkA 932 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (932 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow932part0]
  decide
theorem RRow931part1 : blocks chiPrefix (fun q => (q : Int)) 931 899 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 931 899 33 28 932 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 931 871 932 (by decide)) (by decide)
theorem RRow931part0 : blocks chiPrefix (fun q => (q : Int)) 931 931 1 = (1035 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 931 931 1 32 33 (1004) (31) (1035)
    (by decide) (by decide) (by decide) (RRow931part1) (by decide)
theorem RRow931 : checkR 931 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow931part0]
  decide
theorem ARow931part1 : blocks rTable aTable 931 899 34 = (228 : Int) := by
  exact blocks_piece rTable aTable 931 899 34 27 932 (228) (0) (228)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 931 872 932 (by decide)) (by decide)
theorem ARow931part0 : blocks rTable aTable 931 931 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 931 931 2 32 34 (-175) (228) (53)
    (by decide) (by decide) (by decide) (ARow931part1) (by decide)
theorem ARow931 : checkA 931 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (931 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow931part0]
  decide
theorem RRow930part1 : blocks chiPrefix (fun q => (q : Int)) 930 898 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 930 898 33 28 931 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 930 870 931 (by decide)) (by decide)
theorem RRow930part0 : blocks chiPrefix (fun q => (q : Int)) 930 930 1 = (1033 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 930 930 1 32 33 (1003) (30) (1033)
    (by decide) (by decide) (by decide) (RRow930part1) (by decide)
theorem RRow930 : checkR 930 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow930part0]
  decide
theorem ARow930part1 : blocks rTable aTable 930 898 34 = (228 : Int) := by
  exact blocks_piece rTable aTable 930 898 34 27 931 (228) (0) (228)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 930 871 931 (by decide)) (by decide)
theorem ARow930part0 : blocks rTable aTable 930 930 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 930 930 2 32 34 (-173) (228) (55)
    (by decide) (by decide) (by decide) (ARow930part1) (by decide)
theorem ARow930 : checkA 930 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (930 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow930part0]
  decide
theorem RRow928part1 : blocks chiPrefix (fun q => (q : Int)) 928 896 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 928 896 34 27 929 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 928 869 929 (by decide)) (by decide)
theorem RRow928part0 : blocks chiPrefix (fun q => (q : Int)) 928 928 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 928 928 1 32 34 (1031) (0) (1031)
    (by decide) (by decide) (by decide) (RRow928part1) (by decide)
theorem RRow928 : checkR 928 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow928part0]
  decide
theorem ARow928part1 : blocks rTable aTable 928 896 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 928 896 35 26 929 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 928 870 929 (by decide)) (by decide)
theorem ARow928part0 : blocks rTable aTable 928 928 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 928 928 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow928part1) (by decide)
theorem ARow928 : checkA 928 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (928 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow928part0]
  decide
theorem RRow927part1 : blocks chiPrefix (fun q => (q : Int)) 927 895 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 927 895 34 27 928 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 927 868 928 (by decide)) (by decide)
theorem RRow927part0 : blocks chiPrefix (fun q => (q : Int)) 927 927 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 927 927 1 32 34 (1031) (0) (1031)
    (by decide) (by decide) (by decide) (RRow927part1) (by decide)
theorem RRow927 : checkR 927 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow927part0]
  decide
theorem ARow927part1 : blocks rTable aTable 927 895 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 927 895 35 26 928 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 927 869 928 (by decide)) (by decide)
theorem ARow927part0 : blocks rTable aTable 927 927 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 927 927 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow927part1) (by decide)
theorem ARow927 : checkA 927 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (927 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow927part0]
  decide
theorem RRow926part1 : blocks chiPrefix (fun q => (q : Int)) 926 894 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 926 894 34 27 927 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 926 867 927 (by decide)) (by decide)
theorem RRow926part0 : blocks chiPrefix (fun q => (q : Int)) 926 926 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 926 926 1 32 34 (1028) (3) (1031)
    (by decide) (by decide) (by decide) (RRow926part1) (by decide)
theorem RRow926 : checkR 926 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow926part0]
  decide
theorem ARow926part1 : blocks rTable aTable 926 894 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 926 894 35 26 927 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 926 868 927 (by decide)) (by decide)
theorem ARow926part0 : blocks rTable aTable 926 926 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 926 926 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow926part1) (by decide)
theorem ARow926 : checkA 926 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (926 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow926part0]
  decide
theorem RRow925part1 : blocks chiPrefix (fun q => (q : Int)) 925 893 34 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 925 893 34 27 926 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 925 866 926 (by decide)) (by decide)
theorem RRow925part0 : blocks chiPrefix (fun q => (q : Int)) 925 925 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 925 925 1 32 34 (1027) (4) (1031)
    (by decide) (by decide) (by decide) (RRow925part1) (by decide)
theorem RRow925 : checkR 925 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow925part0]
  decide
theorem ARow925part1 : blocks rTable aTable 925 893 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 925 893 35 26 926 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 925 867 926 (by decide)) (by decide)
theorem ARow925part0 : blocks rTable aTable 925 925 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 925 925 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow925part1) (by decide)
theorem ARow925 : checkA 925 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (925 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow925part0]
  decide
theorem RRow924part1 : blocks chiPrefix (fun q => (q : Int)) 924 892 34 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 924 892 34 27 925 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 924 865 925 (by decide)) (by decide)
theorem RRow924part0 : blocks chiPrefix (fun q => (q : Int)) 924 924 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 924 924 1 32 34 (1026) (5) (1031)
    (by decide) (by decide) (by decide) (RRow924part1) (by decide)
theorem RRow924 : checkR 924 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow924part0]
  decide
theorem ARow924part1 : blocks rTable aTable 924 892 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 924 892 35 26 925 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 924 866 925 (by decide)) (by decide)
theorem ARow924part0 : blocks rTable aTable 924 924 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 924 924 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow924part1) (by decide)
theorem ARow924 : checkA 924 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (924 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow924part0]
  decide
theorem RRow923part1 : blocks chiPrefix (fun q => (q : Int)) 923 891 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 923 891 33 27 924 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 923 864 924 (by decide)) (by decide)
theorem RRow923part0 : blocks chiPrefix (fun q => (q : Int)) 923 923 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 923 923 1 32 33 (997) (34) (1031)
    (by decide) (by decide) (by decide) (RRow923part1) (by decide)
theorem RRow923 : checkR 923 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow923part0]
  decide
theorem ARow923part1 : blocks rTable aTable 923 891 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 923 891 35 26 924 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 923 865 924 (by decide)) (by decide)
theorem ARow923part0 : blocks rTable aTable 923 923 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 923 923 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow923part1) (by decide)
theorem ARow923 : checkA 923 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (923 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow923part0]
  decide
theorem RRow922part1 : blocks chiPrefix (fun q => (q : Int)) 922 890 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 922 890 33 27 923 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 922 863 923 (by decide)) (by decide)
theorem RRow922part0 : blocks chiPrefix (fun q => (q : Int)) 922 922 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 922 922 1 32 33 (997) (34) (1031)
    (by decide) (by decide) (by decide) (RRow922part1) (by decide)
theorem RRow922 : checkR 922 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow922part0]
  decide
theorem ARow922part1 : blocks rTable aTable 922 890 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 922 890 35 26 923 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 922 864 923 (by decide)) (by decide)
theorem ARow922part0 : blocks rTable aTable 922 922 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 922 922 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow922part1) (by decide)
theorem ARow922 : checkA 922 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (922 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow922part0]
  decide
theorem RRow921part1 : blocks chiPrefix (fun q => (q : Int)) 921 889 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 921 889 33 27 922 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 921 862 922 (by decide)) (by decide)
theorem RRow921part0 : blocks chiPrefix (fun q => (q : Int)) 921 921 1 = (1031 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 921 921 1 32 33 (996) (35) (1031)
    (by decide) (by decide) (by decide) (RRow921part1) (by decide)
theorem RRow921 : checkR 921 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow921part0]
  decide
theorem ARow921part1 : blocks rTable aTable 921 889 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 921 889 35 26 922 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 921 863 922 (by decide)) (by decide)
theorem ARow921part0 : blocks rTable aTable 921 921 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 921 921 2 32 35 (-189) (242) (53)
    (by decide) (by decide) (by decide) (ARow921part1) (by decide)
theorem ARow921 : checkA 921 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (921 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow921part0]
  decide
theorem RRow920part1 : blocks chiPrefix (fun q => (q : Int)) 920 888 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 920 888 33 27 921 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 920 861 921 (by decide)) (by decide)
theorem RRow920part0 : blocks chiPrefix (fun q => (q : Int)) 920 920 1 = (1027 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 920 920 1 32 33 (994) (33) (1027)
    (by decide) (by decide) (by decide) (RRow920part1) (by decide)
theorem RRow920 : checkR 920 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow920part0]
  decide
theorem ARow920part1 : blocks rTable aTable 920 888 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 920 888 35 26 921 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 920 862 921 (by decide)) (by decide)
theorem ARow920part0 : blocks rTable aTable 920 920 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 920 920 2 32 35 (-185) (242) (57)
    (by decide) (by decide) (by decide) (ARow920part1) (by decide)
theorem ARow920 : checkA 920 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (920 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow920part0]
  decide
theorem RRow919part1 : blocks chiPrefix (fun q => (q : Int)) 919 887 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 919 887 33 27 920 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 919 860 920 (by decide)) (by decide)
theorem RRow919part0 : blocks chiPrefix (fun q => (q : Int)) 919 919 1 = (1027 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 919 919 1 32 33 (995) (32) (1027)
    (by decide) (by decide) (by decide) (RRow919part1) (by decide)
theorem RRow919 : checkR 919 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow919part0]
  decide
theorem ARow919part1 : blocks rTable aTable 919 887 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 919 887 35 26 920 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 919 861 920 (by decide)) (by decide)
theorem ARow919part0 : blocks rTable aTable 919 919 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 919 919 2 32 35 (-185) (242) (57)
    (by decide) (by decide) (by decide) (ARow919part1) (by decide)
theorem ARow919 : checkA 919 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (919 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow919part0]
  decide
theorem RHigh52single0 : (List.range' 833 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 935 && true) = true
  simp only [RRow935, Bool.true_and]
theorem RHigh52prefix0 : (List.range' 833 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh52single0
theorem RHigh52single1 : (List.range' 834 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 934 && true) = true
  simp only [RRow934, Bool.true_and]
theorem RHigh52prefix1 : (List.range' 833 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 1 1 RHigh52prefix0 RHigh52single1
theorem RHigh52single2 : (List.range' 835 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 933 && true) = true
  simp only [RRow933, Bool.true_and]
theorem RHigh52prefix2 : (List.range' 833 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 2 1 RHigh52prefix1 RHigh52single2
theorem RHigh52single3 : (List.range' 836 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 932 && true) = true
  simp only [RRow932, Bool.true_and]
theorem RHigh52prefix3 : (List.range' 833 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 3 1 RHigh52prefix2 RHigh52single3
theorem RHigh52single4 : (List.range' 837 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 931 && true) = true
  simp only [RRow931, Bool.true_and]
theorem RHigh52prefix4 : (List.range' 833 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 4 1 RHigh52prefix3 RHigh52single4
theorem RHigh52single5 : (List.range' 838 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 930 && true) = true
  simp only [RRow930, Bool.true_and]
theorem RHigh52prefix5 : (List.range' 833 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 5 1 RHigh52prefix4 RHigh52single5
theorem RHigh52single6 : (List.range' 839 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 928 && true) = true
  simp only [RRow928, Bool.true_and]
theorem RHigh52prefix6 : (List.range' 833 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 6 1 RHigh52prefix5 RHigh52single6
theorem RHigh52single7 : (List.range' 840 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 927 && true) = true
  simp only [RRow927, Bool.true_and]
theorem RHigh52prefix7 : (List.range' 833 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 7 1 RHigh52prefix6 RHigh52single7
theorem RHigh52single8 : (List.range' 841 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 926 && true) = true
  simp only [RRow926, Bool.true_and]
theorem RHigh52prefix8 : (List.range' 833 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 8 1 RHigh52prefix7 RHigh52single8
theorem RHigh52single9 : (List.range' 842 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 925 && true) = true
  simp only [RRow925, Bool.true_and]
theorem RHigh52prefix9 : (List.range' 833 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 9 1 RHigh52prefix8 RHigh52single9
theorem RHigh52single10 : (List.range' 843 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 924 && true) = true
  simp only [RRow924, Bool.true_and]
theorem RHigh52prefix10 : (List.range' 833 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 10 1 RHigh52prefix9 RHigh52single10
theorem RHigh52single11 : (List.range' 844 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 923 && true) = true
  simp only [RRow923, Bool.true_and]
theorem RHigh52prefix11 : (List.range' 833 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 11 1 RHigh52prefix10 RHigh52single11
theorem RHigh52single12 : (List.range' 845 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 922 && true) = true
  simp only [RRow922, Bool.true_and]
theorem RHigh52prefix12 : (List.range' 833 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 12 1 RHigh52prefix11 RHigh52single12
theorem RHigh52single13 : (List.range' 846 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 921 && true) = true
  simp only [RRow921, Bool.true_and]
theorem RHigh52prefix13 : (List.range' 833 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 13 1 RHigh52prefix12 RHigh52single13
theorem RHigh52single14 : (List.range' 847 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 920 && true) = true
  simp only [RRow920, Bool.true_and]
theorem RHigh52prefix14 : (List.range' 833 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 14 1 RHigh52prefix13 RHigh52single14
theorem RHigh52single15 : (List.range' 848 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 919 && true) = true
  simp only [RRow919, Bool.true_and]
theorem RHigh52prefix15 : (List.range' 833 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 833 15 1 RHigh52prefix14 RHigh52single15
theorem RHigh52 : (List.range' 833 16).all (fun k => checkR (limit/k)) = true := RHigh52prefix15
theorem AHigh52single0 : (List.range' 833 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 935 && true) = true
  simp only [ARow935, Bool.true_and]
theorem AHigh52prefix0 : (List.range' 833 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh52single0
theorem AHigh52single1 : (List.range' 834 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 934 && true) = true
  simp only [ARow934, Bool.true_and]
theorem AHigh52prefix1 : (List.range' 833 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 1 1 AHigh52prefix0 AHigh52single1
theorem AHigh52single2 : (List.range' 835 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 933 && true) = true
  simp only [ARow933, Bool.true_and]
theorem AHigh52prefix2 : (List.range' 833 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 2 1 AHigh52prefix1 AHigh52single2
theorem AHigh52single3 : (List.range' 836 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 932 && true) = true
  simp only [ARow932, Bool.true_and]
theorem AHigh52prefix3 : (List.range' 833 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 3 1 AHigh52prefix2 AHigh52single3
theorem AHigh52single4 : (List.range' 837 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 931 && true) = true
  simp only [ARow931, Bool.true_and]
theorem AHigh52prefix4 : (List.range' 833 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 4 1 AHigh52prefix3 AHigh52single4
theorem AHigh52single5 : (List.range' 838 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 930 && true) = true
  simp only [ARow930, Bool.true_and]
theorem AHigh52prefix5 : (List.range' 833 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 5 1 AHigh52prefix4 AHigh52single5
theorem AHigh52single6 : (List.range' 839 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 928 && true) = true
  simp only [ARow928, Bool.true_and]
theorem AHigh52prefix6 : (List.range' 833 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 6 1 AHigh52prefix5 AHigh52single6
theorem AHigh52single7 : (List.range' 840 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 927 && true) = true
  simp only [ARow927, Bool.true_and]
theorem AHigh52prefix7 : (List.range' 833 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 7 1 AHigh52prefix6 AHigh52single7
theorem AHigh52single8 : (List.range' 841 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 926 && true) = true
  simp only [ARow926, Bool.true_and]
theorem AHigh52prefix8 : (List.range' 833 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 8 1 AHigh52prefix7 AHigh52single8
theorem AHigh52single9 : (List.range' 842 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 925 && true) = true
  simp only [ARow925, Bool.true_and]
theorem AHigh52prefix9 : (List.range' 833 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 9 1 AHigh52prefix8 AHigh52single9
theorem AHigh52single10 : (List.range' 843 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 924 && true) = true
  simp only [ARow924, Bool.true_and]
theorem AHigh52prefix10 : (List.range' 833 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 10 1 AHigh52prefix9 AHigh52single10
theorem AHigh52single11 : (List.range' 844 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 923 && true) = true
  simp only [ARow923, Bool.true_and]
theorem AHigh52prefix11 : (List.range' 833 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 11 1 AHigh52prefix10 AHigh52single11
theorem AHigh52single12 : (List.range' 845 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 922 && true) = true
  simp only [ARow922, Bool.true_and]
theorem AHigh52prefix12 : (List.range' 833 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 12 1 AHigh52prefix11 AHigh52single12
theorem AHigh52single13 : (List.range' 846 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 921 && true) = true
  simp only [ARow921, Bool.true_and]
theorem AHigh52prefix13 : (List.range' 833 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 13 1 AHigh52prefix12 AHigh52single13
theorem AHigh52single14 : (List.range' 847 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 920 && true) = true
  simp only [ARow920, Bool.true_and]
theorem AHigh52prefix14 : (List.range' 833 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 14 1 AHigh52prefix13 AHigh52single14
theorem AHigh52single15 : (List.range' 848 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 919 && true) = true
  simp only [ARow919, Bool.true_and]
theorem AHigh52prefix15 : (List.range' 833 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 833 15 1 AHigh52prefix14 AHigh52single15
theorem AHigh52 : (List.range' 833 16).all (fun k => checkA (limit/k)) = true := AHigh52prefix15
end SunIdealNumeric

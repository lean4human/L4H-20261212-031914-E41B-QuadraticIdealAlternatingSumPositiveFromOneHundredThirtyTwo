import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1057part1 : blocks chiPrefix (fun q => (q : Int)) 1057 1025 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1057 1025 33 32 1058 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1057 993 1058 (by decide)) (by decide)
theorem RRow1057part0 : blocks chiPrefix (fun q => (q : Int)) 1057 1057 1 = (1170 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1057 1057 1 32 33 (1142) (28) (1170)
    (by decide) (by decide) (by decide) (RRow1057part1) (by decide)
theorem RRow1057 : checkR 1057 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1057part0]
  decide
theorem ARow1057part1 : blocks rTable aTable 1057 1025 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1057 1025 34 31 1058 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1057 994 1058 (by decide)) (by decide)
theorem ARow1057part0 : blocks rTable aTable 1057 1057 2 = (103 : Int) := by
  exact blocks_piece rTable aTable 1057 1057 2 32 34 (-117) (220) (103)
    (by decide) (by decide) (by decide) (ARow1057part1) (by decide)
theorem ARow1057 : checkA 1057 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1057 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1057part0]
  decide
theorem RRow1056part1 : blocks chiPrefix (fun q => (q : Int)) 1056 1024 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1056 1024 33 32 1057 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1056 992 1057 (by decide)) (by decide)
theorem RRow1056part0 : blocks chiPrefix (fun q => (q : Int)) 1056 1056 1 = (1170 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1056 1056 1 32 33 (1142) (28) (1170)
    (by decide) (by decide) (by decide) (RRow1056part1) (by decide)
theorem RRow1056 : checkR 1056 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1056part0]
  decide
theorem ARow1056part1 : blocks rTable aTable 1056 1024 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1056 1024 34 31 1057 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1056 993 1057 (by decide)) (by decide)
theorem ARow1056part0 : blocks rTable aTable 1056 1056 2 = (103 : Int) := by
  exact blocks_piece rTable aTable 1056 1056 2 32 34 (-117) (220) (103)
    (by decide) (by decide) (by decide) (ARow1056part1) (by decide)
theorem ARow1056 : checkA 1056 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1056 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1056part0]
  decide
theorem RRow1054part1 : blocks chiPrefix (fun q => (q : Int)) 1054 1022 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1054 1022 33 31 1055 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1054 991 1055 (by decide)) (by decide)
theorem RRow1054part0 : blocks chiPrefix (fun q => (q : Int)) 1054 1054 1 = (1166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1054 1054 1 32 33 (1139) (27) (1166)
    (by decide) (by decide) (by decide) (RRow1054part1) (by decide)
theorem RRow1054 : checkR 1054 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1054part0]
  decide
theorem ARow1054part1 : blocks rTable aTable 1054 1022 35 = (232 : Int) := by
  exact blocks_piece rTable aTable 1054 1022 35 30 1055 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1054 992 1055 (by decide)) (by decide)
theorem ARow1054part0 : blocks rTable aTable 1054 1054 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1054 1054 2 32 35 (-133) (232) (99)
    (by decide) (by decide) (by decide) (ARow1054part1) (by decide)
theorem ARow1054 : checkA 1054 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1054 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1054part0]
  decide
theorem RRow1053part1 : blocks chiPrefix (fun q => (q : Int)) 1053 1021 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1053 1021 33 31 1054 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1053 990 1054 (by decide)) (by decide)
theorem RRow1053part0 : blocks chiPrefix (fun q => (q : Int)) 1053 1053 1 = (1166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1053 1053 1 32 33 (1138) (28) (1166)
    (by decide) (by decide) (by decide) (RRow1053part1) (by decide)
theorem RRow1053 : checkR 1053 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1053part0]
  decide
theorem ARow1053part1 : blocks rTable aTable 1053 1021 34 = (216 : Int) := by
  exact blocks_piece rTable aTable 1053 1021 34 30 1054 (216) (0) (216)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1053 991 1054 (by decide)) (by decide)
theorem ARow1053part0 : blocks rTable aTable 1053 1053 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1053 1053 2 32 34 (-117) (216) (99)
    (by decide) (by decide) (by decide) (ARow1053part1) (by decide)
theorem ARow1053 : checkA 1053 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1053 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1053part0]
  decide
theorem RRow1051part1 : blocks chiPrefix (fun q => (q : Int)) 1051 1019 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1051 1019 33 31 1052 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1051 988 1052 (by decide)) (by decide)
theorem RRow1051part0 : blocks chiPrefix (fun q => (q : Int)) 1051 1051 1 = (1166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1051 1051 1 32 33 (1134) (32) (1166)
    (by decide) (by decide) (by decide) (RRow1051part1) (by decide)
theorem RRow1051 : checkR 1051 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1051part0]
  decide
theorem ARow1051part1 : blocks rTable aTable 1051 1019 34 = (216 : Int) := by
  exact blocks_piece rTable aTable 1051 1019 34 30 1052 (216) (0) (216)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1051 989 1052 (by decide)) (by decide)
theorem ARow1051part0 : blocks rTable aTable 1051 1051 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1051 1051 2 32 34 (-117) (216) (99)
    (by decide) (by decide) (by decide) (ARow1051part1) (by decide)
theorem ARow1051 : checkA 1051 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1051 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1051part0]
  decide
theorem RRow1050part1 : blocks chiPrefix (fun q => (q : Int)) 1050 1018 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1050 1018 33 31 1051 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1050 987 1051 (by decide)) (by decide)
theorem RRow1050part0 : blocks chiPrefix (fun q => (q : Int)) 1050 1050 1 = (1164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1050 1050 1 32 33 (1133) (31) (1164)
    (by decide) (by decide) (by decide) (RRow1050part1) (by decide)
theorem RRow1050 : checkR 1050 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1050part0]
  decide
theorem ARow1050part1 : blocks rTable aTable 1050 1018 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1050 1018 34 30 1051 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1050 988 1051 (by decide)) (by decide)
theorem ARow1050part0 : blocks rTable aTable 1050 1050 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 1050 1050 2 32 34 (-117) (214) (97)
    (by decide) (by decide) (by decide) (ARow1050part1) (by decide)
theorem ARow1050 : checkA 1050 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1050 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1050part0]
  decide
theorem RRow1049part1 : blocks chiPrefix (fun q => (q : Int)) 1049 1017 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1049 1017 33 31 1050 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1049 986 1050 (by decide)) (by decide)
theorem RRow1049part0 : blocks chiPrefix (fun q => (q : Int)) 1049 1049 1 = (1164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1049 1049 1 32 33 (1134) (30) (1164)
    (by decide) (by decide) (by decide) (RRow1049part1) (by decide)
theorem RRow1049 : checkR 1049 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1049part0]
  decide
theorem ARow1049part1 : blocks rTable aTable 1049 1017 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1049 1017 34 30 1050 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1049 987 1050 (by decide)) (by decide)
theorem ARow1049part0 : blocks rTable aTable 1049 1049 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 1049 1049 2 32 34 (-117) (214) (97)
    (by decide) (by decide) (by decide) (ARow1049part1) (by decide)
theorem ARow1049 : checkA 1049 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1049 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1049part0]
  decide
theorem RRow1047part1 : blocks chiPrefix (fun q => (q : Int)) 1047 1015 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1047 1015 33 31 1048 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1047 984 1048 (by decide)) (by decide)
theorem RRow1047part0 : blocks chiPrefix (fun q => (q : Int)) 1047 1047 1 = (1160 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1047 1047 1 32 33 (1132) (28) (1160)
    (by decide) (by decide) (by decide) (RRow1047part1) (by decide)
theorem RRow1047 : checkR 1047 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1047part0]
  decide
theorem ARow1047part1 : blocks rTable aTable 1047 1015 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1047 1015 34 30 1048 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1047 985 1048 (by decide)) (by decide)
theorem ARow1047part0 : blocks rTable aTable 1047 1047 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 1047 1047 2 32 34 (-115) (212) (97)
    (by decide) (by decide) (by decide) (ARow1047part1) (by decide)
theorem ARow1047 : checkA 1047 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1047 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1047part0]
  decide
theorem RRow1046part1 : blocks chiPrefix (fun q => (q : Int)) 1046 1014 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1046 1014 33 31 1047 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1046 983 1047 (by decide)) (by decide)
theorem RRow1046part0 : blocks chiPrefix (fun q => (q : Int)) 1046 1046 1 = (1160 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1046 1046 1 32 33 (1130) (30) (1160)
    (by decide) (by decide) (by decide) (RRow1046part1) (by decide)
theorem RRow1046 : checkR 1046 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1046part0]
  decide
theorem ARow1046part1 : blocks rTable aTable 1046 1014 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1046 1014 34 30 1047 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1046 984 1047 (by decide)) (by decide)
theorem ARow1046part0 : blocks rTable aTable 1046 1046 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 1046 1046 2 32 34 (-115) (212) (97)
    (by decide) (by decide) (by decide) (ARow1046part1) (by decide)
theorem ARow1046 : checkA 1046 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1046 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1046part0]
  decide
theorem RRow1044part1 : blocks chiPrefix (fun q => (q : Int)) 1044 1012 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1044 1012 33 31 1045 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1044 981 1045 (by decide)) (by decide)
theorem RRow1044part0 : blocks chiPrefix (fun q => (q : Int)) 1044 1044 1 = (1158 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1044 1044 1 32 33 (1127) (31) (1158)
    (by decide) (by decide) (by decide) (RRow1044part1) (by decide)
theorem RRow1044 : checkR 1044 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1044part0]
  decide
theorem ARow1044part1 : blocks rTable aTable 1044 1012 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1044 1012 34 30 1045 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1044 982 1045 (by decide)) (by decide)
theorem ARow1044part0 : blocks rTable aTable 1044 1044 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1044 1044 2 32 34 (-113) (212) (99)
    (by decide) (by decide) (by decide) (ARow1044part1) (by decide)
theorem ARow1044 : checkA 1044 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1044 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1044part0]
  decide
theorem RRow1043part1 : blocks chiPrefix (fun q => (q : Int)) 1043 1011 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1043 1011 33 31 1044 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1043 980 1044 (by decide)) (by decide)
theorem RRow1043part0 : blocks chiPrefix (fun q => (q : Int)) 1043 1043 1 = (1158 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1043 1043 1 32 33 (1125) (33) (1158)
    (by decide) (by decide) (by decide) (RRow1043part1) (by decide)
theorem RRow1043 : checkR 1043 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1043part0]
  decide
theorem ARow1043part1 : blocks rTable aTable 1043 1011 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1043 1011 34 30 1044 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1043 981 1044 (by decide)) (by decide)
theorem ARow1043part0 : blocks rTable aTable 1043 1043 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1043 1043 2 32 34 (-113) (212) (99)
    (by decide) (by decide) (by decide) (ARow1043part1) (by decide)
theorem ARow1043 : checkA 1043 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1043 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1043part0]
  decide
theorem RRow1041part1 : blocks chiPrefix (fun q => (q : Int)) 1041 1009 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1041 1009 33 31 1042 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1041 978 1042 (by decide)) (by decide)
theorem RRow1041part0 : blocks chiPrefix (fun q => (q : Int)) 1041 1041 1 = (1156 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1041 1041 1 32 33 (1124) (32) (1156)
    (by decide) (by decide) (by decide) (RRow1041part1) (by decide)
theorem RRow1041 : checkR 1041 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1041part0]
  decide
theorem ARow1041part1 : blocks rTable aTable 1041 1009 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1041 1009 34 30 1042 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1041 979 1042 (by decide)) (by decide)
theorem ARow1041part0 : blocks rTable aTable 1041 1041 2 = (101 : Int) := by
  exact blocks_piece rTable aTable 1041 1041 2 32 34 (-111) (212) (101)
    (by decide) (by decide) (by decide) (ARow1041part1) (by decide)
theorem ARow1041 : checkA 1041 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1041 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1041part0]
  decide
theorem RRow1040part1 : blocks chiPrefix (fun q => (q : Int)) 1040 1008 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1040 1008 33 31 1041 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1040 977 1041 (by decide)) (by decide)
theorem RRow1040part0 : blocks chiPrefix (fun q => (q : Int)) 1040 1040 1 = (1152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1040 1040 1 32 33 (1122) (30) (1152)
    (by decide) (by decide) (by decide) (RRow1040part1) (by decide)
theorem RRow1040 : checkR 1040 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1040part0]
  decide
theorem ARow1040part1 : blocks rTable aTable 1040 1008 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1040 1008 34 30 1041 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1040 978 1041 (by decide)) (by decide)
theorem ARow1040part0 : blocks rTable aTable 1040 1040 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 1040 1040 2 32 34 (-107) (212) (105)
    (by decide) (by decide) (by decide) (ARow1040part1) (by decide)
theorem ARow1040 : checkA 1040 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1040 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1040part0]
  decide
theorem RRow1039part1 : blocks chiPrefix (fun q => (q : Int)) 1039 1007 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1039 1007 33 31 1040 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1039 976 1040 (by decide)) (by decide)
theorem RRow1039part0 : blocks chiPrefix (fun q => (q : Int)) 1039 1039 1 = (1152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1039 1039 1 32 33 (1123) (29) (1152)
    (by decide) (by decide) (by decide) (RRow1039part1) (by decide)
theorem RRow1039 : checkR 1039 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1039part0]
  decide
theorem ARow1039part1 : blocks rTable aTable 1039 1007 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1039 1007 34 30 1040 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1039 977 1040 (by decide)) (by decide)
theorem ARow1039part0 : blocks rTable aTable 1039 1039 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 1039 1039 2 32 34 (-107) (212) (105)
    (by decide) (by decide) (by decide) (ARow1039part1) (by decide)
theorem ARow1039 : checkA 1039 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1039 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1039part0]
  decide
theorem RRow1037part1 : blocks chiPrefix (fun q => (q : Int)) 1037 1005 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1037 1005 33 31 1038 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1037 974 1038 (by decide)) (by decide)
theorem RRow1037part0 : blocks chiPrefix (fun q => (q : Int)) 1037 1037 1 = (1152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1037 1037 1 32 33 (1120) (32) (1152)
    (by decide) (by decide) (by decide) (RRow1037part1) (by decide)
theorem RRow1037 : checkR 1037 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1037part0]
  decide
theorem ARow1037part1 : blocks rTable aTable 1037 1005 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1037 1005 34 30 1038 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1037 975 1038 (by decide)) (by decide)
theorem ARow1037part0 : blocks rTable aTable 1037 1037 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 1037 1037 2 32 34 (-107) (212) (105)
    (by decide) (by decide) (by decide) (ARow1037part1) (by decide)
theorem ARow1037 : checkA 1037 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1037 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1037part0]
  decide
theorem RRow1036part1 : blocks chiPrefix (fun q => (q : Int)) 1036 1004 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1036 1004 33 31 1037 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1036 973 1037 (by decide)) (by decide)
theorem RRow1036part0 : blocks chiPrefix (fun q => (q : Int)) 1036 1036 1 = (1152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1036 1036 1 32 33 (1118) (34) (1152)
    (by decide) (by decide) (by decide) (RRow1036part1) (by decide)
theorem RRow1036 : checkR 1036 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1036part0]
  decide
theorem ARow1036part1 : blocks rTable aTable 1036 1004 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1036 1004 34 30 1037 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1036 974 1037 (by decide)) (by decide)
theorem ARow1036part0 : blocks rTable aTable 1036 1036 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 1036 1036 2 32 34 (-107) (212) (105)
    (by decide) (by decide) (by decide) (ARow1036part1) (by decide)
theorem ARow1036 : checkA 1036 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1036 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1036part0]
  decide
theorem RHigh46single0 : (List.range' 737 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1057 && true) = true
  simp only [RRow1057, Bool.true_and]
theorem RHigh46prefix0 : (List.range' 737 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh46single0
theorem RHigh46single1 : (List.range' 738 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1056 && true) = true
  simp only [RRow1056, Bool.true_and]
theorem RHigh46prefix1 : (List.range' 737 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 1 1 RHigh46prefix0 RHigh46single1
theorem RHigh46single2 : (List.range' 739 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1054 && true) = true
  simp only [RRow1054, Bool.true_and]
theorem RHigh46prefix2 : (List.range' 737 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 2 1 RHigh46prefix1 RHigh46single2
theorem RHigh46single3 : (List.range' 740 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1053 && true) = true
  simp only [RRow1053, Bool.true_and]
theorem RHigh46prefix3 : (List.range' 737 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 3 1 RHigh46prefix2 RHigh46single3
theorem RHigh46single4 : (List.range' 741 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1051 && true) = true
  simp only [RRow1051, Bool.true_and]
theorem RHigh46prefix4 : (List.range' 737 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 4 1 RHigh46prefix3 RHigh46single4
theorem RHigh46single5 : (List.range' 742 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1050 && true) = true
  simp only [RRow1050, Bool.true_and]
theorem RHigh46prefix5 : (List.range' 737 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 5 1 RHigh46prefix4 RHigh46single5
theorem RHigh46single6 : (List.range' 743 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1049 && true) = true
  simp only [RRow1049, Bool.true_and]
theorem RHigh46prefix6 : (List.range' 737 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 6 1 RHigh46prefix5 RHigh46single6
theorem RHigh46single7 : (List.range' 744 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1047 && true) = true
  simp only [RRow1047, Bool.true_and]
theorem RHigh46prefix7 : (List.range' 737 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 7 1 RHigh46prefix6 RHigh46single7
theorem RHigh46single8 : (List.range' 745 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1046 && true) = true
  simp only [RRow1046, Bool.true_and]
theorem RHigh46prefix8 : (List.range' 737 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 8 1 RHigh46prefix7 RHigh46single8
theorem RHigh46single9 : (List.range' 746 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1044 && true) = true
  simp only [RRow1044, Bool.true_and]
theorem RHigh46prefix9 : (List.range' 737 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 9 1 RHigh46prefix8 RHigh46single9
theorem RHigh46single10 : (List.range' 747 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1043 && true) = true
  simp only [RRow1043, Bool.true_and]
theorem RHigh46prefix10 : (List.range' 737 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 10 1 RHigh46prefix9 RHigh46single10
theorem RHigh46single11 : (List.range' 748 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1041 && true) = true
  simp only [RRow1041, Bool.true_and]
theorem RHigh46prefix11 : (List.range' 737 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 11 1 RHigh46prefix10 RHigh46single11
theorem RHigh46single12 : (List.range' 749 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1040 && true) = true
  simp only [RRow1040, Bool.true_and]
theorem RHigh46prefix12 : (List.range' 737 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 12 1 RHigh46prefix11 RHigh46single12
theorem RHigh46single13 : (List.range' 750 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1039 && true) = true
  simp only [RRow1039, Bool.true_and]
theorem RHigh46prefix13 : (List.range' 737 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 13 1 RHigh46prefix12 RHigh46single13
theorem RHigh46single14 : (List.range' 751 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1037 && true) = true
  simp only [RRow1037, Bool.true_and]
theorem RHigh46prefix14 : (List.range' 737 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 14 1 RHigh46prefix13 RHigh46single14
theorem RHigh46single15 : (List.range' 752 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1036 && true) = true
  simp only [RRow1036, Bool.true_and]
theorem RHigh46prefix15 : (List.range' 737 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 737 15 1 RHigh46prefix14 RHigh46single15
theorem RHigh46 : (List.range' 737 16).all (fun k => checkR (limit/k)) = true := RHigh46prefix15
theorem AHigh46single0 : (List.range' 737 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1057 && true) = true
  simp only [ARow1057, Bool.true_and]
theorem AHigh46prefix0 : (List.range' 737 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh46single0
theorem AHigh46single1 : (List.range' 738 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1056 && true) = true
  simp only [ARow1056, Bool.true_and]
theorem AHigh46prefix1 : (List.range' 737 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 1 1 AHigh46prefix0 AHigh46single1
theorem AHigh46single2 : (List.range' 739 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1054 && true) = true
  simp only [ARow1054, Bool.true_and]
theorem AHigh46prefix2 : (List.range' 737 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 2 1 AHigh46prefix1 AHigh46single2
theorem AHigh46single3 : (List.range' 740 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1053 && true) = true
  simp only [ARow1053, Bool.true_and]
theorem AHigh46prefix3 : (List.range' 737 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 3 1 AHigh46prefix2 AHigh46single3
theorem AHigh46single4 : (List.range' 741 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1051 && true) = true
  simp only [ARow1051, Bool.true_and]
theorem AHigh46prefix4 : (List.range' 737 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 4 1 AHigh46prefix3 AHigh46single4
theorem AHigh46single5 : (List.range' 742 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1050 && true) = true
  simp only [ARow1050, Bool.true_and]
theorem AHigh46prefix5 : (List.range' 737 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 5 1 AHigh46prefix4 AHigh46single5
theorem AHigh46single6 : (List.range' 743 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1049 && true) = true
  simp only [ARow1049, Bool.true_and]
theorem AHigh46prefix6 : (List.range' 737 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 6 1 AHigh46prefix5 AHigh46single6
theorem AHigh46single7 : (List.range' 744 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1047 && true) = true
  simp only [ARow1047, Bool.true_and]
theorem AHigh46prefix7 : (List.range' 737 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 7 1 AHigh46prefix6 AHigh46single7
theorem AHigh46single8 : (List.range' 745 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1046 && true) = true
  simp only [ARow1046, Bool.true_and]
theorem AHigh46prefix8 : (List.range' 737 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 8 1 AHigh46prefix7 AHigh46single8
theorem AHigh46single9 : (List.range' 746 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1044 && true) = true
  simp only [ARow1044, Bool.true_and]
theorem AHigh46prefix9 : (List.range' 737 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 9 1 AHigh46prefix8 AHigh46single9
theorem AHigh46single10 : (List.range' 747 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1043 && true) = true
  simp only [ARow1043, Bool.true_and]
theorem AHigh46prefix10 : (List.range' 737 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 10 1 AHigh46prefix9 AHigh46single10
theorem AHigh46single11 : (List.range' 748 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1041 && true) = true
  simp only [ARow1041, Bool.true_and]
theorem AHigh46prefix11 : (List.range' 737 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 11 1 AHigh46prefix10 AHigh46single11
theorem AHigh46single12 : (List.range' 749 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1040 && true) = true
  simp only [ARow1040, Bool.true_and]
theorem AHigh46prefix12 : (List.range' 737 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 12 1 AHigh46prefix11 AHigh46single12
theorem AHigh46single13 : (List.range' 750 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1039 && true) = true
  simp only [ARow1039, Bool.true_and]
theorem AHigh46prefix13 : (List.range' 737 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 13 1 AHigh46prefix12 AHigh46single13
theorem AHigh46single14 : (List.range' 751 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1037 && true) = true
  simp only [ARow1037, Bool.true_and]
theorem AHigh46prefix14 : (List.range' 737 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 14 1 AHigh46prefix13 AHigh46single14
theorem AHigh46single15 : (List.range' 752 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1036 && true) = true
  simp only [ARow1036, Bool.true_and]
theorem AHigh46prefix15 : (List.range' 737 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 737 15 1 AHigh46prefix14 AHigh46single15
theorem AHigh46 : (List.range' 737 16).all (fun k => checkA (limit/k)) = true := AHigh46prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1081part1 : blocks chiPrefix (fun q => (q : Int)) 1081 1049 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1081 1049 33 32 1082 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1081 1017 1082 (by decide)) (by decide)
theorem RRow1081part0 : blocks chiPrefix (fun q => (q : Int)) 1081 1081 1 = (1199 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1081 1081 1 32 33 (1167) (32) (1199)
    (by decide) (by decide) (by decide) (RRow1081part1) (by decide)
theorem RRow1081 : checkR 1081 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1081part0]
  decide
theorem ARow1081part1 : blocks rTable aTable 1081 1049 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1081 1049 34 31 1082 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1081 1018 1082 (by decide)) (by decide)
theorem ARow1081part0 : blocks rTable aTable 1081 1081 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 1081 1081 2 32 34 (-132) (222) (90)
    (by decide) (by decide) (by decide) (ARow1081part1) (by decide)
theorem ARow1081 : checkA 1081 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1081 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1081part0]
  decide
theorem RRow1079part1 : blocks chiPrefix (fun q => (q : Int)) 1079 1047 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1079 1047 33 32 1080 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1079 1015 1080 (by decide)) (by decide)
theorem RRow1079part0 : blocks chiPrefix (fun q => (q : Int)) 1079 1079 1 = (1199 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1079 1079 1 32 33 (1165) (34) (1199)
    (by decide) (by decide) (by decide) (RRow1079part1) (by decide)
theorem RRow1079 : checkR 1079 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1079part0]
  decide
theorem ARow1079part1 : blocks rTable aTable 1079 1047 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1079 1047 34 31 1080 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1079 1016 1080 (by decide)) (by decide)
theorem ARow1079part0 : blocks rTable aTable 1079 1079 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 1079 1079 2 32 34 (-132) (222) (90)
    (by decide) (by decide) (by decide) (ARow1079part1) (by decide)
theorem ARow1079 : checkA 1079 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1079 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1079part0]
  decide
theorem RRow1078part1 : blocks chiPrefix (fun q => (q : Int)) 1078 1046 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1078 1046 33 32 1079 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1078 1014 1079 (by decide)) (by decide)
theorem RRow1078part0 : blocks chiPrefix (fun q => (q : Int)) 1078 1078 1 = (1199 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1078 1078 1 32 33 (1165) (34) (1199)
    (by decide) (by decide) (by decide) (RRow1078part1) (by decide)
theorem RRow1078 : checkR 1078 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1078part0]
  decide
theorem ARow1078part1 : blocks rTable aTable 1078 1046 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1078 1046 34 31 1079 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1078 1015 1079 (by decide)) (by decide)
theorem ARow1078part0 : blocks rTable aTable 1078 1078 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 1078 1078 2 32 34 (-132) (222) (90)
    (by decide) (by decide) (by decide) (ARow1078part1) (by decide)
theorem ARow1078 : checkA 1078 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1078 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1078part0]
  decide
theorem RRow1076part1 : blocks chiPrefix (fun q => (q : Int)) 1076 1044 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1076 1044 33 32 1077 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1076 1012 1077 (by decide)) (by decide)
theorem RRow1076part0 : blocks chiPrefix (fun q => (q : Int)) 1076 1076 1 = (1197 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1076 1076 1 32 33 (1162) (35) (1197)
    (by decide) (by decide) (by decide) (RRow1076part1) (by decide)
theorem RRow1076 : checkR 1076 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1076part0]
  decide
theorem ARow1076part1 : blocks rTable aTable 1076 1044 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1076 1044 34 31 1077 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1076 1013 1077 (by decide)) (by decide)
theorem ARow1076part0 : blocks rTable aTable 1076 1076 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 1076 1076 2 32 34 (-134) (222) (88)
    (by decide) (by decide) (by decide) (ARow1076part1) (by decide)
theorem ARow1076 : checkA 1076 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1076 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1076part0]
  decide
theorem RRow1075part1 : blocks chiPrefix (fun q => (q : Int)) 1075 1043 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1075 1043 33 32 1076 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1075 1011 1076 (by decide)) (by decide)
theorem RRow1075part0 : blocks chiPrefix (fun q => (q : Int)) 1075 1075 1 = (1197 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1075 1075 1 32 33 (1161) (36) (1197)
    (by decide) (by decide) (by decide) (RRow1075part1) (by decide)
theorem RRow1075 : checkR 1075 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1075part0]
  decide
theorem ARow1075part1 : blocks rTable aTable 1075 1043 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1075 1043 34 31 1076 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1075 1012 1076 (by decide)) (by decide)
theorem ARow1075part0 : blocks rTable aTable 1075 1075 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 1075 1075 2 32 34 (-134) (222) (88)
    (by decide) (by decide) (by decide) (ARow1075part1) (by decide)
theorem ARow1075 : checkA 1075 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1075 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1075part0]
  decide
theorem RRow1073part1 : blocks chiPrefix (fun q => (q : Int)) 1073 1041 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1073 1041 33 32 1074 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1073 1009 1074 (by decide)) (by decide)
theorem RRow1073part0 : blocks chiPrefix (fun q => (q : Int)) 1073 1073 1 = (1191 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1073 1073 1 32 33 (1158) (33) (1191)
    (by decide) (by decide) (by decide) (RRow1073part1) (by decide)
theorem RRow1073 : checkR 1073 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1073part0]
  decide
theorem ARow1073part1 : blocks rTable aTable 1073 1041 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1073 1041 34 31 1074 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1073 1010 1074 (by decide)) (by decide)
theorem ARow1073part0 : blocks rTable aTable 1073 1073 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1073 1073 2 32 34 (-136) (222) (86)
    (by decide) (by decide) (by decide) (ARow1073part1) (by decide)
theorem ARow1073 : checkA 1073 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1073 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1073part0]
  decide
theorem RRow1072part1 : blocks chiPrefix (fun q => (q : Int)) 1072 1040 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1072 1040 33 32 1073 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1072 1008 1073 (by decide)) (by decide)
theorem RRow1072part0 : blocks chiPrefix (fun q => (q : Int)) 1072 1072 1 = (1191 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1072 1072 1 32 33 (1158) (33) (1191)
    (by decide) (by decide) (by decide) (RRow1072part1) (by decide)
theorem RRow1072 : checkR 1072 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1072part0]
  decide
theorem ARow1072part1 : blocks rTable aTable 1072 1040 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1072 1040 34 31 1073 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1072 1009 1073 (by decide)) (by decide)
theorem ARow1072part0 : blocks rTable aTable 1072 1072 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1072 1072 2 32 34 (-136) (222) (86)
    (by decide) (by decide) (by decide) (ARow1072part1) (by decide)
theorem ARow1072 : checkA 1072 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1072 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1072part0]
  decide
theorem RRow1070part1 : blocks chiPrefix (fun q => (q : Int)) 1070 1038 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1070 1038 33 32 1071 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1070 1006 1071 (by decide)) (by decide)
theorem RRow1070part0 : blocks chiPrefix (fun q => (q : Int)) 1070 1070 1 = (1189 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1070 1070 1 32 33 (1155) (34) (1189)
    (by decide) (by decide) (by decide) (RRow1070part1) (by decide)
theorem RRow1070 : checkR 1070 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1070part0]
  decide
theorem ARow1070part1 : blocks rTable aTable 1070 1038 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1070 1038 34 31 1071 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1070 1007 1071 (by decide)) (by decide)
theorem ARow1070part0 : blocks rTable aTable 1070 1070 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1070 1070 2 32 34 (-136) (220) (84)
    (by decide) (by decide) (by decide) (ARow1070part1) (by decide)
theorem ARow1070 : checkA 1070 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1070 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1070part0]
  decide
theorem RRow1069part1 : blocks chiPrefix (fun q => (q : Int)) 1069 1037 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1069 1037 33 32 1070 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1069 1005 1070 (by decide)) (by decide)
theorem RRow1069part0 : blocks chiPrefix (fun q => (q : Int)) 1069 1069 1 = (1189 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1069 1069 1 32 33 (1155) (34) (1189)
    (by decide) (by decide) (by decide) (RRow1069part1) (by decide)
theorem RRow1069 : checkR 1069 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1069part0]
  decide
theorem ARow1069part1 : blocks rTable aTable 1069 1037 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1069 1037 34 31 1070 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1069 1006 1070 (by decide)) (by decide)
theorem ARow1069part0 : blocks rTable aTable 1069 1069 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1069 1069 2 32 34 (-136) (220) (84)
    (by decide) (by decide) (by decide) (ARow1069part1) (by decide)
theorem ARow1069 : checkA 1069 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1069 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1069part0]
  decide
theorem RRow1067part1 : blocks chiPrefix (fun q => (q : Int)) 1067 1035 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1067 1035 33 32 1068 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1067 1003 1068 (by decide)) (by decide)
theorem RRow1067part0 : blocks chiPrefix (fun q => (q : Int)) 1067 1067 1 = (1185 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1067 1067 1 32 33 (1152) (33) (1185)
    (by decide) (by decide) (by decide) (RRow1067part1) (by decide)
theorem RRow1067 : checkR 1067 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1067part0]
  decide
theorem ARow1067part1 : blocks rTable aTable 1067 1035 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1067 1035 34 31 1068 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1067 1004 1068 (by decide)) (by decide)
theorem ARow1067part0 : blocks rTable aTable 1067 1067 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 1067 1067 2 32 34 (-132) (220) (88)
    (by decide) (by decide) (by decide) (ARow1067part1) (by decide)
theorem ARow1067 : checkA 1067 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1067 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1067part0]
  decide
theorem RRow1066part1 : blocks chiPrefix (fun q => (q : Int)) 1066 1034 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1066 1034 33 32 1067 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1066 1002 1067 (by decide)) (by decide)
theorem RRow1066part0 : blocks chiPrefix (fun q => (q : Int)) 1066 1066 1 = (1181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1066 1066 1 32 33 (1150) (31) (1181)
    (by decide) (by decide) (by decide) (RRow1066part1) (by decide)
theorem RRow1066 : checkR 1066 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1066part0]
  decide
theorem ARow1066part1 : blocks rTable aTable 1066 1034 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1066 1034 34 31 1067 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1066 1003 1067 (by decide)) (by decide)
theorem ARow1066part0 : blocks rTable aTable 1066 1066 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 1066 1066 2 32 34 (-128) (220) (92)
    (by decide) (by decide) (by decide) (ARow1066part1) (by decide)
theorem ARow1066 : checkA 1066 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1066 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1066part0]
  decide
theorem RRow1064part1 : blocks chiPrefix (fun q => (q : Int)) 1064 1032 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1064 1032 33 32 1065 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1064 1000 1065 (by decide)) (by decide)
theorem RRow1064part0 : blocks chiPrefix (fun q => (q : Int)) 1064 1064 1 = (1181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1064 1064 1 32 33 (1150) (31) (1181)
    (by decide) (by decide) (by decide) (RRow1064part1) (by decide)
theorem RRow1064 : checkR 1064 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1064part0]
  decide
theorem ARow1064part1 : blocks rTable aTable 1064 1032 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1064 1032 34 31 1065 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1064 1001 1065 (by decide)) (by decide)
theorem ARow1064part0 : blocks rTable aTable 1064 1064 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 1064 1064 2 32 34 (-128) (220) (92)
    (by decide) (by decide) (by decide) (ARow1064part1) (by decide)
theorem ARow1064 : checkA 1064 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1064 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1064part0]
  decide
theorem RRow1063part1 : blocks chiPrefix (fun q => (q : Int)) 1063 1031 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1063 1031 33 32 1064 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1063 999 1064 (by decide)) (by decide)
theorem RRow1063part0 : blocks chiPrefix (fun q => (q : Int)) 1063 1063 1 = (1181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1063 1063 1 32 33 (1149) (32) (1181)
    (by decide) (by decide) (by decide) (RRow1063part1) (by decide)
theorem RRow1063 : checkR 1063 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1063part0]
  decide
theorem ARow1063part1 : blocks rTable aTable 1063 1031 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1063 1031 34 31 1064 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1063 1000 1064 (by decide)) (by decide)
theorem ARow1063part0 : blocks rTable aTable 1063 1063 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 1063 1063 2 32 34 (-128) (220) (92)
    (by decide) (by decide) (by decide) (ARow1063part1) (by decide)
theorem ARow1063 : checkA 1063 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1063 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1063part0]
  decide
theorem RRow1061part1 : blocks chiPrefix (fun q => (q : Int)) 1061 1029 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1061 1029 33 32 1062 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1061 997 1062 (by decide)) (by decide)
theorem RRow1061part0 : blocks chiPrefix (fun q => (q : Int)) 1061 1061 1 = (1175 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1061 1061 1 32 33 (1145) (30) (1175)
    (by decide) (by decide) (by decide) (RRow1061part1) (by decide)
theorem RRow1061 : checkR 1061 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1061part0]
  decide
theorem ARow1061part1 : blocks rTable aTable 1061 1029 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1061 1029 34 31 1062 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1061 998 1062 (by decide)) (by decide)
theorem ARow1061part0 : blocks rTable aTable 1061 1061 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 1061 1061 2 32 34 (-122) (220) (98)
    (by decide) (by decide) (by decide) (ARow1061part1) (by decide)
theorem ARow1061 : checkA 1061 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1061 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1061part0]
  decide
theorem RRow1060part1 : blocks chiPrefix (fun q => (q : Int)) 1060 1028 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1060 1028 33 32 1061 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1060 996 1061 (by decide)) (by decide)
theorem RRow1060part0 : blocks chiPrefix (fun q => (q : Int)) 1060 1060 1 = (1175 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1060 1060 1 32 33 (1144) (31) (1175)
    (by decide) (by decide) (by decide) (RRow1060part1) (by decide)
theorem RRow1060 : checkR 1060 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1060part0]
  decide
theorem ARow1060part1 : blocks rTable aTable 1060 1028 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1060 1028 34 31 1061 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1060 997 1061 (by decide)) (by decide)
theorem ARow1060part0 : blocks rTable aTable 1060 1060 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 1060 1060 2 32 34 (-122) (220) (98)
    (by decide) (by decide) (by decide) (ARow1060part1) (by decide)
theorem ARow1060 : checkA 1060 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1060 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1060part0]
  decide
theorem RRow1058part1 : blocks chiPrefix (fun q => (q : Int)) 1058 1026 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1058 1026 33 32 1059 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1058 994 1059 (by decide)) (by decide)
theorem RRow1058part0 : blocks chiPrefix (fun q => (q : Int)) 1058 1058 1 = (1171 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1058 1058 1 32 33 (1142) (29) (1171)
    (by decide) (by decide) (by decide) (RRow1058part1) (by decide)
theorem RRow1058 : checkR 1058 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1058part0]
  decide
theorem ARow1058part1 : blocks rTable aTable 1058 1026 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1058 1026 34 31 1059 (220) (0) (220)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1058 995 1059 (by decide)) (by decide)
theorem ARow1058part0 : blocks rTable aTable 1058 1058 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1058 1058 2 32 34 (-118) (220) (102)
    (by decide) (by decide) (by decide) (ARow1058part1) (by decide)
theorem ARow1058 : checkA 1058 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1058 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1058part0]
  decide
theorem RHigh45single0 : (List.range' 721 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1081 && true) = true
  simp only [RRow1081, Bool.true_and]
theorem RHigh45prefix0 : (List.range' 721 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh45single0
theorem RHigh45single1 : (List.range' 722 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1079 && true) = true
  simp only [RRow1079, Bool.true_and]
theorem RHigh45prefix1 : (List.range' 721 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 1 1 RHigh45prefix0 RHigh45single1
theorem RHigh45single2 : (List.range' 723 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1078 && true) = true
  simp only [RRow1078, Bool.true_and]
theorem RHigh45prefix2 : (List.range' 721 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 2 1 RHigh45prefix1 RHigh45single2
theorem RHigh45single3 : (List.range' 724 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1076 && true) = true
  simp only [RRow1076, Bool.true_and]
theorem RHigh45prefix3 : (List.range' 721 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 3 1 RHigh45prefix2 RHigh45single3
theorem RHigh45single4 : (List.range' 725 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1075 && true) = true
  simp only [RRow1075, Bool.true_and]
theorem RHigh45prefix4 : (List.range' 721 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 4 1 RHigh45prefix3 RHigh45single4
theorem RHigh45single5 : (List.range' 726 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1073 && true) = true
  simp only [RRow1073, Bool.true_and]
theorem RHigh45prefix5 : (List.range' 721 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 5 1 RHigh45prefix4 RHigh45single5
theorem RHigh45single6 : (List.range' 727 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1072 && true) = true
  simp only [RRow1072, Bool.true_and]
theorem RHigh45prefix6 : (List.range' 721 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 6 1 RHigh45prefix5 RHigh45single6
theorem RHigh45single7 : (List.range' 728 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1070 && true) = true
  simp only [RRow1070, Bool.true_and]
theorem RHigh45prefix7 : (List.range' 721 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 7 1 RHigh45prefix6 RHigh45single7
theorem RHigh45single8 : (List.range' 729 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1069 && true) = true
  simp only [RRow1069, Bool.true_and]
theorem RHigh45prefix8 : (List.range' 721 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 8 1 RHigh45prefix7 RHigh45single8
theorem RHigh45single9 : (List.range' 730 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1067 && true) = true
  simp only [RRow1067, Bool.true_and]
theorem RHigh45prefix9 : (List.range' 721 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 9 1 RHigh45prefix8 RHigh45single9
theorem RHigh45single10 : (List.range' 731 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1066 && true) = true
  simp only [RRow1066, Bool.true_and]
theorem RHigh45prefix10 : (List.range' 721 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 10 1 RHigh45prefix9 RHigh45single10
theorem RHigh45single11 : (List.range' 732 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1064 && true) = true
  simp only [RRow1064, Bool.true_and]
theorem RHigh45prefix11 : (List.range' 721 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 11 1 RHigh45prefix10 RHigh45single11
theorem RHigh45single12 : (List.range' 733 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1063 && true) = true
  simp only [RRow1063, Bool.true_and]
theorem RHigh45prefix12 : (List.range' 721 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 12 1 RHigh45prefix11 RHigh45single12
theorem RHigh45single13 : (List.range' 734 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1061 && true) = true
  simp only [RRow1061, Bool.true_and]
theorem RHigh45prefix13 : (List.range' 721 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 13 1 RHigh45prefix12 RHigh45single13
theorem RHigh45single14 : (List.range' 735 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1060 && true) = true
  simp only [RRow1060, Bool.true_and]
theorem RHigh45prefix14 : (List.range' 721 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 14 1 RHigh45prefix13 RHigh45single14
theorem RHigh45single15 : (List.range' 736 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1058 && true) = true
  simp only [RRow1058, Bool.true_and]
theorem RHigh45prefix15 : (List.range' 721 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 721 15 1 RHigh45prefix14 RHigh45single15
theorem RHigh45 : (List.range' 721 16).all (fun k => checkR (limit/k)) = true := RHigh45prefix15
theorem AHigh45single0 : (List.range' 721 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1081 && true) = true
  simp only [ARow1081, Bool.true_and]
theorem AHigh45prefix0 : (List.range' 721 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh45single0
theorem AHigh45single1 : (List.range' 722 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1079 && true) = true
  simp only [ARow1079, Bool.true_and]
theorem AHigh45prefix1 : (List.range' 721 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 1 1 AHigh45prefix0 AHigh45single1
theorem AHigh45single2 : (List.range' 723 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1078 && true) = true
  simp only [ARow1078, Bool.true_and]
theorem AHigh45prefix2 : (List.range' 721 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 2 1 AHigh45prefix1 AHigh45single2
theorem AHigh45single3 : (List.range' 724 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1076 && true) = true
  simp only [ARow1076, Bool.true_and]
theorem AHigh45prefix3 : (List.range' 721 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 3 1 AHigh45prefix2 AHigh45single3
theorem AHigh45single4 : (List.range' 725 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1075 && true) = true
  simp only [ARow1075, Bool.true_and]
theorem AHigh45prefix4 : (List.range' 721 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 4 1 AHigh45prefix3 AHigh45single4
theorem AHigh45single5 : (List.range' 726 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1073 && true) = true
  simp only [ARow1073, Bool.true_and]
theorem AHigh45prefix5 : (List.range' 721 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 5 1 AHigh45prefix4 AHigh45single5
theorem AHigh45single6 : (List.range' 727 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1072 && true) = true
  simp only [ARow1072, Bool.true_and]
theorem AHigh45prefix6 : (List.range' 721 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 6 1 AHigh45prefix5 AHigh45single6
theorem AHigh45single7 : (List.range' 728 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1070 && true) = true
  simp only [ARow1070, Bool.true_and]
theorem AHigh45prefix7 : (List.range' 721 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 7 1 AHigh45prefix6 AHigh45single7
theorem AHigh45single8 : (List.range' 729 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1069 && true) = true
  simp only [ARow1069, Bool.true_and]
theorem AHigh45prefix8 : (List.range' 721 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 8 1 AHigh45prefix7 AHigh45single8
theorem AHigh45single9 : (List.range' 730 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1067 && true) = true
  simp only [ARow1067, Bool.true_and]
theorem AHigh45prefix9 : (List.range' 721 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 9 1 AHigh45prefix8 AHigh45single9
theorem AHigh45single10 : (List.range' 731 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1066 && true) = true
  simp only [ARow1066, Bool.true_and]
theorem AHigh45prefix10 : (List.range' 721 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 10 1 AHigh45prefix9 AHigh45single10
theorem AHigh45single11 : (List.range' 732 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1064 && true) = true
  simp only [ARow1064, Bool.true_and]
theorem AHigh45prefix11 : (List.range' 721 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 11 1 AHigh45prefix10 AHigh45single11
theorem AHigh45single12 : (List.range' 733 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1063 && true) = true
  simp only [ARow1063, Bool.true_and]
theorem AHigh45prefix12 : (List.range' 721 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 12 1 AHigh45prefix11 AHigh45single12
theorem AHigh45single13 : (List.range' 734 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1061 && true) = true
  simp only [ARow1061, Bool.true_and]
theorem AHigh45prefix13 : (List.range' 721 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 13 1 AHigh45prefix12 AHigh45single13
theorem AHigh45single14 : (List.range' 735 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1060 && true) = true
  simp only [ARow1060, Bool.true_and]
theorem AHigh45prefix14 : (List.range' 721 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 14 1 AHigh45prefix13 AHigh45single14
theorem AHigh45single15 : (List.range' 736 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1058 && true) = true
  simp only [ARow1058, Bool.true_and]
theorem AHigh45prefix15 : (List.range' 721 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 721 15 1 AHigh45prefix14 AHigh45single15
theorem AHigh45 : (List.range' 721 16).all (fun k => checkA (limit/k)) = true := AHigh45prefix15
end SunIdealNumeric

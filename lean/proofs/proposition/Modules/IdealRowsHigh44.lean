import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1105part2 : blocks chiPrefix (fun q => (q : Int)) 1105 1041 553 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1105 1041 553 1 1106 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1105 1040 1106 (by decide)) (by decide)
theorem RRow1105part1 : blocks chiPrefix (fun q => (q : Int)) 1105 1073 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1105 1073 33 32 553 (32) (1) (33)
    (by decide) (by decide) (by decide) (RRow1105part2) (by decide)
theorem RRow1105part0 : blocks chiPrefix (fun q => (q : Int)) 1105 1105 1 = (1226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1105 1105 1 32 33 (1193) (33) (1226)
    (by decide) (by decide) (by decide) (RRow1105part1) (by decide)
theorem RRow1105 : checkR 1105 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1105part0]
  decide
theorem ARow1105part1 : blocks rTable aTable 1105 1073 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1105 1073 34 32 1106 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1105 1041 1106 (by decide)) (by decide)
theorem ARow1105part0 : blocks rTable aTable 1105 1105 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1105 1105 2 32 34 (-119) (210) (91)
    (by decide) (by decide) (by decide) (ARow1105part1) (by decide)
theorem ARow1105 : checkA 1105 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1105 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1105part0]
  decide
theorem RRow1103part2 : blocks chiPrefix (fun q => (q : Int)) 1103 1039 552 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1103 1039 552 1 1104 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1103 1038 1104 (by decide)) (by decide)
theorem RRow1103part1 : blocks chiPrefix (fun q => (q : Int)) 1103 1071 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1103 1071 33 32 552 (34) (0) (34)
    (by decide) (by decide) (by decide) (RRow1103part2) (by decide)
theorem RRow1103part0 : blocks chiPrefix (fun q => (q : Int)) 1103 1103 1 = (1226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1103 1103 1 32 33 (1192) (34) (1226)
    (by decide) (by decide) (by decide) (RRow1103part1) (by decide)
theorem RRow1103 : checkR 1103 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1103part0]
  decide
theorem ARow1103part1 : blocks rTable aTable 1103 1071 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1103 1071 34 32 1104 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1103 1039 1104 (by decide)) (by decide)
theorem ARow1103part0 : blocks rTable aTable 1103 1103 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1103 1103 2 32 34 (-119) (210) (91)
    (by decide) (by decide) (by decide) (ARow1103part1) (by decide)
theorem ARow1103 : checkA 1103 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1103 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1103part0]
  decide
theorem RRow1102part2 : blocks chiPrefix (fun q => (q : Int)) 1102 1038 552 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1102 1038 552 1 1103 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1102 1037 1103 (by decide)) (by decide)
theorem RRow1102part1 : blocks chiPrefix (fun q => (q : Int)) 1102 1070 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1102 1070 33 32 552 (34) (1) (35)
    (by decide) (by decide) (by decide) (RRow1102part2) (by decide)
theorem RRow1102part0 : blocks chiPrefix (fun q => (q : Int)) 1102 1102 1 = (1226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1102 1102 1 32 33 (1191) (35) (1226)
    (by decide) (by decide) (by decide) (RRow1102part1) (by decide)
theorem RRow1102 : checkR 1102 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1102part0]
  decide
theorem ARow1102part1 : blocks rTable aTable 1102 1070 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1102 1070 34 32 1103 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1102 1038 1103 (by decide)) (by decide)
theorem ARow1102part0 : blocks rTable aTable 1102 1102 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1102 1102 2 32 34 (-119) (210) (91)
    (by decide) (by decide) (by decide) (ARow1102part1) (by decide)
theorem ARow1102 : checkA 1102 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1102 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1102part0]
  decide
theorem RRow1100part2 : blocks chiPrefix (fun q => (q : Int)) 1100 1036 551 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1100 1036 551 1 1101 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1100 1035 1101 (by decide)) (by decide)
theorem RRow1100part1 : blocks chiPrefix (fun q => (q : Int)) 1100 1068 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1100 1068 33 32 551 (37) (1) (38)
    (by decide) (by decide) (by decide) (RRow1100part2) (by decide)
theorem RRow1100part0 : blocks chiPrefix (fun q => (q : Int)) 1100 1100 1 = (1226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1100 1100 1 32 33 (1188) (38) (1226)
    (by decide) (by decide) (by decide) (RRow1100part1) (by decide)
theorem RRow1100 : checkR 1100 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1100part0]
  decide
theorem ARow1100part1 : blocks rTable aTable 1100 1068 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1100 1068 34 32 1101 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1100 1036 1101 (by decide)) (by decide)
theorem ARow1100part0 : blocks rTable aTable 1100 1100 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1100 1100 2 32 34 (-119) (210) (91)
    (by decide) (by decide) (by decide) (ARow1100part1) (by decide)
theorem ARow1100 : checkA 1100 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1100 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1100part0]
  decide
theorem RRow1099part2 : blocks chiPrefix (fun q => (q : Int)) 1099 1035 550 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1099 1035 550 1 1100 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1099 1034 1100 (by decide)) (by decide)
theorem RRow1099part1 : blocks chiPrefix (fun q => (q : Int)) 1099 1067 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1099 1067 33 32 550 (37) (1) (38)
    (by decide) (by decide) (by decide) (RRow1099part2) (by decide)
theorem RRow1099part0 : blocks chiPrefix (fun q => (q : Int)) 1099 1099 1 = (1224 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1099 1099 1 32 33 (1186) (38) (1224)
    (by decide) (by decide) (by decide) (RRow1099part1) (by decide)
theorem RRow1099 : checkR 1099 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1099part0]
  decide
theorem ARow1099part1 : blocks rTable aTable 1099 1067 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1099 1067 34 32 1100 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1099 1035 1100 (by decide)) (by decide)
theorem ARow1099part0 : blocks rTable aTable 1099 1099 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 1099 1099 2 32 34 (-117) (210) (93)
    (by decide) (by decide) (by decide) (ARow1099part1) (by decide)
theorem ARow1099 : checkA 1099 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1099 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1099part0]
  decide
theorem RRow1097part2 : blocks chiPrefix (fun q => (q : Int)) 1097 1033 549 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1097 1033 549 1 1098 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1097 1032 1098 (by decide)) (by decide)
theorem RRow1097part1 : blocks chiPrefix (fun q => (q : Int)) 1097 1065 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1097 1065 33 32 549 (42) (-1) (41)
    (by decide) (by decide) (by decide) (RRow1097part2) (by decide)
theorem RRow1097part0 : blocks chiPrefix (fun q => (q : Int)) 1097 1097 1 = (1224 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1097 1097 1 32 33 (1183) (41) (1224)
    (by decide) (by decide) (by decide) (RRow1097part1) (by decide)
theorem RRow1097 : checkR 1097 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1097part0]
  decide
theorem ARow1097part1 : blocks rTable aTable 1097 1065 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1097 1065 34 32 1098 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1097 1033 1098 (by decide)) (by decide)
theorem ARow1097part0 : blocks rTable aTable 1097 1097 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 1097 1097 2 32 34 (-117) (210) (93)
    (by decide) (by decide) (by decide) (ARow1097part1) (by decide)
theorem ARow1097 : checkA 1097 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1097 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1097part0]
  decide
theorem RRow1096part2 : blocks chiPrefix (fun q => (q : Int)) 1096 1032 549 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1096 1032 549 1 1097 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1096 1031 1097 (by decide)) (by decide)
theorem RRow1096part1 : blocks chiPrefix (fun q => (q : Int)) 1096 1064 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1096 1064 33 32 549 (42) (-2) (40)
    (by decide) (by decide) (by decide) (RRow1096part2) (by decide)
theorem RRow1096part0 : blocks chiPrefix (fun q => (q : Int)) 1096 1096 1 = (1222 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1096 1096 1 32 33 (1182) (40) (1222)
    (by decide) (by decide) (by decide) (RRow1096part1) (by decide)
theorem RRow1096 : checkR 1096 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1096part0]
  decide
theorem ARow1096part1 : blocks rTable aTable 1096 1064 34 = (208 : Int) := by
  exact blocks_piece rTable aTable 1096 1064 34 32 1097 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1096 1032 1097 (by decide)) (by decide)
theorem ARow1096part0 : blocks rTable aTable 1096 1096 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1096 1096 2 32 34 (-117) (208) (91)
    (by decide) (by decide) (by decide) (ARow1096part1) (by decide)
theorem ARow1096 : checkA 1096 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1096 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1096part0]
  decide
theorem RRow1094part2 : blocks chiPrefix (fun q => (q : Int)) 1094 1030 548 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1094 1030 548 1 1095 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1094 1029 1095 (by decide)) (by decide)
theorem RRow1094part1 : blocks chiPrefix (fun q => (q : Int)) 1094 1062 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1094 1062 33 32 548 (40) (-1) (39)
    (by decide) (by decide) (by decide) (RRow1094part2) (by decide)
theorem RRow1094part0 : blocks chiPrefix (fun q => (q : Int)) 1094 1094 1 = (1220 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1094 1094 1 32 33 (1181) (39) (1220)
    (by decide) (by decide) (by decide) (RRow1094part1) (by decide)
theorem RRow1094 : checkR 1094 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1094part0]
  decide
theorem ARow1094part1 : blocks rTable aTable 1094 1062 34 = (208 : Int) := by
  exact blocks_piece rTable aTable 1094 1062 34 32 1095 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1094 1030 1095 (by decide)) (by decide)
theorem ARow1094part0 : blocks rTable aTable 1094 1094 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 1094 1094 2 32 34 (-115) (208) (93)
    (by decide) (by decide) (by decide) (ARow1094part1) (by decide)
theorem ARow1094 : checkA 1094 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1094 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1094part0]
  decide
theorem RRow1093part2 : blocks chiPrefix (fun q => (q : Int)) 1093 1029 547 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1093 1029 547 1 1094 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1093 1028 1094 (by decide)) (by decide)
theorem RRow1093part1 : blocks chiPrefix (fun q => (q : Int)) 1093 1061 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1093 1061 33 32 547 (38) (0) (38)
    (by decide) (by decide) (by decide) (RRow1093part2) (by decide)
theorem RRow1093part0 : blocks chiPrefix (fun q => (q : Int)) 1093 1093 1 = (1218 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1093 1093 1 32 33 (1180) (38) (1218)
    (by decide) (by decide) (by decide) (RRow1093part1) (by decide)
theorem RRow1093 : checkR 1093 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1093part0]
  decide
theorem ARow1093part1 : blocks rTable aTable 1093 1061 34 = (208 : Int) := by
  exact blocks_piece rTable aTable 1093 1061 34 32 1094 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1093 1029 1094 (by decide)) (by decide)
theorem ARow1093part0 : blocks rTable aTable 1093 1093 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 1093 1093 2 32 34 (-113) (208) (95)
    (by decide) (by decide) (by decide) (ARow1093part1) (by decide)
theorem ARow1093 : checkA 1093 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1093 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1093part0]
  decide
theorem RRow1091part2 : blocks chiPrefix (fun q => (q : Int)) 1091 1027 546 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1091 1027 546 1 1092 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1091 1026 1092 (by decide)) (by decide)
theorem RRow1091part1 : blocks chiPrefix (fun q => (q : Int)) 1091 1059 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1091 1059 33 32 546 (37) (1) (38)
    (by decide) (by decide) (by decide) (RRow1091part2) (by decide)
theorem RRow1091part0 : blocks chiPrefix (fun q => (q : Int)) 1091 1091 1 = (1218 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1091 1091 1 32 33 (1180) (38) (1218)
    (by decide) (by decide) (by decide) (RRow1091part1) (by decide)
theorem RRow1091 : checkR 1091 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1091part0]
  decide
theorem ARow1091part1 : blocks rTable aTable 1091 1059 34 = (208 : Int) := by
  exact blocks_piece rTable aTable 1091 1059 34 32 1092 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1091 1027 1092 (by decide)) (by decide)
theorem ARow1091part0 : blocks rTable aTable 1091 1091 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 1091 1091 2 32 34 (-113) (208) (95)
    (by decide) (by decide) (by decide) (ARow1091part1) (by decide)
theorem ARow1091 : checkA 1091 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1091 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1091part0]
  decide
theorem RRow1090part2 : blocks chiPrefix (fun q => (q : Int)) 1090 1026 546 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1090 1026 546 1 1091 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1090 1025 1091 (by decide)) (by decide)
theorem RRow1090part1 : blocks chiPrefix (fun q => (q : Int)) 1090 1058 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1090 1058 33 32 546 (37) (0) (37)
    (by decide) (by decide) (by decide) (RRow1090part2) (by decide)
theorem RRow1090part0 : blocks chiPrefix (fun q => (q : Int)) 1090 1090 1 = (1216 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1090 1090 1 32 33 (1179) (37) (1216)
    (by decide) (by decide) (by decide) (RRow1090part1) (by decide)
theorem RRow1090 : checkR 1090 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1090part0]
  decide
theorem ARow1090part1 : blocks rTable aTable 1090 1058 34 = (206 : Int) := by
  exact blocks_piece rTable aTable 1090 1058 34 32 1091 (206) (0) (206)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1090 1026 1091 (by decide)) (by decide)
theorem ARow1090part0 : blocks rTable aTable 1090 1090 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 1090 1090 2 32 34 (-113) (206) (93)
    (by decide) (by decide) (by decide) (ARow1090part1) (by decide)
theorem ARow1090 : checkA 1090 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1090 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1090part0]
  decide
theorem RRow1088part1 : blocks chiPrefix (fun q => (q : Int)) 1088 1056 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1088 1056 33 32 1089 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1088 1024 1089 (by decide)) (by decide)
theorem RRow1088part0 : blocks chiPrefix (fun q => (q : Int)) 1088 1088 1 = (1207 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1088 1088 1 32 33 (1175) (32) (1207)
    (by decide) (by decide) (by decide) (RRow1088part1) (by decide)
theorem RRow1088 : checkR 1088 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1088part0]
  decide
theorem ARow1088part1 : blocks rTable aTable 1088 1056 35 = (230 : Int) := by
  exact blocks_piece rTable aTable 1088 1056 35 31 1089 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1088 1025 1089 (by decide)) (by decide)
theorem ARow1088part0 : blocks rTable aTable 1088 1088 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 1088 1088 2 32 35 (-132) (230) (98)
    (by decide) (by decide) (by decide) (ARow1088part1) (by decide)
theorem ARow1088 : checkA 1088 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1088 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1088part0]
  decide
theorem RRow1087part1 : blocks chiPrefix (fun q => (q : Int)) 1087 1055 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1087 1055 33 32 1088 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1087 1023 1088 (by decide)) (by decide)
theorem RRow1087part0 : blocks chiPrefix (fun q => (q : Int)) 1087 1087 1 = (1205 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1087 1087 1 32 33 (1173) (32) (1205)
    (by decide) (by decide) (by decide) (RRow1087part1) (by decide)
theorem RRow1087 : checkR 1087 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1087part0]
  decide
theorem ARow1087part1 : blocks rTable aTable 1087 1055 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1087 1055 34 31 1088 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1087 1024 1088 (by decide)) (by decide)
theorem ARow1087part0 : blocks rTable aTable 1087 1087 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1087 1087 2 32 34 (-118) (214) (96)
    (by decide) (by decide) (by decide) (ARow1087part1) (by decide)
theorem ARow1087 : checkA 1087 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1087 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1087part0]
  decide
theorem RRow1085part1 : blocks chiPrefix (fun q => (q : Int)) 1085 1053 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1085 1053 33 32 1086 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1085 1021 1086 (by decide)) (by decide)
theorem RRow1085part0 : blocks chiPrefix (fun q => (q : Int)) 1085 1085 1 = (1205 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1085 1085 1 32 33 (1170) (35) (1205)
    (by decide) (by decide) (by decide) (RRow1085part1) (by decide)
theorem RRow1085 : checkR 1085 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1085part0]
  decide
theorem ARow1085part1 : blocks rTable aTable 1085 1053 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1085 1053 34 31 1086 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1085 1022 1086 (by decide)) (by decide)
theorem ARow1085part0 : blocks rTable aTable 1085 1085 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1085 1085 2 32 34 (-118) (214) (96)
    (by decide) (by decide) (by decide) (ARow1085part1) (by decide)
theorem ARow1085 : checkA 1085 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1085 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1085part0]
  decide
theorem RRow1084part1 : blocks chiPrefix (fun q => (q : Int)) 1084 1052 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1084 1052 33 32 1085 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1084 1020 1085 (by decide)) (by decide)
theorem RRow1084part0 : blocks chiPrefix (fun q => (q : Int)) 1084 1084 1 = (1205 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1084 1084 1 32 33 (1172) (33) (1205)
    (by decide) (by decide) (by decide) (RRow1084part1) (by decide)
theorem RRow1084 : checkR 1084 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1084part0]
  decide
theorem ARow1084part1 : blocks rTable aTable 1084 1052 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1084 1052 34 31 1085 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1084 1021 1085 (by decide)) (by decide)
theorem ARow1084part0 : blocks rTable aTable 1084 1084 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1084 1084 2 32 34 (-118) (214) (96)
    (by decide) (by decide) (by decide) (ARow1084part1) (by decide)
theorem ARow1084 : checkA 1084 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1084 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1084part0]
  decide
theorem RRow1082part1 : blocks chiPrefix (fun q => (q : Int)) 1082 1050 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1082 1050 33 32 1083 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1082 1018 1083 (by decide)) (by decide)
theorem RRow1082part0 : blocks chiPrefix (fun q => (q : Int)) 1082 1082 1 = (1199 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1082 1082 1 32 33 (1168) (31) (1199)
    (by decide) (by decide) (by decide) (RRow1082part1) (by decide)
theorem RRow1082 : checkR 1082 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1082part0]
  decide
theorem ARow1082part1 : blocks rTable aTable 1082 1050 34 = (222 : Int) := by
  exact blocks_piece rTable aTable 1082 1050 34 31 1083 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1082 1019 1083 (by decide)) (by decide)
theorem ARow1082part0 : blocks rTable aTable 1082 1082 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 1082 1082 2 32 34 (-132) (222) (90)
    (by decide) (by decide) (by decide) (ARow1082part1) (by decide)
theorem ARow1082 : checkA 1082 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1082 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1082part0]
  decide
theorem RHigh44single0 : (List.range' 705 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1105 && true) = true
  simp only [RRow1105, Bool.true_and]
theorem RHigh44prefix0 : (List.range' 705 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh44single0
theorem RHigh44single1 : (List.range' 706 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1103 && true) = true
  simp only [RRow1103, Bool.true_and]
theorem RHigh44prefix1 : (List.range' 705 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 1 1 RHigh44prefix0 RHigh44single1
theorem RHigh44single2 : (List.range' 707 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1102 && true) = true
  simp only [RRow1102, Bool.true_and]
theorem RHigh44prefix2 : (List.range' 705 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 2 1 RHigh44prefix1 RHigh44single2
theorem RHigh44single3 : (List.range' 708 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1100 && true) = true
  simp only [RRow1100, Bool.true_and]
theorem RHigh44prefix3 : (List.range' 705 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 3 1 RHigh44prefix2 RHigh44single3
theorem RHigh44single4 : (List.range' 709 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1099 && true) = true
  simp only [RRow1099, Bool.true_and]
theorem RHigh44prefix4 : (List.range' 705 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 4 1 RHigh44prefix3 RHigh44single4
theorem RHigh44single5 : (List.range' 710 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1097 && true) = true
  simp only [RRow1097, Bool.true_and]
theorem RHigh44prefix5 : (List.range' 705 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 5 1 RHigh44prefix4 RHigh44single5
theorem RHigh44single6 : (List.range' 711 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1096 && true) = true
  simp only [RRow1096, Bool.true_and]
theorem RHigh44prefix6 : (List.range' 705 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 6 1 RHigh44prefix5 RHigh44single6
theorem RHigh44single7 : (List.range' 712 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1094 && true) = true
  simp only [RRow1094, Bool.true_and]
theorem RHigh44prefix7 : (List.range' 705 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 7 1 RHigh44prefix6 RHigh44single7
theorem RHigh44single8 : (List.range' 713 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1093 && true) = true
  simp only [RRow1093, Bool.true_and]
theorem RHigh44prefix8 : (List.range' 705 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 8 1 RHigh44prefix7 RHigh44single8
theorem RHigh44single9 : (List.range' 714 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1091 && true) = true
  simp only [RRow1091, Bool.true_and]
theorem RHigh44prefix9 : (List.range' 705 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 9 1 RHigh44prefix8 RHigh44single9
theorem RHigh44single10 : (List.range' 715 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1090 && true) = true
  simp only [RRow1090, Bool.true_and]
theorem RHigh44prefix10 : (List.range' 705 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 10 1 RHigh44prefix9 RHigh44single10
theorem RHigh44single11 : (List.range' 716 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1088 && true) = true
  simp only [RRow1088, Bool.true_and]
theorem RHigh44prefix11 : (List.range' 705 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 11 1 RHigh44prefix10 RHigh44single11
theorem RHigh44single12 : (List.range' 717 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1087 && true) = true
  simp only [RRow1087, Bool.true_and]
theorem RHigh44prefix12 : (List.range' 705 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 12 1 RHigh44prefix11 RHigh44single12
theorem RHigh44single13 : (List.range' 718 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1085 && true) = true
  simp only [RRow1085, Bool.true_and]
theorem RHigh44prefix13 : (List.range' 705 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 13 1 RHigh44prefix12 RHigh44single13
theorem RHigh44single14 : (List.range' 719 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1084 && true) = true
  simp only [RRow1084, Bool.true_and]
theorem RHigh44prefix14 : (List.range' 705 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 14 1 RHigh44prefix13 RHigh44single14
theorem RHigh44single15 : (List.range' 720 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1082 && true) = true
  simp only [RRow1082, Bool.true_and]
theorem RHigh44prefix15 : (List.range' 705 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 705 15 1 RHigh44prefix14 RHigh44single15
theorem RHigh44 : (List.range' 705 16).all (fun k => checkR (limit/k)) = true := RHigh44prefix15
theorem AHigh44single0 : (List.range' 705 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1105 && true) = true
  simp only [ARow1105, Bool.true_and]
theorem AHigh44prefix0 : (List.range' 705 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh44single0
theorem AHigh44single1 : (List.range' 706 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1103 && true) = true
  simp only [ARow1103, Bool.true_and]
theorem AHigh44prefix1 : (List.range' 705 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 1 1 AHigh44prefix0 AHigh44single1
theorem AHigh44single2 : (List.range' 707 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1102 && true) = true
  simp only [ARow1102, Bool.true_and]
theorem AHigh44prefix2 : (List.range' 705 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 2 1 AHigh44prefix1 AHigh44single2
theorem AHigh44single3 : (List.range' 708 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1100 && true) = true
  simp only [ARow1100, Bool.true_and]
theorem AHigh44prefix3 : (List.range' 705 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 3 1 AHigh44prefix2 AHigh44single3
theorem AHigh44single4 : (List.range' 709 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1099 && true) = true
  simp only [ARow1099, Bool.true_and]
theorem AHigh44prefix4 : (List.range' 705 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 4 1 AHigh44prefix3 AHigh44single4
theorem AHigh44single5 : (List.range' 710 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1097 && true) = true
  simp only [ARow1097, Bool.true_and]
theorem AHigh44prefix5 : (List.range' 705 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 5 1 AHigh44prefix4 AHigh44single5
theorem AHigh44single6 : (List.range' 711 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1096 && true) = true
  simp only [ARow1096, Bool.true_and]
theorem AHigh44prefix6 : (List.range' 705 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 6 1 AHigh44prefix5 AHigh44single6
theorem AHigh44single7 : (List.range' 712 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1094 && true) = true
  simp only [ARow1094, Bool.true_and]
theorem AHigh44prefix7 : (List.range' 705 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 7 1 AHigh44prefix6 AHigh44single7
theorem AHigh44single8 : (List.range' 713 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1093 && true) = true
  simp only [ARow1093, Bool.true_and]
theorem AHigh44prefix8 : (List.range' 705 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 8 1 AHigh44prefix7 AHigh44single8
theorem AHigh44single9 : (List.range' 714 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1091 && true) = true
  simp only [ARow1091, Bool.true_and]
theorem AHigh44prefix9 : (List.range' 705 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 9 1 AHigh44prefix8 AHigh44single9
theorem AHigh44single10 : (List.range' 715 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1090 && true) = true
  simp only [ARow1090, Bool.true_and]
theorem AHigh44prefix10 : (List.range' 705 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 10 1 AHigh44prefix9 AHigh44single10
theorem AHigh44single11 : (List.range' 716 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1088 && true) = true
  simp only [ARow1088, Bool.true_and]
theorem AHigh44prefix11 : (List.range' 705 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 11 1 AHigh44prefix10 AHigh44single11
theorem AHigh44single12 : (List.range' 717 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1087 && true) = true
  simp only [ARow1087, Bool.true_and]
theorem AHigh44prefix12 : (List.range' 705 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 12 1 AHigh44prefix11 AHigh44single12
theorem AHigh44single13 : (List.range' 718 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1085 && true) = true
  simp only [ARow1085, Bool.true_and]
theorem AHigh44prefix13 : (List.range' 705 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 13 1 AHigh44prefix12 AHigh44single13
theorem AHigh44single14 : (List.range' 719 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1084 && true) = true
  simp only [ARow1084, Bool.true_and]
theorem AHigh44prefix14 : (List.range' 705 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 14 1 AHigh44prefix13 AHigh44single14
theorem AHigh44single15 : (List.range' 720 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1082 && true) = true
  simp only [ARow1082, Bool.true_and]
theorem AHigh44prefix15 : (List.range' 705 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 705 15 1 AHigh44prefix14 AHigh44single15
theorem AHigh44 : (List.range' 705 16).all (fun k => checkA (limit/k)) = true := AHigh44prefix15
end SunIdealNumeric

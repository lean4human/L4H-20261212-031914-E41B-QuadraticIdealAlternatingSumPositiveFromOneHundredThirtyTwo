import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1158part2 : blocks chiPrefix (fun q => (q : Int)) 1158 1094 290 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1158 1094 290 3 1159 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1158 1091 1159 (by decide)) (by decide)
theorem RRow1158part1 : blocks chiPrefix (fun q => (q : Int)) 1158 1126 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1158 1126 33 32 290 (33) (1) (34)
    (by decide) (by decide) (by decide) (RRow1158part2) (by decide)
theorem RRow1158part0 : blocks chiPrefix (fun q => (q : Int)) 1158 1158 1 = (1284 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1158 1158 1 32 33 (1250) (34) (1284)
    (by decide) (by decide) (by decide) (RRow1158part1) (by decide)
theorem RRow1158 : checkR 1158 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1158part0]
  decide
theorem ARow1158part2 : blocks rTable aTable 1158 1094 387 = (639 : Int) := by
  exact blocks_piece rTable aTable 1158 1094 387 2 1159 (639) (0) (639)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1158 1092 1159 (by decide)) (by decide)
theorem ARow1158part1 : blocks rTable aTable 1158 1126 34 = (223 : Int) := by
  exact blocks_piece rTable aTable 1158 1126 34 32 387 (-416) (639) (223)
    (by decide) (by decide) (by decide) (ARow1158part2) (by decide)
theorem ARow1158part0 : blocks rTable aTable 1158 1158 2 = (69 : Int) := by
  exact blocks_piece rTable aTable 1158 1158 2 32 34 (-154) (223) (69)
    (by decide) (by decide) (by decide) (ARow1158part1) (by decide)
theorem ARow1158 : checkA 1158 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1158 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1158part0]
  decide
theorem RRow1156part2 : blocks chiPrefix (fun q => (q : Int)) 1156 1092 290 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1156 1092 290 3 1157 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1156 1089 1157 (by decide)) (by decide)
theorem RRow1156part1 : blocks chiPrefix (fun q => (q : Int)) 1156 1124 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1156 1124 33 32 290 (31) (1) (32)
    (by decide) (by decide) (by decide) (RRow1156part2) (by decide)
theorem RRow1156part0 : blocks chiPrefix (fun q => (q : Int)) 1156 1156 1 = (1280 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1156 1156 1 32 33 (1248) (32) (1280)
    (by decide) (by decide) (by decide) (RRow1156part1) (by decide)
theorem RRow1156 : checkR 1156 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1156part0]
  decide
theorem ARow1156part2 : blocks rTable aTable 1156 1092 386 = (639 : Int) := by
  exact blocks_piece rTable aTable 1156 1092 386 2 1157 (639) (0) (639)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1156 1090 1157 (by decide)) (by decide)
theorem ARow1156part1 : blocks rTable aTable 1156 1124 34 = (223 : Int) := by
  exact blocks_piece rTable aTable 1156 1124 34 32 386 (-416) (639) (223)
    (by decide) (by decide) (by decide) (ARow1156part2) (by decide)
theorem ARow1156part0 : blocks rTable aTable 1156 1156 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1156 1156 2 32 34 (-158) (223) (65)
    (by decide) (by decide) (by decide) (ARow1156part1) (by decide)
theorem ARow1156 : checkA 1156 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1156 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1156part0]
  decide
theorem RRow1154part2 : blocks chiPrefix (fun q => (q : Int)) 1154 1090 385 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1154 1090 385 2 1155 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1154 1088 1155 (by decide)) (by decide)
theorem RRow1154part1 : blocks chiPrefix (fun q => (q : Int)) 1154 1122 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1154 1122 33 32 385 (28) (2) (30)
    (by decide) (by decide) (by decide) (RRow1154part2) (by decide)
theorem RRow1154part0 : blocks chiPrefix (fun q => (q : Int)) 1154 1154 1 = (1277 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1154 1154 1 32 33 (1247) (30) (1277)
    (by decide) (by decide) (by decide) (RRow1154part1) (by decide)
theorem RRow1154 : checkR 1154 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1154part0]
  decide
theorem ARow1154part2 : blocks rTable aTable 1154 1090 578 = (639 : Int) := by
  exact blocks_piece rTable aTable 1154 1090 578 1 1155 (639) (0) (639)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1154 1089 1155 (by decide)) (by decide)
theorem ARow1154part1 : blocks rTable aTable 1154 1122 34 = (220 : Int) := by
  exact blocks_piece rTable aTable 1154 1122 34 32 578 (-419) (639) (220)
    (by decide) (by decide) (by decide) (ARow1154part2) (by decide)
theorem ARow1154part0 : blocks rTable aTable 1154 1154 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 1154 1154 2 32 34 (-154) (220) (66)
    (by decide) (by decide) (by decide) (ARow1154part1) (by decide)
theorem ARow1154 : checkA 1154 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1154 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1154part0]
  decide
theorem RRow1152part2 : blocks chiPrefix (fun q => (q : Int)) 1152 1088 385 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1152 1088 385 2 1153 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1152 1086 1153 (by decide)) (by decide)
theorem RRow1152part1 : blocks chiPrefix (fun q => (q : Int)) 1152 1120 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1152 1120 33 32 385 (28) (0) (28)
    (by decide) (by decide) (by decide) (RRow1152part2) (by decide)
theorem RRow1152part0 : blocks chiPrefix (fun q => (q : Int)) 1152 1152 1 = (1273 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1152 1152 1 32 33 (1245) (28) (1273)
    (by decide) (by decide) (by decide) (RRow1152part1) (by decide)
theorem RRow1152 : checkR 1152 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1152part0]
  decide
theorem ARow1152part2 : blocks rTable aTable 1152 1088 577 = (637 : Int) := by
  exact blocks_piece rTable aTable 1152 1088 577 1 1153 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1152 1087 1153 (by decide)) (by decide)
theorem ARow1152part1 : blocks rTable aTable 1152 1120 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1152 1120 34 32 577 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1152part2) (by decide)
theorem ARow1152part0 : blocks rTable aTable 1152 1152 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 1152 1152 2 32 34 (-152) (218) (66)
    (by decide) (by decide) (by decide) (ARow1152part1) (by decide)
theorem ARow1152 : checkA 1152 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1152 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1152part0]
  decide
theorem RRow1151part2 : blocks chiPrefix (fun q => (q : Int)) 1151 1087 384 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1151 1087 384 2 1152 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1151 1085 1152 (by decide)) (by decide)
theorem RRow1151part1 : blocks chiPrefix (fun q => (q : Int)) 1151 1119 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1151 1119 33 32 384 (28) (0) (28)
    (by decide) (by decide) (by decide) (RRow1151part2) (by decide)
theorem RRow1151part0 : blocks chiPrefix (fun q => (q : Int)) 1151 1151 1 = (1270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1151 1151 1 32 33 (1242) (28) (1270)
    (by decide) (by decide) (by decide) (RRow1151part1) (by decide)
theorem RRow1151 : checkR 1151 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1151part0]
  decide
theorem ARow1151part2 : blocks rTable aTable 1151 1087 576 = (637 : Int) := by
  exact blocks_piece rTable aTable 1151 1087 576 1 1152 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1151 1086 1152 (by decide)) (by decide)
theorem ARow1151part1 : blocks rTable aTable 1151 1119 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1151 1119 34 32 576 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1151part2) (by decide)
theorem ARow1151part0 : blocks rTable aTable 1151 1151 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1151 1151 2 32 34 (-155) (218) (63)
    (by decide) (by decide) (by decide) (ARow1151part1) (by decide)
theorem ARow1151 : checkA 1151 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1151 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1151part0]
  decide
theorem RRow1149part2 : blocks chiPrefix (fun q => (q : Int)) 1149 1085 384 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1149 1085 384 2 1150 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1149 1083 1150 (by decide)) (by decide)
theorem RRow1149part1 : blocks chiPrefix (fun q => (q : Int)) 1149 1117 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1149 1117 33 32 384 (27) (2) (29)
    (by decide) (by decide) (by decide) (RRow1149part2) (by decide)
theorem RRow1149part0 : blocks chiPrefix (fun q => (q : Int)) 1149 1149 1 = (1270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1149 1149 1 32 33 (1241) (29) (1270)
    (by decide) (by decide) (by decide) (RRow1149part1) (by decide)
theorem RRow1149 : checkR 1149 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1149part0]
  decide
theorem ARow1149part2 : blocks rTable aTable 1149 1085 575 = (637 : Int) := by
  exact blocks_piece rTable aTable 1149 1085 575 1 1150 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1149 1084 1150 (by decide)) (by decide)
theorem ARow1149part1 : blocks rTable aTable 1149 1117 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1149 1117 34 32 575 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1149part2) (by decide)
theorem ARow1149part0 : blocks rTable aTable 1149 1149 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1149 1149 2 32 34 (-155) (218) (63)
    (by decide) (by decide) (by decide) (ARow1149part1) (by decide)
theorem ARow1149 : checkA 1149 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1149 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1149part0]
  decide
theorem RRow1147part2 : blocks chiPrefix (fun q => (q : Int)) 1147 1083 383 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1147 1083 383 2 1148 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1147 1081 1148 (by decide)) (by decide)
theorem RRow1147part1 : blocks chiPrefix (fun q => (q : Int)) 1147 1115 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1147 1115 33 32 383 (30) (1) (31)
    (by decide) (by decide) (by decide) (RRow1147part2) (by decide)
theorem RRow1147part0 : blocks chiPrefix (fun q => (q : Int)) 1147 1147 1 = (1270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1147 1147 1 32 33 (1239) (31) (1270)
    (by decide) (by decide) (by decide) (RRow1147part1) (by decide)
theorem RRow1147 : checkR 1147 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1147part0]
  decide
theorem ARow1147part2 : blocks rTable aTable 1147 1083 574 = (637 : Int) := by
  exact blocks_piece rTable aTable 1147 1083 574 1 1148 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1147 1082 1148 (by decide)) (by decide)
theorem ARow1147part1 : blocks rTable aTable 1147 1115 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1147 1115 34 32 574 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1147part2) (by decide)
theorem ARow1147part0 : blocks rTable aTable 1147 1147 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1147 1147 2 32 34 (-155) (218) (63)
    (by decide) (by decide) (by decide) (ARow1147part1) (by decide)
theorem ARow1147 : checkA 1147 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1147 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1147part0]
  decide
theorem RRow1146part2 : blocks chiPrefix (fun q => (q : Int)) 1146 1082 383 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1146 1082 383 2 1147 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1146 1080 1147 (by decide)) (by decide)
theorem RRow1146part1 : blocks chiPrefix (fun q => (q : Int)) 1146 1114 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1146 1114 33 32 383 (31) (0) (31)
    (by decide) (by decide) (by decide) (RRow1146part2) (by decide)
theorem RRow1146part0 : blocks chiPrefix (fun q => (q : Int)) 1146 1146 1 = (1270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1146 1146 1 32 33 (1239) (31) (1270)
    (by decide) (by decide) (by decide) (RRow1146part1) (by decide)
theorem RRow1146 : checkR 1146 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1146part0]
  decide
theorem ARow1146part2 : blocks rTable aTable 1146 1082 574 = (637 : Int) := by
  exact blocks_piece rTable aTable 1146 1082 574 1 1147 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1146 1081 1147 (by decide)) (by decide)
theorem ARow1146part1 : blocks rTable aTable 1146 1114 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1146 1114 34 32 574 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1146part2) (by decide)
theorem ARow1146part0 : blocks rTable aTable 1146 1146 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1146 1146 2 32 34 (-155) (218) (63)
    (by decide) (by decide) (by decide) (ARow1146part1) (by decide)
theorem ARow1146 : checkA 1146 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1146 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1146part0]
  decide
theorem RRow1144part2 : blocks chiPrefix (fun q => (q : Int)) 1144 1080 382 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1144 1080 382 2 1145 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1144 1078 1145 (by decide)) (by decide)
theorem RRow1144part1 : blocks chiPrefix (fun q => (q : Int)) 1144 1112 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1144 1112 33 32 382 (33) (0) (33)
    (by decide) (by decide) (by decide) (RRow1144part2) (by decide)
theorem RRow1144part0 : blocks chiPrefix (fun q => (q : Int)) 1144 1144 1 = (1270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1144 1144 1 32 33 (1237) (33) (1270)
    (by decide) (by decide) (by decide) (RRow1144part1) (by decide)
theorem RRow1144 : checkR 1144 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1144part0]
  decide
theorem ARow1144part2 : blocks rTable aTable 1144 1080 573 = (637 : Int) := by
  exact blocks_piece rTable aTable 1144 1080 573 1 1145 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1144 1079 1145 (by decide)) (by decide)
theorem ARow1144part1 : blocks rTable aTable 1144 1112 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1144 1112 34 32 573 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1144part2) (by decide)
theorem ARow1144part0 : blocks rTable aTable 1144 1144 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1144 1144 2 32 34 (-155) (218) (63)
    (by decide) (by decide) (by decide) (ARow1144part1) (by decide)
theorem ARow1144 : checkA 1144 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1144 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1144part0]
  decide
theorem RRow1142part2 : blocks chiPrefix (fun q => (q : Int)) 1142 1078 381 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1142 1078 381 2 1143 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1142 1076 1143 (by decide)) (by decide)
theorem RRow1142part1 : blocks chiPrefix (fun q => (q : Int)) 1142 1110 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1142 1110 33 32 381 (38) (-1) (37)
    (by decide) (by decide) (by decide) (RRow1142part2) (by decide)
theorem RRow1142part0 : blocks chiPrefix (fun q => (q : Int)) 1142 1142 1 = (1270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1142 1142 1 32 33 (1233) (37) (1270)
    (by decide) (by decide) (by decide) (RRow1142part1) (by decide)
theorem RRow1142 : checkR 1142 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1142part0]
  decide
theorem ARow1142part2 : blocks rTable aTable 1142 1078 572 = (637 : Int) := by
  exact blocks_piece rTable aTable 1142 1078 572 1 1143 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1142 1077 1143 (by decide)) (by decide)
theorem ARow1142part1 : blocks rTable aTable 1142 1110 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1142 1110 34 32 572 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1142part2) (by decide)
theorem ARow1142part0 : blocks rTable aTable 1142 1142 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1142 1142 2 32 34 (-155) (218) (63)
    (by decide) (by decide) (by decide) (ARow1142part1) (by decide)
theorem ARow1142 : checkA 1142 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1142 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1142part0]
  decide
theorem RRow1141part2 : blocks chiPrefix (fun q => (q : Int)) 1141 1077 381 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1141 1077 381 2 1142 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1141 1075 1142 (by decide)) (by decide)
theorem RRow1141part1 : blocks chiPrefix (fun q => (q : Int)) 1141 1109 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1141 1109 33 32 381 (38) (-2) (36)
    (by decide) (by decide) (by decide) (RRow1141part2) (by decide)
theorem RRow1141part0 : blocks chiPrefix (fun q => (q : Int)) 1141 1141 1 = (1268 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1141 1141 1 32 33 (1232) (36) (1268)
    (by decide) (by decide) (by decide) (RRow1141part1) (by decide)
theorem RRow1141 : checkR 1141 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1141part0]
  decide
theorem ARow1141part2 : blocks rTable aTable 1141 1077 571 = (637 : Int) := by
  exact blocks_piece rTable aTable 1141 1077 571 1 1142 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1141 1076 1142 (by decide)) (by decide)
theorem ARow1141part1 : blocks rTable aTable 1141 1109 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1141 1109 34 32 571 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1141part2) (by decide)
theorem ARow1141part0 : blocks rTable aTable 1141 1141 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1141 1141 2 32 34 (-153) (218) (65)
    (by decide) (by decide) (by decide) (ARow1141part1) (by decide)
theorem ARow1141 : checkA 1141 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1141 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1141part0]
  decide
theorem RRow1139part2 : blocks chiPrefix (fun q => (q : Int)) 1139 1075 380 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1139 1075 380 2 1140 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1139 1073 1140 (by decide)) (by decide)
theorem RRow1139part1 : blocks chiPrefix (fun q => (q : Int)) 1139 1107 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1139 1107 33 32 380 (38) (-1) (37)
    (by decide) (by decide) (by decide) (RRow1139part2) (by decide)
theorem RRow1139part0 : blocks chiPrefix (fun q => (q : Int)) 1139 1139 1 = (1268 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1139 1139 1 32 33 (1231) (37) (1268)
    (by decide) (by decide) (by decide) (RRow1139part1) (by decide)
theorem RRow1139 : checkR 1139 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1139part0]
  decide
theorem ARow1139part2 : blocks rTable aTable 1139 1075 570 = (637 : Int) := by
  exact blocks_piece rTable aTable 1139 1075 570 1 1140 (637) (0) (637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1139 1074 1140 (by decide)) (by decide)
theorem ARow1139part1 : blocks rTable aTable 1139 1107 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1139 1107 34 32 570 (-419) (637) (218)
    (by decide) (by decide) (by decide) (ARow1139part2) (by decide)
theorem ARow1139part0 : blocks rTable aTable 1139 1139 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1139 1139 2 32 34 (-153) (218) (65)
    (by decide) (by decide) (by decide) (ARow1139part1) (by decide)
theorem ARow1139 : checkA 1139 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1139 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1139part0]
  decide
theorem RRow1137part2 : blocks chiPrefix (fun q => (q : Int)) 1137 1073 380 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1137 1073 380 2 1138 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1137 1071 1138 (by decide)) (by decide)
theorem RRow1137part1 : blocks chiPrefix (fun q => (q : Int)) 1137 1105 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1137 1105 33 32 380 (37) (-3) (34)
    (by decide) (by decide) (by decide) (RRow1137part2) (by decide)
theorem RRow1137part0 : blocks chiPrefix (fun q => (q : Int)) 1137 1137 1 = (1262 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1137 1137 1 32 33 (1228) (34) (1262)
    (by decide) (by decide) (by decide) (RRow1137part1) (by decide)
theorem RRow1137 : checkR 1137 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1137part0]
  decide
theorem ARow1137part2 : blocks rTable aTable 1137 1073 569 = (633 : Int) := by
  exact blocks_piece rTable aTable 1137 1073 569 1 1138 (633) (0) (633)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1137 1072 1138 (by decide)) (by decide)
theorem ARow1137part1 : blocks rTable aTable 1137 1105 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1137 1105 34 32 569 (-415) (633) (218)
    (by decide) (by decide) (by decide) (ARow1137part2) (by decide)
theorem ARow1137part0 : blocks rTable aTable 1137 1137 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 1137 1137 2 32 34 (-147) (218) (71)
    (by decide) (by decide) (by decide) (ARow1137part1) (by decide)
theorem ARow1137 : checkA 1137 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1137 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1137part0]
  decide
theorem RRow1136part2 : blocks chiPrefix (fun q => (q : Int)) 1136 1072 379 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1136 1072 379 2 1137 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1136 1070 1137 (by decide)) (by decide)
theorem RRow1136part1 : blocks chiPrefix (fun q => (q : Int)) 1136 1104 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1136 1104 33 32 379 (34) (-2) (32)
    (by decide) (by decide) (by decide) (RRow1136part2) (by decide)
theorem RRow1136part0 : blocks chiPrefix (fun q => (q : Int)) 1136 1136 1 = (1258 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1136 1136 1 32 33 (1226) (32) (1258)
    (by decide) (by decide) (by decide) (RRow1136part1) (by decide)
theorem RRow1136 : checkR 1136 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1136part0]
  decide
theorem ARow1136part2 : blocks rTable aTable 1136 1072 569 = (629 : Int) := by
  exact blocks_piece rTable aTable 1136 1072 569 1 1137 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1136 1071 1137 (by decide)) (by decide)
theorem ARow1136part1 : blocks rTable aTable 1136 1104 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1136 1104 34 32 569 (-411) (629) (218)
    (by decide) (by decide) (by decide) (ARow1136part2) (by decide)
theorem ARow1136part0 : blocks rTable aTable 1136 1136 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 1136 1136 2 32 34 (-143) (218) (75)
    (by decide) (by decide) (by decide) (ARow1136part1) (by decide)
theorem ARow1136 : checkA 1136 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1136 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1136part0]
  decide
theorem RRow1134part2 : blocks chiPrefix (fun q => (q : Int)) 1134 1070 379 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1134 1070 379 2 1135 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1134 1068 1135 (by decide)) (by decide)
theorem RRow1134part1 : blocks chiPrefix (fun q => (q : Int)) 1134 1102 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1134 1102 33 32 379 (34) (-1) (33)
    (by decide) (by decide) (by decide) (RRow1134part2) (by decide)
theorem RRow1134part0 : blocks chiPrefix (fun q => (q : Int)) 1134 1134 1 = (1258 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1134 1134 1 32 33 (1225) (33) (1258)
    (by decide) (by decide) (by decide) (RRow1134part1) (by decide)
theorem RRow1134 : checkR 1134 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1134part0]
  decide
theorem ARow1134part2 : blocks rTable aTable 1134 1070 568 = (629 : Int) := by
  exact blocks_piece rTable aTable 1134 1070 568 1 1135 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1134 1069 1135 (by decide)) (by decide)
theorem ARow1134part1 : blocks rTable aTable 1134 1102 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1134 1102 34 32 568 (-411) (629) (218)
    (by decide) (by decide) (by decide) (ARow1134part2) (by decide)
theorem ARow1134part0 : blocks rTable aTable 1134 1134 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 1134 1134 2 32 34 (-143) (218) (75)
    (by decide) (by decide) (by decide) (ARow1134part1) (by decide)
theorem ARow1134 : checkA 1134 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1134 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1134part0]
  decide
theorem RRow1132part2 : blocks chiPrefix (fun q => (q : Int)) 1132 1068 378 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1132 1068 378 2 1133 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1132 1066 1133 (by decide)) (by decide)
theorem RRow1132part1 : blocks chiPrefix (fun q => (q : Int)) 1132 1100 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1132 1100 33 32 378 (36) (1) (37)
    (by decide) (by decide) (by decide) (RRow1132part2) (by decide)
theorem RRow1132part0 : blocks chiPrefix (fun q => (q : Int)) 1132 1132 1 = (1258 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1132 1132 1 32 33 (1221) (37) (1258)
    (by decide) (by decide) (by decide) (RRow1132part1) (by decide)
theorem RRow1132 : checkR 1132 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1132part0]
  decide
theorem ARow1132part2 : blocks rTable aTable 1132 1068 567 = (629 : Int) := by
  exact blocks_piece rTable aTable 1132 1068 567 1 1133 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1132 1067 1133 (by decide)) (by decide)
theorem ARow1132part1 : blocks rTable aTable 1132 1100 34 = (218 : Int) := by
  exact blocks_piece rTable aTable 1132 1100 34 32 567 (-411) (629) (218)
    (by decide) (by decide) (by decide) (ARow1132part2) (by decide)
theorem ARow1132part0 : blocks rTable aTable 1132 1132 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 1132 1132 2 32 34 (-143) (218) (75)
    (by decide) (by decide) (by decide) (ARow1132part1) (by decide)
theorem ARow1132 : checkA 1132 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1132 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1132part0]
  decide
theorem RHigh42single0 : (List.range' 673 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1158 && true) = true
  simp only [RRow1158, Bool.true_and]
theorem RHigh42prefix0 : (List.range' 673 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh42single0
theorem RHigh42single1 : (List.range' 674 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1156 && true) = true
  simp only [RRow1156, Bool.true_and]
theorem RHigh42prefix1 : (List.range' 673 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 1 1 RHigh42prefix0 RHigh42single1
theorem RHigh42single2 : (List.range' 675 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1154 && true) = true
  simp only [RRow1154, Bool.true_and]
theorem RHigh42prefix2 : (List.range' 673 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 2 1 RHigh42prefix1 RHigh42single2
theorem RHigh42single3 : (List.range' 676 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1152 && true) = true
  simp only [RRow1152, Bool.true_and]
theorem RHigh42prefix3 : (List.range' 673 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 3 1 RHigh42prefix2 RHigh42single3
theorem RHigh42single4 : (List.range' 677 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1151 && true) = true
  simp only [RRow1151, Bool.true_and]
theorem RHigh42prefix4 : (List.range' 673 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 4 1 RHigh42prefix3 RHigh42single4
theorem RHigh42single5 : (List.range' 678 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1149 && true) = true
  simp only [RRow1149, Bool.true_and]
theorem RHigh42prefix5 : (List.range' 673 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 5 1 RHigh42prefix4 RHigh42single5
theorem RHigh42single6 : (List.range' 679 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1147 && true) = true
  simp only [RRow1147, Bool.true_and]
theorem RHigh42prefix6 : (List.range' 673 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 6 1 RHigh42prefix5 RHigh42single6
theorem RHigh42single7 : (List.range' 680 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1146 && true) = true
  simp only [RRow1146, Bool.true_and]
theorem RHigh42prefix7 : (List.range' 673 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 7 1 RHigh42prefix6 RHigh42single7
theorem RHigh42single8 : (List.range' 681 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1144 && true) = true
  simp only [RRow1144, Bool.true_and]
theorem RHigh42prefix8 : (List.range' 673 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 8 1 RHigh42prefix7 RHigh42single8
theorem RHigh42single9 : (List.range' 682 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1142 && true) = true
  simp only [RRow1142, Bool.true_and]
theorem RHigh42prefix9 : (List.range' 673 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 9 1 RHigh42prefix8 RHigh42single9
theorem RHigh42single10 : (List.range' 683 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1141 && true) = true
  simp only [RRow1141, Bool.true_and]
theorem RHigh42prefix10 : (List.range' 673 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 10 1 RHigh42prefix9 RHigh42single10
theorem RHigh42single11 : (List.range' 684 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1139 && true) = true
  simp only [RRow1139, Bool.true_and]
theorem RHigh42prefix11 : (List.range' 673 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 11 1 RHigh42prefix10 RHigh42single11
theorem RHigh42single12 : (List.range' 685 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1137 && true) = true
  simp only [RRow1137, Bool.true_and]
theorem RHigh42prefix12 : (List.range' 673 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 12 1 RHigh42prefix11 RHigh42single12
theorem RHigh42single13 : (List.range' 686 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1136 && true) = true
  simp only [RRow1136, Bool.true_and]
theorem RHigh42prefix13 : (List.range' 673 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 13 1 RHigh42prefix12 RHigh42single13
theorem RHigh42single14 : (List.range' 687 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1134 && true) = true
  simp only [RRow1134, Bool.true_and]
theorem RHigh42prefix14 : (List.range' 673 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 14 1 RHigh42prefix13 RHigh42single14
theorem RHigh42single15 : (List.range' 688 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1132 && true) = true
  simp only [RRow1132, Bool.true_and]
theorem RHigh42prefix15 : (List.range' 673 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 673 15 1 RHigh42prefix14 RHigh42single15
theorem RHigh42 : (List.range' 673 16).all (fun k => checkR (limit/k)) = true := RHigh42prefix15
theorem AHigh42single0 : (List.range' 673 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1158 && true) = true
  simp only [ARow1158, Bool.true_and]
theorem AHigh42prefix0 : (List.range' 673 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh42single0
theorem AHigh42single1 : (List.range' 674 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1156 && true) = true
  simp only [ARow1156, Bool.true_and]
theorem AHigh42prefix1 : (List.range' 673 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 1 1 AHigh42prefix0 AHigh42single1
theorem AHigh42single2 : (List.range' 675 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1154 && true) = true
  simp only [ARow1154, Bool.true_and]
theorem AHigh42prefix2 : (List.range' 673 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 2 1 AHigh42prefix1 AHigh42single2
theorem AHigh42single3 : (List.range' 676 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1152 && true) = true
  simp only [ARow1152, Bool.true_and]
theorem AHigh42prefix3 : (List.range' 673 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 3 1 AHigh42prefix2 AHigh42single3
theorem AHigh42single4 : (List.range' 677 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1151 && true) = true
  simp only [ARow1151, Bool.true_and]
theorem AHigh42prefix4 : (List.range' 673 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 4 1 AHigh42prefix3 AHigh42single4
theorem AHigh42single5 : (List.range' 678 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1149 && true) = true
  simp only [ARow1149, Bool.true_and]
theorem AHigh42prefix5 : (List.range' 673 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 5 1 AHigh42prefix4 AHigh42single5
theorem AHigh42single6 : (List.range' 679 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1147 && true) = true
  simp only [ARow1147, Bool.true_and]
theorem AHigh42prefix6 : (List.range' 673 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 6 1 AHigh42prefix5 AHigh42single6
theorem AHigh42single7 : (List.range' 680 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1146 && true) = true
  simp only [ARow1146, Bool.true_and]
theorem AHigh42prefix7 : (List.range' 673 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 7 1 AHigh42prefix6 AHigh42single7
theorem AHigh42single8 : (List.range' 681 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1144 && true) = true
  simp only [ARow1144, Bool.true_and]
theorem AHigh42prefix8 : (List.range' 673 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 8 1 AHigh42prefix7 AHigh42single8
theorem AHigh42single9 : (List.range' 682 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1142 && true) = true
  simp only [ARow1142, Bool.true_and]
theorem AHigh42prefix9 : (List.range' 673 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 9 1 AHigh42prefix8 AHigh42single9
theorem AHigh42single10 : (List.range' 683 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1141 && true) = true
  simp only [ARow1141, Bool.true_and]
theorem AHigh42prefix10 : (List.range' 673 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 10 1 AHigh42prefix9 AHigh42single10
theorem AHigh42single11 : (List.range' 684 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1139 && true) = true
  simp only [ARow1139, Bool.true_and]
theorem AHigh42prefix11 : (List.range' 673 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 11 1 AHigh42prefix10 AHigh42single11
theorem AHigh42single12 : (List.range' 685 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1137 && true) = true
  simp only [ARow1137, Bool.true_and]
theorem AHigh42prefix12 : (List.range' 673 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 12 1 AHigh42prefix11 AHigh42single12
theorem AHigh42single13 : (List.range' 686 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1136 && true) = true
  simp only [ARow1136, Bool.true_and]
theorem AHigh42prefix13 : (List.range' 673 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 13 1 AHigh42prefix12 AHigh42single13
theorem AHigh42single14 : (List.range' 687 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1134 && true) = true
  simp only [ARow1134, Bool.true_and]
theorem AHigh42prefix14 : (List.range' 673 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 14 1 AHigh42prefix13 AHigh42single14
theorem AHigh42single15 : (List.range' 688 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1132 && true) = true
  simp only [ARow1132, Bool.true_and]
theorem AHigh42prefix15 : (List.range' 673 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 673 15 1 AHigh42prefix14 AHigh42single15
theorem AHigh42 : (List.range' 673 16).all (fun k => checkA (limit/k)) = true := AHigh42prefix15
end SunIdealNumeric

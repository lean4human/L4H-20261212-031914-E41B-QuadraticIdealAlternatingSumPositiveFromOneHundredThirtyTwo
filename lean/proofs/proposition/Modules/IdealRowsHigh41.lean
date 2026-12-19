import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1186part2 : blocks chiPrefix (fun q => (q : Int)) 1186 1122 297 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1186 1122 297 3 1187 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1186 1119 1187 (by decide)) (by decide)
theorem RRow1186part1 : blocks chiPrefix (fun q => (q : Int)) 1186 1154 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1186 1154 33 32 297 (35) (4) (39)
    (by decide) (by decide) (by decide) (RRow1186part2) (by decide)
theorem RRow1186part0 : blocks chiPrefix (fun q => (q : Int)) 1186 1186 1 = (1318 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1186 1186 1 32 33 (1279) (39) (1318)
    (by decide) (by decide) (by decide) (RRow1186part1) (by decide)
theorem RRow1186 : checkR 1186 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1186part0]
  decide
theorem ARow1186part2 : blocks rTable aTable 1186 1122 396 = (661 : Int) := by
  exact blocks_piece rTable aTable 1186 1122 396 2 1187 (661) (0) (661)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1186 1120 1187 (by decide)) (by decide)
theorem ARow1186part1 : blocks rTable aTable 1186 1154 34 = (233 : Int) := by
  exact blocks_piece rTable aTable 1186 1154 34 32 396 (-428) (661) (233)
    (by decide) (by decide) (by decide) (ARow1186part2) (by decide)
theorem ARow1186part0 : blocks rTable aTable 1186 1186 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1186 1186 2 32 34 (-170) (233) (63)
    (by decide) (by decide) (by decide) (ARow1186part1) (by decide)
theorem ARow1186 : checkA 1186 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1186 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1186part0]
  decide
theorem RRow1184part2 : blocks chiPrefix (fun q => (q : Int)) 1184 1120 297 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1184 1120 297 3 1185 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1184 1117 1185 (by decide)) (by decide)
theorem RRow1184part1 : blocks chiPrefix (fun q => (q : Int)) 1184 1152 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1184 1152 33 32 297 (37) (1) (38)
    (by decide) (by decide) (by decide) (RRow1184part2) (by decide)
theorem RRow1184part0 : blocks chiPrefix (fun q => (q : Int)) 1184 1184 1 = (1316 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1184 1184 1 32 33 (1278) (38) (1316)
    (by decide) (by decide) (by decide) (RRow1184part1) (by decide)
theorem RRow1184 : checkR 1184 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1184part0]
  decide
theorem ARow1184part2 : blocks rTable aTable 1184 1120 395 = (661 : Int) := by
  exact blocks_piece rTable aTable 1184 1120 395 2 1185 (661) (0) (661)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1184 1118 1185 (by decide)) (by decide)
theorem ARow1184part1 : blocks rTable aTable 1184 1152 34 = (233 : Int) := by
  exact blocks_piece rTable aTable 1184 1152 34 32 395 (-428) (661) (233)
    (by decide) (by decide) (by decide) (ARow1184part2) (by decide)
theorem ARow1184part0 : blocks rTable aTable 1184 1184 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1184 1184 2 32 34 (-168) (233) (65)
    (by decide) (by decide) (by decide) (ARow1184part1) (by decide)
theorem ARow1184 : checkA 1184 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1184 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1184part0]
  decide
theorem RRow1182part2 : blocks chiPrefix (fun q => (q : Int)) 1182 1118 296 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1182 1118 296 3 1183 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1182 1115 1183 (by decide)) (by decide)
theorem RRow1182part1 : blocks chiPrefix (fun q => (q : Int)) 1182 1150 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1182 1150 33 32 296 (36) (2) (38)
    (by decide) (by decide) (by decide) (RRow1182part2) (by decide)
theorem RRow1182part0 : blocks chiPrefix (fun q => (q : Int)) 1182 1182 1 = (1316 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1182 1182 1 32 33 (1278) (38) (1316)
    (by decide) (by decide) (by decide) (RRow1182part1) (by decide)
theorem RRow1182 : checkR 1182 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1182part0]
  decide
theorem ARow1182part2 : blocks rTable aTable 1182 1118 395 = (661 : Int) := by
  exact blocks_piece rTable aTable 1182 1118 395 2 1183 (661) (0) (661)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1182 1116 1183 (by decide)) (by decide)
theorem ARow1182part1 : blocks rTable aTable 1182 1150 34 = (233 : Int) := by
  exact blocks_piece rTable aTable 1182 1150 34 32 395 (-428) (661) (233)
    (by decide) (by decide) (by decide) (ARow1182part2) (by decide)
theorem ARow1182part0 : blocks rTable aTable 1182 1182 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1182 1182 2 32 34 (-168) (233) (65)
    (by decide) (by decide) (by decide) (ARow1182part1) (by decide)
theorem ARow1182 : checkA 1182 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1182 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1182part0]
  decide
theorem RRow1180part2 : blocks chiPrefix (fun q => (q : Int)) 1180 1116 296 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1180 1116 296 3 1181 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1180 1113 1181 (by decide)) (by decide)
theorem RRow1180part1 : blocks chiPrefix (fun q => (q : Int)) 1180 1148 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1180 1148 33 32 296 (37) (4) (41)
    (by decide) (by decide) (by decide) (RRow1180part2) (by decide)
theorem RRow1180part0 : blocks chiPrefix (fun q => (q : Int)) 1180 1180 1 = (1316 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1180 1180 1 32 33 (1275) (41) (1316)
    (by decide) (by decide) (by decide) (RRow1180part1) (by decide)
theorem RRow1180 : checkR 1180 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1180part0]
  decide
theorem ARow1180part2 : blocks rTable aTable 1180 1116 394 = (661 : Int) := by
  exact blocks_piece rTable aTable 1180 1116 394 2 1181 (661) (0) (661)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1180 1114 1181 (by decide)) (by decide)
theorem ARow1180part1 : blocks rTable aTable 1180 1148 34 = (233 : Int) := by
  exact blocks_piece rTable aTable 1180 1148 34 32 394 (-428) (661) (233)
    (by decide) (by decide) (by decide) (ARow1180part2) (by decide)
theorem ARow1180part0 : blocks rTable aTable 1180 1180 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1180 1180 2 32 34 (-168) (233) (65)
    (by decide) (by decide) (by decide) (ARow1180part1) (by decide)
theorem ARow1180 : checkA 1180 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1180 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1180part0]
  decide
theorem RRow1179part2 : blocks chiPrefix (fun q => (q : Int)) 1179 1115 295 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1179 1115 295 3 1180 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1179 1112 1180 (by decide)) (by decide)
theorem RRow1179part1 : blocks chiPrefix (fun q => (q : Int)) 1179 1147 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1179 1147 33 32 295 (40) (1) (41)
    (by decide) (by decide) (by decide) (RRow1179part2) (by decide)
theorem RRow1179part0 : blocks chiPrefix (fun q => (q : Int)) 1179 1179 1 = (1316 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1179 1179 1 32 33 (1275) (41) (1316)
    (by decide) (by decide) (by decide) (RRow1179part1) (by decide)
theorem RRow1179 : checkR 1179 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1179part0]
  decide
theorem ARow1179part2 : blocks rTable aTable 1179 1115 394 = (661 : Int) := by
  exact blocks_piece rTable aTable 1179 1115 394 2 1180 (661) (0) (661)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1179 1113 1180 (by decide)) (by decide)
theorem ARow1179part1 : blocks rTable aTable 1179 1147 34 = (233 : Int) := by
  exact blocks_piece rTable aTable 1179 1147 34 32 394 (-428) (661) (233)
    (by decide) (by decide) (by decide) (ARow1179part2) (by decide)
theorem ARow1179part0 : blocks rTable aTable 1179 1179 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1179 1179 2 32 34 (-168) (233) (65)
    (by decide) (by decide) (by decide) (ARow1179part1) (by decide)
theorem ARow1179 : checkA 1179 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1179 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1179part0]
  decide
theorem RRow1177part2 : blocks chiPrefix (fun q => (q : Int)) 1177 1113 295 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1177 1113 295 3 1178 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1177 1110 1178 (by decide)) (by decide)
theorem RRow1177part1 : blocks chiPrefix (fun q => (q : Int)) 1177 1145 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1177 1145 33 32 295 (39) (0) (39)
    (by decide) (by decide) (by decide) (RRow1177part2) (by decide)
theorem RRow1177part0 : blocks chiPrefix (fun q => (q : Int)) 1177 1177 1 = (1310 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1177 1177 1 32 33 (1271) (39) (1310)
    (by decide) (by decide) (by decide) (RRow1177part1) (by decide)
theorem RRow1177 : checkR 1177 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1177part0]
  decide
theorem ARow1177part2 : blocks rTable aTable 1177 1113 393 = (655 : Int) := by
  exact blocks_piece rTable aTable 1177 1113 393 2 1178 (655) (0) (655)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1177 1111 1178 (by decide)) (by decide)
theorem ARow1177part1 : blocks rTable aTable 1177 1145 34 = (229 : Int) := by
  exact blocks_piece rTable aTable 1177 1145 34 32 393 (-426) (655) (229)
    (by decide) (by decide) (by decide) (ARow1177part2) (by decide)
theorem ARow1177part0 : blocks rTable aTable 1177 1177 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1177 1177 2 32 34 (-170) (229) (59)
    (by decide) (by decide) (by decide) (ARow1177part1) (by decide)
theorem ARow1177 : checkA 1177 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1177 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1177part0]
  decide
theorem RRow1175part2 : blocks chiPrefix (fun q => (q : Int)) 1175 1111 294 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1175 1111 294 3 1176 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1175 1108 1176 (by decide)) (by decide)
theorem RRow1175part1 : blocks chiPrefix (fun q => (q : Int)) 1175 1143 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1175 1143 33 32 294 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow1175part2) (by decide)
theorem RRow1175part0 : blocks chiPrefix (fun q => (q : Int)) 1175 1175 1 = (1304 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1175 1175 1 32 33 (1269) (35) (1304)
    (by decide) (by decide) (by decide) (RRow1175part1) (by decide)
theorem RRow1175 : checkR 1175 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1175part0]
  decide
theorem ARow1175part2 : blocks rTable aTable 1175 1111 392 = (651 : Int) := by
  exact blocks_piece rTable aTable 1175 1111 392 2 1176 (651) (0) (651)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1175 1109 1176 (by decide)) (by decide)
theorem ARow1175part1 : blocks rTable aTable 1175 1143 34 = (229 : Int) := by
  exact blocks_piece rTable aTable 1175 1143 34 32 392 (-422) (651) (229)
    (by decide) (by decide) (by decide) (ARow1175part2) (by decide)
theorem ARow1175part0 : blocks rTable aTable 1175 1175 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 1175 1175 2 32 34 (-168) (229) (61)
    (by decide) (by decide) (by decide) (ARow1175part1) (by decide)
theorem ARow1175 : checkA 1175 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1175 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1175part0]
  decide
theorem RRow1173part2 : blocks chiPrefix (fun q => (q : Int)) 1173 1109 294 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1173 1109 294 3 1174 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1173 1106 1174 (by decide)) (by decide)
theorem RRow1173part1 : blocks chiPrefix (fun q => (q : Int)) 1173 1141 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1173 1141 33 32 294 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow1173part2) (by decide)
theorem RRow1173part0 : blocks chiPrefix (fun q => (q : Int)) 1173 1173 1 = (1302 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1173 1173 1 32 33 (1267) (35) (1302)
    (by decide) (by decide) (by decide) (RRow1173part1) (by decide)
theorem RRow1173 : checkR 1173 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1173part0]
  decide
theorem ARow1173part2 : blocks rTable aTable 1173 1109 392 = (651 : Int) := by
  exact blocks_piece rTable aTable 1173 1109 392 2 1174 (651) (0) (651)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1173 1107 1174 (by decide)) (by decide)
theorem ARow1173part1 : blocks rTable aTable 1173 1141 34 = (229 : Int) := by
  exact blocks_piece rTable aTable 1173 1141 34 32 392 (-422) (651) (229)
    (by decide) (by decide) (by decide) (ARow1173part2) (by decide)
theorem ARow1173part0 : blocks rTable aTable 1173 1173 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1173 1173 2 32 34 (-166) (229) (63)
    (by decide) (by decide) (by decide) (ARow1173part1) (by decide)
theorem ARow1173 : checkA 1173 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1173 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1173part0]
  decide
theorem RRow1172part2 : blocks chiPrefix (fun q => (q : Int)) 1172 1108 294 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1172 1108 294 3 1173 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1172 1105 1173 (by decide)) (by decide)
theorem RRow1172part1 : blocks chiPrefix (fun q => (q : Int)) 1172 1140 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1172 1140 33 32 294 (36) (1) (37)
    (by decide) (by decide) (by decide) (RRow1172part2) (by decide)
theorem RRow1172part0 : blocks chiPrefix (fun q => (q : Int)) 1172 1172 1 = (1302 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1172 1172 1 32 33 (1265) (37) (1302)
    (by decide) (by decide) (by decide) (RRow1172part1) (by decide)
theorem RRow1172 : checkR 1172 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1172part0]
  decide
theorem ARow1172part2 : blocks rTable aTable 1172 1108 391 = (651 : Int) := by
  exact blocks_piece rTable aTable 1172 1108 391 2 1173 (651) (0) (651)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1172 1106 1173 (by decide)) (by decide)
theorem ARow1172part1 : blocks rTable aTable 1172 1140 34 = (229 : Int) := by
  exact blocks_piece rTable aTable 1172 1140 34 32 391 (-422) (651) (229)
    (by decide) (by decide) (by decide) (ARow1172part2) (by decide)
theorem ARow1172part0 : blocks rTable aTable 1172 1172 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1172 1172 2 32 34 (-166) (229) (63)
    (by decide) (by decide) (by decide) (ARow1172part1) (by decide)
theorem ARow1172 : checkA 1172 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1172 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1172part0]
  decide
theorem RRow1170part2 : blocks chiPrefix (fun q => (q : Int)) 1170 1106 293 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1170 1106 293 3 1171 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1170 1103 1171 (by decide)) (by decide)
theorem RRow1170part1 : blocks chiPrefix (fun q => (q : Int)) 1170 1138 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1170 1138 33 32 293 (40) (-3) (37)
    (by decide) (by decide) (by decide) (RRow1170part2) (by decide)
theorem RRow1170part0 : blocks chiPrefix (fun q => (q : Int)) 1170 1170 1 = (1300 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1170 1170 1 32 33 (1263) (37) (1300)
    (by decide) (by decide) (by decide) (RRow1170part1) (by decide)
theorem RRow1170 : checkR 1170 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1170part0]
  decide
theorem ARow1170part2 : blocks rTable aTable 1170 1106 391 = (649 : Int) := by
  exact blocks_piece rTable aTable 1170 1106 391 2 1171 (649) (0) (649)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1170 1104 1171 (by decide)) (by decide)
theorem ARow1170part1 : blocks rTable aTable 1170 1138 34 = (227 : Int) := by
  exact blocks_piece rTable aTable 1170 1138 34 32 391 (-422) (649) (227)
    (by decide) (by decide) (by decide) (ARow1170part2) (by decide)
theorem ARow1170part0 : blocks rTable aTable 1170 1170 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 1170 1170 2 32 34 (-166) (227) (61)
    (by decide) (by decide) (by decide) (ARow1170part1) (by decide)
theorem ARow1170 : checkA 1170 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1170 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1170part0]
  decide
theorem RRow1168part2 : blocks chiPrefix (fun q => (q : Int)) 1168 1104 293 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1168 1104 293 3 1169 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1168 1101 1169 (by decide)) (by decide)
theorem RRow1168part1 : blocks chiPrefix (fun q => (q : Int)) 1168 1136 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1168 1136 33 32 293 (42) (-5) (37)
    (by decide) (by decide) (by decide) (RRow1168part2) (by decide)
theorem RRow1168part0 : blocks chiPrefix (fun q => (q : Int)) 1168 1168 1 = (1300 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1168 1168 1 32 33 (1263) (37) (1300)
    (by decide) (by decide) (by decide) (RRow1168part1) (by decide)
theorem RRow1168 : checkR 1168 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1168part0]
  decide
theorem ARow1168part2 : blocks rTable aTable 1168 1104 390 = (649 : Int) := by
  exact blocks_piece rTable aTable 1168 1104 390 2 1169 (649) (0) (649)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1168 1102 1169 (by decide)) (by decide)
theorem ARow1168part1 : blocks rTable aTable 1168 1136 34 = (227 : Int) := by
  exact blocks_piece rTable aTable 1168 1136 34 32 390 (-422) (649) (227)
    (by decide) (by decide) (by decide) (ARow1168part2) (by decide)
theorem ARow1168part0 : blocks rTable aTable 1168 1168 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 1168 1168 2 32 34 (-166) (227) (61)
    (by decide) (by decide) (by decide) (ARow1168part1) (by decide)
theorem ARow1168 : checkA 1168 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1168 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1168part0]
  decide
theorem RRow1166part2 : blocks chiPrefix (fun q => (q : Int)) 1166 1102 292 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1166 1102 292 3 1167 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1166 1099 1167 (by decide)) (by decide)
theorem RRow1166part1 : blocks chiPrefix (fun q => (q : Int)) 1166 1134 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1166 1134 33 32 292 (41) (-3) (38)
    (by decide) (by decide) (by decide) (RRow1166part2) (by decide)
theorem RRow1166part0 : blocks chiPrefix (fun q => (q : Int)) 1166 1166 1 = (1298 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1166 1166 1 32 33 (1260) (38) (1298)
    (by decide) (by decide) (by decide) (RRow1166part1) (by decide)
theorem RRow1166 : checkR 1166 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1166part0]
  decide
theorem ARow1166part2 : blocks rTable aTable 1166 1102 389 = (649 : Int) := by
  exact blocks_piece rTable aTable 1166 1102 389 2 1167 (649) (0) (649)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1166 1100 1167 (by decide)) (by decide)
theorem ARow1166part1 : blocks rTable aTable 1166 1134 34 = (225 : Int) := by
  exact blocks_piece rTable aTable 1166 1134 34 32 389 (-424) (649) (225)
    (by decide) (by decide) (by decide) (ARow1166part2) (by decide)
theorem ARow1166part0 : blocks rTable aTable 1166 1166 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1166 1166 2 32 34 (-166) (225) (59)
    (by decide) (by decide) (by decide) (ARow1166part1) (by decide)
theorem ARow1166 : checkA 1166 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1166 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1166part0]
  decide
theorem RRow1165part2 : blocks chiPrefix (fun q => (q : Int)) 1165 1101 292 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1165 1101 292 3 1166 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1165 1098 1166 (by decide)) (by decide)
theorem RRow1165part1 : blocks chiPrefix (fun q => (q : Int)) 1165 1133 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1165 1133 33 32 292 (42) (-2) (40)
    (by decide) (by decide) (by decide) (RRow1165part2) (by decide)
theorem RRow1165part0 : blocks chiPrefix (fun q => (q : Int)) 1165 1165 1 = (1298 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1165 1165 1 32 33 (1258) (40) (1298)
    (by decide) (by decide) (by decide) (RRow1165part1) (by decide)
theorem RRow1165 : checkR 1165 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1165part0]
  decide
theorem ARow1165part2 : blocks rTable aTable 1165 1101 389 = (649 : Int) := by
  exact blocks_piece rTable aTable 1165 1101 389 2 1166 (649) (0) (649)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1165 1099 1166 (by decide)) (by decide)
theorem ARow1165part1 : blocks rTable aTable 1165 1133 34 = (225 : Int) := by
  exact blocks_piece rTable aTable 1165 1133 34 32 389 (-424) (649) (225)
    (by decide) (by decide) (by decide) (ARow1165part2) (by decide)
theorem ARow1165part0 : blocks rTable aTable 1165 1165 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1165 1165 2 32 34 (-166) (225) (59)
    (by decide) (by decide) (by decide) (ARow1165part1) (by decide)
theorem ARow1165 : checkA 1165 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1165 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1165part0]
  decide
theorem RRow1163part2 : blocks chiPrefix (fun q => (q : Int)) 1163 1099 291 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1163 1099 291 3 1164 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1163 1096 1164 (by decide)) (by decide)
theorem RRow1163part1 : blocks chiPrefix (fun q => (q : Int)) 1163 1131 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1163 1131 33 32 291 (36) (2) (38)
    (by decide) (by decide) (by decide) (RRow1163part2) (by decide)
theorem RRow1163part0 : blocks chiPrefix (fun q => (q : Int)) 1163 1163 1 = (1294 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1163 1163 1 32 33 (1256) (38) (1294)
    (by decide) (by decide) (by decide) (RRow1163part1) (by decide)
theorem RRow1163 : checkR 1163 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1163part0]
  decide
theorem ARow1163part2 : blocks rTable aTable 1163 1099 388 = (649 : Int) := by
  exact blocks_piece rTable aTable 1163 1099 388 2 1164 (649) (0) (649)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1163 1097 1164 (by decide)) (by decide)
theorem ARow1163part1 : blocks rTable aTable 1163 1131 34 = (225 : Int) := by
  exact blocks_piece rTable aTable 1163 1131 34 32 388 (-424) (649) (225)
    (by decide) (by decide) (by decide) (ARow1163part2) (by decide)
theorem ARow1163part0 : blocks rTable aTable 1163 1163 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1163 1163 2 32 34 (-162) (225) (63)
    (by decide) (by decide) (by decide) (ARow1163part1) (by decide)
theorem ARow1163 : checkA 1163 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1163 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1163part0]
  decide
theorem RRow1161part2 : blocks chiPrefix (fun q => (q : Int)) 1161 1097 291 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1161 1097 291 3 1162 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1161 1094 1162 (by decide)) (by decide)
theorem RRow1161part1 : blocks chiPrefix (fun q => (q : Int)) 1161 1129 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1161 1129 33 32 291 (35) (2) (37)
    (by decide) (by decide) (by decide) (RRow1161part2) (by decide)
theorem RRow1161part0 : blocks chiPrefix (fun q => (q : Int)) 1161 1161 1 = (1292 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1161 1161 1 32 33 (1255) (37) (1292)
    (by decide) (by decide) (by decide) (RRow1161part1) (by decide)
theorem RRow1161 : checkR 1161 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1161part0]
  decide
theorem ARow1161part2 : blocks rTable aTable 1161 1097 388 = (647 : Int) := by
  exact blocks_piece rTable aTable 1161 1097 388 2 1162 (647) (0) (647)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1161 1095 1162 (by decide)) (by decide)
theorem ARow1161part1 : blocks rTable aTable 1161 1129 34 = (223 : Int) := by
  exact blocks_piece rTable aTable 1161 1129 34 32 388 (-424) (647) (223)
    (by decide) (by decide) (by decide) (ARow1161part2) (by decide)
theorem ARow1161part0 : blocks rTable aTable 1161 1161 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 1161 1161 2 32 34 (-162) (223) (61)
    (by decide) (by decide) (by decide) (ARow1161part1) (by decide)
theorem ARow1161 : checkA 1161 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1161 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1161part0]
  decide
theorem RRow1159part2 : blocks chiPrefix (fun q => (q : Int)) 1159 1095 290 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1159 1095 290 3 1160 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1159 1092 1160 (by decide)) (by decide)
theorem RRow1159part1 : blocks chiPrefix (fun q => (q : Int)) 1159 1127 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1159 1127 33 32 290 (32) (0) (32)
    (by decide) (by decide) (by decide) (RRow1159part2) (by decide)
theorem RRow1159part0 : blocks chiPrefix (fun q => (q : Int)) 1159 1159 1 = (1284 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1159 1159 1 32 33 (1252) (32) (1284)
    (by decide) (by decide) (by decide) (RRow1159part1) (by decide)
theorem RRow1159 : checkR 1159 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1159part0]
  decide
theorem ARow1159part2 : blocks rTable aTable 1159 1095 387 = (639 : Int) := by
  exact blocks_piece rTable aTable 1159 1095 387 2 1160 (639) (0) (639)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1159 1093 1160 (by decide)) (by decide)
theorem ARow1159part1 : blocks rTable aTable 1159 1127 34 = (223 : Int) := by
  exact blocks_piece rTable aTable 1159 1127 34 32 387 (-416) (639) (223)
    (by decide) (by decide) (by decide) (ARow1159part2) (by decide)
theorem ARow1159part0 : blocks rTable aTable 1159 1159 2 = (69 : Int) := by
  exact blocks_piece rTable aTable 1159 1159 2 32 34 (-154) (223) (69)
    (by decide) (by decide) (by decide) (ARow1159part1) (by decide)
theorem ARow1159 : checkA 1159 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1159 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1159part0]
  decide
theorem RHigh41single0 : (List.range' 657 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1186 && true) = true
  simp only [RRow1186, Bool.true_and]
theorem RHigh41prefix0 : (List.range' 657 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh41single0
theorem RHigh41single1 : (List.range' 658 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1184 && true) = true
  simp only [RRow1184, Bool.true_and]
theorem RHigh41prefix1 : (List.range' 657 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 1 1 RHigh41prefix0 RHigh41single1
theorem RHigh41single2 : (List.range' 659 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1182 && true) = true
  simp only [RRow1182, Bool.true_and]
theorem RHigh41prefix2 : (List.range' 657 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 2 1 RHigh41prefix1 RHigh41single2
theorem RHigh41single3 : (List.range' 660 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1180 && true) = true
  simp only [RRow1180, Bool.true_and]
theorem RHigh41prefix3 : (List.range' 657 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 3 1 RHigh41prefix2 RHigh41single3
theorem RHigh41single4 : (List.range' 661 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1179 && true) = true
  simp only [RRow1179, Bool.true_and]
theorem RHigh41prefix4 : (List.range' 657 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 4 1 RHigh41prefix3 RHigh41single4
theorem RHigh41single5 : (List.range' 662 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1177 && true) = true
  simp only [RRow1177, Bool.true_and]
theorem RHigh41prefix5 : (List.range' 657 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 5 1 RHigh41prefix4 RHigh41single5
theorem RHigh41single6 : (List.range' 663 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1175 && true) = true
  simp only [RRow1175, Bool.true_and]
theorem RHigh41prefix6 : (List.range' 657 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 6 1 RHigh41prefix5 RHigh41single6
theorem RHigh41single7 : (List.range' 664 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1173 && true) = true
  simp only [RRow1173, Bool.true_and]
theorem RHigh41prefix7 : (List.range' 657 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 7 1 RHigh41prefix6 RHigh41single7
theorem RHigh41single8 : (List.range' 665 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1172 && true) = true
  simp only [RRow1172, Bool.true_and]
theorem RHigh41prefix8 : (List.range' 657 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 8 1 RHigh41prefix7 RHigh41single8
theorem RHigh41single9 : (List.range' 666 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1170 && true) = true
  simp only [RRow1170, Bool.true_and]
theorem RHigh41prefix9 : (List.range' 657 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 9 1 RHigh41prefix8 RHigh41single9
theorem RHigh41single10 : (List.range' 667 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1168 && true) = true
  simp only [RRow1168, Bool.true_and]
theorem RHigh41prefix10 : (List.range' 657 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 10 1 RHigh41prefix9 RHigh41single10
theorem RHigh41single11 : (List.range' 668 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1166 && true) = true
  simp only [RRow1166, Bool.true_and]
theorem RHigh41prefix11 : (List.range' 657 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 11 1 RHigh41prefix10 RHigh41single11
theorem RHigh41single12 : (List.range' 669 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1165 && true) = true
  simp only [RRow1165, Bool.true_and]
theorem RHigh41prefix12 : (List.range' 657 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 12 1 RHigh41prefix11 RHigh41single12
theorem RHigh41single13 : (List.range' 670 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1163 && true) = true
  simp only [RRow1163, Bool.true_and]
theorem RHigh41prefix13 : (List.range' 657 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 13 1 RHigh41prefix12 RHigh41single13
theorem RHigh41single14 : (List.range' 671 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1161 && true) = true
  simp only [RRow1161, Bool.true_and]
theorem RHigh41prefix14 : (List.range' 657 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 14 1 RHigh41prefix13 RHigh41single14
theorem RHigh41single15 : (List.range' 672 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1159 && true) = true
  simp only [RRow1159, Bool.true_and]
theorem RHigh41prefix15 : (List.range' 657 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 657 15 1 RHigh41prefix14 RHigh41single15
theorem RHigh41 : (List.range' 657 16).all (fun k => checkR (limit/k)) = true := RHigh41prefix15
theorem AHigh41single0 : (List.range' 657 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1186 && true) = true
  simp only [ARow1186, Bool.true_and]
theorem AHigh41prefix0 : (List.range' 657 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh41single0
theorem AHigh41single1 : (List.range' 658 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1184 && true) = true
  simp only [ARow1184, Bool.true_and]
theorem AHigh41prefix1 : (List.range' 657 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 1 1 AHigh41prefix0 AHigh41single1
theorem AHigh41single2 : (List.range' 659 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1182 && true) = true
  simp only [ARow1182, Bool.true_and]
theorem AHigh41prefix2 : (List.range' 657 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 2 1 AHigh41prefix1 AHigh41single2
theorem AHigh41single3 : (List.range' 660 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1180 && true) = true
  simp only [ARow1180, Bool.true_and]
theorem AHigh41prefix3 : (List.range' 657 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 3 1 AHigh41prefix2 AHigh41single3
theorem AHigh41single4 : (List.range' 661 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1179 && true) = true
  simp only [ARow1179, Bool.true_and]
theorem AHigh41prefix4 : (List.range' 657 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 4 1 AHigh41prefix3 AHigh41single4
theorem AHigh41single5 : (List.range' 662 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1177 && true) = true
  simp only [ARow1177, Bool.true_and]
theorem AHigh41prefix5 : (List.range' 657 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 5 1 AHigh41prefix4 AHigh41single5
theorem AHigh41single6 : (List.range' 663 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1175 && true) = true
  simp only [ARow1175, Bool.true_and]
theorem AHigh41prefix6 : (List.range' 657 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 6 1 AHigh41prefix5 AHigh41single6
theorem AHigh41single7 : (List.range' 664 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1173 && true) = true
  simp only [ARow1173, Bool.true_and]
theorem AHigh41prefix7 : (List.range' 657 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 7 1 AHigh41prefix6 AHigh41single7
theorem AHigh41single8 : (List.range' 665 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1172 && true) = true
  simp only [ARow1172, Bool.true_and]
theorem AHigh41prefix8 : (List.range' 657 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 8 1 AHigh41prefix7 AHigh41single8
theorem AHigh41single9 : (List.range' 666 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1170 && true) = true
  simp only [ARow1170, Bool.true_and]
theorem AHigh41prefix9 : (List.range' 657 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 9 1 AHigh41prefix8 AHigh41single9
theorem AHigh41single10 : (List.range' 667 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1168 && true) = true
  simp only [ARow1168, Bool.true_and]
theorem AHigh41prefix10 : (List.range' 657 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 10 1 AHigh41prefix9 AHigh41single10
theorem AHigh41single11 : (List.range' 668 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1166 && true) = true
  simp only [ARow1166, Bool.true_and]
theorem AHigh41prefix11 : (List.range' 657 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 11 1 AHigh41prefix10 AHigh41single11
theorem AHigh41single12 : (List.range' 669 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1165 && true) = true
  simp only [ARow1165, Bool.true_and]
theorem AHigh41prefix12 : (List.range' 657 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 12 1 AHigh41prefix11 AHigh41single12
theorem AHigh41single13 : (List.range' 670 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1163 && true) = true
  simp only [ARow1163, Bool.true_and]
theorem AHigh41prefix13 : (List.range' 657 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 13 1 AHigh41prefix12 AHigh41single13
theorem AHigh41single14 : (List.range' 671 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1161 && true) = true
  simp only [ARow1161, Bool.true_and]
theorem AHigh41prefix14 : (List.range' 657 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 14 1 AHigh41prefix13 AHigh41single14
theorem AHigh41single15 : (List.range' 672 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1159 && true) = true
  simp only [ARow1159, Bool.true_and]
theorem AHigh41prefix15 : (List.range' 657 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 657 15 1 AHigh41prefix14 AHigh41single15
theorem AHigh41 : (List.range' 657 16).all (fun k => checkA (limit/k)) = true := AHigh41prefix15
end SunIdealNumeric

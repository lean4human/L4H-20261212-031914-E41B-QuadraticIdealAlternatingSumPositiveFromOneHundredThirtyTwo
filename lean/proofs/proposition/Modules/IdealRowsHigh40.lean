import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1215part2 : blocks chiPrefix (fun q => (q : Int)) 1215 1151 244 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1215 1151 244 4 1216 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1215 1147 1216 (by decide)) (by decide)
theorem RRow1215part1 : blocks chiPrefix (fun q => (q : Int)) 1215 1183 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1215 1183 33 32 244 (40) (-7) (33)
    (by decide) (by decide) (by decide) (RRow1215part2) (by decide)
theorem RRow1215part0 : blocks chiPrefix (fun q => (q : Int)) 1215 1215 1 = (1346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1215 1215 1 32 33 (1313) (33) (1346)
    (by decide) (by decide) (by decide) (RRow1215part1) (by decide)
theorem RRow1215 : checkR 1215 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1215part0]
  decide
theorem ARow1215part2 : blocks rTable aTable 1215 1151 304 = (445 : Int) := by
  exact blocks_piece rTable aTable 1215 1151 304 3 1216 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1215 1148 1216 (by decide)) (by decide)
theorem ARow1215part1 : blocks rTable aTable 1215 1183 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1215 1183 34 32 304 (-206) (445) (239)
    (by decide) (by decide) (by decide) (ARow1215part2) (by decide)
theorem ARow1215part0 : blocks rTable aTable 1215 1215 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1215 1215 2 32 34 (-192) (239) (47)
    (by decide) (by decide) (by decide) (ARow1215part1) (by decide)
theorem ARow1215 : checkA 1215 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1215 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1215part0]
  decide
theorem RRow1214part2 : blocks chiPrefix (fun q => (q : Int)) 1214 1150 243 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1214 1150 243 4 1215 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1214 1146 1215 (by decide)) (by decide)
theorem RRow1214part1 : blocks chiPrefix (fun q => (q : Int)) 1214 1182 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1214 1182 33 32 243 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow1214part2) (by decide)
theorem RRow1214part0 : blocks chiPrefix (fun q => (q : Int)) 1214 1214 1 = (1346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1214 1214 1 32 33 (1311) (35) (1346)
    (by decide) (by decide) (by decide) (RRow1214part1) (by decide)
theorem RRow1214 : checkR 1214 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1214part0]
  decide
theorem ARow1214part2 : blocks rTable aTable 1214 1150 304 = (445 : Int) := by
  exact blocks_piece rTable aTable 1214 1150 304 3 1215 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1214 1147 1215 (by decide)) (by decide)
theorem ARow1214part1 : blocks rTable aTable 1214 1182 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1214 1182 34 32 304 (-206) (445) (239)
    (by decide) (by decide) (by decide) (ARow1214part2) (by decide)
theorem ARow1214part0 : blocks rTable aTable 1214 1214 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1214 1214 2 32 34 (-192) (239) (47)
    (by decide) (by decide) (by decide) (ARow1214part1) (by decide)
theorem ARow1214 : checkA 1214 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1214 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1214part0]
  decide
theorem RRow1212part2 : blocks chiPrefix (fun q => (q : Int)) 1212 1148 243 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1212 1148 243 4 1213 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1212 1144 1213 (by decide)) (by decide)
theorem RRow1212part1 : blocks chiPrefix (fun q => (q : Int)) 1212 1180 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1212 1180 33 32 243 (36) (1) (37)
    (by decide) (by decide) (by decide) (RRow1212part2) (by decide)
theorem RRow1212part0 : blocks chiPrefix (fun q => (q : Int)) 1212 1212 1 = (1346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1212 1212 1 32 33 (1309) (37) (1346)
    (by decide) (by decide) (by decide) (RRow1212part1) (by decide)
theorem RRow1212 : checkR 1212 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1212part0]
  decide
theorem ARow1212part2 : blocks rTable aTable 1212 1148 304 = (445 : Int) := by
  exact blocks_piece rTable aTable 1212 1148 304 3 1213 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1212 1145 1213 (by decide)) (by decide)
theorem ARow1212part1 : blocks rTable aTable 1212 1180 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1212 1180 34 32 304 (-206) (445) (239)
    (by decide) (by decide) (by decide) (ARow1212part2) (by decide)
theorem ARow1212part0 : blocks rTable aTable 1212 1212 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1212 1212 2 32 34 (-192) (239) (47)
    (by decide) (by decide) (by decide) (ARow1212part1) (by decide)
theorem ARow1212 : checkA 1212 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1212 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1212part0]
  decide
theorem RRow1210part2 : blocks chiPrefix (fun q => (q : Int)) 1210 1146 243 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1210 1146 243 4 1211 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1210 1142 1211 (by decide)) (by decide)
theorem RRow1210part1 : blocks chiPrefix (fun q => (q : Int)) 1210 1178 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1210 1178 33 32 243 (38) (1) (39)
    (by decide) (by decide) (by decide) (RRow1210part2) (by decide)
theorem RRow1210part0 : blocks chiPrefix (fun q => (q : Int)) 1210 1210 1 = (1346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1210 1210 1 32 33 (1307) (39) (1346)
    (by decide) (by decide) (by decide) (RRow1210part1) (by decide)
theorem RRow1210 : checkR 1210 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1210part0]
  decide
theorem ARow1210part2 : blocks rTable aTable 1210 1146 303 = (445 : Int) := by
  exact blocks_piece rTable aTable 1210 1146 303 3 1211 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1210 1143 1211 (by decide)) (by decide)
theorem ARow1210part1 : blocks rTable aTable 1210 1178 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1210 1178 34 32 303 (-206) (445) (239)
    (by decide) (by decide) (by decide) (ARow1210part2) (by decide)
theorem ARow1210part0 : blocks rTable aTable 1210 1210 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1210 1210 2 32 34 (-192) (239) (47)
    (by decide) (by decide) (by decide) (ARow1210part1) (by decide)
theorem ARow1210 : checkA 1210 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1210 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1210part0]
  decide
theorem RRow1208part2 : blocks chiPrefix (fun q => (q : Int)) 1208 1144 242 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1208 1144 242 4 1209 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1208 1140 1209 (by decide)) (by decide)
theorem RRow1208part1 : blocks chiPrefix (fun q => (q : Int)) 1208 1176 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1208 1176 33 32 242 (40) (0) (40)
    (by decide) (by decide) (by decide) (RRow1208part2) (by decide)
theorem RRow1208part0 : blocks chiPrefix (fun q => (q : Int)) 1208 1208 1 = (1346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1208 1208 1 32 33 (1306) (40) (1346)
    (by decide) (by decide) (by decide) (RRow1208part1) (by decide)
theorem RRow1208 : checkR 1208 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1208part0]
  decide
theorem ARow1208part2 : blocks rTable aTable 1208 1144 303 = (445 : Int) := by
  exact blocks_piece rTable aTable 1208 1144 303 3 1209 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1208 1141 1209 (by decide)) (by decide)
theorem ARow1208part1 : blocks rTable aTable 1208 1176 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1208 1176 34 32 303 (-206) (445) (239)
    (by decide) (by decide) (by decide) (ARow1208part2) (by decide)
theorem ARow1208part0 : blocks rTable aTable 1208 1208 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1208 1208 2 32 34 (-192) (239) (47)
    (by decide) (by decide) (by decide) (ARow1208part1) (by decide)
theorem ARow1208 : checkA 1208 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1208 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1208part0]
  decide
theorem RRow1206part2 : blocks chiPrefix (fun q => (q : Int)) 1206 1142 242 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1206 1142 242 4 1207 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1206 1138 1207 (by decide)) (by decide)
theorem RRow1206part1 : blocks chiPrefix (fun q => (q : Int)) 1206 1174 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1206 1174 33 32 242 (42) (1) (43)
    (by decide) (by decide) (by decide) (RRow1206part2) (by decide)
theorem RRow1206part0 : blocks chiPrefix (fun q => (q : Int)) 1206 1206 1 = (1346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1206 1206 1 32 33 (1303) (43) (1346)
    (by decide) (by decide) (by decide) (RRow1206part1) (by decide)
theorem RRow1206 : checkR 1206 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1206part0]
  decide
theorem ARow1206part2 : blocks rTable aTable 1206 1142 302 = (445 : Int) := by
  exact blocks_piece rTable aTable 1206 1142 302 3 1207 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1206 1139 1207 (by decide)) (by decide)
theorem ARow1206part1 : blocks rTable aTable 1206 1174 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1206 1174 34 32 302 (-206) (445) (239)
    (by decide) (by decide) (by decide) (ARow1206part2) (by decide)
theorem ARow1206part0 : blocks rTable aTable 1206 1206 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1206 1206 2 32 34 (-192) (239) (47)
    (by decide) (by decide) (by decide) (ARow1206part1) (by decide)
theorem ARow1206 : checkA 1206 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1206 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1206part0]
  decide
theorem RRow1204part2 : blocks chiPrefix (fun q => (q : Int)) 1204 1140 241 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1204 1140 241 4 1205 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1204 1136 1205 (by decide)) (by decide)
theorem RRow1204part1 : blocks chiPrefix (fun q => (q : Int)) 1204 1172 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1204 1172 33 32 241 (35) (5) (40)
    (by decide) (by decide) (by decide) (RRow1204part2) (by decide)
theorem RRow1204part0 : blocks chiPrefix (fun q => (q : Int)) 1204 1204 1 = (1340 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1204 1204 1 32 33 (1300) (40) (1340)
    (by decide) (by decide) (by decide) (RRow1204part1) (by decide)
theorem RRow1204 : checkR 1204 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1204part0]
  decide
theorem ARow1204part2 : blocks rTable aTable 1204 1140 302 = (453 : Int) := by
  exact blocks_piece rTable aTable 1204 1140 302 3 1205 (453) (0) (453)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1204 1137 1205 (by decide)) (by decide)
theorem ARow1204part1 : blocks rTable aTable 1204 1172 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1204 1172 34 32 302 (-214) (453) (239)
    (by decide) (by decide) (by decide) (ARow1204part2) (by decide)
theorem ARow1204part0 : blocks rTable aTable 1204 1204 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 1204 1204 2 32 34 (-186) (239) (53)
    (by decide) (by decide) (by decide) (ARow1204part1) (by decide)
theorem ARow1204 : checkA 1204 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1204 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1204part0]
  decide
theorem RRow1202part2 : blocks chiPrefix (fun q => (q : Int)) 1202 1138 241 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1202 1138 241 4 1203 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1202 1134 1203 (by decide)) (by decide)
theorem RRow1202part1 : blocks chiPrefix (fun q => (q : Int)) 1202 1170 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1202 1170 33 32 241 (34) (4) (38)
    (by decide) (by decide) (by decide) (RRow1202part2) (by decide)
theorem RRow1202part0 : blocks chiPrefix (fun q => (q : Int)) 1202 1202 1 = (1336 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1202 1202 1 32 33 (1298) (38) (1336)
    (by decide) (by decide) (by decide) (RRow1202part1) (by decide)
theorem RRow1202 : checkR 1202 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1202part0]
  decide
theorem ARow1202part2 : blocks rTable aTable 1202 1138 301 = (453 : Int) := by
  exact blocks_piece rTable aTable 1202 1138 301 3 1203 (453) (0) (453)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1202 1135 1203 (by decide)) (by decide)
theorem ARow1202part1 : blocks rTable aTable 1202 1170 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1202 1170 34 32 301 (-214) (453) (239)
    (by decide) (by decide) (by decide) (ARow1202part2) (by decide)
theorem ARow1202part0 : blocks rTable aTable 1202 1202 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 1202 1202 2 32 34 (-182) (239) (57)
    (by decide) (by decide) (by decide) (ARow1202part1) (by decide)
theorem ARow1202 : checkA 1202 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1202 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1202part0]
  decide
theorem RRow1200part2 : blocks chiPrefix (fun q => (q : Int)) 1200 1136 241 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1200 1136 241 4 1201 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1200 1132 1201 (by decide)) (by decide)
theorem RRow1200part1 : blocks chiPrefix (fun q => (q : Int)) 1200 1168 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1200 1168 33 32 241 (34) (2) (36)
    (by decide) (by decide) (by decide) (RRow1200part2) (by decide)
theorem RRow1200part0 : blocks chiPrefix (fun q => (q : Int)) 1200 1200 1 = (1332 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1200 1200 1 32 33 (1296) (36) (1332)
    (by decide) (by decide) (by decide) (RRow1200part1) (by decide)
theorem RRow1200 : checkR 1200 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1200part0]
  decide
theorem ARow1200part2 : blocks rTable aTable 1200 1136 301 = (451 : Int) := by
  exact blocks_piece rTable aTable 1200 1136 301 3 1201 (451) (0) (451)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1200 1133 1201 (by decide)) (by decide)
theorem ARow1200part1 : blocks rTable aTable 1200 1168 34 = (237 : Int) := by
  exact blocks_piece rTable aTable 1200 1168 34 32 301 (-214) (451) (237)
    (by decide) (by decide) (by decide) (ARow1200part2) (by decide)
theorem ARow1200part0 : blocks rTable aTable 1200 1200 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 1200 1200 2 32 34 (-180) (237) (57)
    (by decide) (by decide) (by decide) (ARow1200part1) (by decide)
theorem ARow1200 : checkA 1200 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1200 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1200part0]
  decide
theorem RRow1199part2 : blocks chiPrefix (fun q => (q : Int)) 1199 1135 240 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1199 1135 240 4 1200 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1199 1131 1200 (by decide)) (by decide)
theorem RRow1199part1 : blocks chiPrefix (fun q => (q : Int)) 1199 1167 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1199 1167 33 32 240 (33) (2) (35)
    (by decide) (by decide) (by decide) (RRow1199part2) (by decide)
theorem RRow1199part0 : blocks chiPrefix (fun q => (q : Int)) 1199 1199 1 = (1330 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1199 1199 1 32 33 (1295) (35) (1330)
    (by decide) (by decide) (by decide) (RRow1199part1) (by decide)
theorem RRow1199 : checkR 1199 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1199part0]
  decide
theorem ARow1199part2 : blocks rTable aTable 1199 1135 300 = (449 : Int) := by
  exact blocks_piece rTable aTable 1199 1135 300 3 1200 (449) (0) (449)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1199 1132 1200 (by decide)) (by decide)
theorem ARow1199part1 : blocks rTable aTable 1199 1167 34 = (237 : Int) := by
  exact blocks_piece rTable aTable 1199 1167 34 32 300 (-212) (449) (237)
    (by decide) (by decide) (by decide) (ARow1199part2) (by decide)
theorem ARow1199part0 : blocks rTable aTable 1199 1199 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1199 1199 2 32 34 (-178) (237) (59)
    (by decide) (by decide) (by decide) (ARow1199part1) (by decide)
theorem ARow1199 : checkA 1199 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1199 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1199part0]
  decide
theorem RRow1197part2 : blocks chiPrefix (fun q => (q : Int)) 1197 1133 240 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1197 1133 240 4 1198 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1197 1129 1198 (by decide)) (by decide)
theorem RRow1197part1 : blocks chiPrefix (fun q => (q : Int)) 1197 1165 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1197 1165 33 32 240 (34) (4) (38)
    (by decide) (by decide) (by decide) (RRow1197part2) (by decide)
theorem RRow1197part0 : blocks chiPrefix (fun q => (q : Int)) 1197 1197 1 = (1330 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1197 1197 1 32 33 (1292) (38) (1330)
    (by decide) (by decide) (by decide) (RRow1197part1) (by decide)
theorem RRow1197 : checkR 1197 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1197part0]
  decide
theorem ARow1197part2 : blocks rTable aTable 1197 1133 300 = (449 : Int) := by
  exact blocks_piece rTable aTable 1197 1133 300 3 1198 (449) (0) (449)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1197 1130 1198 (by decide)) (by decide)
theorem ARow1197part1 : blocks rTable aTable 1197 1165 34 = (237 : Int) := by
  exact blocks_piece rTable aTable 1197 1165 34 32 300 (-212) (449) (237)
    (by decide) (by decide) (by decide) (ARow1197part2) (by decide)
theorem ARow1197part0 : blocks rTable aTable 1197 1197 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1197 1197 2 32 34 (-178) (237) (59)
    (by decide) (by decide) (by decide) (ARow1197part1) (by decide)
theorem ARow1197 : checkA 1197 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1197 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1197part0]
  decide
theorem RRow1195part2 : blocks chiPrefix (fun q => (q : Int)) 1195 1131 240 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1195 1131 240 4 1196 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1195 1127 1196 (by decide)) (by decide)
theorem RRow1195part1 : blocks chiPrefix (fun q => (q : Int)) 1195 1163 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1195 1163 33 32 240 (34) (5) (39)
    (by decide) (by decide) (by decide) (RRow1195part2) (by decide)
theorem RRow1195part0 : blocks chiPrefix (fun q => (q : Int)) 1195 1195 1 = (1330 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1195 1195 1 32 33 (1291) (39) (1330)
    (by decide) (by decide) (by decide) (RRow1195part1) (by decide)
theorem RRow1195 : checkR 1195 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1195part0]
  decide
theorem ARow1195part2 : blocks rTable aTable 1195 1131 299 = (449 : Int) := by
  exact blocks_piece rTable aTable 1195 1131 299 3 1196 (449) (0) (449)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1195 1128 1196 (by decide)) (by decide)
theorem ARow1195part1 : blocks rTable aTable 1195 1163 34 = (237 : Int) := by
  exact blocks_piece rTable aTable 1195 1163 34 32 299 (-212) (449) (237)
    (by decide) (by decide) (by decide) (ARow1195part2) (by decide)
theorem ARow1195part0 : blocks rTable aTable 1195 1195 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1195 1195 2 32 34 (-178) (237) (59)
    (by decide) (by decide) (by decide) (ARow1195part1) (by decide)
theorem ARow1195 : checkA 1195 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1195 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1195part0]
  decide
theorem RRow1193part2 : blocks chiPrefix (fun q => (q : Int)) 1193 1129 239 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1193 1129 239 4 1194 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1193 1125 1194 (by decide)) (by decide)
theorem RRow1193part1 : blocks chiPrefix (fun q => (q : Int)) 1193 1161 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1193 1161 33 32 239 (40) (1) (41)
    (by decide) (by decide) (by decide) (RRow1193part2) (by decide)
theorem RRow1193part0 : blocks chiPrefix (fun q => (q : Int)) 1193 1193 1 = (1330 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1193 1193 1 32 33 (1289) (41) (1330)
    (by decide) (by decide) (by decide) (RRow1193part1) (by decide)
theorem RRow1193 : checkR 1193 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1193part0]
  decide
theorem ARow1193part2 : blocks rTable aTable 1193 1129 299 = (449 : Int) := by
  exact blocks_piece rTable aTable 1193 1129 299 3 1194 (449) (0) (449)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1193 1126 1194 (by decide)) (by decide)
theorem ARow1193part1 : blocks rTable aTable 1193 1161 34 = (237 : Int) := by
  exact blocks_piece rTable aTable 1193 1161 34 32 299 (-212) (449) (237)
    (by decide) (by decide) (by decide) (ARow1193part2) (by decide)
theorem ARow1193part0 : blocks rTable aTable 1193 1193 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 1193 1193 2 32 34 (-178) (237) (59)
    (by decide) (by decide) (by decide) (ARow1193part1) (by decide)
theorem ARow1193 : checkA 1193 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1193 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1193part0]
  decide
theorem RRow1191part2 : blocks chiPrefix (fun q => (q : Int)) 1191 1127 239 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1191 1127 239 4 1192 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1191 1123 1192 (by decide)) (by decide)
theorem RRow1191part1 : blocks chiPrefix (fun q => (q : Int)) 1191 1159 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1191 1159 33 32 239 (41) (0) (41)
    (by decide) (by decide) (by decide) (RRow1191part2) (by decide)
theorem RRow1191part0 : blocks chiPrefix (fun q => (q : Int)) 1191 1191 1 = (1328 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1191 1191 1 32 33 (1287) (41) (1328)
    (by decide) (by decide) (by decide) (RRow1191part1) (by decide)
theorem RRow1191 : checkR 1191 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1191part0]
  decide
theorem ARow1191part2 : blocks rTable aTable 1191 1127 298 = (447 : Int) := by
  exact blocks_piece rTable aTable 1191 1127 298 3 1192 (447) (0) (447)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1191 1124 1192 (by decide)) (by decide)
theorem ARow1191part1 : blocks rTable aTable 1191 1159 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 1191 1159 34 32 298 (-212) (447) (235)
    (by decide) (by decide) (by decide) (ARow1191part2) (by decide)
theorem ARow1191part0 : blocks rTable aTable 1191 1191 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 1191 1191 2 32 34 (-178) (235) (57)
    (by decide) (by decide) (by decide) (ARow1191part1) (by decide)
theorem ARow1191 : checkA 1191 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1191 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1191part0]
  decide
theorem RRow1189part2 : blocks chiPrefix (fun q => (q : Int)) 1189 1125 298 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1189 1125 298 3 1190 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1189 1122 1190 (by decide)) (by decide)
theorem RRow1189part1 : blocks chiPrefix (fun q => (q : Int)) 1189 1157 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1189 1157 33 32 298 (42) (1) (43)
    (by decide) (by decide) (by decide) (RRow1189part2) (by decide)
theorem RRow1189part0 : blocks chiPrefix (fun q => (q : Int)) 1189 1189 1 = (1328 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1189 1189 1 32 33 (1285) (43) (1328)
    (by decide) (by decide) (by decide) (RRow1189part1) (by decide)
theorem RRow1189 : checkR 1189 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1189part0]
  decide
theorem ARow1189part2 : blocks rTable aTable 1189 1125 397 = (663 : Int) := by
  exact blocks_piece rTable aTable 1189 1125 397 2 1190 (663) (0) (663)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1189 1123 1190 (by decide)) (by decide)
theorem ARow1189part1 : blocks rTable aTable 1189 1157 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 1189 1157 34 32 397 (-428) (663) (235)
    (by decide) (by decide) (by decide) (ARow1189part2) (by decide)
theorem ARow1189part0 : blocks rTable aTable 1189 1189 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 1189 1189 2 32 34 (-178) (235) (57)
    (by decide) (by decide) (by decide) (ARow1189part1) (by decide)
theorem ARow1189 : checkA 1189 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1189 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1189part0]
  decide
theorem RRow1188part2 : blocks chiPrefix (fun q => (q : Int)) 1188 1124 298 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1188 1124 298 3 1189 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1188 1121 1189 (by decide)) (by decide)
theorem RRow1188part1 : blocks chiPrefix (fun q => (q : Int)) 1188 1156 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1188 1156 33 32 298 (41) (2) (43)
    (by decide) (by decide) (by decide) (RRow1188part2) (by decide)
theorem RRow1188part0 : blocks chiPrefix (fun q => (q : Int)) 1188 1188 1 = (1328 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1188 1188 1 32 33 (1285) (43) (1328)
    (by decide) (by decide) (by decide) (RRow1188part1) (by decide)
theorem RRow1188 : checkR 1188 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1188part0]
  decide
theorem ARow1188part2 : blocks rTable aTable 1188 1124 397 = (663 : Int) := by
  exact blocks_piece rTable aTable 1188 1124 397 2 1189 (663) (0) (663)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1188 1122 1189 (by decide)) (by decide)
theorem ARow1188part1 : blocks rTable aTable 1188 1156 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 1188 1156 34 32 397 (-428) (663) (235)
    (by decide) (by decide) (by decide) (ARow1188part2) (by decide)
theorem ARow1188part0 : blocks rTable aTable 1188 1188 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 1188 1188 2 32 34 (-178) (235) (57)
    (by decide) (by decide) (by decide) (ARow1188part1) (by decide)
theorem ARow1188 : checkA 1188 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1188 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1188part0]
  decide
theorem RHigh40single0 : (List.range' 641 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1215 && true) = true
  simp only [RRow1215, Bool.true_and]
theorem RHigh40prefix0 : (List.range' 641 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh40single0
theorem RHigh40single1 : (List.range' 642 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1214 && true) = true
  simp only [RRow1214, Bool.true_and]
theorem RHigh40prefix1 : (List.range' 641 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 1 1 RHigh40prefix0 RHigh40single1
theorem RHigh40single2 : (List.range' 643 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1212 && true) = true
  simp only [RRow1212, Bool.true_and]
theorem RHigh40prefix2 : (List.range' 641 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 2 1 RHigh40prefix1 RHigh40single2
theorem RHigh40single3 : (List.range' 644 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1210 && true) = true
  simp only [RRow1210, Bool.true_and]
theorem RHigh40prefix3 : (List.range' 641 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 3 1 RHigh40prefix2 RHigh40single3
theorem RHigh40single4 : (List.range' 645 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1208 && true) = true
  simp only [RRow1208, Bool.true_and]
theorem RHigh40prefix4 : (List.range' 641 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 4 1 RHigh40prefix3 RHigh40single4
theorem RHigh40single5 : (List.range' 646 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1206 && true) = true
  simp only [RRow1206, Bool.true_and]
theorem RHigh40prefix5 : (List.range' 641 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 5 1 RHigh40prefix4 RHigh40single5
theorem RHigh40single6 : (List.range' 647 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1204 && true) = true
  simp only [RRow1204, Bool.true_and]
theorem RHigh40prefix6 : (List.range' 641 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 6 1 RHigh40prefix5 RHigh40single6
theorem RHigh40single7 : (List.range' 648 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1202 && true) = true
  simp only [RRow1202, Bool.true_and]
theorem RHigh40prefix7 : (List.range' 641 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 7 1 RHigh40prefix6 RHigh40single7
theorem RHigh40single8 : (List.range' 649 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1200 && true) = true
  simp only [RRow1200, Bool.true_and]
theorem RHigh40prefix8 : (List.range' 641 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 8 1 RHigh40prefix7 RHigh40single8
theorem RHigh40single9 : (List.range' 650 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1199 && true) = true
  simp only [RRow1199, Bool.true_and]
theorem RHigh40prefix9 : (List.range' 641 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 9 1 RHigh40prefix8 RHigh40single9
theorem RHigh40single10 : (List.range' 651 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1197 && true) = true
  simp only [RRow1197, Bool.true_and]
theorem RHigh40prefix10 : (List.range' 641 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 10 1 RHigh40prefix9 RHigh40single10
theorem RHigh40single11 : (List.range' 652 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1195 && true) = true
  simp only [RRow1195, Bool.true_and]
theorem RHigh40prefix11 : (List.range' 641 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 11 1 RHigh40prefix10 RHigh40single11
theorem RHigh40single12 : (List.range' 653 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1193 && true) = true
  simp only [RRow1193, Bool.true_and]
theorem RHigh40prefix12 : (List.range' 641 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 12 1 RHigh40prefix11 RHigh40single12
theorem RHigh40single13 : (List.range' 654 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1191 && true) = true
  simp only [RRow1191, Bool.true_and]
theorem RHigh40prefix13 : (List.range' 641 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 13 1 RHigh40prefix12 RHigh40single13
theorem RHigh40single14 : (List.range' 655 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1189 && true) = true
  simp only [RRow1189, Bool.true_and]
theorem RHigh40prefix14 : (List.range' 641 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 14 1 RHigh40prefix13 RHigh40single14
theorem RHigh40single15 : (List.range' 656 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1188 && true) = true
  simp only [RRow1188, Bool.true_and]
theorem RHigh40prefix15 : (List.range' 641 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 641 15 1 RHigh40prefix14 RHigh40single15
theorem RHigh40 : (List.range' 641 16).all (fun k => checkR (limit/k)) = true := RHigh40prefix15
theorem AHigh40single0 : (List.range' 641 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1215 && true) = true
  simp only [ARow1215, Bool.true_and]
theorem AHigh40prefix0 : (List.range' 641 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh40single0
theorem AHigh40single1 : (List.range' 642 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1214 && true) = true
  simp only [ARow1214, Bool.true_and]
theorem AHigh40prefix1 : (List.range' 641 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 1 1 AHigh40prefix0 AHigh40single1
theorem AHigh40single2 : (List.range' 643 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1212 && true) = true
  simp only [ARow1212, Bool.true_and]
theorem AHigh40prefix2 : (List.range' 641 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 2 1 AHigh40prefix1 AHigh40single2
theorem AHigh40single3 : (List.range' 644 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1210 && true) = true
  simp only [ARow1210, Bool.true_and]
theorem AHigh40prefix3 : (List.range' 641 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 3 1 AHigh40prefix2 AHigh40single3
theorem AHigh40single4 : (List.range' 645 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1208 && true) = true
  simp only [ARow1208, Bool.true_and]
theorem AHigh40prefix4 : (List.range' 641 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 4 1 AHigh40prefix3 AHigh40single4
theorem AHigh40single5 : (List.range' 646 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1206 && true) = true
  simp only [ARow1206, Bool.true_and]
theorem AHigh40prefix5 : (List.range' 641 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 5 1 AHigh40prefix4 AHigh40single5
theorem AHigh40single6 : (List.range' 647 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1204 && true) = true
  simp only [ARow1204, Bool.true_and]
theorem AHigh40prefix6 : (List.range' 641 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 6 1 AHigh40prefix5 AHigh40single6
theorem AHigh40single7 : (List.range' 648 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1202 && true) = true
  simp only [ARow1202, Bool.true_and]
theorem AHigh40prefix7 : (List.range' 641 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 7 1 AHigh40prefix6 AHigh40single7
theorem AHigh40single8 : (List.range' 649 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1200 && true) = true
  simp only [ARow1200, Bool.true_and]
theorem AHigh40prefix8 : (List.range' 641 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 8 1 AHigh40prefix7 AHigh40single8
theorem AHigh40single9 : (List.range' 650 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1199 && true) = true
  simp only [ARow1199, Bool.true_and]
theorem AHigh40prefix9 : (List.range' 641 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 9 1 AHigh40prefix8 AHigh40single9
theorem AHigh40single10 : (List.range' 651 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1197 && true) = true
  simp only [ARow1197, Bool.true_and]
theorem AHigh40prefix10 : (List.range' 641 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 10 1 AHigh40prefix9 AHigh40single10
theorem AHigh40single11 : (List.range' 652 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1195 && true) = true
  simp only [ARow1195, Bool.true_and]
theorem AHigh40prefix11 : (List.range' 641 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 11 1 AHigh40prefix10 AHigh40single11
theorem AHigh40single12 : (List.range' 653 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1193 && true) = true
  simp only [ARow1193, Bool.true_and]
theorem AHigh40prefix12 : (List.range' 641 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 12 1 AHigh40prefix11 AHigh40single12
theorem AHigh40single13 : (List.range' 654 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1191 && true) = true
  simp only [ARow1191, Bool.true_and]
theorem AHigh40prefix13 : (List.range' 641 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 13 1 AHigh40prefix12 AHigh40single13
theorem AHigh40single14 : (List.range' 655 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1189 && true) = true
  simp only [ARow1189, Bool.true_and]
theorem AHigh40prefix14 : (List.range' 641 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 14 1 AHigh40prefix13 AHigh40single14
theorem AHigh40single15 : (List.range' 656 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1188 && true) = true
  simp only [ARow1188, Bool.true_and]
theorem AHigh40prefix15 : (List.range' 641 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 641 15 1 AHigh40prefix14 AHigh40single15
theorem AHigh40 : (List.range' 641 16).all (fun k => checkA (limit/k)) = true := AHigh40prefix15
end SunIdealNumeric

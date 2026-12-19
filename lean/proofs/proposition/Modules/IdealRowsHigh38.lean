import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1279part2 : blocks chiPrefix (fun q => (q : Int)) 1279 1215 183 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1279 1215 183 6 1280 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1279 1209 1280 (by decide)) (by decide)
theorem RRow1279part1 : blocks chiPrefix (fun q => (q : Int)) 1279 1247 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1279 1247 33 32 183 (39) (-4) (35)
    (by decide) (by decide) (by decide) (RRow1279part2) (by decide)
theorem RRow1279part0 : blocks chiPrefix (fun q => (q : Int)) 1279 1279 1 = (1418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1279 1279 1 32 33 (1383) (35) (1418)
    (by decide) (by decide) (by decide) (RRow1279part1) (by decide)
theorem RRow1279 : checkR 1279 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1279part0]
  decide
theorem ARow1279part2 : blocks rTable aTable 1279 1215 214 = (351 : Int) := by
  exact blocks_piece rTable aTable 1279 1215 214 5 1280 (351) (0) (351)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1279 1210 1280 (by decide)) (by decide)
theorem ARow1279part1 : blocks rTable aTable 1279 1247 34 = (252 : Int) := by
  exact blocks_piece rTable aTable 1279 1247 34 32 214 (-99) (351) (252)
    (by decide) (by decide) (by decide) (ARow1279part2) (by decide)
theorem ARow1279part0 : blocks rTable aTable 1279 1279 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1279 1279 2 32 34 (-211) (252) (41)
    (by decide) (by decide) (by decide) (ARow1279part1) (by decide)
theorem ARow1279 : checkA 1279 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1279 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1279part0]
  decide
theorem RRow1277part2 : blocks chiPrefix (fun q => (q : Int)) 1277 1213 183 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1277 1213 183 6 1278 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1277 1207 1278 (by decide)) (by decide)
theorem RRow1277part1 : blocks chiPrefix (fun q => (q : Int)) 1277 1245 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1277 1245 33 32 183 (40) (-1) (39)
    (by decide) (by decide) (by decide) (RRow1277part2) (by decide)
theorem RRow1277part0 : blocks chiPrefix (fun q => (q : Int)) 1277 1277 1 = (1418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1277 1277 1 32 33 (1379) (39) (1418)
    (by decide) (by decide) (by decide) (RRow1277part1) (by decide)
theorem RRow1277 : checkR 1277 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1277part0]
  decide
theorem ARow1277part2 : blocks rTable aTable 1277 1213 213 = (351 : Int) := by
  exact blocks_piece rTable aTable 1277 1213 213 5 1278 (351) (0) (351)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1277 1208 1278 (by decide)) (by decide)
theorem ARow1277part1 : blocks rTable aTable 1277 1245 34 = (252 : Int) := by
  exact blocks_piece rTable aTable 1277 1245 34 32 213 (-99) (351) (252)
    (by decide) (by decide) (by decide) (ARow1277part2) (by decide)
theorem ARow1277part0 : blocks rTable aTable 1277 1277 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1277 1277 2 32 34 (-211) (252) (41)
    (by decide) (by decide) (by decide) (ARow1277part1) (by decide)
theorem ARow1277 : checkA 1277 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1277 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1277part0]
  decide
theorem RRow1275part2 : blocks chiPrefix (fun q => (q : Int)) 1275 1211 183 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1275 1211 183 6 1276 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1275 1205 1276 (by decide)) (by decide)
theorem RRow1275part1 : blocks chiPrefix (fun q => (q : Int)) 1275 1243 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1275 1243 33 32 183 (40) (1) (41)
    (by decide) (by decide) (by decide) (RRow1275part2) (by decide)
theorem RRow1275part0 : blocks chiPrefix (fun q => (q : Int)) 1275 1275 1 = (1418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1275 1275 1 32 33 (1377) (41) (1418)
    (by decide) (by decide) (by decide) (RRow1275part1) (by decide)
theorem RRow1275 : checkR 1275 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1275part0]
  decide
theorem ARow1275part2 : blocks rTable aTable 1275 1211 213 = (351 : Int) := by
  exact blocks_piece rTable aTable 1275 1211 213 5 1276 (351) (0) (351)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1275 1206 1276 (by decide)) (by decide)
theorem ARow1275part1 : blocks rTable aTable 1275 1243 34 = (252 : Int) := by
  exact blocks_piece rTable aTable 1275 1243 34 32 213 (-99) (351) (252)
    (by decide) (by decide) (by decide) (ARow1275part2) (by decide)
theorem ARow1275part0 : blocks rTable aTable 1275 1275 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1275 1275 2 32 34 (-211) (252) (41)
    (by decide) (by decide) (by decide) (ARow1275part1) (by decide)
theorem ARow1275 : checkA 1275 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1275 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1275part0]
  decide
theorem RRow1273part2 : blocks chiPrefix (fun q => (q : Int)) 1273 1209 182 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1273 1209 182 6 1274 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1273 1203 1274 (by decide)) (by decide)
theorem RRow1273part1 : blocks chiPrefix (fun q => (q : Int)) 1273 1241 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1273 1241 33 32 182 (37) (1) (38)
    (by decide) (by decide) (by decide) (RRow1273part2) (by decide)
theorem RRow1273part0 : blocks chiPrefix (fun q => (q : Int)) 1273 1273 1 = (1414 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1273 1273 1 32 33 (1376) (38) (1414)
    (by decide) (by decide) (by decide) (RRow1273part1) (by decide)
theorem RRow1273 : checkR 1273 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1273part0]
  decide
theorem ARow1273part2 : blocks rTable aTable 1273 1209 213 = (351 : Int) := by
  exact blocks_piece rTable aTable 1273 1209 213 5 1274 (351) (0) (351)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1273 1204 1274 (by decide)) (by decide)
theorem ARow1273part1 : blocks rTable aTable 1273 1241 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1273 1241 34 32 213 (-91) (351) (260)
    (by decide) (by decide) (by decide) (ARow1273part2) (by decide)
theorem ARow1273part0 : blocks rTable aTable 1273 1273 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1273 1273 2 32 34 (-223) (260) (37)
    (by decide) (by decide) (by decide) (ARow1273part1) (by decide)
theorem ARow1273 : checkA 1273 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1273 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1273part0]
  decide
theorem RRow1271part2 : blocks chiPrefix (fun q => (q : Int)) 1271 1207 182 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1271 1207 182 6 1272 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1271 1201 1272 (by decide)) (by decide)
theorem RRow1271part1 : blocks chiPrefix (fun q => (q : Int)) 1271 1239 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1271 1239 33 32 182 (38) (0) (38)
    (by decide) (by decide) (by decide) (RRow1271part2) (by decide)
theorem RRow1271part0 : blocks chiPrefix (fun q => (q : Int)) 1271 1271 1 = (1410 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1271 1271 1 32 33 (1372) (38) (1410)
    (by decide) (by decide) (by decide) (RRow1271part1) (by decide)
theorem RRow1271 : checkR 1271 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1271part0]
  decide
theorem ARow1271part2 : blocks rTable aTable 1271 1207 212 = (347 : Int) := by
  exact blocks_piece rTable aTable 1271 1207 212 5 1272 (347) (0) (347)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1271 1202 1272 (by decide)) (by decide)
theorem ARow1271part1 : blocks rTable aTable 1271 1239 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1271 1239 34 32 212 (-87) (347) (260)
    (by decide) (by decide) (by decide) (ARow1271part2) (by decide)
theorem ARow1271part0 : blocks rTable aTable 1271 1271 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1271 1271 2 32 34 (-219) (260) (41)
    (by decide) (by decide) (by decide) (ARow1271part1) (by decide)
theorem ARow1271 : checkA 1271 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1271 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1271part0]
  decide
theorem RRow1269part2 : blocks chiPrefix (fun q => (q : Int)) 1269 1205 182 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1269 1205 182 6 1270 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1269 1199 1270 (by decide)) (by decide)
theorem RRow1269part1 : blocks chiPrefix (fun q => (q : Int)) 1269 1237 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1269 1237 33 32 182 (38) (0) (38)
    (by decide) (by decide) (by decide) (RRow1269part2) (by decide)
theorem RRow1269part0 : blocks chiPrefix (fun q => (q : Int)) 1269 1269 1 = (1410 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1269 1269 1 32 33 (1372) (38) (1410)
    (by decide) (by decide) (by decide) (RRow1269part1) (by decide)
theorem RRow1269 : checkR 1269 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1269part0]
  decide
theorem ARow1269part2 : blocks rTable aTable 1269 1205 212 = (347 : Int) := by
  exact blocks_piece rTable aTable 1269 1205 212 5 1270 (347) (0) (347)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1269 1200 1270 (by decide)) (by decide)
theorem ARow1269part1 : blocks rTable aTable 1269 1237 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1269 1237 34 32 212 (-87) (347) (260)
    (by decide) (by decide) (by decide) (ARow1269part2) (by decide)
theorem ARow1269part0 : blocks rTable aTable 1269 1269 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1269 1269 2 32 34 (-219) (260) (41)
    (by decide) (by decide) (by decide) (ARow1269part1) (by decide)
theorem ARow1269 : checkA 1269 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1269 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1269part0]
  decide
theorem RRow1267part2 : blocks chiPrefix (fun q => (q : Int)) 1267 1203 182 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1267 1203 182 6 1268 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1267 1197 1268 (by decide)) (by decide)
theorem RRow1267part1 : blocks chiPrefix (fun q => (q : Int)) 1267 1235 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1267 1235 33 32 182 (40) (3) (43)
    (by decide) (by decide) (by decide) (RRow1267part2) (by decide)
theorem RRow1267part0 : blocks chiPrefix (fun q => (q : Int)) 1267 1267 1 = (1410 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1267 1267 1 32 33 (1367) (43) (1410)
    (by decide) (by decide) (by decide) (RRow1267part1) (by decide)
theorem RRow1267 : checkR 1267 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1267part0]
  decide
theorem ARow1267part2 : blocks rTable aTable 1267 1203 212 = (347 : Int) := by
  exact blocks_piece rTable aTable 1267 1203 212 5 1268 (347) (0) (347)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1267 1198 1268 (by decide)) (by decide)
theorem ARow1267part1 : blocks rTable aTable 1267 1235 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1267 1235 34 32 212 (-87) (347) (260)
    (by decide) (by decide) (by decide) (ARow1267part2) (by decide)
theorem ARow1267part0 : blocks rTable aTable 1267 1267 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1267 1267 2 32 34 (-219) (260) (41)
    (by decide) (by decide) (by decide) (ARow1267part1) (by decide)
theorem ARow1267 : checkA 1267 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1267 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1267part0]
  decide
theorem RRow1265part2 : blocks chiPrefix (fun q => (q : Int)) 1265 1201 181 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1265 1201 181 6 1266 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1265 1195 1266 (by decide)) (by decide)
theorem RRow1265part1 : blocks chiPrefix (fun q => (q : Int)) 1265 1233 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1265 1233 33 32 181 (47) (-6) (41)
    (by decide) (by decide) (by decide) (RRow1265part2) (by decide)
theorem RRow1265part0 : blocks chiPrefix (fun q => (q : Int)) 1265 1265 1 = (1406 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1265 1265 1 32 33 (1365) (41) (1406)
    (by decide) (by decide) (by decide) (RRow1265part1) (by decide)
theorem RRow1265 : checkR 1265 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1265part0]
  decide
theorem ARow1265part2 : blocks rTable aTable 1265 1201 211 = (349 : Int) := by
  exact blocks_piece rTable aTable 1265 1201 211 5 1266 (349) (0) (349)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1265 1196 1266 (by decide)) (by decide)
theorem ARow1265part1 : blocks rTable aTable 1265 1233 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1265 1233 34 32 211 (-89) (349) (260)
    (by decide) (by decide) (by decide) (ARow1265part2) (by decide)
theorem ARow1265part0 : blocks rTable aTable 1265 1265 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1265 1265 2 32 34 (-223) (260) (37)
    (by decide) (by decide) (by decide) (ARow1265part1) (by decide)
theorem ARow1265 : checkA 1265 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1265 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1265part0]
  decide
theorem RRow1263part2 : blocks chiPrefix (fun q => (q : Int)) 1263 1199 181 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1263 1199 181 6 1264 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1263 1193 1264 (by decide)) (by decide)
theorem RRow1263part1 : blocks chiPrefix (fun q => (q : Int)) 1263 1231 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1263 1231 33 32 181 (48) (-6) (42)
    (by decide) (by decide) (by decide) (RRow1263part2) (by decide)
theorem RRow1263part0 : blocks chiPrefix (fun q => (q : Int)) 1263 1263 1 = (1406 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1263 1263 1 32 33 (1364) (42) (1406)
    (by decide) (by decide) (by decide) (RRow1263part1) (by decide)
theorem RRow1263 : checkR 1263 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1263part0]
  decide
theorem ARow1263part2 : blocks rTable aTable 1263 1199 211 = (349 : Int) := by
  exact blocks_piece rTable aTable 1263 1199 211 5 1264 (349) (0) (349)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1263 1194 1264 (by decide)) (by decide)
theorem ARow1263part1 : blocks rTable aTable 1263 1231 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1263 1231 34 32 211 (-89) (349) (260)
    (by decide) (by decide) (by decide) (ARow1263part2) (by decide)
theorem ARow1263part0 : blocks rTable aTable 1263 1263 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1263 1263 2 32 34 (-223) (260) (37)
    (by decide) (by decide) (by decide) (ARow1263part1) (by decide)
theorem ARow1263 : checkA 1263 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1263 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1263part0]
  decide
theorem RRow1261part2 : blocks chiPrefix (fun q => (q : Int)) 1261 1197 181 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1261 1197 181 6 1262 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1261 1191 1262 (by decide)) (by decide)
theorem RRow1261part1 : blocks chiPrefix (fun q => (q : Int)) 1261 1229 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1261 1229 33 32 181 (48) (-3) (45)
    (by decide) (by decide) (by decide) (RRow1261part2) (by decide)
theorem RRow1261part0 : blocks chiPrefix (fun q => (q : Int)) 1261 1261 1 = (1406 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1261 1261 1 32 33 (1361) (45) (1406)
    (by decide) (by decide) (by decide) (RRow1261part1) (by decide)
theorem RRow1261 : checkR 1261 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1261part0]
  decide
theorem ARow1261part2 : blocks rTable aTable 1261 1197 211 = (349 : Int) := by
  exact blocks_piece rTable aTable 1261 1197 211 5 1262 (349) (0) (349)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1261 1192 1262 (by decide)) (by decide)
theorem ARow1261part1 : blocks rTable aTable 1261 1229 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1261 1229 34 32 211 (-89) (349) (260)
    (by decide) (by decide) (by decide) (ARow1261part2) (by decide)
theorem ARow1261part0 : blocks rTable aTable 1261 1261 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1261 1261 2 32 34 (-223) (260) (37)
    (by decide) (by decide) (by decide) (ARow1261part1) (by decide)
theorem ARow1261 : checkA 1261 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1261 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1261part0]
  decide
theorem RRow1259part2 : blocks chiPrefix (fun q => (q : Int)) 1259 1195 210 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1259 1195 210 5 1260 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1259 1190 1260 (by decide)) (by decide)
theorem RRow1259part1 : blocks chiPrefix (fun q => (q : Int)) 1259 1227 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1259 1227 33 32 210 (41) (3) (44)
    (by decide) (by decide) (by decide) (RRow1259part2) (by decide)
theorem RRow1259part0 : blocks chiPrefix (fun q => (q : Int)) 1259 1259 1 = (1406 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1259 1259 1 32 33 (1362) (44) (1406)
    (by decide) (by decide) (by decide) (RRow1259part1) (by decide)
theorem RRow1259 : checkR 1259 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1259part0]
  decide
theorem ARow1259part2 : blocks rTable aTable 1259 1195 252 = (397 : Int) := by
  exact blocks_piece rTable aTable 1259 1195 252 4 1260 (397) (0) (397)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1259 1191 1260 (by decide)) (by decide)
theorem ARow1259part1 : blocks rTable aTable 1259 1227 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1259 1227 34 32 252 (-137) (397) (260)
    (by decide) (by decide) (by decide) (ARow1259part2) (by decide)
theorem ARow1259part0 : blocks rTable aTable 1259 1259 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1259 1259 2 32 34 (-223) (260) (37)
    (by decide) (by decide) (by decide) (ARow1259part1) (by decide)
theorem ARow1259 : checkA 1259 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1259 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1259part0]
  decide
theorem RRow1257part2 : blocks chiPrefix (fun q => (q : Int)) 1257 1193 210 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1257 1193 210 5 1258 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1257 1188 1258 (by decide)) (by decide)
theorem RRow1257part1 : blocks chiPrefix (fun q => (q : Int)) 1257 1225 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1257 1225 33 32 210 (42) (3) (45)
    (by decide) (by decide) (by decide) (RRow1257part2) (by decide)
theorem RRow1257part0 : blocks chiPrefix (fun q => (q : Int)) 1257 1257 1 = (1404 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1257 1257 1 32 33 (1359) (45) (1404)
    (by decide) (by decide) (by decide) (RRow1257part1) (by decide)
theorem RRow1257 : checkR 1257 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1257part0]
  decide
theorem ARow1257part2 : blocks rTable aTable 1257 1193 252 = (395 : Int) := by
  exact blocks_piece rTable aTable 1257 1193 252 4 1258 (395) (0) (395)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1257 1189 1258 (by decide)) (by decide)
theorem ARow1257part1 : blocks rTable aTable 1257 1225 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1257 1225 34 32 252 (-137) (395) (258)
    (by decide) (by decide) (by decide) (ARow1257part2) (by decide)
theorem ARow1257part0 : blocks rTable aTable 1257 1257 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1257 1257 2 32 34 (-223) (258) (35)
    (by decide) (by decide) (by decide) (ARow1257part1) (by decide)
theorem ARow1257 : checkA 1257 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1257 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1257part0]
  decide
theorem RRow1255part2 : blocks chiPrefix (fun q => (q : Int)) 1255 1191 210 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1255 1191 210 5 1256 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1255 1186 1256 (by decide)) (by decide)
theorem RRow1255part1 : blocks chiPrefix (fun q => (q : Int)) 1255 1223 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1255 1223 33 32 210 (43) (1) (44)
    (by decide) (by decide) (by decide) (RRow1255part2) (by decide)
theorem RRow1255part0 : blocks chiPrefix (fun q => (q : Int)) 1255 1255 1 = (1400 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1255 1255 1 32 33 (1356) (44) (1400)
    (by decide) (by decide) (by decide) (RRow1255part1) (by decide)
theorem RRow1255 : checkR 1255 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1255part0]
  decide
theorem ARow1255part2 : blocks rTable aTable 1255 1191 252 = (395 : Int) := by
  exact blocks_piece rTable aTable 1255 1191 252 4 1256 (395) (0) (395)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1255 1187 1256 (by decide)) (by decide)
theorem ARow1255part1 : blocks rTable aTable 1255 1223 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1255 1223 34 32 252 (-137) (395) (258)
    (by decide) (by decide) (by decide) (ARow1255part2) (by decide)
theorem ARow1255part0 : blocks rTable aTable 1255 1255 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 1255 1255 2 32 34 (-219) (258) (39)
    (by decide) (by decide) (by decide) (ARow1255part1) (by decide)
theorem ARow1255 : checkA 1255 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1255 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1255part0]
  decide
theorem RRow1253part2 : blocks chiPrefix (fun q => (q : Int)) 1253 1189 209 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1253 1189 209 5 1254 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1253 1184 1254 (by decide)) (by decide)
theorem RRow1253part1 : blocks chiPrefix (fun q => (q : Int)) 1253 1221 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1253 1221 33 32 209 (35) (5) (40)
    (by decide) (by decide) (by decide) (RRow1253part2) (by decide)
theorem RRow1253part0 : blocks chiPrefix (fun q => (q : Int)) 1253 1253 1 = (1392 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1253 1253 1 32 33 (1352) (40) (1392)
    (by decide) (by decide) (by decide) (RRow1253part1) (by decide)
theorem RRow1253 : checkR 1253 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1253part0]
  decide
theorem ARow1253part2 : blocks rTable aTable 1253 1189 251 = (401 : Int) := by
  exact blocks_piece rTable aTable 1253 1189 251 4 1254 (401) (0) (401)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1253 1185 1254 (by decide)) (by decide)
theorem ARow1253part1 : blocks rTable aTable 1253 1221 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1253 1221 34 32 251 (-143) (401) (258)
    (by decide) (by decide) (by decide) (ARow1253part2) (by decide)
theorem ARow1253part0 : blocks rTable aTable 1253 1253 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1253 1253 2 32 34 (-211) (258) (47)
    (by decide) (by decide) (by decide) (ARow1253part1) (by decide)
theorem ARow1253 : checkA 1253 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1253 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1253part0]
  decide
theorem RRow1251part2 : blocks chiPrefix (fun q => (q : Int)) 1251 1187 209 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1251 1187 209 5 1252 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1251 1182 1252 (by decide)) (by decide)
theorem RRow1251part1 : blocks chiPrefix (fun q => (q : Int)) 1251 1219 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1251 1219 33 32 209 (34) (5) (39)
    (by decide) (by decide) (by decide) (RRow1251part2) (by decide)
theorem RRow1251part0 : blocks chiPrefix (fun q => (q : Int)) 1251 1251 1 = (1390 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1251 1251 1 32 33 (1351) (39) (1390)
    (by decide) (by decide) (by decide) (RRow1251part1) (by decide)
theorem RRow1251 : checkR 1251 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1251part0]
  decide
theorem ARow1251part2 : blocks rTable aTable 1251 1187 251 = (399 : Int) := by
  exact blocks_piece rTable aTable 1251 1187 251 4 1252 (399) (0) (399)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1251 1183 1252 (by decide)) (by decide)
theorem ARow1251part1 : blocks rTable aTable 1251 1219 34 = (256 : Int) := by
  exact blocks_piece rTable aTable 1251 1219 34 32 251 (-143) (399) (256)
    (by decide) (by decide) (by decide) (ARow1251part2) (by decide)
theorem ARow1251part0 : blocks rTable aTable 1251 1251 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 1251 1251 2 32 34 (-211) (256) (45)
    (by decide) (by decide) (by decide) (ARow1251part1) (by decide)
theorem ARow1251 : checkA 1251 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1251 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1251part0]
  decide
theorem RRow1249part2 : blocks chiPrefix (fun q => (q : Int)) 1249 1185 209 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1249 1185 209 5 1250 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1249 1180 1250 (by decide)) (by decide)
theorem RRow1249part1 : blocks chiPrefix (fun q => (q : Int)) 1249 1217 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1249 1217 33 32 209 (34) (2) (36)
    (by decide) (by decide) (by decide) (RRow1249part2) (by decide)
theorem RRow1249part0 : blocks chiPrefix (fun q => (q : Int)) 1249 1249 1 = (1383 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1249 1249 1 32 33 (1347) (36) (1383)
    (by decide) (by decide) (by decide) (RRow1249part1) (by decide)
theorem RRow1249 : checkR 1249 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1249part0]
  decide
theorem ARow1249part2 : blocks rTable aTable 1249 1185 250 = (401 : Int) := by
  exact blocks_piece rTable aTable 1249 1185 250 4 1250 (401) (0) (401)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1249 1181 1250 (by decide)) (by decide)
theorem ARow1249part1 : blocks rTable aTable 1249 1217 34 = (253 : Int) := by
  exact blocks_piece rTable aTable 1249 1217 34 32 250 (-148) (401) (253)
    (by decide) (by decide) (by decide) (ARow1249part2) (by decide)
theorem ARow1249part0 : blocks rTable aTable 1249 1249 2 = (38 : Int) := by
  exact blocks_piece rTable aTable 1249 1249 2 32 34 (-215) (253) (38)
    (by decide) (by decide) (by decide) (ARow1249part1) (by decide)
theorem ARow1249 : checkA 1249 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1249 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1249part0]
  decide
theorem RHigh38single0 : (List.range' 609 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1279 && true) = true
  simp only [RRow1279, Bool.true_and]
theorem RHigh38prefix0 : (List.range' 609 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh38single0
theorem RHigh38single1 : (List.range' 610 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1277 && true) = true
  simp only [RRow1277, Bool.true_and]
theorem RHigh38prefix1 : (List.range' 609 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 1 1 RHigh38prefix0 RHigh38single1
theorem RHigh38single2 : (List.range' 611 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1275 && true) = true
  simp only [RRow1275, Bool.true_and]
theorem RHigh38prefix2 : (List.range' 609 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 2 1 RHigh38prefix1 RHigh38single2
theorem RHigh38single3 : (List.range' 612 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1273 && true) = true
  simp only [RRow1273, Bool.true_and]
theorem RHigh38prefix3 : (List.range' 609 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 3 1 RHigh38prefix2 RHigh38single3
theorem RHigh38single4 : (List.range' 613 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1271 && true) = true
  simp only [RRow1271, Bool.true_and]
theorem RHigh38prefix4 : (List.range' 609 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 4 1 RHigh38prefix3 RHigh38single4
theorem RHigh38single5 : (List.range' 614 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1269 && true) = true
  simp only [RRow1269, Bool.true_and]
theorem RHigh38prefix5 : (List.range' 609 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 5 1 RHigh38prefix4 RHigh38single5
theorem RHigh38single6 : (List.range' 615 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1267 && true) = true
  simp only [RRow1267, Bool.true_and]
theorem RHigh38prefix6 : (List.range' 609 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 6 1 RHigh38prefix5 RHigh38single6
theorem RHigh38single7 : (List.range' 616 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1265 && true) = true
  simp only [RRow1265, Bool.true_and]
theorem RHigh38prefix7 : (List.range' 609 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 7 1 RHigh38prefix6 RHigh38single7
theorem RHigh38single8 : (List.range' 617 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1263 && true) = true
  simp only [RRow1263, Bool.true_and]
theorem RHigh38prefix8 : (List.range' 609 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 8 1 RHigh38prefix7 RHigh38single8
theorem RHigh38single9 : (List.range' 618 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1261 && true) = true
  simp only [RRow1261, Bool.true_and]
theorem RHigh38prefix9 : (List.range' 609 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 9 1 RHigh38prefix8 RHigh38single9
theorem RHigh38single10 : (List.range' 619 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1259 && true) = true
  simp only [RRow1259, Bool.true_and]
theorem RHigh38prefix10 : (List.range' 609 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 10 1 RHigh38prefix9 RHigh38single10
theorem RHigh38single11 : (List.range' 620 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1257 && true) = true
  simp only [RRow1257, Bool.true_and]
theorem RHigh38prefix11 : (List.range' 609 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 11 1 RHigh38prefix10 RHigh38single11
theorem RHigh38single12 : (List.range' 621 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1255 && true) = true
  simp only [RRow1255, Bool.true_and]
theorem RHigh38prefix12 : (List.range' 609 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 12 1 RHigh38prefix11 RHigh38single12
theorem RHigh38single13 : (List.range' 622 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1253 && true) = true
  simp only [RRow1253, Bool.true_and]
theorem RHigh38prefix13 : (List.range' 609 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 13 1 RHigh38prefix12 RHigh38single13
theorem RHigh38single14 : (List.range' 623 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1251 && true) = true
  simp only [RRow1251, Bool.true_and]
theorem RHigh38prefix14 : (List.range' 609 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 14 1 RHigh38prefix13 RHigh38single14
theorem RHigh38single15 : (List.range' 624 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1249 && true) = true
  simp only [RRow1249, Bool.true_and]
theorem RHigh38prefix15 : (List.range' 609 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 609 15 1 RHigh38prefix14 RHigh38single15
theorem RHigh38 : (List.range' 609 16).all (fun k => checkR (limit/k)) = true := RHigh38prefix15
theorem AHigh38single0 : (List.range' 609 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1279 && true) = true
  simp only [ARow1279, Bool.true_and]
theorem AHigh38prefix0 : (List.range' 609 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh38single0
theorem AHigh38single1 : (List.range' 610 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1277 && true) = true
  simp only [ARow1277, Bool.true_and]
theorem AHigh38prefix1 : (List.range' 609 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 1 1 AHigh38prefix0 AHigh38single1
theorem AHigh38single2 : (List.range' 611 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1275 && true) = true
  simp only [ARow1275, Bool.true_and]
theorem AHigh38prefix2 : (List.range' 609 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 2 1 AHigh38prefix1 AHigh38single2
theorem AHigh38single3 : (List.range' 612 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1273 && true) = true
  simp only [ARow1273, Bool.true_and]
theorem AHigh38prefix3 : (List.range' 609 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 3 1 AHigh38prefix2 AHigh38single3
theorem AHigh38single4 : (List.range' 613 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1271 && true) = true
  simp only [ARow1271, Bool.true_and]
theorem AHigh38prefix4 : (List.range' 609 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 4 1 AHigh38prefix3 AHigh38single4
theorem AHigh38single5 : (List.range' 614 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1269 && true) = true
  simp only [ARow1269, Bool.true_and]
theorem AHigh38prefix5 : (List.range' 609 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 5 1 AHigh38prefix4 AHigh38single5
theorem AHigh38single6 : (List.range' 615 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1267 && true) = true
  simp only [ARow1267, Bool.true_and]
theorem AHigh38prefix6 : (List.range' 609 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 6 1 AHigh38prefix5 AHigh38single6
theorem AHigh38single7 : (List.range' 616 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1265 && true) = true
  simp only [ARow1265, Bool.true_and]
theorem AHigh38prefix7 : (List.range' 609 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 7 1 AHigh38prefix6 AHigh38single7
theorem AHigh38single8 : (List.range' 617 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1263 && true) = true
  simp only [ARow1263, Bool.true_and]
theorem AHigh38prefix8 : (List.range' 609 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 8 1 AHigh38prefix7 AHigh38single8
theorem AHigh38single9 : (List.range' 618 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1261 && true) = true
  simp only [ARow1261, Bool.true_and]
theorem AHigh38prefix9 : (List.range' 609 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 9 1 AHigh38prefix8 AHigh38single9
theorem AHigh38single10 : (List.range' 619 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1259 && true) = true
  simp only [ARow1259, Bool.true_and]
theorem AHigh38prefix10 : (List.range' 609 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 10 1 AHigh38prefix9 AHigh38single10
theorem AHigh38single11 : (List.range' 620 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1257 && true) = true
  simp only [ARow1257, Bool.true_and]
theorem AHigh38prefix11 : (List.range' 609 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 11 1 AHigh38prefix10 AHigh38single11
theorem AHigh38single12 : (List.range' 621 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1255 && true) = true
  simp only [ARow1255, Bool.true_and]
theorem AHigh38prefix12 : (List.range' 609 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 12 1 AHigh38prefix11 AHigh38single12
theorem AHigh38single13 : (List.range' 622 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1253 && true) = true
  simp only [ARow1253, Bool.true_and]
theorem AHigh38prefix13 : (List.range' 609 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 13 1 AHigh38prefix12 AHigh38single13
theorem AHigh38single14 : (List.range' 623 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1251 && true) = true
  simp only [ARow1251, Bool.true_and]
theorem AHigh38prefix14 : (List.range' 609 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 14 1 AHigh38prefix13 AHigh38single14
theorem AHigh38single15 : (List.range' 624 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1249 && true) = true
  simp only [ARow1249, Bool.true_and]
theorem AHigh38prefix15 : (List.range' 609 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 609 15 1 AHigh38prefix14 AHigh38single15
theorem AHigh38 : (List.range' 609 16).all (fun k => checkA (limit/k)) = true := AHigh38prefix15
end SunIdealNumeric

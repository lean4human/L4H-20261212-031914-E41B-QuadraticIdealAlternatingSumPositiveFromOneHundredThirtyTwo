import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1314part2 : blocks chiPrefix (fun q => (q : Int)) 1314 1250 165 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1314 1250 165 7 1315 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1314 1243 1315 (by decide)) (by decide)
theorem RRow1314part1 : blocks chiPrefix (fun q => (q : Int)) 1314 1282 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1314 1282 33 32 165 (49) (-6) (43)
    (by decide) (by decide) (by decide) (RRow1314part2) (by decide)
theorem RRow1314part0 : blocks chiPrefix (fun q => (q : Int)) 1314 1314 1 = (1463 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1314 1314 1 32 33 (1420) (43) (1463)
    (by decide) (by decide) (by decide) (RRow1314part1) (by decide)
theorem RRow1314 : checkR 1314 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1314part0]
  decide
theorem ARow1314part2 : blocks rTable aTable 1314 1250 188 = (406 : Int) := by
  exact blocks_piece rTable aTable 1314 1250 188 6 1315 (406) (0) (406)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1314 1244 1315 (by decide)) (by decide)
theorem ARow1314part1 : blocks rTable aTable 1314 1282 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1314 1282 34 32 188 (-134) (406) (272)
    (by decide) (by decide) (by decide) (ARow1314part2) (by decide)
theorem ARow1314part0 : blocks rTable aTable 1314 1314 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1314 1314 2 32 34 (-245) (272) (27)
    (by decide) (by decide) (by decide) (ARow1314part1) (by decide)
theorem ARow1314 : checkA 1314 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1314 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1314part0]
  decide
theorem RRow1312part2 : blocks chiPrefix (fun q => (q : Int)) 1312 1248 165 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1312 1248 165 7 1313 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1312 1241 1313 (by decide)) (by decide)
theorem RRow1312part1 : blocks chiPrefix (fun q => (q : Int)) 1312 1280 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1312 1280 33 32 165 (49) (-9) (40)
    (by decide) (by decide) (by decide) (RRow1312part2) (by decide)
theorem RRow1312part0 : blocks chiPrefix (fun q => (q : Int)) 1312 1312 1 = (1457 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1312 1312 1 32 33 (1417) (40) (1457)
    (by decide) (by decide) (by decide) (RRow1312part1) (by decide)
theorem RRow1312 : checkR 1312 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1312part0]
  decide
theorem ARow1312part2 : blocks rTable aTable 1312 1248 188 = (406 : Int) := by
  exact blocks_piece rTable aTable 1312 1248 188 6 1313 (406) (0) (406)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1312 1242 1313 (by decide)) (by decide)
theorem ARow1312part1 : blocks rTable aTable 1312 1280 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1312 1280 34 32 188 (-134) (406) (272)
    (by decide) (by decide) (by decide) (ARow1312part2) (by decide)
theorem ARow1312part0 : blocks rTable aTable 1312 1312 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1312 1312 2 32 34 (-239) (272) (33)
    (by decide) (by decide) (by decide) (ARow1312part1) (by decide)
theorem ARow1312 : checkA 1312 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1312 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1312part0]
  decide
theorem RRow1309part2 : blocks chiPrefix (fun q => (q : Int)) 1309 1245 164 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1309 1245 164 7 1310 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1309 1238 1310 (by decide)) (by decide)
theorem RRow1309part1 : blocks chiPrefix (fun q => (q : Int)) 1309 1277 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1309 1277 33 32 164 (47) (-6) (41)
    (by decide) (by decide) (by decide) (RRow1309part2) (by decide)
theorem RRow1309part0 : blocks chiPrefix (fun q => (q : Int)) 1309 1309 1 = (1455 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1309 1309 1 32 33 (1414) (41) (1455)
    (by decide) (by decide) (by decide) (RRow1309part1) (by decide)
theorem RRow1309 : checkR 1309 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1309part0]
  decide
theorem ARow1309part2 : blocks rTable aTable 1309 1245 188 = (404 : Int) := by
  exact blocks_piece rTable aTable 1309 1245 188 6 1310 (404) (0) (404)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1309 1239 1310 (by decide)) (by decide)
theorem ARow1309part1 : blocks rTable aTable 1309 1277 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1309 1277 34 32 188 (-132) (404) (272)
    (by decide) (by decide) (by decide) (ARow1309part2) (by decide)
theorem ARow1309part0 : blocks rTable aTable 1309 1309 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1309 1309 2 32 34 (-237) (272) (35)
    (by decide) (by decide) (by decide) (ARow1309part1) (by decide)
theorem ARow1309 : checkA 1309 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1309 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1309part0]
  decide
theorem RRow1307part2 : blocks chiPrefix (fun q => (q : Int)) 1307 1243 164 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1307 1243 164 7 1308 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1307 1236 1308 (by decide)) (by decide)
theorem RRow1307part1 : blocks chiPrefix (fun q => (q : Int)) 1307 1275 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1307 1275 33 32 164 (50) (-5) (45)
    (by decide) (by decide) (by decide) (RRow1307part2) (by decide)
theorem RRow1307part0 : blocks chiPrefix (fun q => (q : Int)) 1307 1307 1 = (1455 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1307 1307 1 32 33 (1410) (45) (1455)
    (by decide) (by decide) (by decide) (RRow1307part1) (by decide)
theorem RRow1307 : checkR 1307 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1307part0]
  decide
theorem ARow1307part2 : blocks rTable aTable 1307 1243 187 = (408 : Int) := by
  exact blocks_piece rTable aTable 1307 1243 187 6 1308 (408) (0) (408)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1307 1237 1308 (by decide)) (by decide)
theorem ARow1307part1 : blocks rTable aTable 1307 1275 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1307 1275 34 32 187 (-136) (408) (272)
    (by decide) (by decide) (by decide) (ARow1307part2) (by decide)
theorem ARow1307part0 : blocks rTable aTable 1307 1307 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1307 1307 2 32 34 (-237) (272) (35)
    (by decide) (by decide) (by decide) (ARow1307part1) (by decide)
theorem ARow1307 : checkA 1307 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1307 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1307part0]
  decide
theorem RRow1305part2 : blocks chiPrefix (fun q => (q : Int)) 1305 1241 164 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1305 1241 164 7 1306 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1305 1234 1306 (by decide)) (by decide)
theorem RRow1305part1 : blocks chiPrefix (fun q => (q : Int)) 1305 1273 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1305 1273 33 32 164 (50) (-5) (45)
    (by decide) (by decide) (by decide) (RRow1305part2) (by decide)
theorem RRow1305part0 : blocks chiPrefix (fun q => (q : Int)) 1305 1305 1 = (1453 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1305 1305 1 32 33 (1408) (45) (1453)
    (by decide) (by decide) (by decide) (RRow1305part1) (by decide)
theorem RRow1305 : checkR 1305 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1305part0]
  decide
theorem ARow1305part2 : blocks rTable aTable 1305 1241 187 = (406 : Int) := by
  exact blocks_piece rTable aTable 1305 1241 187 6 1306 (406) (0) (406)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1305 1235 1306 (by decide)) (by decide)
theorem ARow1305part1 : blocks rTable aTable 1305 1273 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1305 1273 34 32 187 (-136) (406) (270)
    (by decide) (by decide) (by decide) (ARow1305part2) (by decide)
theorem ARow1305part0 : blocks rTable aTable 1305 1305 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1305 1305 2 32 34 (-237) (270) (33)
    (by decide) (by decide) (by decide) (ARow1305part1) (by decide)
theorem ARow1305 : checkA 1305 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1305 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1305part0]
  decide
theorem RRow1303part2 : blocks chiPrefix (fun q => (q : Int)) 1303 1239 163 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1303 1239 163 7 1304 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1303 1232 1304 (by decide)) (by decide)
theorem RRow1303part1 : blocks chiPrefix (fun q => (q : Int)) 1303 1271 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1303 1271 33 32 163 (43) (1) (44)
    (by decide) (by decide) (by decide) (RRow1303part2) (by decide)
theorem RRow1303part0 : blocks chiPrefix (fun q => (q : Int)) 1303 1303 1 = (1451 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1303 1303 1 32 33 (1407) (44) (1451)
    (by decide) (by decide) (by decide) (RRow1303part1) (by decide)
theorem RRow1303 : checkR 1303 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1303part0]
  decide
theorem ARow1303part2 : blocks rTable aTable 1303 1239 187 = (404 : Int) := by
  exact blocks_piece rTable aTable 1303 1239 187 6 1304 (404) (0) (404)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1303 1233 1304 (by decide)) (by decide)
theorem ARow1303part1 : blocks rTable aTable 1303 1271 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1303 1271 34 32 187 (-134) (404) (270)
    (by decide) (by decide) (by decide) (ARow1303part2) (by decide)
theorem ARow1303part0 : blocks rTable aTable 1303 1303 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1303 1303 2 32 34 (-235) (270) (35)
    (by decide) (by decide) (by decide) (ARow1303part1) (by decide)
theorem ARow1303 : checkA 1303 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1303 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1303part0]
  decide
theorem RRow1301part2 : blocks chiPrefix (fun q => (q : Int)) 1301 1237 163 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1301 1237 163 7 1302 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1301 1230 1302 (by decide)) (by decide)
theorem RRow1301part1 : blocks chiPrefix (fun q => (q : Int)) 1301 1269 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1301 1269 33 32 163 (44) (0) (44)
    (by decide) (by decide) (by decide) (RRow1301part2) (by decide)
theorem RRow1301part0 : blocks chiPrefix (fun q => (q : Int)) 1301 1301 1 = (1451 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1301 1301 1 32 33 (1407) (44) (1451)
    (by decide) (by decide) (by decide) (RRow1301part1) (by decide)
theorem RRow1301 : checkR 1301 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1301part0]
  decide
theorem ARow1301part2 : blocks rTable aTable 1301 1237 186 = (404 : Int) := by
  exact blocks_piece rTable aTable 1301 1237 186 6 1302 (404) (0) (404)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1301 1231 1302 (by decide)) (by decide)
theorem ARow1301part1 : blocks rTable aTable 1301 1269 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1301 1269 34 32 186 (-134) (404) (270)
    (by decide) (by decide) (by decide) (ARow1301part2) (by decide)
theorem ARow1301part0 : blocks rTable aTable 1301 1301 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1301 1301 2 32 34 (-235) (270) (35)
    (by decide) (by decide) (by decide) (ARow1301part1) (by decide)
theorem ARow1301 : checkA 1301 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1301 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1301part0]
  decide
theorem RRow1299part2 : blocks chiPrefix (fun q => (q : Int)) 1299 1235 163 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1299 1235 163 7 1300 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1299 1228 1300 (by decide)) (by decide)
theorem RRow1299part1 : blocks chiPrefix (fun q => (q : Int)) 1299 1267 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1299 1267 33 32 163 (43) (2) (45)
    (by decide) (by decide) (by decide) (RRow1299part2) (by decide)
theorem RRow1299part0 : blocks chiPrefix (fun q => (q : Int)) 1299 1299 1 = (1451 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1299 1299 1 32 33 (1406) (45) (1451)
    (by decide) (by decide) (by decide) (RRow1299part1) (by decide)
theorem RRow1299 : checkR 1299 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1299part0]
  decide
theorem ARow1299part2 : blocks rTable aTable 1299 1235 186 = (404 : Int) := by
  exact blocks_piece rTable aTable 1299 1235 186 6 1300 (404) (0) (404)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1299 1229 1300 (by decide)) (by decide)
theorem ARow1299part1 : blocks rTable aTable 1299 1267 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1299 1267 34 32 186 (-134) (404) (270)
    (by decide) (by decide) (by decide) (ARow1299part2) (by decide)
theorem ARow1299part0 : blocks rTable aTable 1299 1299 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1299 1299 2 32 34 (-235) (270) (35)
    (by decide) (by decide) (by decide) (ARow1299part1) (by decide)
theorem ARow1299 : checkA 1299 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1299 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1299part0]
  decide
theorem RRow1296part2 : blocks chiPrefix (fun q => (q : Int)) 1296 1232 163 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1296 1232 163 7 1297 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1296 1225 1297 (by decide)) (by decide)
theorem RRow1296part1 : blocks chiPrefix (fun q => (q : Int)) 1296 1264 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1296 1264 33 32 163 (42) (-2) (40)
    (by decide) (by decide) (by decide) (RRow1296part2) (by decide)
theorem RRow1296part0 : blocks chiPrefix (fun q => (q : Int)) 1296 1296 1 = (1441 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1296 1296 1 32 33 (1401) (40) (1441)
    (by decide) (by decide) (by decide) (RRow1296part1) (by decide)
theorem RRow1296 : checkR 1296 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1296part0]
  decide
theorem ARow1296part2 : blocks rTable aTable 1296 1232 186 = (402 : Int) := by
  exact blocks_piece rTable aTable 1296 1232 186 6 1297 (402) (0) (402)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1296 1226 1297 (by decide)) (by decide)
theorem ARow1296part1 : blocks rTable aTable 1296 1264 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1296 1264 34 32 186 (-134) (402) (268)
    (by decide) (by decide) (by decide) (ARow1296part2) (by decide)
theorem ARow1296part0 : blocks rTable aTable 1296 1296 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1296 1296 2 32 34 (-235) (268) (33)
    (by decide) (by decide) (by decide) (ARow1296part1) (by decide)
theorem ARow1296 : checkA 1296 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1296 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1296part0]
  decide
theorem RRow1294part2 : blocks chiPrefix (fun q => (q : Int)) 1294 1230 185 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1294 1230 185 6 1295 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1294 1224 1295 (by decide)) (by decide)
theorem RRow1294part1 : blocks chiPrefix (fun q => (q : Int)) 1294 1262 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1294 1262 33 32 185 (34) (4) (38)
    (by decide) (by decide) (by decide) (RRow1294part2) (by decide)
theorem RRow1294part0 : blocks chiPrefix (fun q => (q : Int)) 1294 1294 1 = (1436 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1294 1294 1 32 33 (1398) (38) (1436)
    (by decide) (by decide) (by decide) (RRow1294part1) (by decide)
theorem RRow1294 : checkR 1294 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1294part0]
  decide
theorem ARow1294part2 : blocks rTable aTable 1294 1230 216 = (363 : Int) := by
  exact blocks_piece rTable aTable 1294 1230 216 5 1295 (363) (0) (363)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1294 1225 1295 (by decide)) (by decide)
theorem ARow1294part1 : blocks rTable aTable 1294 1262 34 = (262 : Int) := by
  exact blocks_piece rTable aTable 1294 1262 34 32 216 (-101) (363) (262)
    (by decide) (by decide) (by decide) (ARow1294part2) (by decide)
theorem ARow1294part0 : blocks rTable aTable 1294 1294 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1294 1294 2 32 34 (-227) (262) (35)
    (by decide) (by decide) (by decide) (ARow1294part1) (by decide)
theorem ARow1294 : checkA 1294 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1294 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1294part0]
  decide
theorem RRow1292part2 : blocks chiPrefix (fun q => (q : Int)) 1292 1228 185 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1292 1228 185 6 1293 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1292 1222 1293 (by decide)) (by decide)
theorem RRow1292part1 : blocks chiPrefix (fun q => (q : Int)) 1292 1260 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1292 1260 33 32 185 (34) (7) (41)
    (by decide) (by decide) (by decide) (RRow1292part2) (by decide)
theorem RRow1292part0 : blocks chiPrefix (fun q => (q : Int)) 1292 1292 1 = (1436 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1292 1292 1 32 33 (1395) (41) (1436)
    (by decide) (by decide) (by decide) (RRow1292part1) (by decide)
theorem RRow1292 : checkR 1292 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1292part0]
  decide
theorem ARow1292part2 : blocks rTable aTable 1292 1228 216 = (363 : Int) := by
  exact blocks_piece rTable aTable 1292 1228 216 5 1293 (363) (0) (363)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1292 1223 1293 (by decide)) (by decide)
theorem ARow1292part1 : blocks rTable aTable 1292 1260 34 = (262 : Int) := by
  exact blocks_piece rTable aTable 1292 1260 34 32 216 (-101) (363) (262)
    (by decide) (by decide) (by decide) (ARow1292part2) (by decide)
theorem ARow1292part0 : blocks rTable aTable 1292 1292 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1292 1292 2 32 34 (-227) (262) (35)
    (by decide) (by decide) (by decide) (ARow1292part1) (by decide)
theorem ARow1292 : checkA 1292 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1292 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1292part0]
  decide
theorem RRow1290part2 : blocks chiPrefix (fun q => (q : Int)) 1290 1226 185 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1290 1226 185 6 1291 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1290 1220 1291 (by decide)) (by decide)
theorem RRow1290part1 : blocks chiPrefix (fun q => (q : Int)) 1290 1258 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1290 1258 33 32 185 (34) (5) (39)
    (by decide) (by decide) (by decide) (RRow1290part2) (by decide)
theorem RRow1290part0 : blocks chiPrefix (fun q => (q : Int)) 1290 1290 1 = (1430 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1290 1290 1 32 33 (1391) (39) (1430)
    (by decide) (by decide) (by decide) (RRow1290part1) (by decide)
theorem RRow1290 : checkR 1290 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1290part0]
  decide
theorem ARow1290part2 : blocks rTable aTable 1290 1226 216 = (357 : Int) := by
  exact blocks_piece rTable aTable 1290 1226 216 5 1291 (357) (0) (357)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1290 1221 1291 (by decide)) (by decide)
theorem ARow1290part1 : blocks rTable aTable 1290 1258 34 = (256 : Int) := by
  exact blocks_piece rTable aTable 1290 1258 34 32 216 (-101) (357) (256)
    (by decide) (by decide) (by decide) (ARow1290part2) (by decide)
theorem ARow1290part0 : blocks rTable aTable 1290 1290 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1290 1290 2 32 34 (-219) (256) (37)
    (by decide) (by decide) (by decide) (ARow1290part1) (by decide)
theorem ARow1290 : checkA 1290 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1290 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1290part0]
  decide
theorem RRow1288part2 : blocks chiPrefix (fun q => (q : Int)) 1288 1224 185 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1288 1224 185 6 1289 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1288 1218 1289 (by decide)) (by decide)
theorem RRow1288part1 : blocks chiPrefix (fun q => (q : Int)) 1288 1256 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1288 1256 33 32 185 (32) (6) (38)
    (by decide) (by decide) (by decide) (RRow1288part2) (by decide)
theorem RRow1288part0 : blocks chiPrefix (fun q => (q : Int)) 1288 1288 1 = (1428 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1288 1288 1 32 33 (1390) (38) (1428)
    (by decide) (by decide) (by decide) (RRow1288part1) (by decide)
theorem RRow1288 : checkR 1288 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1288part0]
  decide
theorem ARow1288part2 : blocks rTable aTable 1288 1224 215 = (355 : Int) := by
  exact blocks_piece rTable aTable 1288 1224 215 5 1289 (355) (0) (355)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1288 1219 1289 (by decide)) (by decide)
theorem ARow1288part1 : blocks rTable aTable 1288 1256 34 = (254 : Int) := by
  exact blocks_piece rTable aTable 1288 1256 34 32 215 (-101) (355) (254)
    (by decide) (by decide) (by decide) (ARow1288part2) (by decide)
theorem ARow1288part0 : blocks rTable aTable 1288 1288 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1288 1288 2 32 34 (-219) (254) (35)
    (by decide) (by decide) (by decide) (ARow1288part1) (by decide)
theorem ARow1288 : checkA 1288 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1288 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1288part0]
  decide
theorem RRow1286part2 : blocks chiPrefix (fun q => (q : Int)) 1286 1222 184 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1286 1222 184 6 1287 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1286 1216 1287 (by decide)) (by decide)
theorem RRow1286part1 : blocks chiPrefix (fun q => (q : Int)) 1286 1254 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1286 1254 33 32 184 (32) (8) (40)
    (by decide) (by decide) (by decide) (RRow1286part2) (by decide)
theorem RRow1286part0 : blocks chiPrefix (fun q => (q : Int)) 1286 1286 1 = (1428 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1286 1286 1 32 33 (1388) (40) (1428)
    (by decide) (by decide) (by decide) (RRow1286part1) (by decide)
theorem RRow1286 : checkR 1286 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1286part0]
  decide
theorem ARow1286part2 : blocks rTable aTable 1286 1222 215 = (355 : Int) := by
  exact blocks_piece rTable aTable 1286 1222 215 5 1287 (355) (0) (355)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1286 1217 1287 (by decide)) (by decide)
theorem ARow1286part1 : blocks rTable aTable 1286 1254 34 = (254 : Int) := by
  exact blocks_piece rTable aTable 1286 1254 34 32 215 (-101) (355) (254)
    (by decide) (by decide) (by decide) (ARow1286part2) (by decide)
theorem ARow1286part0 : blocks rTable aTable 1286 1286 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1286 1286 2 32 34 (-219) (254) (35)
    (by decide) (by decide) (by decide) (ARow1286part1) (by decide)
theorem ARow1286 : checkA 1286 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1286 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1286part0]
  decide
theorem RRow1284part2 : blocks chiPrefix (fun q => (q : Int)) 1284 1220 184 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1284 1220 184 6 1285 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1284 1214 1285 (by decide)) (by decide)
theorem RRow1284part1 : blocks chiPrefix (fun q => (q : Int)) 1284 1252 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1284 1252 33 32 184 (32) (7) (39)
    (by decide) (by decide) (by decide) (RRow1284part2) (by decide)
theorem RRow1284part0 : blocks chiPrefix (fun q => (q : Int)) 1284 1284 1 = (1426 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1284 1284 1 32 33 (1387) (39) (1426)
    (by decide) (by decide) (by decide) (RRow1284part1) (by decide)
theorem RRow1284 : checkR 1284 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1284part0]
  decide
theorem ARow1284part2 : blocks rTable aTable 1284 1220 215 = (355 : Int) := by
  exact blocks_piece rTable aTable 1284 1220 215 5 1285 (355) (0) (355)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1284 1215 1285 (by decide)) (by decide)
theorem ARow1284part1 : blocks rTable aTable 1284 1252 34 = (254 : Int) := by
  exact blocks_piece rTable aTable 1284 1252 34 32 215 (-101) (355) (254)
    (by decide) (by decide) (by decide) (ARow1284part2) (by decide)
theorem ARow1284part0 : blocks rTable aTable 1284 1284 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1284 1284 2 32 34 (-217) (254) (37)
    (by decide) (by decide) (by decide) (ARow1284part1) (by decide)
theorem ARow1284 : checkA 1284 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1284 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1284part0]
  decide
theorem RRow1281part2 : blocks chiPrefix (fun q => (q : Int)) 1281 1217 184 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1281 1217 184 6 1282 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1281 1211 1282 (by decide)) (by decide)
theorem RRow1281part1 : blocks chiPrefix (fun q => (q : Int)) 1281 1249 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1281 1249 33 32 184 (31) (4) (35)
    (by decide) (by decide) (by decide) (RRow1281part2) (by decide)
theorem RRow1281part0 : blocks chiPrefix (fun q => (q : Int)) 1281 1281 1 = (1418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1281 1281 1 32 33 (1383) (35) (1418)
    (by decide) (by decide) (by decide) (RRow1281part1) (by decide)
theorem RRow1281 : checkR 1281 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1281part0]
  decide
theorem ARow1281part2 : blocks rTable aTable 1281 1217 214 = (351 : Int) := by
  exact blocks_piece rTable aTable 1281 1217 214 5 1282 (351) (0) (351)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1281 1212 1282 (by decide)) (by decide)
theorem ARow1281part1 : blocks rTable aTable 1281 1249 34 = (252 : Int) := by
  exact blocks_piece rTable aTable 1281 1249 34 32 214 (-99) (351) (252)
    (by decide) (by decide) (by decide) (ARow1281part2) (by decide)
theorem ARow1281part0 : blocks rTable aTable 1281 1281 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1281 1281 2 32 34 (-211) (252) (41)
    (by decide) (by decide) (by decide) (ARow1281part1) (by decide)
theorem ARow1281 : checkA 1281 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1281 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1281part0]
  decide
theorem RHigh37single0 : (List.range' 593 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1314 && true) = true
  simp only [RRow1314, Bool.true_and]
theorem RHigh37prefix0 : (List.range' 593 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh37single0
theorem RHigh37single1 : (List.range' 594 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1312 && true) = true
  simp only [RRow1312, Bool.true_and]
theorem RHigh37prefix1 : (List.range' 593 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 1 1 RHigh37prefix0 RHigh37single1
theorem RHigh37single2 : (List.range' 595 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1309 && true) = true
  simp only [RRow1309, Bool.true_and]
theorem RHigh37prefix2 : (List.range' 593 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 2 1 RHigh37prefix1 RHigh37single2
theorem RHigh37single3 : (List.range' 596 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1307 && true) = true
  simp only [RRow1307, Bool.true_and]
theorem RHigh37prefix3 : (List.range' 593 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 3 1 RHigh37prefix2 RHigh37single3
theorem RHigh37single4 : (List.range' 597 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1305 && true) = true
  simp only [RRow1305, Bool.true_and]
theorem RHigh37prefix4 : (List.range' 593 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 4 1 RHigh37prefix3 RHigh37single4
theorem RHigh37single5 : (List.range' 598 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1303 && true) = true
  simp only [RRow1303, Bool.true_and]
theorem RHigh37prefix5 : (List.range' 593 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 5 1 RHigh37prefix4 RHigh37single5
theorem RHigh37single6 : (List.range' 599 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1301 && true) = true
  simp only [RRow1301, Bool.true_and]
theorem RHigh37prefix6 : (List.range' 593 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 6 1 RHigh37prefix5 RHigh37single6
theorem RHigh37single7 : (List.range' 600 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1299 && true) = true
  simp only [RRow1299, Bool.true_and]
theorem RHigh37prefix7 : (List.range' 593 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 7 1 RHigh37prefix6 RHigh37single7
theorem RHigh37single8 : (List.range' 601 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1296 && true) = true
  simp only [RRow1296, Bool.true_and]
theorem RHigh37prefix8 : (List.range' 593 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 8 1 RHigh37prefix7 RHigh37single8
theorem RHigh37single9 : (List.range' 602 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1294 && true) = true
  simp only [RRow1294, Bool.true_and]
theorem RHigh37prefix9 : (List.range' 593 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 9 1 RHigh37prefix8 RHigh37single9
theorem RHigh37single10 : (List.range' 603 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1292 && true) = true
  simp only [RRow1292, Bool.true_and]
theorem RHigh37prefix10 : (List.range' 593 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 10 1 RHigh37prefix9 RHigh37single10
theorem RHigh37single11 : (List.range' 604 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1290 && true) = true
  simp only [RRow1290, Bool.true_and]
theorem RHigh37prefix11 : (List.range' 593 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 11 1 RHigh37prefix10 RHigh37single11
theorem RHigh37single12 : (List.range' 605 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1288 && true) = true
  simp only [RRow1288, Bool.true_and]
theorem RHigh37prefix12 : (List.range' 593 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 12 1 RHigh37prefix11 RHigh37single12
theorem RHigh37single13 : (List.range' 606 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1286 && true) = true
  simp only [RRow1286, Bool.true_and]
theorem RHigh37prefix13 : (List.range' 593 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 13 1 RHigh37prefix12 RHigh37single13
theorem RHigh37single14 : (List.range' 607 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1284 && true) = true
  simp only [RRow1284, Bool.true_and]
theorem RHigh37prefix14 : (List.range' 593 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 14 1 RHigh37prefix13 RHigh37single14
theorem RHigh37single15 : (List.range' 608 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1281 && true) = true
  simp only [RRow1281, Bool.true_and]
theorem RHigh37prefix15 : (List.range' 593 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 593 15 1 RHigh37prefix14 RHigh37single15
theorem RHigh37 : (List.range' 593 16).all (fun k => checkR (limit/k)) = true := RHigh37prefix15
theorem AHigh37single0 : (List.range' 593 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1314 && true) = true
  simp only [ARow1314, Bool.true_and]
theorem AHigh37prefix0 : (List.range' 593 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh37single0
theorem AHigh37single1 : (List.range' 594 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1312 && true) = true
  simp only [ARow1312, Bool.true_and]
theorem AHigh37prefix1 : (List.range' 593 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 1 1 AHigh37prefix0 AHigh37single1
theorem AHigh37single2 : (List.range' 595 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1309 && true) = true
  simp only [ARow1309, Bool.true_and]
theorem AHigh37prefix2 : (List.range' 593 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 2 1 AHigh37prefix1 AHigh37single2
theorem AHigh37single3 : (List.range' 596 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1307 && true) = true
  simp only [ARow1307, Bool.true_and]
theorem AHigh37prefix3 : (List.range' 593 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 3 1 AHigh37prefix2 AHigh37single3
theorem AHigh37single4 : (List.range' 597 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1305 && true) = true
  simp only [ARow1305, Bool.true_and]
theorem AHigh37prefix4 : (List.range' 593 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 4 1 AHigh37prefix3 AHigh37single4
theorem AHigh37single5 : (List.range' 598 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1303 && true) = true
  simp only [ARow1303, Bool.true_and]
theorem AHigh37prefix5 : (List.range' 593 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 5 1 AHigh37prefix4 AHigh37single5
theorem AHigh37single6 : (List.range' 599 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1301 && true) = true
  simp only [ARow1301, Bool.true_and]
theorem AHigh37prefix6 : (List.range' 593 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 6 1 AHigh37prefix5 AHigh37single6
theorem AHigh37single7 : (List.range' 600 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1299 && true) = true
  simp only [ARow1299, Bool.true_and]
theorem AHigh37prefix7 : (List.range' 593 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 7 1 AHigh37prefix6 AHigh37single7
theorem AHigh37single8 : (List.range' 601 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1296 && true) = true
  simp only [ARow1296, Bool.true_and]
theorem AHigh37prefix8 : (List.range' 593 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 8 1 AHigh37prefix7 AHigh37single8
theorem AHigh37single9 : (List.range' 602 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1294 && true) = true
  simp only [ARow1294, Bool.true_and]
theorem AHigh37prefix9 : (List.range' 593 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 9 1 AHigh37prefix8 AHigh37single9
theorem AHigh37single10 : (List.range' 603 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1292 && true) = true
  simp only [ARow1292, Bool.true_and]
theorem AHigh37prefix10 : (List.range' 593 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 10 1 AHigh37prefix9 AHigh37single10
theorem AHigh37single11 : (List.range' 604 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1290 && true) = true
  simp only [ARow1290, Bool.true_and]
theorem AHigh37prefix11 : (List.range' 593 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 11 1 AHigh37prefix10 AHigh37single11
theorem AHigh37single12 : (List.range' 605 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1288 && true) = true
  simp only [ARow1288, Bool.true_and]
theorem AHigh37prefix12 : (List.range' 593 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 12 1 AHigh37prefix11 AHigh37single12
theorem AHigh37single13 : (List.range' 606 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1286 && true) = true
  simp only [ARow1286, Bool.true_and]
theorem AHigh37prefix13 : (List.range' 593 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 13 1 AHigh37prefix12 AHigh37single13
theorem AHigh37single14 : (List.range' 607 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1284 && true) = true
  simp only [ARow1284, Bool.true_and]
theorem AHigh37prefix14 : (List.range' 593 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 14 1 AHigh37prefix13 AHigh37single14
theorem AHigh37single15 : (List.range' 608 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1281 && true) = true
  simp only [ARow1281, Bool.true_and]
theorem AHigh37prefix15 : (List.range' 593 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 593 15 1 AHigh37prefix14 AHigh37single15
theorem AHigh37 : (List.range' 593 16).all (fun k => checkA (limit/k)) = true := AHigh37prefix15
end SunIdealNumeric

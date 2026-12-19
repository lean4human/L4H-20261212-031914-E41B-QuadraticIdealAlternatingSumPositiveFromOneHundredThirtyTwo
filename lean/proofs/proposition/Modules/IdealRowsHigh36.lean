import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1350part2 : blocks chiPrefix (fun q => (q : Int)) 1350 1286 151 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1350 1286 151 8 1351 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1350 1278 1351 (by decide)) (by decide)
theorem RRow1350part1 : blocks chiPrefix (fun q => (q : Int)) 1350 1318 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1350 1318 33 32 151 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow1350part2) (by decide)
theorem RRow1350part0 : blocks chiPrefix (fun q => (q : Int)) 1350 1350 1 = (1495 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1350 1350 1 32 33 (1460) (35) (1495)
    (by decide) (by decide) (by decide) (RRow1350part1) (by decide)
theorem RRow1350 : checkR 1350 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1350part0]
  decide
theorem ARow1350part2 : blocks rTable aTable 1350 1286 169 = (439 : Int) := by
  exact blocks_piece rTable aTable 1350 1286 169 7 1351 (439) (0) (439)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1350 1279 1351 (by decide)) (by decide)
theorem ARow1350part1 : blocks rTable aTable 1350 1318 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1350 1318 34 32 169 (-169) (439) (270)
    (by decide) (by decide) (by decide) (ARow1350part2) (by decide)
theorem ARow1350part0 : blocks rTable aTable 1350 1350 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1350 1350 2 32 34 (-243) (270) (27)
    (by decide) (by decide) (by decide) (ARow1350part1) (by decide)
theorem ARow1350 : checkA 1350 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1350 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1350part0]
  decide
theorem RRow1348part2 : blocks chiPrefix (fun q => (q : Int)) 1348 1284 150 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1348 1284 150 8 1349 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1348 1276 1349 (by decide)) (by decide)
theorem RRow1348part1 : blocks chiPrefix (fun q => (q : Int)) 1348 1316 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1348 1316 33 32 150 (38) (-2) (36)
    (by decide) (by decide) (by decide) (RRow1348part2) (by decide)
theorem RRow1348part0 : blocks chiPrefix (fun q => (q : Int)) 1348 1348 1 = (1491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1348 1348 1 32 33 (1455) (36) (1491)
    (by decide) (by decide) (by decide) (RRow1348part1) (by decide)
theorem RRow1348 : checkR 1348 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1348part0]
  decide
theorem ARow1348part2 : blocks rTable aTable 1348 1284 169 = (439 : Int) := by
  exact blocks_piece rTable aTable 1348 1284 169 7 1349 (439) (0) (439)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1348 1277 1349 (by decide)) (by decide)
theorem ARow1348part1 : blocks rTable aTable 1348 1316 34 = (278 : Int) := by
  exact blocks_piece rTable aTable 1348 1316 34 32 169 (-161) (439) (278)
    (by decide) (by decide) (by decide) (ARow1348part2) (by decide)
theorem ARow1348part0 : blocks rTable aTable 1348 1348 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 1348 1348 2 32 34 (-255) (278) (23)
    (by decide) (by decide) (by decide) (ARow1348part1) (by decide)
theorem ARow1348 : checkA 1348 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1348 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1348part0]
  decide
theorem RRow1346part2 : blocks chiPrefix (fun q => (q : Int)) 1346 1282 150 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1346 1282 150 8 1347 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1346 1274 1347 (by decide)) (by decide)
theorem RRow1346part1 : blocks chiPrefix (fun q => (q : Int)) 1346 1314 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1346 1314 33 32 150 (38) (-5) (33)
    (by decide) (by decide) (by decide) (RRow1346part2) (by decide)
theorem RRow1346part0 : blocks chiPrefix (fun q => (q : Int)) 1346 1346 1 = (1485 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1346 1346 1 32 33 (1452) (33) (1485)
    (by decide) (by decide) (by decide) (RRow1346part1) (by decide)
theorem RRow1346 : checkR 1346 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1346part0]
  decide
theorem ARow1346part2 : blocks rTable aTable 1346 1282 169 = (437 : Int) := by
  exact blocks_piece rTable aTable 1346 1282 169 7 1347 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1346 1275 1347 (by decide)) (by decide)
theorem ARow1346part1 : blocks rTable aTable 1346 1314 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1346 1314 34 32 169 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1346part2) (by decide)
theorem ARow1346part0 : blocks rTable aTable 1346 1346 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 1346 1346 2 32 34 (-251) (276) (25)
    (by decide) (by decide) (by decide) (ARow1346part1) (by decide)
theorem ARow1346 : checkA 1346 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1346 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1346part0]
  decide
theorem RRow1343part2 : blocks chiPrefix (fun q => (q : Int)) 1343 1279 150 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1343 1279 150 8 1344 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1343 1271 1344 (by decide)) (by decide)
theorem RRow1343part1 : blocks chiPrefix (fun q => (q : Int)) 1343 1311 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1343 1311 33 32 150 (38) (-6) (32)
    (by decide) (by decide) (by decide) (RRow1343part2) (by decide)
theorem RRow1343part0 : blocks chiPrefix (fun q => (q : Int)) 1343 1343 1 = (1483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1343 1343 1 32 33 (1451) (32) (1483)
    (by decide) (by decide) (by decide) (RRow1343part1) (by decide)
theorem RRow1343 : checkR 1343 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1343part0]
  decide
theorem ARow1343part2 : blocks rTable aTable 1343 1279 168 = (437 : Int) := by
  exact blocks_piece rTable aTable 1343 1279 168 7 1344 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1343 1272 1344 (by decide)) (by decide)
theorem ARow1343part1 : blocks rTable aTable 1343 1311 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1343 1311 34 32 168 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1343part2) (by decide)
theorem ARow1343part0 : blocks rTable aTable 1343 1343 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1343 1343 2 32 34 (-249) (276) (27)
    (by decide) (by decide) (by decide) (ARow1343part1) (by decide)
theorem ARow1343 : checkA 1343 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1343 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1343part0]
  decide
theorem RRow1341part2 : blocks chiPrefix (fun q => (q : Int)) 1341 1277 150 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1341 1277 150 8 1342 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1341 1269 1342 (by decide)) (by decide)
theorem RRow1341part1 : blocks chiPrefix (fun q => (q : Int)) 1341 1309 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1341 1309 33 32 150 (40) (-4) (36)
    (by decide) (by decide) (by decide) (RRow1341part2) (by decide)
theorem RRow1341part0 : blocks chiPrefix (fun q => (q : Int)) 1341 1341 1 = (1483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1341 1341 1 32 33 (1447) (36) (1483)
    (by decide) (by decide) (by decide) (RRow1341part1) (by decide)
theorem RRow1341 : checkR 1341 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1341part0]
  decide
theorem ARow1341part2 : blocks rTable aTable 1341 1277 168 = (437 : Int) := by
  exact blocks_piece rTable aTable 1341 1277 168 7 1342 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1341 1270 1342 (by decide)) (by decide)
theorem ARow1341part1 : blocks rTable aTable 1341 1309 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1341 1309 34 32 168 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1341part2) (by decide)
theorem ARow1341part0 : blocks rTable aTable 1341 1341 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1341 1341 2 32 34 (-249) (276) (27)
    (by decide) (by decide) (by decide) (ARow1341part1) (by decide)
theorem ARow1341 : checkA 1341 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1341 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1341part0]
  decide
theorem RRow1339part2 : blocks chiPrefix (fun q => (q : Int)) 1339 1275 149 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1339 1275 149 8 1340 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1339 1267 1340 (by decide)) (by decide)
theorem RRow1339part1 : blocks chiPrefix (fun q => (q : Int)) 1339 1307 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1339 1307 33 32 149 (48) (-9) (39)
    (by decide) (by decide) (by decide) (RRow1339part2) (by decide)
theorem RRow1339part0 : blocks chiPrefix (fun q => (q : Int)) 1339 1339 1 = (1483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1339 1339 1 32 33 (1444) (39) (1483)
    (by decide) (by decide) (by decide) (RRow1339part1) (by decide)
theorem RRow1339 : checkR 1339 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1339part0]
  decide
theorem ARow1339part2 : blocks rTable aTable 1339 1275 168 = (437 : Int) := by
  exact blocks_piece rTable aTable 1339 1275 168 7 1340 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1339 1268 1340 (by decide)) (by decide)
theorem ARow1339part1 : blocks rTable aTable 1339 1307 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1339 1307 34 32 168 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1339part2) (by decide)
theorem ARow1339part0 : blocks rTable aTable 1339 1339 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1339 1339 2 32 34 (-249) (276) (27)
    (by decide) (by decide) (by decide) (ARow1339part1) (by decide)
theorem ARow1339 : checkA 1339 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1339 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1339part0]
  decide
theorem RRow1336part2 : blocks chiPrefix (fun q => (q : Int)) 1336 1272 149 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1336 1272 149 8 1337 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1336 1264 1337 (by decide)) (by decide)
theorem RRow1336part1 : blocks chiPrefix (fun q => (q : Int)) 1336 1304 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1336 1304 33 32 149 (49) (-8) (41)
    (by decide) (by decide) (by decide) (RRow1336part2) (by decide)
theorem RRow1336part0 : blocks chiPrefix (fun q => (q : Int)) 1336 1336 1 = (1483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1336 1336 1 32 33 (1442) (41) (1483)
    (by decide) (by decide) (by decide) (RRow1336part1) (by decide)
theorem RRow1336 : checkR 1336 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1336part0]
  decide
theorem ARow1336part2 : blocks rTable aTable 1336 1272 168 = (437 : Int) := by
  exact blocks_piece rTable aTable 1336 1272 168 7 1337 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1336 1265 1337 (by decide)) (by decide)
theorem ARow1336part1 : blocks rTable aTable 1336 1304 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1336 1304 34 32 168 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1336part2) (by decide)
theorem ARow1336part0 : blocks rTable aTable 1336 1336 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1336 1336 2 32 34 (-249) (276) (27)
    (by decide) (by decide) (by decide) (ARow1336part1) (by decide)
theorem ARow1336 : checkA 1336 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1336 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1336part0]
  decide
theorem RRow1334part2 : blocks chiPrefix (fun q => (q : Int)) 1334 1270 149 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1334 1270 149 8 1335 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1334 1262 1335 (by decide)) (by decide)
theorem RRow1334part1 : blocks chiPrefix (fun q => (q : Int)) 1334 1302 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1334 1302 33 32 149 (48) (-6) (42)
    (by decide) (by decide) (by decide) (RRow1334part2) (by decide)
theorem RRow1334part0 : blocks chiPrefix (fun q => (q : Int)) 1334 1334 1 = (1483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1334 1334 1 32 33 (1441) (42) (1483)
    (by decide) (by decide) (by decide) (RRow1334part1) (by decide)
theorem RRow1334 : checkR 1334 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1334part0]
  decide
theorem ARow1334part2 : blocks rTable aTable 1334 1270 167 = (437 : Int) := by
  exact blocks_piece rTable aTable 1334 1270 167 7 1335 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1334 1263 1335 (by decide)) (by decide)
theorem ARow1334part1 : blocks rTable aTable 1334 1302 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1334 1302 34 32 167 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1334part2) (by decide)
theorem ARow1334part0 : blocks rTable aTable 1334 1334 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1334 1334 2 32 34 (-249) (276) (27)
    (by decide) (by decide) (by decide) (ARow1334part1) (by decide)
theorem ARow1334 : checkA 1334 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1334 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1334part0]
  decide
theorem RRow1332part2 : blocks chiPrefix (fun q => (q : Int)) 1332 1268 149 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1332 1268 149 8 1333 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1332 1260 1333 (by decide)) (by decide)
theorem RRow1332part1 : blocks chiPrefix (fun q => (q : Int)) 1332 1300 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1332 1300 33 32 149 (47) (-6) (41)
    (by decide) (by decide) (by decide) (RRow1332part2) (by decide)
theorem RRow1332part0 : blocks chiPrefix (fun q => (q : Int)) 1332 1332 1 = (1483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1332 1332 1 32 33 (1442) (41) (1483)
    (by decide) (by decide) (by decide) (RRow1332part1) (by decide)
theorem RRow1332 : checkR 1332 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1332part0]
  decide
theorem ARow1332part2 : blocks rTable aTable 1332 1268 167 = (437 : Int) := by
  exact blocks_piece rTable aTable 1332 1268 167 7 1333 (437) (0) (437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1332 1261 1333 (by decide)) (by decide)
theorem ARow1332part1 : blocks rTable aTable 1332 1300 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1332 1300 34 32 167 (-161) (437) (276)
    (by decide) (by decide) (by decide) (ARow1332part2) (by decide)
theorem ARow1332part0 : blocks rTable aTable 1332 1332 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1332 1332 2 32 34 (-249) (276) (27)
    (by decide) (by decide) (by decide) (ARow1332part1) (by decide)
theorem ARow1332 : checkA 1332 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1332 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1332part0]
  decide
theorem RRow1330part2 : blocks chiPrefix (fun q => (q : Int)) 1330 1266 167 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1330 1266 167 7 1331 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1330 1259 1331 (by decide)) (by decide)
theorem RRow1330part1 : blocks chiPrefix (fun q => (q : Int)) 1330 1298 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1330 1298 33 32 167 (40) (2) (42)
    (by decide) (by decide) (by decide) (RRow1330part2) (by decide)
theorem RRow1330part0 : blocks chiPrefix (fun q => (q : Int)) 1330 1330 1 = (1479 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1330 1330 1 32 33 (1437) (42) (1479)
    (by decide) (by decide) (by decide) (RRow1330part1) (by decide)
theorem RRow1330 : checkR 1330 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1330part0]
  decide
theorem ARow1330part2 : blocks rTable aTable 1330 1266 191 = (410 : Int) := by
  exact blocks_piece rTable aTable 1330 1266 191 6 1331 (410) (0) (410)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1330 1260 1331 (by decide)) (by decide)
theorem ARow1330part1 : blocks rTable aTable 1330 1298 34 = (278 : Int) := by
  exact blocks_piece rTable aTable 1330 1298 34 32 191 (-132) (410) (278)
    (by decide) (by decide) (by decide) (ARow1330part2) (by decide)
theorem ARow1330part0 : blocks rTable aTable 1330 1330 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 1330 1330 2 32 34 (-255) (278) (23)
    (by decide) (by decide) (by decide) (ARow1330part1) (by decide)
theorem ARow1330 : checkA 1330 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1330 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1330part0]
  decide
theorem RRow1327part2 : blocks chiPrefix (fun q => (q : Int)) 1327 1263 166 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1327 1263 166 7 1328 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1327 1256 1328 (by decide)) (by decide)
theorem RRow1327part1 : blocks chiPrefix (fun q => (q : Int)) 1327 1295 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1327 1295 33 32 166 (40) (-1) (39)
    (by decide) (by decide) (by decide) (RRow1327part2) (by decide)
theorem RRow1327part0 : blocks chiPrefix (fun q => (q : Int)) 1327 1327 1 = (1473 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1327 1327 1 32 33 (1434) (39) (1473)
    (by decide) (by decide) (by decide) (RRow1327part1) (by decide)
theorem RRow1327 : checkR 1327 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1327part0]
  decide
theorem ARow1327part2 : blocks rTable aTable 1327 1263 190 = (408 : Int) := by
  exact blocks_piece rTable aTable 1327 1263 190 6 1328 (408) (0) (408)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1327 1257 1328 (by decide)) (by decide)
theorem ARow1327part1 : blocks rTable aTable 1327 1295 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1327 1295 34 32 190 (-132) (408) (276)
    (by decide) (by decide) (by decide) (ARow1327part2) (by decide)
theorem ARow1327part0 : blocks rTable aTable 1327 1327 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 1327 1327 2 32 34 (-251) (276) (25)
    (by decide) (by decide) (by decide) (ARow1327part1) (by decide)
theorem ARow1327 : checkA 1327 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1327 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1327part0]
  decide
theorem RRow1325part2 : blocks chiPrefix (fun q => (q : Int)) 1325 1261 166 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1325 1261 166 7 1326 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1325 1254 1326 (by decide)) (by decide)
theorem RRow1325part1 : blocks chiPrefix (fun q => (q : Int)) 1325 1293 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1325 1293 33 32 166 (40) (2) (42)
    (by decide) (by decide) (by decide) (RRow1325part2) (by decide)
theorem RRow1325part0 : blocks chiPrefix (fun q => (q : Int)) 1325 1325 1 = (1473 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1325 1325 1 32 33 (1431) (42) (1473)
    (by decide) (by decide) (by decide) (RRow1325part1) (by decide)
theorem RRow1325 : checkR 1325 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1325part0]
  decide
theorem ARow1325part2 : blocks rTable aTable 1325 1261 190 = (408 : Int) := by
  exact blocks_piece rTable aTable 1325 1261 190 6 1326 (408) (0) (408)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1325 1255 1326 (by decide)) (by decide)
theorem ARow1325part1 : blocks rTable aTable 1325 1293 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1325 1293 34 32 190 (-132) (408) (276)
    (by decide) (by decide) (by decide) (ARow1325part2) (by decide)
theorem ARow1325part0 : blocks rTable aTable 1325 1325 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 1325 1325 2 32 34 (-251) (276) (25)
    (by decide) (by decide) (by decide) (ARow1325part1) (by decide)
theorem ARow1325 : checkA 1325 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1325 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1325part0]
  decide
theorem RRow1323part2 : blocks chiPrefix (fun q => (q : Int)) 1323 1259 166 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1323 1259 166 7 1324 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1323 1252 1324 (by decide)) (by decide)
theorem RRow1323part1 : blocks chiPrefix (fun q => (q : Int)) 1323 1291 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1323 1291 33 32 166 (41) (1) (42)
    (by decide) (by decide) (by decide) (RRow1323part2) (by decide)
theorem RRow1323part0 : blocks chiPrefix (fun q => (q : Int)) 1323 1323 1 = (1471 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1323 1323 1 32 33 (1429) (42) (1471)
    (by decide) (by decide) (by decide) (RRow1323part1) (by decide)
theorem RRow1323 : checkR 1323 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1323part0]
  decide
theorem ARow1323part2 : blocks rTable aTable 1323 1259 190 = (406 : Int) := by
  exact blocks_piece rTable aTable 1323 1259 190 6 1324 (406) (0) (406)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1323 1253 1324 (by decide)) (by decide)
theorem ARow1323part1 : blocks rTable aTable 1323 1291 34 = (274 : Int) := by
  exact blocks_piece rTable aTable 1323 1291 34 32 190 (-132) (406) (274)
    (by decide) (by decide) (by decide) (ARow1323part2) (by decide)
theorem ARow1323part0 : blocks rTable aTable 1323 1323 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 1323 1323 2 32 34 (-251) (274) (23)
    (by decide) (by decide) (by decide) (ARow1323part1) (by decide)
theorem ARow1323 : checkA 1323 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1323 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1323part0]
  decide
theorem RRow1321part2 : blocks chiPrefix (fun q => (q : Int)) 1321 1257 166 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1321 1257 166 7 1322 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1321 1250 1322 (by decide)) (by decide)
theorem RRow1321part1 : blocks chiPrefix (fun q => (q : Int)) 1321 1289 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1321 1289 33 32 166 (40) (1) (41)
    (by decide) (by decide) (by decide) (RRow1321part2) (by decide)
theorem RRow1321part0 : blocks chiPrefix (fun q => (q : Int)) 1321 1321 1 = (1467 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1321 1321 1 32 33 (1426) (41) (1467)
    (by decide) (by decide) (by decide) (RRow1321part1) (by decide)
theorem RRow1321 : checkR 1321 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1321part0]
  decide
theorem ARow1321part2 : blocks rTable aTable 1321 1257 189 = (408 : Int) := by
  exact blocks_piece rTable aTable 1321 1257 189 6 1322 (408) (0) (408)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1321 1251 1322 (by decide)) (by decide)
theorem ARow1321part1 : blocks rTable aTable 1321 1289 34 = (274 : Int) := by
  exact blocks_piece rTable aTable 1321 1289 34 32 189 (-134) (408) (274)
    (by decide) (by decide) (by decide) (ARow1321part2) (by decide)
theorem ARow1321part0 : blocks rTable aTable 1321 1321 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1321 1321 2 32 34 (-247) (274) (27)
    (by decide) (by decide) (by decide) (ARow1321part1) (by decide)
theorem ARow1321 : checkA 1321 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1321 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1321part0]
  decide
theorem RRow1318part2 : blocks chiPrefix (fun q => (q : Int)) 1318 1254 165 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1318 1254 165 7 1319 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1318 1247 1319 (by decide)) (by decide)
theorem RRow1318part1 : blocks chiPrefix (fun q => (q : Int)) 1318 1286 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1318 1286 33 32 165 (48) (-6) (42)
    (by decide) (by decide) (by decide) (RRow1318part2) (by decide)
theorem RRow1318part0 : blocks chiPrefix (fun q => (q : Int)) 1318 1318 1 = (1465 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1318 1318 1 32 33 (1423) (42) (1465)
    (by decide) (by decide) (by decide) (RRow1318part1) (by decide)
theorem RRow1318 : checkR 1318 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1318part0]
  decide
theorem ARow1318part2 : blocks rTable aTable 1318 1254 189 = (406 : Int) := by
  exact blocks_piece rTable aTable 1318 1254 189 6 1319 (406) (0) (406)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1318 1248 1319 (by decide)) (by decide)
theorem ARow1318part1 : blocks rTable aTable 1318 1286 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1318 1286 34 32 189 (-134) (406) (272)
    (by decide) (by decide) (by decide) (ARow1318part2) (by decide)
theorem ARow1318part0 : blocks rTable aTable 1318 1318 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 1318 1318 2 32 34 (-247) (272) (25)
    (by decide) (by decide) (by decide) (ARow1318part1) (by decide)
theorem ARow1318 : checkA 1318 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1318 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1318part0]
  decide
theorem RRow1316part2 : blocks chiPrefix (fun q => (q : Int)) 1316 1252 165 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1316 1252 165 7 1317 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1316 1245 1317 (by decide)) (by decide)
theorem RRow1316part1 : blocks chiPrefix (fun q => (q : Int)) 1316 1284 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1316 1284 33 32 165 (48) (-5) (43)
    (by decide) (by decide) (by decide) (RRow1316part2) (by decide)
theorem RRow1316part0 : blocks chiPrefix (fun q => (q : Int)) 1316 1316 1 = (1463 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1316 1316 1 32 33 (1420) (43) (1463)
    (by decide) (by decide) (by decide) (RRow1316part1) (by decide)
theorem RRow1316 : checkR 1316 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1316part0]
  decide
theorem ARow1316part2 : blocks rTable aTable 1316 1252 189 = (406 : Int) := by
  exact blocks_piece rTable aTable 1316 1252 189 6 1317 (406) (0) (406)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1316 1246 1317 (by decide)) (by decide)
theorem ARow1316part1 : blocks rTable aTable 1316 1284 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1316 1284 34 32 189 (-134) (406) (272)
    (by decide) (by decide) (by decide) (ARow1316part2) (by decide)
theorem ARow1316part0 : blocks rTable aTable 1316 1316 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1316 1316 2 32 34 (-245) (272) (27)
    (by decide) (by decide) (by decide) (ARow1316part1) (by decide)
theorem ARow1316 : checkA 1316 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1316 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1316part0]
  decide
theorem RHigh36single0 : (List.range' 577 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1350 && true) = true
  simp only [RRow1350, Bool.true_and]
theorem RHigh36prefix0 : (List.range' 577 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh36single0
theorem RHigh36single1 : (List.range' 578 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1348 && true) = true
  simp only [RRow1348, Bool.true_and]
theorem RHigh36prefix1 : (List.range' 577 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 1 1 RHigh36prefix0 RHigh36single1
theorem RHigh36single2 : (List.range' 579 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1346 && true) = true
  simp only [RRow1346, Bool.true_and]
theorem RHigh36prefix2 : (List.range' 577 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 2 1 RHigh36prefix1 RHigh36single2
theorem RHigh36single3 : (List.range' 580 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1343 && true) = true
  simp only [RRow1343, Bool.true_and]
theorem RHigh36prefix3 : (List.range' 577 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 3 1 RHigh36prefix2 RHigh36single3
theorem RHigh36single4 : (List.range' 581 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1341 && true) = true
  simp only [RRow1341, Bool.true_and]
theorem RHigh36prefix4 : (List.range' 577 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 4 1 RHigh36prefix3 RHigh36single4
theorem RHigh36single5 : (List.range' 582 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1339 && true) = true
  simp only [RRow1339, Bool.true_and]
theorem RHigh36prefix5 : (List.range' 577 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 5 1 RHigh36prefix4 RHigh36single5
theorem RHigh36single6 : (List.range' 583 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1336 && true) = true
  simp only [RRow1336, Bool.true_and]
theorem RHigh36prefix6 : (List.range' 577 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 6 1 RHigh36prefix5 RHigh36single6
theorem RHigh36single7 : (List.range' 584 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1334 && true) = true
  simp only [RRow1334, Bool.true_and]
theorem RHigh36prefix7 : (List.range' 577 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 7 1 RHigh36prefix6 RHigh36single7
theorem RHigh36single8 : (List.range' 585 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1332 && true) = true
  simp only [RRow1332, Bool.true_and]
theorem RHigh36prefix8 : (List.range' 577 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 8 1 RHigh36prefix7 RHigh36single8
theorem RHigh36single9 : (List.range' 586 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1330 && true) = true
  simp only [RRow1330, Bool.true_and]
theorem RHigh36prefix9 : (List.range' 577 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 9 1 RHigh36prefix8 RHigh36single9
theorem RHigh36single10 : (List.range' 587 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1327 && true) = true
  simp only [RRow1327, Bool.true_and]
theorem RHigh36prefix10 : (List.range' 577 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 10 1 RHigh36prefix9 RHigh36single10
theorem RHigh36single11 : (List.range' 588 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1325 && true) = true
  simp only [RRow1325, Bool.true_and]
theorem RHigh36prefix11 : (List.range' 577 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 11 1 RHigh36prefix10 RHigh36single11
theorem RHigh36single12 : (List.range' 589 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1323 && true) = true
  simp only [RRow1323, Bool.true_and]
theorem RHigh36prefix12 : (List.range' 577 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 12 1 RHigh36prefix11 RHigh36single12
theorem RHigh36single13 : (List.range' 590 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1321 && true) = true
  simp only [RRow1321, Bool.true_and]
theorem RHigh36prefix13 : (List.range' 577 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 13 1 RHigh36prefix12 RHigh36single13
theorem RHigh36single14 : (List.range' 591 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1318 && true) = true
  simp only [RRow1318, Bool.true_and]
theorem RHigh36prefix14 : (List.range' 577 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 14 1 RHigh36prefix13 RHigh36single14
theorem RHigh36single15 : (List.range' 592 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1316 && true) = true
  simp only [RRow1316, Bool.true_and]
theorem RHigh36prefix15 : (List.range' 577 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 577 15 1 RHigh36prefix14 RHigh36single15
theorem RHigh36 : (List.range' 577 16).all (fun k => checkR (limit/k)) = true := RHigh36prefix15
theorem AHigh36single0 : (List.range' 577 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1350 && true) = true
  simp only [ARow1350, Bool.true_and]
theorem AHigh36prefix0 : (List.range' 577 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh36single0
theorem AHigh36single1 : (List.range' 578 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1348 && true) = true
  simp only [ARow1348, Bool.true_and]
theorem AHigh36prefix1 : (List.range' 577 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 1 1 AHigh36prefix0 AHigh36single1
theorem AHigh36single2 : (List.range' 579 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1346 && true) = true
  simp only [ARow1346, Bool.true_and]
theorem AHigh36prefix2 : (List.range' 577 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 2 1 AHigh36prefix1 AHigh36single2
theorem AHigh36single3 : (List.range' 580 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1343 && true) = true
  simp only [ARow1343, Bool.true_and]
theorem AHigh36prefix3 : (List.range' 577 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 3 1 AHigh36prefix2 AHigh36single3
theorem AHigh36single4 : (List.range' 581 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1341 && true) = true
  simp only [ARow1341, Bool.true_and]
theorem AHigh36prefix4 : (List.range' 577 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 4 1 AHigh36prefix3 AHigh36single4
theorem AHigh36single5 : (List.range' 582 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1339 && true) = true
  simp only [ARow1339, Bool.true_and]
theorem AHigh36prefix5 : (List.range' 577 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 5 1 AHigh36prefix4 AHigh36single5
theorem AHigh36single6 : (List.range' 583 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1336 && true) = true
  simp only [ARow1336, Bool.true_and]
theorem AHigh36prefix6 : (List.range' 577 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 6 1 AHigh36prefix5 AHigh36single6
theorem AHigh36single7 : (List.range' 584 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1334 && true) = true
  simp only [ARow1334, Bool.true_and]
theorem AHigh36prefix7 : (List.range' 577 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 7 1 AHigh36prefix6 AHigh36single7
theorem AHigh36single8 : (List.range' 585 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1332 && true) = true
  simp only [ARow1332, Bool.true_and]
theorem AHigh36prefix8 : (List.range' 577 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 8 1 AHigh36prefix7 AHigh36single8
theorem AHigh36single9 : (List.range' 586 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1330 && true) = true
  simp only [ARow1330, Bool.true_and]
theorem AHigh36prefix9 : (List.range' 577 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 9 1 AHigh36prefix8 AHigh36single9
theorem AHigh36single10 : (List.range' 587 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1327 && true) = true
  simp only [ARow1327, Bool.true_and]
theorem AHigh36prefix10 : (List.range' 577 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 10 1 AHigh36prefix9 AHigh36single10
theorem AHigh36single11 : (List.range' 588 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1325 && true) = true
  simp only [ARow1325, Bool.true_and]
theorem AHigh36prefix11 : (List.range' 577 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 11 1 AHigh36prefix10 AHigh36single11
theorem AHigh36single12 : (List.range' 589 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1323 && true) = true
  simp only [ARow1323, Bool.true_and]
theorem AHigh36prefix12 : (List.range' 577 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 12 1 AHigh36prefix11 AHigh36single12
theorem AHigh36single13 : (List.range' 590 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1321 && true) = true
  simp only [ARow1321, Bool.true_and]
theorem AHigh36prefix13 : (List.range' 577 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 13 1 AHigh36prefix12 AHigh36single13
theorem AHigh36single14 : (List.range' 591 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1318 && true) = true
  simp only [ARow1318, Bool.true_and]
theorem AHigh36prefix14 : (List.range' 577 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 14 1 AHigh36prefix13 AHigh36single14
theorem AHigh36single15 : (List.range' 592 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1316 && true) = true
  simp only [ARow1316, Bool.true_and]
theorem AHigh36prefix15 : (List.range' 577 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 577 15 1 AHigh36prefix14 AHigh36single15
theorem AHigh36 : (List.range' 577 16).all (fun k => checkA (limit/k)) = true := AHigh36prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1389part2 : blocks chiPrefix (fun q => (q : Int)) 1389 1325 139 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1389 1325 139 9 1390 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1389 1316 1390 (by decide)) (by decide)
theorem RRow1389part1 : blocks chiPrefix (fun q => (q : Int)) 1389 1357 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1389 1357 33 32 139 (46) (-1) (45)
    (by decide) (by decide) (by decide) (RRow1389part2) (by decide)
theorem RRow1389part0 : blocks chiPrefix (fun q => (q : Int)) 1389 1389 1 = (1547 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1389 1389 1 32 33 (1502) (45) (1547)
    (by decide) (by decide) (by decide) (RRow1389part1) (by decide)
theorem RRow1389 : checkR 1389 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1389part0]
  decide
theorem ARow1389part2 : blocks rTable aTable 1389 1325 155 = (446 : Int) := by
  exact blocks_piece rTable aTable 1389 1325 155 8 1390 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1389 1317 1390 (by decide)) (by decide)
theorem ARow1389part1 : blocks rTable aTable 1389 1357 34 = (267 : Int) := by
  exact blocks_piece rTable aTable 1389 1357 34 32 155 (-179) (446) (267)
    (by decide) (by decide) (by decide) (ARow1389part2) (by decide)
theorem ARow1389part0 : blocks rTable aTable 1389 1389 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1389 1389 2 32 34 (-238) (267) (29)
    (by decide) (by decide) (by decide) (ARow1389part1) (by decide)
theorem ARow1389 : checkA 1389 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1389 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1389part0]
  decide
theorem RRow1386part2 : blocks chiPrefix (fun q => (q : Int)) 1386 1322 139 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1386 1322 139 9 1387 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1386 1313 1387 (by decide)) (by decide)
theorem RRow1386part1 : blocks chiPrefix (fun q => (q : Int)) 1386 1354 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1386 1354 33 32 139 (45) (-1) (44)
    (by decide) (by decide) (by decide) (RRow1386part2) (by decide)
theorem RRow1386part0 : blocks chiPrefix (fun q => (q : Int)) 1386 1386 1 = (1541 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1386 1386 1 32 33 (1497) (44) (1541)
    (by decide) (by decide) (by decide) (RRow1386part1) (by decide)
theorem RRow1386 : checkR 1386 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1386part0]
  decide
theorem ARow1386part2 : blocks rTable aTable 1386 1322 155 = (440 : Int) := by
  exact blocks_piece rTable aTable 1386 1322 155 8 1387 (440) (0) (440)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1386 1314 1387 (by decide)) (by decide)
theorem ARow1386part1 : blocks rTable aTable 1386 1354 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1386 1354 34 32 155 (-175) (440) (265)
    (by decide) (by decide) (by decide) (ARow1386part2) (by decide)
theorem ARow1386part0 : blocks rTable aTable 1386 1386 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 1386 1386 2 32 34 (-234) (265) (31)
    (by decide) (by decide) (by decide) (ARow1386part1) (by decide)
theorem ARow1386 : checkA 1386 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1386 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1386part0]
  decide
theorem RRow1384part2 : blocks chiPrefix (fun q => (q : Int)) 1384 1320 139 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1384 1320 139 9 1385 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1384 1311 1385 (by decide)) (by decide)
theorem RRow1384part1 : blocks chiPrefix (fun q => (q : Int)) 1384 1352 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1384 1352 33 32 139 (45) (1) (46)
    (by decide) (by decide) (by decide) (RRow1384part2) (by decide)
theorem RRow1384part0 : blocks chiPrefix (fun q => (q : Int)) 1384 1384 1 = (1541 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1384 1384 1 32 33 (1495) (46) (1541)
    (by decide) (by decide) (by decide) (RRow1384part1) (by decide)
theorem RRow1384 : checkR 1384 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1384part0]
  decide
theorem ARow1384part2 : blocks rTable aTable 1384 1320 154 = (440 : Int) := by
  exact blocks_piece rTable aTable 1384 1320 154 8 1385 (440) (0) (440)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1384 1312 1385 (by decide)) (by decide)
theorem ARow1384part1 : blocks rTable aTable 1384 1352 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1384 1352 34 32 154 (-175) (440) (265)
    (by decide) (by decide) (by decide) (ARow1384part2) (by decide)
theorem ARow1384part0 : blocks rTable aTable 1384 1384 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 1384 1384 2 32 34 (-234) (265) (31)
    (by decide) (by decide) (by decide) (ARow1384part1) (by decide)
theorem ARow1384 : checkA 1384 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1384 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1384part0]
  decide
theorem RRow1381part2 : blocks chiPrefix (fun q => (q : Int)) 1381 1317 139 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1381 1317 139 9 1382 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1381 1308 1382 (by decide)) (by decide)
theorem RRow1381part1 : blocks chiPrefix (fun q => (q : Int)) 1381 1349 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1381 1349 33 32 139 (45) (3) (48)
    (by decide) (by decide) (by decide) (RRow1381part2) (by decide)
theorem RRow1381part0 : blocks chiPrefix (fun q => (q : Int)) 1381 1381 1 = (1539 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1381 1381 1 32 33 (1491) (48) (1539)
    (by decide) (by decide) (by decide) (RRow1381part1) (by decide)
theorem RRow1381 : checkR 1381 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1381part0]
  decide
theorem ARow1381part2 : blocks rTable aTable 1381 1317 154 = (440 : Int) := by
  exact blocks_piece rTable aTable 1381 1317 154 8 1382 (440) (0) (440)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1381 1309 1382 (by decide)) (by decide)
theorem ARow1381part1 : blocks rTable aTable 1381 1349 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1381 1349 34 32 154 (-175) (440) (265)
    (by decide) (by decide) (by decide) (ARow1381part2) (by decide)
theorem ARow1381part0 : blocks rTable aTable 1381 1381 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1381 1381 2 32 34 (-232) (265) (33)
    (by decide) (by decide) (by decide) (ARow1381part1) (by decide)
theorem ARow1381 : checkA 1381 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1381 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1381part0]
  decide
theorem RRow1379part2 : blocks chiPrefix (fun q => (q : Int)) 1379 1315 138 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1379 1315 138 9 1380 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1379 1306 1380 (by decide)) (by decide)
theorem RRow1379part1 : blocks chiPrefix (fun q => (q : Int)) 1379 1347 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1379 1347 33 32 138 (45) (3) (48)
    (by decide) (by decide) (by decide) (RRow1379part2) (by decide)
theorem RRow1379part0 : blocks chiPrefix (fun q => (q : Int)) 1379 1379 1 = (1539 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1379 1379 1 32 33 (1491) (48) (1539)
    (by decide) (by decide) (by decide) (RRow1379part1) (by decide)
theorem RRow1379 : checkR 1379 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1379part0]
  decide
theorem ARow1379part2 : blocks rTable aTable 1379 1315 154 = (440 : Int) := by
  exact blocks_piece rTable aTable 1379 1315 154 8 1380 (440) (0) (440)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1379 1307 1380 (by decide)) (by decide)
theorem ARow1379part1 : blocks rTable aTable 1379 1347 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1379 1347 34 32 154 (-175) (440) (265)
    (by decide) (by decide) (by decide) (ARow1379part2) (by decide)
theorem ARow1379part0 : blocks rTable aTable 1379 1379 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1379 1379 2 32 34 (-232) (265) (33)
    (by decide) (by decide) (by decide) (ARow1379part1) (by decide)
theorem ARow1379 : checkA 1379 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1379 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1379part0]
  decide
theorem RRow1377part2 : blocks chiPrefix (fun q => (q : Int)) 1377 1313 138 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1377 1313 138 9 1378 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1377 1304 1378 (by decide)) (by decide)
theorem RRow1377part1 : blocks chiPrefix (fun q => (q : Int)) 1377 1345 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1377 1345 33 32 138 (46) (2) (48)
    (by decide) (by decide) (by decide) (RRow1377part2) (by decide)
theorem RRow1377part0 : blocks chiPrefix (fun q => (q : Int)) 1377 1377 1 = (1539 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1377 1377 1 32 33 (1491) (48) (1539)
    (by decide) (by decide) (by decide) (RRow1377part1) (by decide)
theorem RRow1377 : checkR 1377 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1377part0]
  decide
theorem ARow1377part2 : blocks rTable aTable 1377 1313 154 = (440 : Int) := by
  exact blocks_piece rTable aTable 1377 1313 154 8 1378 (440) (0) (440)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1377 1305 1378 (by decide)) (by decide)
theorem ARow1377part1 : blocks rTable aTable 1377 1345 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1377 1345 34 32 154 (-175) (440) (265)
    (by decide) (by decide) (by decide) (ARow1377part2) (by decide)
theorem ARow1377part0 : blocks rTable aTable 1377 1377 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1377 1377 2 32 34 (-232) (265) (33)
    (by decide) (by decide) (by decide) (ARow1377part1) (by decide)
theorem ARow1377 : checkA 1377 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1377 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1377part0]
  decide
theorem RRow1374part2 : blocks chiPrefix (fun q => (q : Int)) 1374 1310 138 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1374 1310 138 9 1375 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1374 1301 1375 (by decide)) (by decide)
theorem RRow1374part1 : blocks chiPrefix (fun q => (q : Int)) 1374 1342 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1374 1342 33 32 138 (45) (-1) (44)
    (by decide) (by decide) (by decide) (RRow1374part2) (by decide)
theorem RRow1374part0 : blocks chiPrefix (fun q => (q : Int)) 1374 1374 1 = (1527 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1374 1374 1 32 33 (1483) (44) (1527)
    (by decide) (by decide) (by decide) (RRow1374part1) (by decide)
theorem RRow1374 : checkR 1374 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1374part0]
  decide
theorem ARow1374part2 : blocks rTable aTable 1374 1310 153 = (446 : Int) := by
  exact blocks_piece rTable aTable 1374 1310 153 8 1375 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1374 1302 1375 (by decide)) (by decide)
theorem ARow1374part1 : blocks rTable aTable 1374 1342 34 = (279 : Int) := by
  exact blocks_piece rTable aTable 1374 1342 34 32 153 (-167) (446) (279)
    (by decide) (by decide) (by decide) (ARow1374part2) (by decide)
theorem ARow1374part0 : blocks rTable aTable 1374 1374 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 1374 1374 2 32 34 (-254) (279) (25)
    (by decide) (by decide) (by decide) (ARow1374part1) (by decide)
theorem ARow1374 : checkA 1374 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1374 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1374part0]
  decide
theorem RRow1372part2 : blocks chiPrefix (fun q => (q : Int)) 1372 1308 138 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1372 1308 138 9 1373 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1372 1299 1373 (by decide)) (by decide)
theorem RRow1372part1 : blocks chiPrefix (fun q => (q : Int)) 1372 1340 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1372 1340 33 32 138 (45) (2) (47)
    (by decide) (by decide) (by decide) (RRow1372part2) (by decide)
theorem RRow1372part0 : blocks chiPrefix (fun q => (q : Int)) 1372 1372 1 = (1527 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1372 1372 1 32 33 (1480) (47) (1527)
    (by decide) (by decide) (by decide) (RRow1372part1) (by decide)
theorem RRow1372 : checkR 1372 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1372part0]
  decide
theorem ARow1372part2 : blocks rTable aTable 1372 1308 153 = (446 : Int) := by
  exact blocks_piece rTable aTable 1372 1308 153 8 1373 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1372 1300 1373 (by decide)) (by decide)
theorem ARow1372part1 : blocks rTable aTable 1372 1340 34 = (279 : Int) := by
  exact blocks_piece rTable aTable 1372 1340 34 32 153 (-167) (446) (279)
    (by decide) (by decide) (by decide) (ARow1372part2) (by decide)
theorem ARow1372part0 : blocks rTable aTable 1372 1372 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 1372 1372 2 32 34 (-254) (279) (25)
    (by decide) (by decide) (by decide) (ARow1372part1) (by decide)
theorem ARow1372 : checkA 1372 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1372 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1372part0]
  decide
theorem RRow1369part2 : blocks chiPrefix (fun q => (q : Int)) 1369 1305 137 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1369 1305 137 9 1370 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1369 1296 1370 (by decide)) (by decide)
theorem RRow1369part1 : blocks chiPrefix (fun q => (q : Int)) 1369 1337 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1369 1337 33 32 137 (34) (11) (45)
    (by decide) (by decide) (by decide) (RRow1369part2) (by decide)
theorem RRow1369part0 : blocks chiPrefix (fun q => (q : Int)) 1369 1369 1 = (1523 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1369 1369 1 32 33 (1478) (45) (1523)
    (by decide) (by decide) (by decide) (RRow1369part1) (by decide)
theorem RRow1369 : checkR 1369 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1369part0]
  decide
theorem ARow1369part2 : blocks rTable aTable 1369 1305 153 = (446 : Int) := by
  exact blocks_piece rTable aTable 1369 1305 153 8 1370 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1369 1297 1370 (by decide)) (by decide)
theorem ARow1369part1 : blocks rTable aTable 1369 1337 34 = (279 : Int) := by
  exact blocks_piece rTable aTable 1369 1337 34 32 153 (-167) (446) (279)
    (by decide) (by decide) (by decide) (ARow1369part2) (by decide)
theorem ARow1369part0 : blocks rTable aTable 1369 1369 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1369 1369 2 32 34 (-250) (279) (29)
    (by decide) (by decide) (by decide) (ARow1369part1) (by decide)
theorem ARow1369 : checkA 1369 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1369 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1369part0]
  decide
theorem RRow1367part2 : blocks chiPrefix (fun q => (q : Int)) 1367 1303 152 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1367 1303 152 8 1368 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1367 1295 1368 (by decide)) (by decide)
theorem RRow1367part1 : blocks chiPrefix (fun q => (q : Int)) 1367 1335 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1367 1335 33 32 152 (34) (9) (43)
    (by decide) (by decide) (by decide) (RRow1367part2) (by decide)
theorem RRow1367part0 : blocks chiPrefix (fun q => (q : Int)) 1367 1367 1 = (1516 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1367 1367 1 32 33 (1473) (43) (1516)
    (by decide) (by decide) (by decide) (RRow1367part1) (by decide)
theorem RRow1367 : checkR 1367 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1367part0]
  decide
theorem ARow1367part2 : blocks rTable aTable 1367 1303 171 = (445 : Int) := by
  exact blocks_piece rTable aTable 1367 1303 171 7 1368 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1367 1296 1368 (by decide)) (by decide)
theorem ARow1367part1 : blocks rTable aTable 1367 1335 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1367 1335 34 32 171 (-173) (445) (272)
    (by decide) (by decide) (by decide) (ARow1367part2) (by decide)
theorem ARow1367part0 : blocks rTable aTable 1367 1367 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 1367 1367 2 32 34 (-238) (272) (34)
    (by decide) (by decide) (by decide) (ARow1367part1) (by decide)
theorem ARow1367 : checkA 1367 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1367 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1367part0]
  decide
theorem RRow1364part2 : blocks chiPrefix (fun q => (q : Int)) 1364 1300 152 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1364 1300 152 8 1365 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1364 1292 1365 (by decide)) (by decide)
theorem RRow1364part1 : blocks chiPrefix (fun q => (q : Int)) 1364 1332 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1364 1332 33 32 152 (31) (9) (40)
    (by decide) (by decide) (by decide) (RRow1364part2) (by decide)
theorem RRow1364part0 : blocks chiPrefix (fun q => (q : Int)) 1364 1364 1 = (1514 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1364 1364 1 32 33 (1474) (40) (1514)
    (by decide) (by decide) (by decide) (RRow1364part1) (by decide)
theorem RRow1364 : checkR 1364 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1364part0]
  decide
theorem ARow1364part2 : blocks rTable aTable 1364 1300 171 = (445 : Int) := by
  exact blocks_piece rTable aTable 1364 1300 171 7 1365 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1364 1293 1365 (by decide)) (by decide)
theorem ARow1364part1 : blocks rTable aTable 1364 1332 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1364 1332 34 32 171 (-173) (445) (272)
    (by decide) (by decide) (by decide) (ARow1364part2) (by decide)
theorem ARow1364part0 : blocks rTable aTable 1364 1364 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 1364 1364 2 32 34 (-236) (272) (36)
    (by decide) (by decide) (by decide) (ARow1364part1) (by decide)
theorem ARow1364 : checkA 1364 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1364 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1364part0]
  decide
theorem RRow1362part2 : blocks chiPrefix (fun q => (q : Int)) 1362 1298 152 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1362 1298 152 8 1363 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1362 1290 1363 (by decide)) (by decide)
theorem RRow1362part1 : blocks chiPrefix (fun q => (q : Int)) 1362 1330 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1362 1330 33 32 152 (32) (9) (41)
    (by decide) (by decide) (by decide) (RRow1362part2) (by decide)
theorem RRow1362part0 : blocks chiPrefix (fun q => (q : Int)) 1362 1362 1 = (1514 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1362 1362 1 32 33 (1473) (41) (1514)
    (by decide) (by decide) (by decide) (RRow1362part1) (by decide)
theorem RRow1362 : checkR 1362 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1362part0]
  decide
theorem ARow1362part2 : blocks rTable aTable 1362 1298 171 = (445 : Int) := by
  exact blocks_piece rTable aTable 1362 1298 171 7 1363 (445) (0) (445)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1362 1291 1363 (by decide)) (by decide)
theorem ARow1362part1 : blocks rTable aTable 1362 1330 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1362 1330 34 32 171 (-173) (445) (272)
    (by decide) (by decide) (by decide) (ARow1362part2) (by decide)
theorem ARow1362part0 : blocks rTable aTable 1362 1362 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 1362 1362 2 32 34 (-236) (272) (36)
    (by decide) (by decide) (by decide) (ARow1362part1) (by decide)
theorem ARow1362 : checkA 1362 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1362 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1362part0]
  decide
theorem RRow1360part2 : blocks chiPrefix (fun q => (q : Int)) 1360 1296 152 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1360 1296 152 8 1361 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1360 1288 1361 (by decide)) (by decide)
theorem RRow1360part1 : blocks chiPrefix (fun q => (q : Int)) 1360 1328 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1360 1328 33 32 152 (32) (6) (38)
    (by decide) (by decide) (by decide) (RRow1360part2) (by decide)
theorem RRow1360part0 : blocks chiPrefix (fun q => (q : Int)) 1360 1360 1 = (1508 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1360 1360 1 32 33 (1470) (38) (1508)
    (by decide) (by decide) (by decide) (RRow1360part1) (by decide)
theorem RRow1360 : checkR 1360 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1360part0]
  decide
theorem ARow1360part2 : blocks rTable aTable 1360 1296 171 = (443 : Int) := by
  exact blocks_piece rTable aTable 1360 1296 171 7 1361 (443) (0) (443)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1360 1289 1361 (by decide)) (by decide)
theorem ARow1360part1 : blocks rTable aTable 1360 1328 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1360 1328 34 32 171 (-173) (443) (270)
    (by decide) (by decide) (by decide) (ARow1360part2) (by decide)
theorem ARow1360part0 : blocks rTable aTable 1360 1360 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 1360 1360 2 32 34 (-240) (270) (30)
    (by decide) (by decide) (by decide) (ARow1360part1) (by decide)
theorem ARow1360 : checkA 1360 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1360 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1360part0]
  decide
theorem RRow1357part2 : blocks chiPrefix (fun q => (q : Int)) 1357 1293 151 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1357 1293 151 8 1358 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1357 1285 1358 (by decide)) (by decide)
theorem RRow1357part1 : blocks chiPrefix (fun q => (q : Int)) 1357 1325 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1357 1325 33 32 151 (41) (1) (42)
    (by decide) (by decide) (by decide) (RRow1357part2) (by decide)
theorem RRow1357part0 : blocks chiPrefix (fun q => (q : Int)) 1357 1357 1 = (1508 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1357 1357 1 32 33 (1466) (42) (1508)
    (by decide) (by decide) (by decide) (RRow1357part1) (by decide)
theorem RRow1357 : checkR 1357 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1357part0]
  decide
theorem ARow1357part2 : blocks rTable aTable 1357 1293 170 = (443 : Int) := by
  exact blocks_piece rTable aTable 1357 1293 170 7 1358 (443) (0) (443)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1357 1286 1358 (by decide)) (by decide)
theorem ARow1357part1 : blocks rTable aTable 1357 1325 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1357 1325 34 32 170 (-173) (443) (270)
    (by decide) (by decide) (by decide) (ARow1357part2) (by decide)
theorem ARow1357part0 : blocks rTable aTable 1357 1357 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 1357 1357 2 32 34 (-240) (270) (30)
    (by decide) (by decide) (by decide) (ARow1357part1) (by decide)
theorem ARow1357 : checkA 1357 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1357 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1357part0]
  decide
theorem RRow1355part2 : blocks chiPrefix (fun q => (q : Int)) 1355 1291 151 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1355 1291 151 8 1356 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1355 1283 1356 (by decide)) (by decide)
theorem RRow1355part1 : blocks chiPrefix (fun q => (q : Int)) 1355 1323 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1355 1323 33 32 151 (39) (1) (40)
    (by decide) (by decide) (by decide) (RRow1355part2) (by decide)
theorem RRow1355part0 : blocks chiPrefix (fun q => (q : Int)) 1355 1355 1 = (1504 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1355 1355 1 32 33 (1464) (40) (1504)
    (by decide) (by decide) (by decide) (RRow1355part1) (by decide)
theorem RRow1355 : checkR 1355 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1355part0]
  decide
theorem ARow1355part2 : blocks rTable aTable 1355 1291 170 = (439 : Int) := by
  exact blocks_piece rTable aTable 1355 1291 170 7 1356 (439) (0) (439)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1355 1284 1356 (by decide)) (by decide)
theorem ARow1355part1 : blocks rTable aTable 1355 1323 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1355 1323 34 32 170 (-169) (439) (270)
    (by decide) (by decide) (by decide) (ARow1355part2) (by decide)
theorem ARow1355part0 : blocks rTable aTable 1355 1355 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 1355 1355 2 32 34 (-236) (270) (34)
    (by decide) (by decide) (by decide) (ARow1355part1) (by decide)
theorem ARow1355 : checkA 1355 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1355 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1355part0]
  decide
theorem RRow1353part2 : blocks chiPrefix (fun q => (q : Int)) 1353 1289 151 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1353 1289 151 8 1354 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1353 1281 1354 (by decide)) (by decide)
theorem RRow1353part1 : blocks chiPrefix (fun q => (q : Int)) 1353 1321 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1353 1321 33 32 151 (39) (2) (41)
    (by decide) (by decide) (by decide) (RRow1353part2) (by decide)
theorem RRow1353part0 : blocks chiPrefix (fun q => (q : Int)) 1353 1353 1 = (1504 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1353 1353 1 32 33 (1463) (41) (1504)
    (by decide) (by decide) (by decide) (RRow1353part1) (by decide)
theorem RRow1353 : checkR 1353 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1353part0]
  decide
theorem ARow1353part2 : blocks rTable aTable 1353 1289 170 = (439 : Int) := by
  exact blocks_piece rTable aTable 1353 1289 170 7 1354 (439) (0) (439)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1353 1282 1354 (by decide)) (by decide)
theorem ARow1353part1 : blocks rTable aTable 1353 1321 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1353 1321 34 32 170 (-169) (439) (270)
    (by decide) (by decide) (by decide) (ARow1353part2) (by decide)
theorem ARow1353part0 : blocks rTable aTable 1353 1353 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 1353 1353 2 32 34 (-236) (270) (34)
    (by decide) (by decide) (by decide) (ARow1353part1) (by decide)
theorem ARow1353 : checkA 1353 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1353 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1353part0]
  decide
theorem RHigh35single0 : (List.range' 561 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1389 && true) = true
  simp only [RRow1389, Bool.true_and]
theorem RHigh35prefix0 : (List.range' 561 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh35single0
theorem RHigh35single1 : (List.range' 562 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1386 && true) = true
  simp only [RRow1386, Bool.true_and]
theorem RHigh35prefix1 : (List.range' 561 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 1 1 RHigh35prefix0 RHigh35single1
theorem RHigh35single2 : (List.range' 563 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1384 && true) = true
  simp only [RRow1384, Bool.true_and]
theorem RHigh35prefix2 : (List.range' 561 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 2 1 RHigh35prefix1 RHigh35single2
theorem RHigh35single3 : (List.range' 564 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1381 && true) = true
  simp only [RRow1381, Bool.true_and]
theorem RHigh35prefix3 : (List.range' 561 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 3 1 RHigh35prefix2 RHigh35single3
theorem RHigh35single4 : (List.range' 565 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1379 && true) = true
  simp only [RRow1379, Bool.true_and]
theorem RHigh35prefix4 : (List.range' 561 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 4 1 RHigh35prefix3 RHigh35single4
theorem RHigh35single5 : (List.range' 566 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1377 && true) = true
  simp only [RRow1377, Bool.true_and]
theorem RHigh35prefix5 : (List.range' 561 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 5 1 RHigh35prefix4 RHigh35single5
theorem RHigh35single6 : (List.range' 567 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1374 && true) = true
  simp only [RRow1374, Bool.true_and]
theorem RHigh35prefix6 : (List.range' 561 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 6 1 RHigh35prefix5 RHigh35single6
theorem RHigh35single7 : (List.range' 568 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1372 && true) = true
  simp only [RRow1372, Bool.true_and]
theorem RHigh35prefix7 : (List.range' 561 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 7 1 RHigh35prefix6 RHigh35single7
theorem RHigh35single8 : (List.range' 569 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1369 && true) = true
  simp only [RRow1369, Bool.true_and]
theorem RHigh35prefix8 : (List.range' 561 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 8 1 RHigh35prefix7 RHigh35single8
theorem RHigh35single9 : (List.range' 570 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1367 && true) = true
  simp only [RRow1367, Bool.true_and]
theorem RHigh35prefix9 : (List.range' 561 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 9 1 RHigh35prefix8 RHigh35single9
theorem RHigh35single10 : (List.range' 571 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1364 && true) = true
  simp only [RRow1364, Bool.true_and]
theorem RHigh35prefix10 : (List.range' 561 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 10 1 RHigh35prefix9 RHigh35single10
theorem RHigh35single11 : (List.range' 572 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1362 && true) = true
  simp only [RRow1362, Bool.true_and]
theorem RHigh35prefix11 : (List.range' 561 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 11 1 RHigh35prefix10 RHigh35single11
theorem RHigh35single12 : (List.range' 573 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1360 && true) = true
  simp only [RRow1360, Bool.true_and]
theorem RHigh35prefix12 : (List.range' 561 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 12 1 RHigh35prefix11 RHigh35single12
theorem RHigh35single13 : (List.range' 574 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1357 && true) = true
  simp only [RRow1357, Bool.true_and]
theorem RHigh35prefix13 : (List.range' 561 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 13 1 RHigh35prefix12 RHigh35single13
theorem RHigh35single14 : (List.range' 575 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1355 && true) = true
  simp only [RRow1355, Bool.true_and]
theorem RHigh35prefix14 : (List.range' 561 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 14 1 RHigh35prefix13 RHigh35single14
theorem RHigh35single15 : (List.range' 576 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1353 && true) = true
  simp only [RRow1353, Bool.true_and]
theorem RHigh35prefix15 : (List.range' 561 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 561 15 1 RHigh35prefix14 RHigh35single15
theorem RHigh35 : (List.range' 561 16).all (fun k => checkR (limit/k)) = true := RHigh35prefix15
theorem AHigh35single0 : (List.range' 561 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1389 && true) = true
  simp only [ARow1389, Bool.true_and]
theorem AHigh35prefix0 : (List.range' 561 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh35single0
theorem AHigh35single1 : (List.range' 562 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1386 && true) = true
  simp only [ARow1386, Bool.true_and]
theorem AHigh35prefix1 : (List.range' 561 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 1 1 AHigh35prefix0 AHigh35single1
theorem AHigh35single2 : (List.range' 563 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1384 && true) = true
  simp only [ARow1384, Bool.true_and]
theorem AHigh35prefix2 : (List.range' 561 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 2 1 AHigh35prefix1 AHigh35single2
theorem AHigh35single3 : (List.range' 564 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1381 && true) = true
  simp only [ARow1381, Bool.true_and]
theorem AHigh35prefix3 : (List.range' 561 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 3 1 AHigh35prefix2 AHigh35single3
theorem AHigh35single4 : (List.range' 565 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1379 && true) = true
  simp only [ARow1379, Bool.true_and]
theorem AHigh35prefix4 : (List.range' 561 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 4 1 AHigh35prefix3 AHigh35single4
theorem AHigh35single5 : (List.range' 566 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1377 && true) = true
  simp only [ARow1377, Bool.true_and]
theorem AHigh35prefix5 : (List.range' 561 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 5 1 AHigh35prefix4 AHigh35single5
theorem AHigh35single6 : (List.range' 567 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1374 && true) = true
  simp only [ARow1374, Bool.true_and]
theorem AHigh35prefix6 : (List.range' 561 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 6 1 AHigh35prefix5 AHigh35single6
theorem AHigh35single7 : (List.range' 568 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1372 && true) = true
  simp only [ARow1372, Bool.true_and]
theorem AHigh35prefix7 : (List.range' 561 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 7 1 AHigh35prefix6 AHigh35single7
theorem AHigh35single8 : (List.range' 569 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1369 && true) = true
  simp only [ARow1369, Bool.true_and]
theorem AHigh35prefix8 : (List.range' 561 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 8 1 AHigh35prefix7 AHigh35single8
theorem AHigh35single9 : (List.range' 570 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1367 && true) = true
  simp only [ARow1367, Bool.true_and]
theorem AHigh35prefix9 : (List.range' 561 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 9 1 AHigh35prefix8 AHigh35single9
theorem AHigh35single10 : (List.range' 571 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1364 && true) = true
  simp only [ARow1364, Bool.true_and]
theorem AHigh35prefix10 : (List.range' 561 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 10 1 AHigh35prefix9 AHigh35single10
theorem AHigh35single11 : (List.range' 572 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1362 && true) = true
  simp only [ARow1362, Bool.true_and]
theorem AHigh35prefix11 : (List.range' 561 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 11 1 AHigh35prefix10 AHigh35single11
theorem AHigh35single12 : (List.range' 573 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1360 && true) = true
  simp only [ARow1360, Bool.true_and]
theorem AHigh35prefix12 : (List.range' 561 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 12 1 AHigh35prefix11 AHigh35single12
theorem AHigh35single13 : (List.range' 574 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1357 && true) = true
  simp only [ARow1357, Bool.true_and]
theorem AHigh35prefix13 : (List.range' 561 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 13 1 AHigh35prefix12 AHigh35single13
theorem AHigh35single14 : (List.range' 575 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1355 && true) = true
  simp only [ARow1355, Bool.true_and]
theorem AHigh35prefix14 : (List.range' 561 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 14 1 AHigh35prefix13 AHigh35single14
theorem AHigh35single15 : (List.range' 576 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1353 && true) = true
  simp only [ARow1353, Bool.true_and]
theorem AHigh35prefix15 : (List.range' 561 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 561 15 1 AHigh35prefix14 AHigh35single15
theorem AHigh35 : (List.range' 561 16).all (fun k => checkA (limit/k)) = true := AHigh35prefix15
end SunIdealNumeric

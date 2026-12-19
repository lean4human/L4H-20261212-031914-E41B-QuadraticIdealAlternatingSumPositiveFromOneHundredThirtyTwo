import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1430part2 : blocks chiPrefix (fun q => (q : Int)) 1430 1366 131 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1430 1366 131 10 1431 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1430 1356 1431 (by decide)) (by decide)
theorem RRow1430part1 : blocks chiPrefix (fun q => (q : Int)) 1430 1398 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1430 1398 33 32 131 (45) (2) (47)
    (by decide) (by decide) (by decide) (RRow1430part2) (by decide)
theorem RRow1430part0 : blocks chiPrefix (fun q => (q : Int)) 1430 1430 1 = (1589 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1430 1430 1 32 33 (1542) (47) (1589)
    (by decide) (by decide) (by decide) (RRow1430part1) (by decide)
theorem RRow1430 : checkR 1430 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1430part0]
  decide
theorem ARow1430part2 : blocks rTable aTable 1430 1366 144 = (507 : Int) := by
  exact blocks_piece rTable aTable 1430 1366 144 9 1431 (507) (0) (507)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1430 1357 1431 (by decide)) (by decide)
theorem ARow1430part1 : blocks rTable aTable 1430 1398 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1430 1398 34 32 144 (-244) (507) (263)
    (by decide) (by decide) (by decide) (ARow1430part2) (by decide)
theorem ARow1430part0 : blocks rTable aTable 1430 1430 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1430 1430 2 32 34 (-212) (263) (51)
    (by decide) (by decide) (by decide) (ARow1430part1) (by decide)
theorem ARow1430 : checkA 1430 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1430 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1430part0]
  decide
theorem RRow1427part2 : blocks chiPrefix (fun q => (q : Int)) 1427 1363 130 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1427 1363 130 10 1428 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1427 1353 1428 (by decide)) (by decide)
theorem RRow1427part1 : blocks chiPrefix (fun q => (q : Int)) 1427 1395 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1427 1395 33 32 130 (45) (4) (49)
    (by decide) (by decide) (by decide) (RRow1427part2) (by decide)
theorem RRow1427part0 : blocks chiPrefix (fun q => (q : Int)) 1427 1427 1 = (1589 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1427 1427 1 32 33 (1540) (49) (1589)
    (by decide) (by decide) (by decide) (RRow1427part1) (by decide)
theorem RRow1427 : checkR 1427 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1427part0]
  decide
theorem ARow1427part2 : blocks rTable aTable 1427 1363 143 = (507 : Int) := by
  exact blocks_piece rTable aTable 1427 1363 143 9 1428 (507) (0) (507)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1427 1354 1428 (by decide)) (by decide)
theorem ARow1427part1 : blocks rTable aTable 1427 1395 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1427 1395 34 32 143 (-244) (507) (263)
    (by decide) (by decide) (by decide) (ARow1427part2) (by decide)
theorem ARow1427part0 : blocks rTable aTable 1427 1427 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1427 1427 2 32 34 (-212) (263) (51)
    (by decide) (by decide) (by decide) (ARow1427part1) (by decide)
theorem ARow1427 : checkA 1427 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1427 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1427part0]
  decide
theorem RRow1424part2 : blocks chiPrefix (fun q => (q : Int)) 1424 1360 130 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1424 1360 130 10 1425 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1424 1350 1425 (by decide)) (by decide)
theorem RRow1424part1 : blocks chiPrefix (fun q => (q : Int)) 1424 1392 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1424 1392 33 32 130 (44) (1) (45)
    (by decide) (by decide) (by decide) (RRow1424part2) (by decide)
theorem RRow1424part0 : blocks chiPrefix (fun q => (q : Int)) 1424 1424 1 = (1583 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1424 1424 1 32 33 (1538) (45) (1583)
    (by decide) (by decide) (by decide) (RRow1424part1) (by decide)
theorem RRow1424 : checkR 1424 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1424part0]
  decide
theorem ARow1424part2 : blocks rTable aTable 1424 1360 143 = (505 : Int) := by
  exact blocks_piece rTable aTable 1424 1360 143 9 1425 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1424 1351 1425 (by decide)) (by decide)
theorem ARow1424part1 : blocks rTable aTable 1424 1392 34 = (269 : Int) := by
  exact blocks_piece rTable aTable 1424 1392 34 32 143 (-236) (505) (269)
    (by decide) (by decide) (by decide) (ARow1424part2) (by decide)
theorem ARow1424part0 : blocks rTable aTable 1424 1424 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 1424 1424 2 32 34 (-224) (269) (45)
    (by decide) (by decide) (by decide) (ARow1424part1) (by decide)
theorem ARow1424 : checkA 1424 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1424 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1424part0]
  decide
theorem RRow1422part2 : blocks chiPrefix (fun q => (q : Int)) 1422 1358 130 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1422 1358 130 10 1423 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1422 1348 1423 (by decide)) (by decide)
theorem RRow1422part1 : blocks chiPrefix (fun q => (q : Int)) 1422 1390 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1422 1390 33 32 130 (43) (2) (45)
    (by decide) (by decide) (by decide) (RRow1422part2) (by decide)
theorem RRow1422part0 : blocks chiPrefix (fun q => (q : Int)) 1422 1422 1 = (1581 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1422 1422 1 32 33 (1536) (45) (1581)
    (by decide) (by decide) (by decide) (RRow1422part1) (by decide)
theorem RRow1422 : checkR 1422 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1422part0]
  decide
theorem ARow1422part2 : blocks rTable aTable 1422 1358 143 = (505 : Int) := by
  exact blocks_piece rTable aTable 1422 1358 143 9 1423 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1422 1349 1423 (by decide)) (by decide)
theorem ARow1422part1 : blocks rTable aTable 1422 1390 34 = (267 : Int) := by
  exact blocks_piece rTable aTable 1422 1390 34 32 143 (-238) (505) (267)
    (by decide) (by decide) (by decide) (ARow1422part2) (by decide)
theorem ARow1422part0 : blocks rTable aTable 1422 1422 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 1422 1422 2 32 34 (-224) (267) (43)
    (by decide) (by decide) (by decide) (ARow1422part1) (by decide)
theorem ARow1422 : checkA 1422 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1422 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1422part0]
  decide
theorem RRow1419part2 : blocks chiPrefix (fun q => (q : Int)) 1419 1355 130 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1419 1355 130 10 1420 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1419 1345 1420 (by decide)) (by decide)
theorem RRow1419part1 : blocks chiPrefix (fun q => (q : Int)) 1419 1387 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1419 1387 33 32 130 (44) (3) (47)
    (by decide) (by decide) (by decide) (RRow1419part2) (by decide)
theorem RRow1419part0 : blocks chiPrefix (fun q => (q : Int)) 1419 1419 1 = (1581 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1419 1419 1 32 33 (1534) (47) (1581)
    (by decide) (by decide) (by decide) (RRow1419part1) (by decide)
theorem RRow1419 : checkR 1419 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1419part0]
  decide
theorem ARow1419part2 : blocks rTable aTable 1419 1355 142 = (505 : Int) := by
  exact blocks_piece rTable aTable 1419 1355 142 9 1420 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1419 1346 1420 (by decide)) (by decide)
theorem ARow1419part1 : blocks rTable aTable 1419 1387 34 = (267 : Int) := by
  exact blocks_piece rTable aTable 1419 1387 34 32 142 (-238) (505) (267)
    (by decide) (by decide) (by decide) (ARow1419part2) (by decide)
theorem ARow1419part0 : blocks rTable aTable 1419 1419 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 1419 1419 2 32 34 (-224) (267) (43)
    (by decide) (by decide) (by decide) (ARow1419part1) (by decide)
theorem ARow1419 : checkA 1419 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1419 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1419part0]
  decide
theorem RRow1417part2 : blocks chiPrefix (fun q => (q : Int)) 1417 1353 129 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1417 1353 129 10 1418 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1417 1343 1418 (by decide)) (by decide)
theorem RRow1417part1 : blocks chiPrefix (fun q => (q : Int)) 1417 1385 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1417 1385 33 32 129 (31) (12) (43)
    (by decide) (by decide) (by decide) (RRow1417part2) (by decide)
theorem RRow1417part0 : blocks chiPrefix (fun q => (q : Int)) 1417 1417 1 = (1573 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1417 1417 1 32 33 (1530) (43) (1573)
    (by decide) (by decide) (by decide) (RRow1417part1) (by decide)
theorem RRow1417 : checkR 1417 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1417part0]
  decide
theorem ARow1417part2 : blocks rTable aTable 1417 1353 142 = (505 : Int) := by
  exact blocks_piece rTable aTable 1417 1353 142 9 1418 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1417 1344 1418 (by decide)) (by decide)
theorem ARow1417part1 : blocks rTable aTable 1417 1385 34 = (267 : Int) := by
  exact blocks_piece rTable aTable 1417 1385 34 32 142 (-238) (505) (267)
    (by decide) (by decide) (by decide) (ARow1417part2) (by decide)
theorem ARow1417part0 : blocks rTable aTable 1417 1417 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1417 1417 2 32 34 (-232) (267) (35)
    (by decide) (by decide) (by decide) (ARow1417part1) (by decide)
theorem ARow1417 : checkA 1417 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1417 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1417part0]
  decide
theorem RRow1414part2 : blocks chiPrefix (fun q => (q : Int)) 1414 1350 129 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1414 1350 129 10 1415 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1414 1340 1415 (by decide)) (by decide)
theorem RRow1414part1 : blocks chiPrefix (fun q => (q : Int)) 1414 1382 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1414 1382 33 32 129 (31) (10) (41)
    (by decide) (by decide) (by decide) (RRow1414part2) (by decide)
theorem RRow1414part0 : blocks chiPrefix (fun q => (q : Int)) 1414 1414 1 = (1569 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1414 1414 1 32 33 (1528) (41) (1569)
    (by decide) (by decide) (by decide) (RRow1414part1) (by decide)
theorem RRow1414 : checkR 1414 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1414part0]
  decide
theorem ARow1414part2 : blocks rTable aTable 1414 1350 142 = (505 : Int) := by
  exact blocks_piece rTable aTable 1414 1350 142 9 1415 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1414 1341 1415 (by decide)) (by decide)
theorem ARow1414part1 : blocks rTable aTable 1414 1382 34 = (267 : Int) := by
  exact blocks_piece rTable aTable 1414 1382 34 32 142 (-238) (505) (267)
    (by decide) (by decide) (by decide) (ARow1414part2) (by decide)
theorem ARow1414part0 : blocks rTable aTable 1414 1414 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 1414 1414 2 32 34 (-236) (267) (31)
    (by decide) (by decide) (by decide) (ARow1414part1) (by decide)
theorem ARow1414 : checkA 1414 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1414 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1414part0]
  decide
theorem RRow1411part2 : blocks chiPrefix (fun q => (q : Int)) 1411 1347 129 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1411 1347 129 10 1412 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1411 1337 1412 (by decide)) (by decide)
theorem RRow1411part1 : blocks chiPrefix (fun q => (q : Int)) 1411 1379 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1411 1379 33 32 129 (32) (11) (43)
    (by decide) (by decide) (by decide) (RRow1411part2) (by decide)
theorem RRow1411part0 : blocks chiPrefix (fun q => (q : Int)) 1411 1411 1 = (1567 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1411 1411 1 32 33 (1524) (43) (1567)
    (by decide) (by decide) (by decide) (RRow1411part1) (by decide)
theorem RRow1411 : checkR 1411 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1411part0]
  decide
theorem ARow1411part2 : blocks rTable aTable 1411 1347 142 = (503 : Int) := by
  exact blocks_piece rTable aTable 1411 1347 142 9 1412 (503) (0) (503)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1411 1338 1412 (by decide)) (by decide)
theorem ARow1411part1 : blocks rTable aTable 1411 1379 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1411 1379 34 32 142 (-238) (503) (265)
    (by decide) (by decide) (by decide) (ARow1411part2) (by decide)
theorem ARow1411part0 : blocks rTable aTable 1411 1411 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1411 1411 2 32 34 (-236) (265) (29)
    (by decide) (by decide) (by decide) (ARow1411part1) (by decide)
theorem ARow1411 : checkA 1411 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1411 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1411part0]
  decide
theorem RRow1409part2 : blocks chiPrefix (fun q => (q : Int)) 1409 1345 129 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1409 1345 129 10 1410 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1409 1335 1410 (by decide)) (by decide)
theorem RRow1409part1 : blocks chiPrefix (fun q => (q : Int)) 1409 1377 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1409 1377 33 32 129 (32) (9) (41)
    (by decide) (by decide) (by decide) (RRow1409part2) (by decide)
theorem RRow1409part0 : blocks chiPrefix (fun q => (q : Int)) 1409 1409 1 = (1563 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1409 1409 1 32 33 (1522) (41) (1563)
    (by decide) (by decide) (by decide) (RRow1409part1) (by decide)
theorem RRow1409 : checkR 1409 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1409part0]
  decide
theorem ARow1409part2 : blocks rTable aTable 1409 1345 141 = (499 : Int) := by
  exact blocks_piece rTable aTable 1409 1345 141 9 1410 (499) (0) (499)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1409 1336 1410 (by decide)) (by decide)
theorem ARow1409part1 : blocks rTable aTable 1409 1377 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1409 1377 34 32 141 (-234) (499) (265)
    (by decide) (by decide) (by decide) (ARow1409part2) (by decide)
theorem ARow1409part0 : blocks rTable aTable 1409 1409 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1409 1409 2 32 34 (-232) (265) (33)
    (by decide) (by decide) (by decide) (ARow1409part1) (by decide)
theorem ARow1409 : checkA 1409 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1409 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1409part0]
  decide
theorem RRow1406part2 : blocks chiPrefix (fun q => (q : Int)) 1406 1342 128 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1406 1342 128 10 1407 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1406 1332 1407 (by decide)) (by decide)
theorem RRow1406part1 : blocks chiPrefix (fun q => (q : Int)) 1406 1374 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1406 1374 33 32 128 (31) (9) (40)
    (by decide) (by decide) (by decide) (RRow1406part2) (by decide)
theorem RRow1406part0 : blocks chiPrefix (fun q => (q : Int)) 1406 1406 1 = (1559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1406 1406 1 32 33 (1519) (40) (1559)
    (by decide) (by decide) (by decide) (RRow1406part1) (by decide)
theorem RRow1406 : checkR 1406 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1406part0]
  decide
theorem ARow1406part2 : blocks rTable aTable 1406 1342 141 = (497 : Int) := by
  exact blocks_piece rTable aTable 1406 1342 141 9 1407 (497) (0) (497)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1406 1333 1407 (by decide)) (by decide)
theorem ARow1406part1 : blocks rTable aTable 1406 1374 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1406 1374 34 32 141 (-234) (497) (263)
    (by decide) (by decide) (by decide) (ARow1406part2) (by decide)
theorem ARow1406part0 : blocks rTable aTable 1406 1406 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1406 1406 2 32 34 (-230) (263) (33)
    (by decide) (by decide) (by decide) (ARow1406part1) (by decide)
theorem ARow1406 : checkA 1406 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1406 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1406part0]
  decide
theorem RRow1404part2 : blocks chiPrefix (fun q => (q : Int)) 1404 1340 141 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1404 1340 141 9 1405 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1404 1331 1405 (by decide)) (by decide)
theorem RRow1404part1 : blocks chiPrefix (fun q => (q : Int)) 1404 1372 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1404 1372 33 32 141 (52) (-10) (42)
    (by decide) (by decide) (by decide) (RRow1404part2) (by decide)
theorem RRow1404part0 : blocks chiPrefix (fun q => (q : Int)) 1404 1404 1 = (1559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1404 1404 1 32 33 (1517) (42) (1559)
    (by decide) (by decide) (by decide) (RRow1404part1) (by decide)
theorem RRow1404 : checkR 1404 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1404part0]
  decide
theorem ARow1404part2 : blocks rTable aTable 1404 1340 157 = (446 : Int) := by
  exact blocks_piece rTable aTable 1404 1340 157 8 1405 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1404 1332 1405 (by decide)) (by decide)
theorem ARow1404part1 : blocks rTable aTable 1404 1372 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1404 1372 34 32 157 (-183) (446) (263)
    (by decide) (by decide) (by decide) (ARow1404part2) (by decide)
theorem ARow1404part0 : blocks rTable aTable 1404 1404 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1404 1404 2 32 34 (-230) (263) (33)
    (by decide) (by decide) (by decide) (ARow1404part1) (by decide)
theorem ARow1404 : checkA 1404 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1404 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1404part0]
  decide
theorem RRow1401part2 : blocks chiPrefix (fun q => (q : Int)) 1401 1337 141 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1401 1337 141 9 1402 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1401 1328 1402 (by decide)) (by decide)
theorem RRow1401part1 : blocks chiPrefix (fun q => (q : Int)) 1401 1369 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1401 1369 33 32 141 (55) (-9) (46)
    (by decide) (by decide) (by decide) (RRow1401part2) (by decide)
theorem RRow1401part0 : blocks chiPrefix (fun q => (q : Int)) 1401 1401 1 = (1559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1401 1401 1 32 33 (1513) (46) (1559)
    (by decide) (by decide) (by decide) (RRow1401part1) (by decide)
theorem RRow1401 : checkR 1401 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1401part0]
  decide
theorem ARow1401part2 : blocks rTable aTable 1401 1337 156 = (446 : Int) := by
  exact blocks_piece rTable aTable 1401 1337 156 8 1402 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1401 1329 1402 (by decide)) (by decide)
theorem ARow1401part1 : blocks rTable aTable 1401 1369 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1401 1369 34 32 156 (-183) (446) (263)
    (by decide) (by decide) (by decide) (ARow1401part2) (by decide)
theorem ARow1401part0 : blocks rTable aTable 1401 1401 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1401 1401 2 32 34 (-230) (263) (33)
    (by decide) (by decide) (by decide) (ARow1401part1) (by decide)
theorem ARow1401 : checkA 1401 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1401 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1401part0]
  decide
theorem RRow1399part2 : blocks chiPrefix (fun q => (q : Int)) 1399 1335 140 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1399 1335 140 9 1400 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1399 1326 1400 (by decide)) (by decide)
theorem RRow1399part1 : blocks chiPrefix (fun q => (q : Int)) 1399 1367 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1399 1367 33 32 140 (54) (-10) (44)
    (by decide) (by decide) (by decide) (RRow1399part2) (by decide)
theorem RRow1399part0 : blocks chiPrefix (fun q => (q : Int)) 1399 1399 1 = (1555 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1399 1399 1 32 33 (1511) (44) (1555)
    (by decide) (by decide) (by decide) (RRow1399part1) (by decide)
theorem RRow1399 : checkR 1399 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1399part0]
  decide
theorem ARow1399part2 : blocks rTable aTable 1399 1335 156 = (446 : Int) := by
  exact blocks_piece rTable aTable 1399 1335 156 8 1400 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1399 1327 1400 (by decide)) (by decide)
theorem ARow1399part1 : blocks rTable aTable 1399 1367 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1399 1367 34 32 156 (-183) (446) (263)
    (by decide) (by decide) (by decide) (ARow1399part2) (by decide)
theorem ARow1399part0 : blocks rTable aTable 1399 1399 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1399 1399 2 32 34 (-226) (263) (37)
    (by decide) (by decide) (by decide) (ARow1399part1) (by decide)
theorem ARow1399 : checkA 1399 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1399 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1399part0]
  decide
theorem RRow1396part2 : blocks chiPrefix (fun q => (q : Int)) 1396 1332 140 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1396 1332 140 9 1397 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1396 1323 1397 (by decide)) (by decide)
theorem RRow1396part1 : blocks chiPrefix (fun q => (q : Int)) 1396 1364 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1396 1364 33 32 140 (55) (-10) (45)
    (by decide) (by decide) (by decide) (RRow1396part2) (by decide)
theorem RRow1396part0 : blocks chiPrefix (fun q => (q : Int)) 1396 1396 1 = (1551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1396 1396 1 32 33 (1506) (45) (1551)
    (by decide) (by decide) (by decide) (RRow1396part1) (by decide)
theorem RRow1396 : checkR 1396 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1396part0]
  decide
theorem ARow1396part2 : blocks rTable aTable 1396 1332 156 = (446 : Int) := by
  exact blocks_piece rTable aTable 1396 1332 156 8 1397 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1396 1324 1397 (by decide)) (by decide)
theorem ARow1396part1 : blocks rTable aTable 1396 1364 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1396 1364 34 32 156 (-183) (446) (263)
    (by decide) (by decide) (by decide) (ARow1396part2) (by decide)
theorem ARow1396part0 : blocks rTable aTable 1396 1396 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1396 1396 2 32 34 (-230) (263) (33)
    (by decide) (by decide) (by decide) (ARow1396part1) (by decide)
theorem ARow1396 : checkA 1396 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1396 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1396part0]
  decide
theorem RRow1394part2 : blocks chiPrefix (fun q => (q : Int)) 1394 1330 140 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1394 1330 140 9 1395 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1394 1321 1395 (by decide)) (by decide)
theorem RRow1394part1 : blocks chiPrefix (fun q => (q : Int)) 1394 1362 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1394 1362 33 32 140 (57) (-11) (46)
    (by decide) (by decide) (by decide) (RRow1394part2) (by decide)
theorem RRow1394part0 : blocks chiPrefix (fun q => (q : Int)) 1394 1394 1 = (1551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1394 1394 1 32 33 (1505) (46) (1551)
    (by decide) (by decide) (by decide) (RRow1394part1) (by decide)
theorem RRow1394 : checkR 1394 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1394part0]
  decide
theorem ARow1394part2 : blocks rTable aTable 1394 1330 155 = (446 : Int) := by
  exact blocks_piece rTable aTable 1394 1330 155 8 1395 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1394 1322 1395 (by decide)) (by decide)
theorem ARow1394part1 : blocks rTable aTable 1394 1362 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1394 1362 34 32 155 (-183) (446) (263)
    (by decide) (by decide) (by decide) (ARow1394part2) (by decide)
theorem ARow1394part0 : blocks rTable aTable 1394 1394 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 1394 1394 2 32 34 (-230) (263) (33)
    (by decide) (by decide) (by decide) (ARow1394part1) (by decide)
theorem ARow1394 : checkA 1394 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1394 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1394part0]
  decide
theorem RRow1391part2 : blocks chiPrefix (fun q => (q : Int)) 1391 1327 140 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1391 1327 140 9 1392 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1391 1318 1392 (by decide)) (by decide)
theorem RRow1391part1 : blocks chiPrefix (fun q => (q : Int)) 1391 1359 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1391 1359 33 32 140 (57) (-12) (45)
    (by decide) (by decide) (by decide) (RRow1391part2) (by decide)
theorem RRow1391part0 : blocks chiPrefix (fun q => (q : Int)) 1391 1391 1 = (1547 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1391 1391 1 32 33 (1502) (45) (1547)
    (by decide) (by decide) (by decide) (RRow1391part1) (by decide)
theorem RRow1391 : checkR 1391 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1391part0]
  decide
theorem ARow1391part2 : blocks rTable aTable 1391 1327 155 = (446 : Int) := by
  exact blocks_piece rTable aTable 1391 1327 155 8 1392 (446) (0) (446)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1391 1319 1392 (by decide)) (by decide)
theorem ARow1391part1 : blocks rTable aTable 1391 1359 34 = (267 : Int) := by
  exact blocks_piece rTable aTable 1391 1359 34 32 155 (-179) (446) (267)
    (by decide) (by decide) (by decide) (ARow1391part2) (by decide)
theorem ARow1391part0 : blocks rTable aTable 1391 1391 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1391 1391 2 32 34 (-238) (267) (29)
    (by decide) (by decide) (by decide) (ARow1391part1) (by decide)
theorem ARow1391 : checkA 1391 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1391 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1391part0]
  decide
theorem RHigh34single0 : (List.range' 545 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1430 && true) = true
  simp only [RRow1430, Bool.true_and]
theorem RHigh34prefix0 : (List.range' 545 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh34single0
theorem RHigh34single1 : (List.range' 546 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1427 && true) = true
  simp only [RRow1427, Bool.true_and]
theorem RHigh34prefix1 : (List.range' 545 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 1 1 RHigh34prefix0 RHigh34single1
theorem RHigh34single2 : (List.range' 547 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1424 && true) = true
  simp only [RRow1424, Bool.true_and]
theorem RHigh34prefix2 : (List.range' 545 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 2 1 RHigh34prefix1 RHigh34single2
theorem RHigh34single3 : (List.range' 548 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1422 && true) = true
  simp only [RRow1422, Bool.true_and]
theorem RHigh34prefix3 : (List.range' 545 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 3 1 RHigh34prefix2 RHigh34single3
theorem RHigh34single4 : (List.range' 549 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1419 && true) = true
  simp only [RRow1419, Bool.true_and]
theorem RHigh34prefix4 : (List.range' 545 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 4 1 RHigh34prefix3 RHigh34single4
theorem RHigh34single5 : (List.range' 550 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1417 && true) = true
  simp only [RRow1417, Bool.true_and]
theorem RHigh34prefix5 : (List.range' 545 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 5 1 RHigh34prefix4 RHigh34single5
theorem RHigh34single6 : (List.range' 551 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1414 && true) = true
  simp only [RRow1414, Bool.true_and]
theorem RHigh34prefix6 : (List.range' 545 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 6 1 RHigh34prefix5 RHigh34single6
theorem RHigh34single7 : (List.range' 552 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1411 && true) = true
  simp only [RRow1411, Bool.true_and]
theorem RHigh34prefix7 : (List.range' 545 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 7 1 RHigh34prefix6 RHigh34single7
theorem RHigh34single8 : (List.range' 553 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1409 && true) = true
  simp only [RRow1409, Bool.true_and]
theorem RHigh34prefix8 : (List.range' 545 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 8 1 RHigh34prefix7 RHigh34single8
theorem RHigh34single9 : (List.range' 554 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1406 && true) = true
  simp only [RRow1406, Bool.true_and]
theorem RHigh34prefix9 : (List.range' 545 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 9 1 RHigh34prefix8 RHigh34single9
theorem RHigh34single10 : (List.range' 555 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1404 && true) = true
  simp only [RRow1404, Bool.true_and]
theorem RHigh34prefix10 : (List.range' 545 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 10 1 RHigh34prefix9 RHigh34single10
theorem RHigh34single11 : (List.range' 556 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1401 && true) = true
  simp only [RRow1401, Bool.true_and]
theorem RHigh34prefix11 : (List.range' 545 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 11 1 RHigh34prefix10 RHigh34single11
theorem RHigh34single12 : (List.range' 557 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1399 && true) = true
  simp only [RRow1399, Bool.true_and]
theorem RHigh34prefix12 : (List.range' 545 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 12 1 RHigh34prefix11 RHigh34single12
theorem RHigh34single13 : (List.range' 558 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1396 && true) = true
  simp only [RRow1396, Bool.true_and]
theorem RHigh34prefix13 : (List.range' 545 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 13 1 RHigh34prefix12 RHigh34single13
theorem RHigh34single14 : (List.range' 559 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1394 && true) = true
  simp only [RRow1394, Bool.true_and]
theorem RHigh34prefix14 : (List.range' 545 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 14 1 RHigh34prefix13 RHigh34single14
theorem RHigh34single15 : (List.range' 560 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1391 && true) = true
  simp only [RRow1391, Bool.true_and]
theorem RHigh34prefix15 : (List.range' 545 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 545 15 1 RHigh34prefix14 RHigh34single15
theorem RHigh34 : (List.range' 545 16).all (fun k => checkR (limit/k)) = true := RHigh34prefix15
theorem AHigh34single0 : (List.range' 545 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1430 && true) = true
  simp only [ARow1430, Bool.true_and]
theorem AHigh34prefix0 : (List.range' 545 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh34single0
theorem AHigh34single1 : (List.range' 546 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1427 && true) = true
  simp only [ARow1427, Bool.true_and]
theorem AHigh34prefix1 : (List.range' 545 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 1 1 AHigh34prefix0 AHigh34single1
theorem AHigh34single2 : (List.range' 547 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1424 && true) = true
  simp only [ARow1424, Bool.true_and]
theorem AHigh34prefix2 : (List.range' 545 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 2 1 AHigh34prefix1 AHigh34single2
theorem AHigh34single3 : (List.range' 548 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1422 && true) = true
  simp only [ARow1422, Bool.true_and]
theorem AHigh34prefix3 : (List.range' 545 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 3 1 AHigh34prefix2 AHigh34single3
theorem AHigh34single4 : (List.range' 549 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1419 && true) = true
  simp only [ARow1419, Bool.true_and]
theorem AHigh34prefix4 : (List.range' 545 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 4 1 AHigh34prefix3 AHigh34single4
theorem AHigh34single5 : (List.range' 550 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1417 && true) = true
  simp only [ARow1417, Bool.true_and]
theorem AHigh34prefix5 : (List.range' 545 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 5 1 AHigh34prefix4 AHigh34single5
theorem AHigh34single6 : (List.range' 551 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1414 && true) = true
  simp only [ARow1414, Bool.true_and]
theorem AHigh34prefix6 : (List.range' 545 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 6 1 AHigh34prefix5 AHigh34single6
theorem AHigh34single7 : (List.range' 552 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1411 && true) = true
  simp only [ARow1411, Bool.true_and]
theorem AHigh34prefix7 : (List.range' 545 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 7 1 AHigh34prefix6 AHigh34single7
theorem AHigh34single8 : (List.range' 553 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1409 && true) = true
  simp only [ARow1409, Bool.true_and]
theorem AHigh34prefix8 : (List.range' 545 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 8 1 AHigh34prefix7 AHigh34single8
theorem AHigh34single9 : (List.range' 554 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1406 && true) = true
  simp only [ARow1406, Bool.true_and]
theorem AHigh34prefix9 : (List.range' 545 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 9 1 AHigh34prefix8 AHigh34single9
theorem AHigh34single10 : (List.range' 555 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1404 && true) = true
  simp only [ARow1404, Bool.true_and]
theorem AHigh34prefix10 : (List.range' 545 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 10 1 AHigh34prefix9 AHigh34single10
theorem AHigh34single11 : (List.range' 556 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1401 && true) = true
  simp only [ARow1401, Bool.true_and]
theorem AHigh34prefix11 : (List.range' 545 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 11 1 AHigh34prefix10 AHigh34single11
theorem AHigh34single12 : (List.range' 557 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1399 && true) = true
  simp only [ARow1399, Bool.true_and]
theorem AHigh34prefix12 : (List.range' 545 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 12 1 AHigh34prefix11 AHigh34single12
theorem AHigh34single13 : (List.range' 558 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1396 && true) = true
  simp only [ARow1396, Bool.true_and]
theorem AHigh34prefix13 : (List.range' 545 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 13 1 AHigh34prefix12 AHigh34single13
theorem AHigh34single14 : (List.range' 559 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1394 && true) = true
  simp only [ARow1394, Bool.true_and]
theorem AHigh34prefix14 : (List.range' 545 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 14 1 AHigh34prefix13 AHigh34single14
theorem AHigh34single15 : (List.range' 560 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1391 && true) = true
  simp only [ARow1391, Bool.true_and]
theorem AHigh34prefix15 : (List.range' 545 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 545 15 1 AHigh34prefix14 AHigh34single15
theorem AHigh34 : (List.range' 545 16).all (fun k => checkA (limit/k)) = true := AHigh34prefix15
end SunIdealNumeric

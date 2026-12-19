import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1473part2 : blocks chiPrefix (fun q => (q : Int)) 1473 1409 123 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1473 1409 123 11 1474 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1473 1398 1474 (by decide)) (by decide)
theorem RRow1473part1 : blocks chiPrefix (fun q => (q : Int)) 1473 1441 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1473 1441 33 32 123 (46) (0) (46)
    (by decide) (by decide) (by decide) (RRow1473part2) (by decide)
theorem RRow1473part0 : blocks chiPrefix (fun q => (q : Int)) 1473 1473 1 = (1635 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1473 1473 1 32 33 (1589) (46) (1635)
    (by decide) (by decide) (by decide) (RRow1473part1) (by decide)
theorem RRow1473 : checkR 1473 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1473part0]
  decide
theorem ARow1473part2 : blocks rTable aTable 1473 1409 134 = (569 : Int) := by
  exact blocks_piece rTable aTable 1473 1409 134 10 1474 (569) (0) (569)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1473 1399 1474 (by decide)) (by decide)
theorem ARow1473part1 : blocks rTable aTable 1473 1441 34 = (264 : Int) := by
  exact blocks_piece rTable aTable 1473 1441 34 32 134 (-305) (569) (264)
    (by decide) (by decide) (by decide) (ARow1473part2) (by decide)
theorem ARow1473part0 : blocks rTable aTable 1473 1473 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 1473 1473 2 32 34 (-191) (264) (73)
    (by decide) (by decide) (by decide) (ARow1473part1) (by decide)
theorem ARow1473 : checkA 1473 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1473 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1473part0]
  decide
theorem RRow1470part2 : blocks chiPrefix (fun q => (q : Int)) 1470 1406 123 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1470 1406 123 11 1471 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1470 1395 1471 (by decide)) (by decide)
theorem RRow1470part1 : blocks chiPrefix (fun q => (q : Int)) 1470 1438 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1470 1438 33 32 123 (46) (-1) (45)
    (by decide) (by decide) (by decide) (RRow1470part2) (by decide)
theorem RRow1470part0 : blocks chiPrefix (fun q => (q : Int)) 1470 1470 1 = (1631 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1470 1470 1 32 33 (1586) (45) (1631)
    (by decide) (by decide) (by decide) (RRow1470part1) (by decide)
theorem RRow1470 : checkR 1470 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1470part0]
  decide
theorem ARow1470part2 : blocks rTable aTable 1470 1406 134 = (569 : Int) := by
  exact blocks_piece rTable aTable 1470 1406 134 10 1471 (569) (0) (569)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1470 1396 1471 (by decide)) (by decide)
theorem ARow1470part1 : blocks rTable aTable 1470 1438 34 = (264 : Int) := by
  exact blocks_piece rTable aTable 1470 1438 34 32 134 (-305) (569) (264)
    (by decide) (by decide) (by decide) (ARow1470part2) (by decide)
theorem ARow1470part0 : blocks rTable aTable 1470 1470 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 1470 1470 2 32 34 (-187) (264) (77)
    (by decide) (by decide) (by decide) (ARow1470part1) (by decide)
theorem ARow1470 : checkA 1470 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1470 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1470part0]
  decide
theorem RRow1467part2 : blocks chiPrefix (fun q => (q : Int)) 1467 1403 123 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1467 1403 123 11 1468 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1467 1392 1468 (by decide)) (by decide)
theorem RRow1467part1 : blocks chiPrefix (fun q => (q : Int)) 1467 1435 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1467 1435 33 32 123 (42) (2) (44)
    (by decide) (by decide) (by decide) (RRow1467part2) (by decide)
theorem RRow1467part0 : blocks chiPrefix (fun q => (q : Int)) 1467 1467 1 = (1631 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1467 1467 1 32 33 (1587) (44) (1631)
    (by decide) (by decide) (by decide) (RRow1467part1) (by decide)
theorem RRow1467 : checkR 1467 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1467part0]
  decide
theorem ARow1467part2 : blocks rTable aTable 1467 1403 134 = (569 : Int) := by
  exact blocks_piece rTable aTable 1467 1403 134 10 1468 (569) (0) (569)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1467 1393 1468 (by decide)) (by decide)
theorem ARow1467part1 : blocks rTable aTable 1467 1435 34 = (264 : Int) := by
  exact blocks_piece rTable aTable 1467 1435 34 32 134 (-305) (569) (264)
    (by decide) (by decide) (by decide) (ARow1467part2) (by decide)
theorem ARow1467part0 : blocks rTable aTable 1467 1467 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 1467 1467 2 32 34 (-187) (264) (77)
    (by decide) (by decide) (by decide) (ARow1467part1) (by decide)
theorem ARow1467 : checkA 1467 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1467 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1467part0]
  decide
theorem RRow1465part2 : blocks chiPrefix (fun q => (q : Int)) 1465 1401 123 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1465 1401 123 11 1466 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1465 1390 1466 (by decide)) (by decide)
theorem RRow1465part1 : blocks chiPrefix (fun q => (q : Int)) 1465 1433 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1465 1433 33 32 123 (42) (0) (42)
    (by decide) (by decide) (by decide) (RRow1465part2) (by decide)
theorem RRow1465part0 : blocks chiPrefix (fun q => (q : Int)) 1465 1465 1 = (1625 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1465 1465 1 32 33 (1583) (42) (1625)
    (by decide) (by decide) (by decide) (RRow1465part1) (by decide)
theorem RRow1465 : checkR 1465 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1465part0]
  decide
theorem ARow1465part2 : blocks rTable aTable 1465 1401 134 = (565 : Int) := by
  exact blocks_piece rTable aTable 1465 1401 134 10 1466 (565) (0) (565)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1465 1391 1466 (by decide)) (by decide)
theorem ARow1465part1 : blocks rTable aTable 1465 1433 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1465 1433 34 32 134 (-305) (565) (260)
    (by decide) (by decide) (by decide) (ARow1465part2) (by decide)
theorem ARow1465part0 : blocks rTable aTable 1465 1465 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 1465 1465 2 32 34 (-189) (260) (71)
    (by decide) (by decide) (by decide) (ARow1465part1) (by decide)
theorem ARow1465 : checkA 1465 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1465 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1465part0]
  decide
theorem RRow1462part2 : blocks chiPrefix (fun q => (q : Int)) 1462 1398 122 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1462 1398 122 11 1463 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1462 1387 1463 (by decide)) (by decide)
theorem RRow1462part1 : blocks chiPrefix (fun q => (q : Int)) 1462 1430 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1462 1430 33 32 122 (44) (2) (46)
    (by decide) (by decide) (by decide) (RRow1462part2) (by decide)
theorem RRow1462part0 : blocks chiPrefix (fun q => (q : Int)) 1462 1462 1 = (1625 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1462 1462 1 32 33 (1579) (46) (1625)
    (by decide) (by decide) (by decide) (RRow1462part1) (by decide)
theorem RRow1462 : checkR 1462 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1462part0]
  decide
theorem ARow1462part2 : blocks rTable aTable 1462 1398 133 = (565 : Int) := by
  exact blocks_piece rTable aTable 1462 1398 133 10 1463 (565) (0) (565)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1462 1388 1463 (by decide)) (by decide)
theorem ARow1462part1 : blocks rTable aTable 1462 1430 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1462 1430 34 32 133 (-305) (565) (260)
    (by decide) (by decide) (by decide) (ARow1462part2) (by decide)
theorem ARow1462part0 : blocks rTable aTable 1462 1462 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 1462 1462 2 32 34 (-189) (260) (71)
    (by decide) (by decide) (by decide) (ARow1462part1) (by decide)
theorem ARow1462 : checkA 1462 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1462 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1462part0]
  decide
theorem RRow1459part2 : blocks chiPrefix (fun q => (q : Int)) 1459 1395 122 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1459 1395 122 11 1460 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1459 1384 1460 (by decide)) (by decide)
theorem RRow1459part1 : blocks chiPrefix (fun q => (q : Int)) 1459 1427 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1459 1427 33 32 122 (42) (4) (46)
    (by decide) (by decide) (by decide) (RRow1459part2) (by decide)
theorem RRow1459part0 : blocks chiPrefix (fun q => (q : Int)) 1459 1459 1 = (1621 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1459 1459 1 32 33 (1575) (46) (1621)
    (by decide) (by decide) (by decide) (RRow1459part1) (by decide)
theorem RRow1459 : checkR 1459 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1459part0]
  decide
theorem ARow1459part2 : blocks rTable aTable 1459 1395 133 = (565 : Int) := by
  exact blocks_piece rTable aTable 1459 1395 133 10 1460 (565) (0) (565)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1459 1385 1460 (by decide)) (by decide)
theorem ARow1459part1 : blocks rTable aTable 1459 1427 34 = (264 : Int) := by
  exact blocks_piece rTable aTable 1459 1427 34 32 133 (-301) (565) (264)
    (by decide) (by decide) (by decide) (ARow1459part2) (by decide)
theorem ARow1459part0 : blocks rTable aTable 1459 1459 2 = (67 : Int) := by
  exact blocks_piece rTable aTable 1459 1459 2 32 34 (-197) (264) (67)
    (by decide) (by decide) (by decide) (ARow1459part1) (by decide)
theorem ARow1459 : checkA 1459 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1459 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1459part0]
  decide
theorem RRow1456part2 : blocks chiPrefix (fun q => (q : Int)) 1456 1392 122 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1456 1392 122 11 1457 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1456 1381 1457 (by decide)) (by decide)
theorem RRow1456part1 : blocks chiPrefix (fun q => (q : Int)) 1456 1424 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1456 1424 33 32 122 (42) (0) (42)
    (by decide) (by decide) (by decide) (RRow1456part2) (by decide)
theorem RRow1456part0 : blocks chiPrefix (fun q => (q : Int)) 1456 1456 1 = (1612 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1456 1456 1 32 33 (1570) (42) (1612)
    (by decide) (by decide) (by decide) (RRow1456part1) (by decide)
theorem RRow1456 : checkR 1456 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1456part0]
  decide
theorem ARow1456part2 : blocks rTable aTable 1456 1392 133 = (548 : Int) := by
  exact blocks_piece rTable aTable 1456 1392 133 10 1457 (548) (0) (548)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1456 1382 1457 (by decide)) (by decide)
theorem ARow1456part1 : blocks rTable aTable 1456 1424 34 = (278 : Int) := by
  exact blocks_piece rTable aTable 1456 1424 34 32 133 (-270) (548) (278)
    (by decide) (by decide) (by decide) (ARow1456part2) (by decide)
theorem ARow1456part0 : blocks rTable aTable 1456 1456 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 1456 1456 2 32 34 (-220) (278) (58)
    (by decide) (by decide) (by decide) (ARow1456part1) (by decide)
theorem ARow1456 : checkA 1456 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1456 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1456part0]
  decide
theorem RRow1454part2 : blocks chiPrefix (fun q => (q : Int)) 1454 1390 122 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1454 1390 122 11 1455 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1454 1379 1455 (by decide)) (by decide)
theorem RRow1454part1 : blocks chiPrefix (fun q => (q : Int)) 1454 1422 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1454 1422 33 32 122 (40) (1) (41)
    (by decide) (by decide) (by decide) (RRow1454part2) (by decide)
theorem RRow1454part0 : blocks chiPrefix (fun q => (q : Int)) 1454 1454 1 = (1612 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1454 1454 1 32 33 (1571) (41) (1612)
    (by decide) (by decide) (by decide) (RRow1454part1) (by decide)
theorem RRow1454 : checkR 1454 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1454part0]
  decide
theorem ARow1454part2 : blocks rTable aTable 1454 1390 133 = (548 : Int) := by
  exact blocks_piece rTable aTable 1454 1390 133 10 1455 (548) (0) (548)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1454 1380 1455 (by decide)) (by decide)
theorem ARow1454part1 : blocks rTable aTable 1454 1422 34 = (278 : Int) := by
  exact blocks_piece rTable aTable 1454 1422 34 32 133 (-270) (548) (278)
    (by decide) (by decide) (by decide) (ARow1454part2) (by decide)
theorem ARow1454part0 : blocks rTable aTable 1454 1454 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 1454 1454 2 32 34 (-220) (278) (58)
    (by decide) (by decide) (by decide) (ARow1454part1) (by decide)
theorem ARow1454 : checkA 1454 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1454 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1454part0]
  decide
theorem RRow1451part2 : blocks chiPrefix (fun q => (q : Int)) 1451 1387 121 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1451 1387 121 11 1452 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1451 1376 1452 (by decide)) (by decide)
theorem RRow1451part1 : blocks chiPrefix (fun q => (q : Int)) 1451 1419 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1451 1419 33 32 121 (27) (13) (40)
    (by decide) (by decide) (by decide) (RRow1451part2) (by decide)
theorem RRow1451part0 : blocks chiPrefix (fun q => (q : Int)) 1451 1451 1 = (1606 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1451 1451 1 32 33 (1566) (40) (1606)
    (by decide) (by decide) (by decide) (RRow1451part1) (by decide)
theorem RRow1451 : checkR 1451 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1451part0]
  decide
theorem ARow1451part2 : blocks rTable aTable 1451 1387 132 = (554 : Int) := by
  exact blocks_piece rTable aTable 1451 1387 132 10 1452 (554) (0) (554)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1451 1377 1452 (by decide)) (by decide)
theorem ARow1451part1 : blocks rTable aTable 1451 1419 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1451 1419 34 32 132 (-284) (554) (270)
    (by decide) (by decide) (by decide) (ARow1451part2) (by decide)
theorem ARow1451part0 : blocks rTable aTable 1451 1451 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 1451 1451 2 32 34 (-218) (270) (52)
    (by decide) (by decide) (by decide) (ARow1451part1) (by decide)
theorem ARow1451 : checkA 1451 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1451 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1451part0]
  decide
theorem RRow1448part2 : blocks chiPrefix (fun q => (q : Int)) 1448 1384 121 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1448 1384 121 11 1449 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1448 1373 1449 (by decide)) (by decide)
theorem RRow1448part1 : blocks chiPrefix (fun q => (q : Int)) 1448 1416 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1448 1416 33 32 121 (29) (10) (39)
    (by decide) (by decide) (by decide) (RRow1448part2) (by decide)
theorem RRow1448part0 : blocks chiPrefix (fun q => (q : Int)) 1448 1448 1 = (1604 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1448 1448 1 32 33 (1565) (39) (1604)
    (by decide) (by decide) (by decide) (RRow1448part1) (by decide)
theorem RRow1448 : checkR 1448 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1448part0]
  decide
theorem ARow1448part2 : blocks rTable aTable 1448 1384 132 = (552 : Int) := by
  exact blocks_piece rTable aTable 1448 1384 132 10 1449 (552) (0) (552)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1448 1374 1449 (by decide)) (by decide)
theorem ARow1448part1 : blocks rTable aTable 1448 1416 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1448 1416 34 32 132 (-284) (552) (268)
    (by decide) (by decide) (by decide) (ARow1448part2) (by decide)
theorem ARow1448part0 : blocks rTable aTable 1448 1448 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 1448 1448 2 32 34 (-218) (268) (50)
    (by decide) (by decide) (by decide) (ARow1448part1) (by decide)
theorem ARow1448 : checkA 1448 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1448 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1448part0]
  decide
theorem RRow1446part2 : blocks chiPrefix (fun q => (q : Int)) 1446 1382 121 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1446 1382 121 11 1447 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1446 1371 1447 (by decide)) (by decide)
theorem RRow1446part1 : blocks chiPrefix (fun q => (q : Int)) 1446 1414 33 = (41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1446 1414 33 32 121 (29) (12) (41)
    (by decide) (by decide) (by decide) (RRow1446part2) (by decide)
theorem RRow1446part0 : blocks chiPrefix (fun q => (q : Int)) 1446 1446 1 = (1604 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1446 1446 1 32 33 (1563) (41) (1604)
    (by decide) (by decide) (by decide) (RRow1446part1) (by decide)
theorem RRow1446 : checkR 1446 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1446part0]
  decide
theorem ARow1446part2 : blocks rTable aTable 1446 1382 132 = (552 : Int) := by
  exact blocks_piece rTable aTable 1446 1382 132 10 1447 (552) (0) (552)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1446 1372 1447 (by decide)) (by decide)
theorem ARow1446part1 : blocks rTable aTable 1446 1414 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1446 1414 34 32 132 (-284) (552) (268)
    (by decide) (by decide) (by decide) (ARow1446part2) (by decide)
theorem ARow1446part0 : blocks rTable aTable 1446 1446 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 1446 1446 2 32 34 (-218) (268) (50)
    (by decide) (by decide) (by decide) (ARow1446part1) (by decide)
theorem ARow1446 : checkA 1446 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1446 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1446part0]
  decide
theorem RRow1443part2 : blocks chiPrefix (fun q => (q : Int)) 1443 1379 132 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1443 1379 132 10 1444 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1443 1369 1444 (by decide)) (by decide)
theorem RRow1443part1 : blocks chiPrefix (fun q => (q : Int)) 1443 1411 33 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1443 1411 33 32 132 (52) (-13) (39)
    (by decide) (by decide) (by decide) (RRow1443part2) (by decide)
theorem RRow1443part0 : blocks chiPrefix (fun q => (q : Int)) 1443 1443 1 = (1597 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1443 1443 1 32 33 (1558) (39) (1597)
    (by decide) (by decide) (by decide) (RRow1443part1) (by decide)
theorem RRow1443 : checkR 1443 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1443part0]
  decide
theorem ARow1443part2 : blocks rTable aTable 1443 1379 145 = (504 : Int) := by
  exact blocks_piece rTable aTable 1443 1379 145 9 1444 (504) (0) (504)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1443 1370 1444 (by decide)) (by decide)
theorem ARow1443part1 : blocks rTable aTable 1443 1411 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1443 1411 34 32 145 (-239) (504) (265)
    (by decide) (by decide) (by decide) (ARow1443part2) (by decide)
theorem ARow1443part0 : blocks rTable aTable 1443 1443 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 1443 1443 2 32 34 (-218) (265) (47)
    (by decide) (by decide) (by decide) (ARow1443part1) (by decide)
theorem ARow1443 : checkA 1443 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1443 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1443part0]
  decide
theorem RRow1440part2 : blocks chiPrefix (fun q => (q : Int)) 1440 1376 131 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1440 1376 131 10 1441 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1440 1366 1441 (by decide)) (by decide)
theorem RRow1440part1 : blocks chiPrefix (fun q => (q : Int)) 1440 1408 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1440 1408 33 32 131 (45) (-7) (38)
    (by decide) (by decide) (by decide) (RRow1440part2) (by decide)
theorem RRow1440part0 : blocks chiPrefix (fun q => (q : Int)) 1440 1440 1 = (1593 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1440 1440 1 32 33 (1555) (38) (1593)
    (by decide) (by decide) (by decide) (RRow1440part1) (by decide)
theorem RRow1440 : checkR 1440 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1440part0]
  decide
theorem ARow1440part2 : blocks rTable aTable 1440 1376 145 = (500 : Int) := by
  exact blocks_piece rTable aTable 1440 1376 145 9 1441 (500) (0) (500)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1440 1367 1441 (by decide)) (by decide)
theorem ARow1440part1 : blocks rTable aTable 1440 1408 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1440 1408 34 32 145 (-235) (500) (265)
    (by decide) (by decide) (by decide) (ARow1440part2) (by decide)
theorem ARow1440part0 : blocks rTable aTable 1440 1440 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1440 1440 2 32 34 (-214) (265) (51)
    (by decide) (by decide) (by decide) (ARow1440part1) (by decide)
theorem ARow1440 : checkA 1440 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1440 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1440part0]
  decide
theorem RRow1438part2 : blocks chiPrefix (fun q => (q : Int)) 1438 1374 131 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1438 1374 131 10 1439 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1438 1364 1439 (by decide)) (by decide)
theorem RRow1438part1 : blocks chiPrefix (fun q => (q : Int)) 1438 1406 33 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1438 1406 33 32 131 (46) (-6) (40)
    (by decide) (by decide) (by decide) (RRow1438part2) (by decide)
theorem RRow1438part0 : blocks chiPrefix (fun q => (q : Int)) 1438 1438 1 = (1593 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1438 1438 1 32 33 (1553) (40) (1593)
    (by decide) (by decide) (by decide) (RRow1438part1) (by decide)
theorem RRow1438 : checkR 1438 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1438part0]
  decide
theorem ARow1438part2 : blocks rTable aTable 1438 1374 144 = (509 : Int) := by
  exact blocks_piece rTable aTable 1438 1374 144 9 1439 (509) (0) (509)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1438 1365 1439 (by decide)) (by decide)
theorem ARow1438part1 : blocks rTable aTable 1438 1406 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1438 1406 34 32 144 (-244) (509) (265)
    (by decide) (by decide) (by decide) (ARow1438part2) (by decide)
theorem ARow1438part0 : blocks rTable aTable 1438 1438 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1438 1438 2 32 34 (-214) (265) (51)
    (by decide) (by decide) (by decide) (ARow1438part1) (by decide)
theorem ARow1438 : checkA 1438 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1438 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1438part0]
  decide
theorem RRow1435part2 : blocks chiPrefix (fun q => (q : Int)) 1435 1371 131 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1435 1371 131 10 1436 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1435 1361 1436 (by decide)) (by decide)
theorem RRow1435part1 : blocks chiPrefix (fun q => (q : Int)) 1435 1403 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1435 1403 33 32 131 (46) (-2) (44)
    (by decide) (by decide) (by decide) (RRow1435part2) (by decide)
theorem RRow1435part0 : blocks chiPrefix (fun q => (q : Int)) 1435 1435 1 = (1593 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1435 1435 1 32 33 (1549) (44) (1593)
    (by decide) (by decide) (by decide) (RRow1435part1) (by decide)
theorem RRow1435 : checkR 1435 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1435part0]
  decide
theorem ARow1435part2 : blocks rTable aTable 1435 1371 144 = (509 : Int) := by
  exact blocks_piece rTable aTable 1435 1371 144 9 1436 (509) (0) (509)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1435 1362 1436 (by decide)) (by decide)
theorem ARow1435part1 : blocks rTable aTable 1435 1403 34 = (265 : Int) := by
  exact blocks_piece rTable aTable 1435 1403 34 32 144 (-244) (509) (265)
    (by decide) (by decide) (by decide) (ARow1435part2) (by decide)
theorem ARow1435part0 : blocks rTable aTable 1435 1435 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1435 1435 2 32 34 (-214) (265) (51)
    (by decide) (by decide) (by decide) (ARow1435part1) (by decide)
theorem ARow1435 : checkA 1435 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1435 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1435part0]
  decide
theorem RRow1432part2 : blocks chiPrefix (fun q => (q : Int)) 1432 1368 131 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1432 1368 131 10 1433 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1432 1358 1433 (by decide)) (by decide)
theorem RRow1432part1 : blocks chiPrefix (fun q => (q : Int)) 1432 1400 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1432 1400 33 32 131 (44) (0) (44)
    (by decide) (by decide) (by decide) (RRow1432part2) (by decide)
theorem RRow1432part0 : blocks chiPrefix (fun q => (q : Int)) 1432 1432 1 = (1591 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1432 1432 1 32 33 (1547) (44) (1591)
    (by decide) (by decide) (by decide) (RRow1432part1) (by decide)
theorem RRow1432 : checkR 1432 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1432part0]
  decide
theorem ARow1432part2 : blocks rTable aTable 1432 1368 144 = (507 : Int) := by
  exact blocks_piece rTable aTable 1432 1368 144 9 1433 (507) (0) (507)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1432 1359 1433 (by decide)) (by decide)
theorem ARow1432part1 : blocks rTable aTable 1432 1400 34 = (263 : Int) := by
  exact blocks_piece rTable aTable 1432 1400 34 32 144 (-244) (507) (263)
    (by decide) (by decide) (by decide) (ARow1432part2) (by decide)
theorem ARow1432part0 : blocks rTable aTable 1432 1432 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 1432 1432 2 32 34 (-214) (263) (49)
    (by decide) (by decide) (by decide) (ARow1432part1) (by decide)
theorem ARow1432 : checkA 1432 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1432 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1432part0]
  decide
theorem RHigh33single0 : (List.range' 529 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1473 && true) = true
  simp only [RRow1473, Bool.true_and]
theorem RHigh33prefix0 : (List.range' 529 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh33single0
theorem RHigh33single1 : (List.range' 530 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1470 && true) = true
  simp only [RRow1470, Bool.true_and]
theorem RHigh33prefix1 : (List.range' 529 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 1 1 RHigh33prefix0 RHigh33single1
theorem RHigh33single2 : (List.range' 531 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1467 && true) = true
  simp only [RRow1467, Bool.true_and]
theorem RHigh33prefix2 : (List.range' 529 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 2 1 RHigh33prefix1 RHigh33single2
theorem RHigh33single3 : (List.range' 532 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1465 && true) = true
  simp only [RRow1465, Bool.true_and]
theorem RHigh33prefix3 : (List.range' 529 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 3 1 RHigh33prefix2 RHigh33single3
theorem RHigh33single4 : (List.range' 533 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1462 && true) = true
  simp only [RRow1462, Bool.true_and]
theorem RHigh33prefix4 : (List.range' 529 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 4 1 RHigh33prefix3 RHigh33single4
theorem RHigh33single5 : (List.range' 534 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1459 && true) = true
  simp only [RRow1459, Bool.true_and]
theorem RHigh33prefix5 : (List.range' 529 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 5 1 RHigh33prefix4 RHigh33single5
theorem RHigh33single6 : (List.range' 535 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1456 && true) = true
  simp only [RRow1456, Bool.true_and]
theorem RHigh33prefix6 : (List.range' 529 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 6 1 RHigh33prefix5 RHigh33single6
theorem RHigh33single7 : (List.range' 536 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1454 && true) = true
  simp only [RRow1454, Bool.true_and]
theorem RHigh33prefix7 : (List.range' 529 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 7 1 RHigh33prefix6 RHigh33single7
theorem RHigh33single8 : (List.range' 537 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1451 && true) = true
  simp only [RRow1451, Bool.true_and]
theorem RHigh33prefix8 : (List.range' 529 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 8 1 RHigh33prefix7 RHigh33single8
theorem RHigh33single9 : (List.range' 538 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1448 && true) = true
  simp only [RRow1448, Bool.true_and]
theorem RHigh33prefix9 : (List.range' 529 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 9 1 RHigh33prefix8 RHigh33single9
theorem RHigh33single10 : (List.range' 539 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1446 && true) = true
  simp only [RRow1446, Bool.true_and]
theorem RHigh33prefix10 : (List.range' 529 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 10 1 RHigh33prefix9 RHigh33single10
theorem RHigh33single11 : (List.range' 540 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1443 && true) = true
  simp only [RRow1443, Bool.true_and]
theorem RHigh33prefix11 : (List.range' 529 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 11 1 RHigh33prefix10 RHigh33single11
theorem RHigh33single12 : (List.range' 541 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1440 && true) = true
  simp only [RRow1440, Bool.true_and]
theorem RHigh33prefix12 : (List.range' 529 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 12 1 RHigh33prefix11 RHigh33single12
theorem RHigh33single13 : (List.range' 542 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1438 && true) = true
  simp only [RRow1438, Bool.true_and]
theorem RHigh33prefix13 : (List.range' 529 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 13 1 RHigh33prefix12 RHigh33single13
theorem RHigh33single14 : (List.range' 543 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1435 && true) = true
  simp only [RRow1435, Bool.true_and]
theorem RHigh33prefix14 : (List.range' 529 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 14 1 RHigh33prefix13 RHigh33single14
theorem RHigh33single15 : (List.range' 544 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1432 && true) = true
  simp only [RRow1432, Bool.true_and]
theorem RHigh33prefix15 : (List.range' 529 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 529 15 1 RHigh33prefix14 RHigh33single15
theorem RHigh33 : (List.range' 529 16).all (fun k => checkR (limit/k)) = true := RHigh33prefix15
theorem AHigh33single0 : (List.range' 529 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1473 && true) = true
  simp only [ARow1473, Bool.true_and]
theorem AHigh33prefix0 : (List.range' 529 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh33single0
theorem AHigh33single1 : (List.range' 530 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1470 && true) = true
  simp only [ARow1470, Bool.true_and]
theorem AHigh33prefix1 : (List.range' 529 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 1 1 AHigh33prefix0 AHigh33single1
theorem AHigh33single2 : (List.range' 531 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1467 && true) = true
  simp only [ARow1467, Bool.true_and]
theorem AHigh33prefix2 : (List.range' 529 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 2 1 AHigh33prefix1 AHigh33single2
theorem AHigh33single3 : (List.range' 532 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1465 && true) = true
  simp only [ARow1465, Bool.true_and]
theorem AHigh33prefix3 : (List.range' 529 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 3 1 AHigh33prefix2 AHigh33single3
theorem AHigh33single4 : (List.range' 533 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1462 && true) = true
  simp only [ARow1462, Bool.true_and]
theorem AHigh33prefix4 : (List.range' 529 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 4 1 AHigh33prefix3 AHigh33single4
theorem AHigh33single5 : (List.range' 534 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1459 && true) = true
  simp only [ARow1459, Bool.true_and]
theorem AHigh33prefix5 : (List.range' 529 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 5 1 AHigh33prefix4 AHigh33single5
theorem AHigh33single6 : (List.range' 535 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1456 && true) = true
  simp only [ARow1456, Bool.true_and]
theorem AHigh33prefix6 : (List.range' 529 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 6 1 AHigh33prefix5 AHigh33single6
theorem AHigh33single7 : (List.range' 536 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1454 && true) = true
  simp only [ARow1454, Bool.true_and]
theorem AHigh33prefix7 : (List.range' 529 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 7 1 AHigh33prefix6 AHigh33single7
theorem AHigh33single8 : (List.range' 537 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1451 && true) = true
  simp only [ARow1451, Bool.true_and]
theorem AHigh33prefix8 : (List.range' 529 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 8 1 AHigh33prefix7 AHigh33single8
theorem AHigh33single9 : (List.range' 538 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1448 && true) = true
  simp only [ARow1448, Bool.true_and]
theorem AHigh33prefix9 : (List.range' 529 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 9 1 AHigh33prefix8 AHigh33single9
theorem AHigh33single10 : (List.range' 539 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1446 && true) = true
  simp only [ARow1446, Bool.true_and]
theorem AHigh33prefix10 : (List.range' 529 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 10 1 AHigh33prefix9 AHigh33single10
theorem AHigh33single11 : (List.range' 540 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1443 && true) = true
  simp only [ARow1443, Bool.true_and]
theorem AHigh33prefix11 : (List.range' 529 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 11 1 AHigh33prefix10 AHigh33single11
theorem AHigh33single12 : (List.range' 541 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1440 && true) = true
  simp only [ARow1440, Bool.true_and]
theorem AHigh33prefix12 : (List.range' 529 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 12 1 AHigh33prefix11 AHigh33single12
theorem AHigh33single13 : (List.range' 542 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1438 && true) = true
  simp only [ARow1438, Bool.true_and]
theorem AHigh33prefix13 : (List.range' 529 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 13 1 AHigh33prefix12 AHigh33single13
theorem AHigh33single14 : (List.range' 543 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1435 && true) = true
  simp only [ARow1435, Bool.true_and]
theorem AHigh33prefix14 : (List.range' 529 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 14 1 AHigh33prefix13 AHigh33single14
theorem AHigh33single15 : (List.range' 544 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1432 && true) = true
  simp only [ARow1432, Bool.true_and]
theorem AHigh33prefix15 : (List.range' 529 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 529 15 1 AHigh33prefix14 AHigh33single15
theorem AHigh33 : (List.range' 529 16).all (fun k => checkA (limit/k)) = true := AHigh33prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1519part2 : blocks chiPrefix (fun q => (q : Int)) 1519 1455 117 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1519 1455 117 12 1520 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1519 1443 1520 (by decide)) (by decide)
theorem RRow1519part1 : blocks chiPrefix (fun q => (q : Int)) 1519 1487 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1519 1487 33 32 117 (62) (-16) (46)
    (by decide) (by decide) (by decide) (RRow1519part2) (by decide)
theorem RRow1519part0 : blocks chiPrefix (fun q => (q : Int)) 1519 1519 1 = (1685 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1519 1519 1 32 33 (1639) (46) (1685)
    (by decide) (by decide) (by decide) (RRow1519part1) (by decide)
theorem RRow1519 : checkR 1519 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1519part0]
  decide
theorem ARow1519part2 : blocks rTable aTable 1519 1455 127 = (606 : Int) := by
  exact blocks_piece rTable aTable 1519 1455 127 11 1520 (606) (0) (606)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1519 1444 1520 (by decide)) (by decide)
theorem ARow1519part1 : blocks rTable aTable 1519 1487 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1519 1487 34 32 127 (-338) (606) (268)
    (by decide) (by decide) (by decide) (ARow1519part2) (by decide)
theorem ARow1519part0 : blocks rTable aTable 1519 1519 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 1519 1519 2 32 34 (-189) (268) (79)
    (by decide) (by decide) (by decide) (ARow1519part1) (by decide)
theorem ARow1519 : checkA 1519 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1519 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1519part0]
  decide
theorem RRow1516part2 : blocks chiPrefix (fun q => (q : Int)) 1516 1452 117 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1516 1452 117 12 1517 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1516 1440 1517 (by decide)) (by decide)
theorem RRow1516part1 : blocks chiPrefix (fun q => (q : Int)) 1516 1484 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1516 1484 33 32 117 (61) (-13) (48)
    (by decide) (by decide) (by decide) (RRow1516part2) (by decide)
theorem RRow1516part0 : blocks chiPrefix (fun q => (q : Int)) 1516 1516 1 = (1685 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1516 1516 1 32 33 (1637) (48) (1685)
    (by decide) (by decide) (by decide) (RRow1516part1) (by decide)
theorem RRow1516 : checkR 1516 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1516part0]
  decide
theorem ARow1516part2 : blocks rTable aTable 1516 1452 127 = (606 : Int) := by
  exact blocks_piece rTable aTable 1516 1452 127 11 1517 (606) (0) (606)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1516 1441 1517 (by decide)) (by decide)
theorem ARow1516part1 : blocks rTable aTable 1516 1484 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1516 1484 34 32 127 (-338) (606) (268)
    (by decide) (by decide) (by decide) (ARow1516part2) (by decide)
theorem ARow1516part0 : blocks rTable aTable 1516 1516 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 1516 1516 2 32 34 (-189) (268) (79)
    (by decide) (by decide) (by decide) (ARow1516part1) (by decide)
theorem ARow1516 : checkA 1516 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1516 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1516part0]
  decide
theorem RRow1513part2 : blocks chiPrefix (fun q => (q : Int)) 1513 1449 117 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1513 1449 117 12 1514 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1513 1437 1514 (by decide)) (by decide)
theorem RRow1513part1 : blocks chiPrefix (fun q => (q : Int)) 1513 1481 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1513 1481 33 32 117 (62) (-14) (48)
    (by decide) (by decide) (by decide) (RRow1513part2) (by decide)
theorem RRow1513part0 : blocks chiPrefix (fun q => (q : Int)) 1513 1513 1 = (1683 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1513 1513 1 32 33 (1635) (48) (1683)
    (by decide) (by decide) (by decide) (RRow1513part1) (by decide)
theorem RRow1513 : checkR 1513 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1513part0]
  decide
theorem ARow1513part2 : blocks rTable aTable 1513 1449 127 = (604 : Int) := by
  exact blocks_piece rTable aTable 1513 1449 127 11 1514 (604) (0) (604)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1513 1438 1514 (by decide)) (by decide)
theorem ARow1513part1 : blocks rTable aTable 1513 1481 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1513 1481 34 32 127 (-338) (604) (266)
    (by decide) (by decide) (by decide) (ARow1513part2) (by decide)
theorem ARow1513part0 : blocks rTable aTable 1513 1513 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 1513 1513 2 32 34 (-189) (266) (77)
    (by decide) (by decide) (by decide) (ARow1513part1) (by decide)
theorem ARow1513 : checkA 1513 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1513 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1513part0]
  decide
theorem RRow1510part2 : blocks chiPrefix (fun q => (q : Int)) 1510 1446 117 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1510 1446 117 12 1511 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1510 1434 1511 (by decide)) (by decide)
theorem RRow1510part1 : blocks chiPrefix (fun q => (q : Int)) 1510 1478 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1510 1478 33 32 117 (62) (-13) (49)
    (by decide) (by decide) (by decide) (RRow1510part2) (by decide)
theorem RRow1510part0 : blocks chiPrefix (fun q => (q : Int)) 1510 1510 1 = (1679 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1510 1510 1 32 33 (1630) (49) (1679)
    (by decide) (by decide) (by decide) (RRow1510part1) (by decide)
theorem RRow1510 : checkR 1510 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1510part0]
  decide
theorem ARow1510part2 : blocks rTable aTable 1510 1446 126 = (600 : Int) := by
  exact blocks_piece rTable aTable 1510 1446 126 11 1511 (600) (0) (600)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1510 1435 1511 (by decide)) (by decide)
theorem ARow1510part1 : blocks rTable aTable 1510 1478 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1510 1478 34 32 126 (-334) (600) (266)
    (by decide) (by decide) (by decide) (ARow1510part2) (by decide)
theorem ARow1510part0 : blocks rTable aTable 1510 1510 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1510 1510 2 32 34 (-185) (266) (81)
    (by decide) (by decide) (by decide) (ARow1510part1) (by decide)
theorem ARow1510 : checkA 1510 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1510 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1510part0]
  decide
theorem RRow1507part2 : blocks chiPrefix (fun q => (q : Int)) 1507 1443 116 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1507 1443 116 12 1508 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1507 1431 1508 (by decide)) (by decide)
theorem RRow1507part1 : blocks chiPrefix (fun q => (q : Int)) 1507 1475 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1507 1475 33 32 116 (62) (-12) (50)
    (by decide) (by decide) (by decide) (RRow1507part2) (by decide)
theorem RRow1507part0 : blocks chiPrefix (fun q => (q : Int)) 1507 1507 1 = (1679 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1507 1507 1 32 33 (1629) (50) (1679)
    (by decide) (by decide) (by decide) (RRow1507part1) (by decide)
theorem RRow1507 : checkR 1507 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1507part0]
  decide
theorem ARow1507part2 : blocks rTable aTable 1507 1443 126 = (600 : Int) := by
  exact blocks_piece rTable aTable 1507 1443 126 11 1508 (600) (0) (600)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1507 1432 1508 (by decide)) (by decide)
theorem ARow1507part1 : blocks rTable aTable 1507 1475 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1507 1475 34 32 126 (-334) (600) (266)
    (by decide) (by decide) (by decide) (ARow1507part2) (by decide)
theorem ARow1507part0 : blocks rTable aTable 1507 1507 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1507 1507 2 32 34 (-185) (266) (81)
    (by decide) (by decide) (by decide) (ARow1507part1) (by decide)
theorem ARow1507 : checkA 1507 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1507 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1507part0]
  decide
theorem RRow1504part2 : blocks chiPrefix (fun q => (q : Int)) 1504 1440 116 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1504 1440 116 12 1505 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1504 1428 1505 (by decide)) (by decide)
theorem RRow1504part1 : blocks chiPrefix (fun q => (q : Int)) 1504 1472 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1504 1472 33 32 116 (60) (-15) (45)
    (by decide) (by decide) (by decide) (RRow1504part2) (by decide)
theorem RRow1504part0 : blocks chiPrefix (fun q => (q : Int)) 1504 1504 1 = (1671 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1504 1504 1 32 33 (1626) (45) (1671)
    (by decide) (by decide) (by decide) (RRow1504part1) (by decide)
theorem RRow1504 : checkR 1504 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1504part0]
  decide
theorem ARow1504part2 : blocks rTable aTable 1504 1440 126 = (600 : Int) := by
  exact blocks_piece rTable aTable 1504 1440 126 11 1505 (600) (0) (600)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1504 1429 1505 (by decide)) (by decide)
theorem ARow1504part1 : blocks rTable aTable 1504 1472 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1504 1472 34 32 126 (-334) (600) (266)
    (by decide) (by decide) (by decide) (ARow1504part2) (by decide)
theorem ARow1504part0 : blocks rTable aTable 1504 1504 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1504 1504 2 32 34 (-185) (266) (81)
    (by decide) (by decide) (by decide) (ARow1504part1) (by decide)
theorem ARow1504 : checkA 1504 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1504 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1504part0]
  decide
theorem RRow1501part2 : blocks chiPrefix (fun q => (q : Int)) 1501 1437 116 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1501 1437 116 12 1502 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1501 1425 1502 (by decide)) (by decide)
theorem RRow1501part1 : blocks chiPrefix (fun q => (q : Int)) 1501 1469 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1501 1469 33 32 116 (61) (-11) (50)
    (by decide) (by decide) (by decide) (RRow1501part2) (by decide)
theorem RRow1501part0 : blocks chiPrefix (fun q => (q : Int)) 1501 1501 1 = (1671 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1501 1501 1 32 33 (1621) (50) (1671)
    (by decide) (by decide) (by decide) (RRow1501part1) (by decide)
theorem RRow1501 : checkR 1501 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1501part0]
  decide
theorem ARow1501part2 : blocks rTable aTable 1501 1437 126 = (600 : Int) := by
  exact blocks_piece rTable aTable 1501 1437 126 11 1502 (600) (0) (600)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1501 1426 1502 (by decide)) (by decide)
theorem ARow1501part1 : blocks rTable aTable 1501 1469 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1501 1469 34 32 126 (-334) (600) (266)
    (by decide) (by decide) (by decide) (ARow1501part2) (by decide)
theorem ARow1501part0 : blocks rTable aTable 1501 1501 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1501 1501 2 32 34 (-185) (266) (81)
    (by decide) (by decide) (by decide) (ARow1501part1) (by decide)
theorem ARow1501 : checkA 1501 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1501 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1501part0]
  decide
theorem RRow1498part2 : blocks chiPrefix (fun q => (q : Int)) 1498 1434 116 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1498 1434 116 12 1499 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1498 1422 1499 (by decide)) (by decide)
theorem RRow1498part1 : blocks chiPrefix (fun q => (q : Int)) 1498 1466 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1498 1466 33 32 116 (61) (-9) (52)
    (by decide) (by decide) (by decide) (RRow1498part2) (by decide)
theorem RRow1498part0 : blocks chiPrefix (fun q => (q : Int)) 1498 1498 1 = (1669 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1498 1498 1 32 33 (1617) (52) (1669)
    (by decide) (by decide) (by decide) (RRow1498part1) (by decide)
theorem RRow1498 : checkR 1498 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1498part0]
  decide
theorem ARow1498part2 : blocks rTable aTable 1498 1434 125 = (598 : Int) := by
  exact blocks_piece rTable aTable 1498 1434 125 11 1499 (598) (0) (598)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1498 1423 1499 (by decide)) (by decide)
theorem ARow1498part1 : blocks rTable aTable 1498 1466 34 = (264 : Int) := by
  exact blocks_piece rTable aTable 1498 1466 34 32 125 (-334) (598) (264)
    (by decide) (by decide) (by decide) (ARow1498part2) (by decide)
theorem ARow1498part0 : blocks rTable aTable 1498 1498 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 1498 1498 2 32 34 (-185) (264) (79)
    (by decide) (by decide) (by decide) (ARow1498part1) (by decide)
theorem ARow1498 : checkA 1498 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1498 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1498part0]
  decide
theorem RRow1495part2 : blocks chiPrefix (fun q => (q : Int)) 1495 1431 116 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1495 1431 116 12 1496 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1495 1419 1496 (by decide)) (by decide)
theorem RRow1495part1 : blocks chiPrefix (fun q => (q : Int)) 1495 1463 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1495 1463 33 32 116 (60) (-11) (49)
    (by decide) (by decide) (by decide) (RRow1495part2) (by decide)
theorem RRow1495part0 : blocks chiPrefix (fun q => (q : Int)) 1495 1495 1 = (1661 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1495 1495 1 32 33 (1612) (49) (1661)
    (by decide) (by decide) (by decide) (RRow1495part1) (by decide)
theorem RRow1495 : checkR 1495 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1495part0]
  decide
theorem ARow1495part2 : blocks rTable aTable 1495 1431 125 = (602 : Int) := by
  exact blocks_piece rTable aTable 1495 1431 125 11 1496 (602) (0) (602)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1495 1420 1496 (by decide)) (by decide)
theorem ARow1495part1 : blocks rTable aTable 1495 1463 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1495 1463 34 32 125 (-334) (602) (268)
    (by decide) (by decide) (by decide) (ARow1495part2) (by decide)
theorem ARow1495part0 : blocks rTable aTable 1495 1495 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 1495 1495 2 32 34 (-189) (268) (79)
    (by decide) (by decide) (by decide) (ARow1495part1) (by decide)
theorem ARow1495 : checkA 1495 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1495 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1495part0]
  decide
theorem RRow1493part2 : blocks chiPrefix (fun q => (q : Int)) 1493 1429 115 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1493 1429 115 12 1494 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1493 1417 1494 (by decide)) (by decide)
theorem RRow1493part1 : blocks chiPrefix (fun q => (q : Int)) 1493 1461 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1493 1461 33 32 115 (45) (-1) (44)
    (by decide) (by decide) (by decide) (RRow1493part2) (by decide)
theorem RRow1493part0 : blocks chiPrefix (fun q => (q : Int)) 1493 1493 1 = (1655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1493 1493 1 32 33 (1611) (44) (1655)
    (by decide) (by decide) (by decide) (RRow1493part1) (by decide)
theorem RRow1493 : checkR 1493 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1493part0]
  decide
theorem ARow1493part2 : blocks rTable aTable 1493 1429 125 = (596 : Int) := by
  exact blocks_piece rTable aTable 1493 1429 125 11 1494 (596) (0) (596)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1493 1418 1494 (by decide)) (by decide)
theorem ARow1493part1 : blocks rTable aTable 1493 1461 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1493 1461 34 32 125 (-328) (596) (268)
    (by decide) (by decide) (by decide) (ARow1493part2) (by decide)
theorem ARow1493part0 : blocks rTable aTable 1493 1493 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1493 1493 2 32 34 (-183) (268) (85)
    (by decide) (by decide) (by decide) (ARow1493part1) (by decide)
theorem ARow1493 : checkA 1493 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1493 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1493part0]
  decide
theorem RRow1490part2 : blocks chiPrefix (fun q => (q : Int)) 1490 1426 115 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1490 1426 115 12 1491 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1490 1414 1491 (by decide)) (by decide)
theorem RRow1490part1 : blocks chiPrefix (fun q => (q : Int)) 1490 1458 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1490 1458 33 32 115 (46) (0) (46)
    (by decide) (by decide) (by decide) (RRow1490part2) (by decide)
theorem RRow1490part0 : blocks chiPrefix (fun q => (q : Int)) 1490 1490 1 = (1655 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1490 1490 1 32 33 (1609) (46) (1655)
    (by decide) (by decide) (by decide) (RRow1490part1) (by decide)
theorem RRow1490 : checkR 1490 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1490part0]
  decide
theorem ARow1490part2 : blocks rTable aTable 1490 1426 125 = (596 : Int) := by
  exact blocks_piece rTable aTable 1490 1426 125 11 1491 (596) (0) (596)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1490 1415 1491 (by decide)) (by decide)
theorem ARow1490part1 : blocks rTable aTable 1490 1458 34 = (268 : Int) := by
  exact blocks_piece rTable aTable 1490 1458 34 32 125 (-328) (596) (268)
    (by decide) (by decide) (by decide) (ARow1490part2) (by decide)
theorem ARow1490part0 : blocks rTable aTable 1490 1490 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1490 1490 2 32 34 (-183) (268) (85)
    (by decide) (by decide) (by decide) (ARow1490part1) (by decide)
theorem ARow1490 : checkA 1490 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1490 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1490part0]
  decide
theorem RRow1487part2 : blocks chiPrefix (fun q => (q : Int)) 1487 1423 115 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1487 1423 115 12 1488 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1487 1411 1488 (by decide)) (by decide)
theorem RRow1487part1 : blocks chiPrefix (fun q => (q : Int)) 1487 1455 33 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1487 1455 33 32 115 (47) (-1) (46)
    (by decide) (by decide) (by decide) (RRow1487part2) (by decide)
theorem RRow1487part0 : blocks chiPrefix (fun q => (q : Int)) 1487 1487 1 = (1653 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1487 1487 1 32 33 (1607) (46) (1653)
    (by decide) (by decide) (by decide) (RRow1487part1) (by decide)
theorem RRow1487 : checkR 1487 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1487part0]
  decide
theorem ARow1487part2 : blocks rTable aTable 1487 1423 124 = (594 : Int) := by
  exact blocks_piece rTable aTable 1487 1423 124 11 1488 (594) (0) (594)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1487 1412 1488 (by decide)) (by decide)
theorem ARow1487part1 : blocks rTable aTable 1487 1455 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1487 1455 34 32 124 (-328) (594) (266)
    (by decide) (by decide) (by decide) (ARow1487part2) (by decide)
theorem ARow1487part0 : blocks rTable aTable 1487 1487 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1487 1487 2 32 34 (-183) (266) (83)
    (by decide) (by decide) (by decide) (ARow1487part1) (by decide)
theorem ARow1487 : checkA 1487 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1487 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1487part0]
  decide
theorem RRow1484part2 : blocks chiPrefix (fun q => (q : Int)) 1484 1420 115 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1484 1420 115 12 1485 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1484 1408 1485 (by decide)) (by decide)
theorem RRow1484part1 : blocks chiPrefix (fun q => (q : Int)) 1484 1452 33 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1484 1452 33 32 115 (47) (4) (51)
    (by decide) (by decide) (by decide) (RRow1484part2) (by decide)
theorem RRow1484part0 : blocks chiPrefix (fun q => (q : Int)) 1484 1484 1 = (1653 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1484 1484 1 32 33 (1602) (51) (1653)
    (by decide) (by decide) (by decide) (RRow1484part1) (by decide)
theorem RRow1484 : checkR 1484 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1484part0]
  decide
theorem ARow1484part2 : blocks rTable aTable 1484 1420 124 = (594 : Int) := by
  exact blocks_piece rTable aTable 1484 1420 124 11 1485 (594) (0) (594)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1484 1409 1485 (by decide)) (by decide)
theorem ARow1484part1 : blocks rTable aTable 1484 1452 34 = (266 : Int) := by
  exact blocks_piece rTable aTable 1484 1452 34 32 124 (-328) (594) (266)
    (by decide) (by decide) (by decide) (ARow1484part2) (by decide)
theorem ARow1484part0 : blocks rTable aTable 1484 1484 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1484 1484 2 32 34 (-183) (266) (83)
    (by decide) (by decide) (by decide) (ARow1484part1) (by decide)
theorem ARow1484 : checkA 1484 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1484 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1484part0]
  decide
theorem RRow1481part2 : blocks chiPrefix (fun q => (q : Int)) 1481 1417 124 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1481 1417 124 11 1482 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1481 1406 1482 (by decide)) (by decide)
theorem RRow1481part1 : blocks chiPrefix (fun q => (q : Int)) 1481 1449 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1481 1449 33 32 124 (60) (-8) (52)
    (by decide) (by decide) (by decide) (RRow1481part2) (by decide)
theorem RRow1481part0 : blocks chiPrefix (fun q => (q : Int)) 1481 1481 1 = (1651 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1481 1481 1 32 33 (1599) (52) (1651)
    (by decide) (by decide) (by decide) (RRow1481part1) (by decide)
theorem RRow1481 : checkR 1481 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1481part0]
  decide
theorem ARow1481part2 : blocks rTable aTable 1481 1417 135 = (579 : Int) := by
  exact blocks_piece rTable aTable 1481 1417 135 10 1482 (579) (0) (579)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1481 1407 1482 (by decide)) (by decide)
theorem ARow1481part1 : blocks rTable aTable 1481 1449 34 = (264 : Int) := by
  exact blocks_piece rTable aTable 1481 1449 34 32 135 (-315) (579) (264)
    (by decide) (by decide) (by decide) (ARow1481part2) (by decide)
theorem ARow1481part0 : blocks rTable aTable 1481 1481 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1481 1481 2 32 34 (-183) (264) (81)
    (by decide) (by decide) (by decide) (ARow1481part1) (by decide)
theorem ARow1481 : checkA 1481 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1481 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1481part0]
  decide
theorem RRow1478part2 : blocks chiPrefix (fun q => (q : Int)) 1478 1414 124 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1478 1414 124 11 1479 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1478 1403 1479 (by decide)) (by decide)
theorem RRow1478part1 : blocks chiPrefix (fun q => (q : Int)) 1478 1446 33 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1478 1446 33 32 124 (61) (-8) (53)
    (by decide) (by decide) (by decide) (RRow1478part2) (by decide)
theorem RRow1478part0 : blocks chiPrefix (fun q => (q : Int)) 1478 1478 1 = (1649 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1478 1478 1 32 33 (1596) (53) (1649)
    (by decide) (by decide) (by decide) (RRow1478part1) (by decide)
theorem RRow1478 : checkR 1478 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1478part0]
  decide
theorem ARow1478part2 : blocks rTable aTable 1478 1414 135 = (577 : Int) := by
  exact blocks_piece rTable aTable 1478 1414 135 10 1479 (577) (0) (577)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1478 1404 1479 (by decide)) (by decide)
theorem ARow1478part1 : blocks rTable aTable 1478 1446 34 = (262 : Int) := by
  exact blocks_piece rTable aTable 1478 1446 34 32 135 (-315) (577) (262)
    (by decide) (by decide) (by decide) (ARow1478part2) (by decide)
theorem ARow1478part0 : blocks rTable aTable 1478 1478 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 1478 1478 2 32 34 (-183) (262) (79)
    (by decide) (by decide) (by decide) (ARow1478part1) (by decide)
theorem ARow1478 : checkA 1478 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1478 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1478part0]
  decide
theorem RRow1476part2 : blocks chiPrefix (fun q => (q : Int)) 1476 1412 124 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1476 1412 124 11 1477 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1476 1401 1477 (by decide)) (by decide)
theorem RRow1476part1 : blocks chiPrefix (fun q => (q : Int)) 1476 1444 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1476 1444 33 32 124 (61) (-9) (52)
    (by decide) (by decide) (by decide) (RRow1476part2) (by decide)
theorem RRow1476part0 : blocks chiPrefix (fun q => (q : Int)) 1476 1476 1 = (1647 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1476 1476 1 32 33 (1595) (52) (1647)
    (by decide) (by decide) (by decide) (RRow1476part1) (by decide)
theorem RRow1476 : checkR 1476 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1476part0]
  decide
theorem ARow1476part2 : blocks rTable aTable 1476 1412 135 = (577 : Int) := by
  exact blocks_piece rTable aTable 1476 1412 135 10 1477 (577) (0) (577)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1476 1402 1477 (by decide)) (by decide)
theorem ARow1476part1 : blocks rTable aTable 1476 1444 34 = (262 : Int) := by
  exact blocks_piece rTable aTable 1476 1444 34 32 135 (-315) (577) (262)
    (by decide) (by decide) (by decide) (ARow1476part2) (by decide)
theorem ARow1476part0 : blocks rTable aTable 1476 1476 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1476 1476 2 32 34 (-181) (262) (81)
    (by decide) (by decide) (by decide) (ARow1476part1) (by decide)
theorem ARow1476 : checkA 1476 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1476 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1476part0]
  decide
theorem RHigh32single0 : (List.range' 513 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1519 && true) = true
  simp only [RRow1519, Bool.true_and]
theorem RHigh32prefix0 : (List.range' 513 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh32single0
theorem RHigh32single1 : (List.range' 514 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1516 && true) = true
  simp only [RRow1516, Bool.true_and]
theorem RHigh32prefix1 : (List.range' 513 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 1 1 RHigh32prefix0 RHigh32single1
theorem RHigh32single2 : (List.range' 515 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1513 && true) = true
  simp only [RRow1513, Bool.true_and]
theorem RHigh32prefix2 : (List.range' 513 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 2 1 RHigh32prefix1 RHigh32single2
theorem RHigh32single3 : (List.range' 516 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1510 && true) = true
  simp only [RRow1510, Bool.true_and]
theorem RHigh32prefix3 : (List.range' 513 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 3 1 RHigh32prefix2 RHigh32single3
theorem RHigh32single4 : (List.range' 517 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1507 && true) = true
  simp only [RRow1507, Bool.true_and]
theorem RHigh32prefix4 : (List.range' 513 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 4 1 RHigh32prefix3 RHigh32single4
theorem RHigh32single5 : (List.range' 518 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1504 && true) = true
  simp only [RRow1504, Bool.true_and]
theorem RHigh32prefix5 : (List.range' 513 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 5 1 RHigh32prefix4 RHigh32single5
theorem RHigh32single6 : (List.range' 519 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1501 && true) = true
  simp only [RRow1501, Bool.true_and]
theorem RHigh32prefix6 : (List.range' 513 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 6 1 RHigh32prefix5 RHigh32single6
theorem RHigh32single7 : (List.range' 520 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1498 && true) = true
  simp only [RRow1498, Bool.true_and]
theorem RHigh32prefix7 : (List.range' 513 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 7 1 RHigh32prefix6 RHigh32single7
theorem RHigh32single8 : (List.range' 521 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1495 && true) = true
  simp only [RRow1495, Bool.true_and]
theorem RHigh32prefix8 : (List.range' 513 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 8 1 RHigh32prefix7 RHigh32single8
theorem RHigh32single9 : (List.range' 522 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1493 && true) = true
  simp only [RRow1493, Bool.true_and]
theorem RHigh32prefix9 : (List.range' 513 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 9 1 RHigh32prefix8 RHigh32single9
theorem RHigh32single10 : (List.range' 523 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1490 && true) = true
  simp only [RRow1490, Bool.true_and]
theorem RHigh32prefix10 : (List.range' 513 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 10 1 RHigh32prefix9 RHigh32single10
theorem RHigh32single11 : (List.range' 524 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1487 && true) = true
  simp only [RRow1487, Bool.true_and]
theorem RHigh32prefix11 : (List.range' 513 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 11 1 RHigh32prefix10 RHigh32single11
theorem RHigh32single12 : (List.range' 525 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1484 && true) = true
  simp only [RRow1484, Bool.true_and]
theorem RHigh32prefix12 : (List.range' 513 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 12 1 RHigh32prefix11 RHigh32single12
theorem RHigh32single13 : (List.range' 526 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1481 && true) = true
  simp only [RRow1481, Bool.true_and]
theorem RHigh32prefix13 : (List.range' 513 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 13 1 RHigh32prefix12 RHigh32single13
theorem RHigh32single14 : (List.range' 527 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1478 && true) = true
  simp only [RRow1478, Bool.true_and]
theorem RHigh32prefix14 : (List.range' 513 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 14 1 RHigh32prefix13 RHigh32single14
theorem RHigh32single15 : (List.range' 528 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1476 && true) = true
  simp only [RRow1476, Bool.true_and]
theorem RHigh32prefix15 : (List.range' 513 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 513 15 1 RHigh32prefix14 RHigh32single15
theorem RHigh32 : (List.range' 513 16).all (fun k => checkR (limit/k)) = true := RHigh32prefix15
theorem AHigh32single0 : (List.range' 513 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1519 && true) = true
  simp only [ARow1519, Bool.true_and]
theorem AHigh32prefix0 : (List.range' 513 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh32single0
theorem AHigh32single1 : (List.range' 514 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1516 && true) = true
  simp only [ARow1516, Bool.true_and]
theorem AHigh32prefix1 : (List.range' 513 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 1 1 AHigh32prefix0 AHigh32single1
theorem AHigh32single2 : (List.range' 515 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1513 && true) = true
  simp only [ARow1513, Bool.true_and]
theorem AHigh32prefix2 : (List.range' 513 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 2 1 AHigh32prefix1 AHigh32single2
theorem AHigh32single3 : (List.range' 516 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1510 && true) = true
  simp only [ARow1510, Bool.true_and]
theorem AHigh32prefix3 : (List.range' 513 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 3 1 AHigh32prefix2 AHigh32single3
theorem AHigh32single4 : (List.range' 517 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1507 && true) = true
  simp only [ARow1507, Bool.true_and]
theorem AHigh32prefix4 : (List.range' 513 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 4 1 AHigh32prefix3 AHigh32single4
theorem AHigh32single5 : (List.range' 518 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1504 && true) = true
  simp only [ARow1504, Bool.true_and]
theorem AHigh32prefix5 : (List.range' 513 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 5 1 AHigh32prefix4 AHigh32single5
theorem AHigh32single6 : (List.range' 519 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1501 && true) = true
  simp only [ARow1501, Bool.true_and]
theorem AHigh32prefix6 : (List.range' 513 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 6 1 AHigh32prefix5 AHigh32single6
theorem AHigh32single7 : (List.range' 520 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1498 && true) = true
  simp only [ARow1498, Bool.true_and]
theorem AHigh32prefix7 : (List.range' 513 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 7 1 AHigh32prefix6 AHigh32single7
theorem AHigh32single8 : (List.range' 521 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1495 && true) = true
  simp only [ARow1495, Bool.true_and]
theorem AHigh32prefix8 : (List.range' 513 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 8 1 AHigh32prefix7 AHigh32single8
theorem AHigh32single9 : (List.range' 522 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1493 && true) = true
  simp only [ARow1493, Bool.true_and]
theorem AHigh32prefix9 : (List.range' 513 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 9 1 AHigh32prefix8 AHigh32single9
theorem AHigh32single10 : (List.range' 523 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1490 && true) = true
  simp only [ARow1490, Bool.true_and]
theorem AHigh32prefix10 : (List.range' 513 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 10 1 AHigh32prefix9 AHigh32single10
theorem AHigh32single11 : (List.range' 524 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1487 && true) = true
  simp only [ARow1487, Bool.true_and]
theorem AHigh32prefix11 : (List.range' 513 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 11 1 AHigh32prefix10 AHigh32single11
theorem AHigh32single12 : (List.range' 525 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1484 && true) = true
  simp only [ARow1484, Bool.true_and]
theorem AHigh32prefix12 : (List.range' 513 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 12 1 AHigh32prefix11 AHigh32single12
theorem AHigh32single13 : (List.range' 526 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1481 && true) = true
  simp only [ARow1481, Bool.true_and]
theorem AHigh32prefix13 : (List.range' 513 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 13 1 AHigh32prefix12 AHigh32single13
theorem AHigh32single14 : (List.range' 527 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1478 && true) = true
  simp only [ARow1478, Bool.true_and]
theorem AHigh32prefix14 : (List.range' 513 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 14 1 AHigh32prefix13 AHigh32single14
theorem AHigh32single15 : (List.range' 528 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1476 && true) = true
  simp only [ARow1476, Bool.true_and]
theorem AHigh32prefix15 : (List.range' 513 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 513 15 1 AHigh32prefix14 AHigh32single15
theorem AHigh32 : (List.range' 513 16).all (fun k => checkA (limit/k)) = true := AHigh32prefix15
end SunIdealNumeric

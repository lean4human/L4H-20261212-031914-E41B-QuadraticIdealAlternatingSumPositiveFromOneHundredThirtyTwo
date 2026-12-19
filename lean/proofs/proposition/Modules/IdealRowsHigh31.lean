import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1568part2 : blocks chiPrefix (fun q => (q : Int)) 1568 1504 105 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1568 1504 105 14 1569 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1568 1490 1569 (by decide)) (by decide)
theorem RRow1568part1 : blocks chiPrefix (fun q => (q : Int)) 1568 1536 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1568 1536 33 32 105 (34) (10) (44)
    (by decide) (by decide) (by decide) (RRow1568part2) (by decide)
theorem RRow1568part0 : blocks chiPrefix (fun q => (q : Int)) 1568 1568 1 = (1737 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1568 1568 1 32 33 (1693) (44) (1737)
    (by decide) (by decide) (by decide) (RRow1568part1) (by decide)
theorem RRow1568 : checkR 1568 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1568part0]
  decide
theorem ARow1568part2 : blocks rTable aTable 1568 1504 113 = (613 : Int) := by
  exact blocks_piece rTable aTable 1568 1504 113 13 1569 (613) (0) (613)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1568 1491 1569 (by decide)) (by decide)
theorem ARow1568part1 : blocks rTable aTable 1568 1536 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1568 1536 34 32 113 (-355) (613) (258)
    (by decide) (by decide) (by decide) (ARow1568part2) (by decide)
theorem ARow1568part0 : blocks rTable aTable 1568 1568 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 1568 1568 2 32 34 (-161) (258) (97)
    (by decide) (by decide) (by decide) (ARow1568part1) (by decide)
theorem ARow1568 : checkA 1568 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1568 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1568part0]
  decide
theorem RRow1565part2 : blocks chiPrefix (fun q => (q : Int)) 1565 1501 105 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1565 1501 105 14 1566 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1565 1487 1566 (by decide)) (by decide)
theorem RRow1565part1 : blocks chiPrefix (fun q => (q : Int)) 1565 1533 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1565 1533 33 32 105 (34) (13) (47)
    (by decide) (by decide) (by decide) (RRow1565part2) (by decide)
theorem RRow1565part0 : blocks chiPrefix (fun q => (q : Int)) 1565 1565 1 = (1736 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1565 1565 1 32 33 (1689) (47) (1736)
    (by decide) (by decide) (by decide) (RRow1565part1) (by decide)
theorem RRow1565 : checkR 1565 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1565part0]
  decide
theorem ARow1565part2 : blocks rTable aTable 1565 1501 112 = (613 : Int) := by
  exact blocks_piece rTable aTable 1565 1501 112 13 1566 (613) (0) (613)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1565 1488 1566 (by decide)) (by decide)
theorem ARow1565part1 : blocks rTable aTable 1565 1533 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1565 1533 34 32 112 (-355) (613) (258)
    (by decide) (by decide) (by decide) (ARow1565part2) (by decide)
theorem ARow1565part0 : blocks rTable aTable 1565 1565 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 1565 1565 2 32 34 (-160) (258) (98)
    (by decide) (by decide) (by decide) (ARow1565part1) (by decide)
theorem ARow1565 : checkA 1565 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1565 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1565part0]
  decide
theorem RRow1561part2 : blocks chiPrefix (fun q => (q : Int)) 1561 1497 105 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1561 1497 105 14 1562 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1561 1483 1562 (by decide)) (by decide)
theorem RRow1561part1 : blocks chiPrefix (fun q => (q : Int)) 1561 1529 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1561 1529 33 32 105 (35) (13) (48)
    (by decide) (by decide) (by decide) (RRow1561part2) (by decide)
theorem RRow1561part0 : blocks chiPrefix (fun q => (q : Int)) 1561 1561 1 = (1732 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1561 1561 1 32 33 (1684) (48) (1732)
    (by decide) (by decide) (by decide) (RRow1561part1) (by decide)
theorem RRow1561 : checkR 1561 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1561part0]
  decide
theorem ARow1561part2 : blocks rTable aTable 1561 1497 112 = (613 : Int) := by
  exact blocks_piece rTable aTable 1561 1497 112 13 1562 (613) (0) (613)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1561 1484 1562 (by decide)) (by decide)
theorem ARow1561part1 : blocks rTable aTable 1561 1529 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1561 1529 34 32 112 (-355) (613) (258)
    (by decide) (by decide) (by decide) (ARow1561part2) (by decide)
theorem ARow1561part0 : blocks rTable aTable 1561 1561 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1561 1561 2 32 34 (-156) (258) (102)
    (by decide) (by decide) (by decide) (ARow1561part1) (by decide)
theorem ARow1561 : checkA 1561 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1561 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1561part0]
  decide
theorem RRow1558part2 : blocks chiPrefix (fun q => (q : Int)) 1558 1494 112 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1558 1494 112 13 1559 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1558 1481 1559 (by decide)) (by decide)
theorem RRow1558part1 : blocks chiPrefix (fun q => (q : Int)) 1558 1526 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1558 1526 33 32 112 (35) (13) (48)
    (by decide) (by decide) (by decide) (RRow1558part2) (by decide)
theorem RRow1558part0 : blocks chiPrefix (fun q => (q : Int)) 1558 1558 1 = (1732 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1558 1558 1 32 33 (1684) (48) (1732)
    (by decide) (by decide) (by decide) (RRow1558part1) (by decide)
theorem RRow1558 : checkR 1558 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1558part0]
  decide
theorem ARow1558part2 : blocks rTable aTable 1558 1494 120 = (621 : Int) := by
  exact blocks_piece rTable aTable 1558 1494 120 12 1559 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1558 1482 1559 (by decide)) (by decide)
theorem ARow1558part1 : blocks rTable aTable 1558 1526 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1558 1526 34 32 120 (-363) (621) (258)
    (by decide) (by decide) (by decide) (ARow1558part2) (by decide)
theorem ARow1558part0 : blocks rTable aTable 1558 1558 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1558 1558 2 32 34 (-156) (258) (102)
    (by decide) (by decide) (by decide) (ARow1558part1) (by decide)
theorem ARow1558 : checkA 1558 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1558 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1558part0]
  decide
theorem RRow1555part2 : blocks chiPrefix (fun q => (q : Int)) 1555 1491 112 = (16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1555 1491 112 13 1556 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1555 1478 1556 (by decide)) (by decide)
theorem RRow1555part1 : blocks chiPrefix (fun q => (q : Int)) 1555 1523 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1555 1523 33 32 112 (34) (16) (50)
    (by decide) (by decide) (by decide) (RRow1555part2) (by decide)
theorem RRow1555part0 : blocks chiPrefix (fun q => (q : Int)) 1555 1555 1 = (1728 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1555 1555 1 32 33 (1678) (50) (1728)
    (by decide) (by decide) (by decide) (RRow1555part1) (by decide)
theorem RRow1555 : checkR 1555 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1555part0]
  decide
theorem ARow1555part2 : blocks rTable aTable 1555 1491 120 = (621 : Int) := by
  exact blocks_piece rTable aTable 1555 1491 120 12 1556 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1555 1479 1556 (by decide)) (by decide)
theorem ARow1555part1 : blocks rTable aTable 1555 1523 34 = (262 : Int) := by
  exact blocks_piece rTable aTable 1555 1523 34 32 120 (-359) (621) (262)
    (by decide) (by decide) (by decide) (ARow1555part2) (by decide)
theorem ARow1555part0 : blocks rTable aTable 1555 1555 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 1555 1555 2 32 34 (-164) (262) (98)
    (by decide) (by decide) (by decide) (ARow1555part1) (by decide)
theorem ARow1555 : checkA 1555 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1555 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1555part0]
  decide
theorem RRow1552part2 : blocks chiPrefix (fun q => (q : Int)) 1552 1488 111 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1552 1488 111 13 1553 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1552 1475 1553 (by decide)) (by decide)
theorem RRow1552part1 : blocks chiPrefix (fun q => (q : Int)) 1552 1520 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1552 1520 33 32 111 (49) (0) (49)
    (by decide) (by decide) (by decide) (RRow1552part2) (by decide)
theorem RRow1552part0 : blocks chiPrefix (fun q => (q : Int)) 1552 1552 1 = (1726 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1552 1552 1 32 33 (1677) (49) (1726)
    (by decide) (by decide) (by decide) (RRow1552part1) (by decide)
theorem RRow1552 : checkR 1552 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1552part0]
  decide
theorem ARow1552part2 : blocks rTable aTable 1552 1488 120 = (619 : Int) := by
  exact blocks_piece rTable aTable 1552 1488 120 12 1553 (619) (0) (619)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1552 1476 1553 (by decide)) (by decide)
theorem ARow1552part1 : blocks rTable aTable 1552 1520 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1552 1520 34 32 120 (-359) (619) (260)
    (by decide) (by decide) (by decide) (ARow1552part2) (by decide)
theorem ARow1552part0 : blocks rTable aTable 1552 1552 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1552 1552 2 32 34 (-164) (260) (96)
    (by decide) (by decide) (by decide) (ARow1552part1) (by decide)
theorem ARow1552 : checkA 1552 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1552 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1552part0]
  decide
theorem RRow1549part2 : blocks chiPrefix (fun q => (q : Int)) 1549 1485 111 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1549 1485 111 13 1550 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1549 1472 1550 (by decide)) (by decide)
theorem RRow1549part1 : blocks chiPrefix (fun q => (q : Int)) 1549 1517 33 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1549 1517 33 32 111 (48) (3) (51)
    (by decide) (by decide) (by decide) (RRow1549part2) (by decide)
theorem RRow1549part0 : blocks chiPrefix (fun q => (q : Int)) 1549 1549 1 = (1724 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1549 1549 1 32 33 (1673) (51) (1724)
    (by decide) (by decide) (by decide) (RRow1549part1) (by decide)
theorem RRow1549 : checkR 1549 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1549part0]
  decide
theorem ARow1549part2 : blocks rTable aTable 1549 1485 120 = (619 : Int) := by
  exact blocks_piece rTable aTable 1549 1485 120 12 1550 (619) (0) (619)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1549 1473 1550 (by decide)) (by decide)
theorem ARow1549part1 : blocks rTable aTable 1549 1517 34 = (258 : Int) := by
  exact blocks_piece rTable aTable 1549 1517 34 32 120 (-361) (619) (258)
    (by decide) (by decide) (by decide) (ARow1549part2) (by decide)
theorem ARow1549part0 : blocks rTable aTable 1549 1549 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 1549 1549 2 32 34 (-164) (258) (94)
    (by decide) (by decide) (by decide) (ARow1549part1) (by decide)
theorem ARow1549 : checkA 1549 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1549 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1549part0]
  decide
theorem RRow1546part2 : blocks chiPrefix (fun q => (q : Int)) 1546 1482 111 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1546 1482 111 13 1547 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1546 1469 1547 (by decide)) (by decide)
theorem RRow1546part1 : blocks chiPrefix (fun q => (q : Int)) 1546 1514 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1546 1514 33 32 111 (46) (3) (49)
    (by decide) (by decide) (by decide) (RRow1546part2) (by decide)
theorem RRow1546part0 : blocks chiPrefix (fun q => (q : Int)) 1546 1546 1 = (1718 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1546 1546 1 32 33 (1669) (49) (1718)
    (by decide) (by decide) (by decide) (RRow1546part1) (by decide)
theorem RRow1546 : checkR 1546 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1546part0]
  decide
theorem ARow1546part2 : blocks rTable aTable 1546 1482 119 = (615 : Int) := by
  exact blocks_piece rTable aTable 1546 1482 119 12 1547 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1546 1470 1547 (by decide)) (by decide)
theorem ARow1546part1 : blocks rTable aTable 1546 1514 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1546 1514 34 32 119 (-355) (615) (260)
    (by decide) (by decide) (by decide) (ARow1546part2) (by decide)
theorem ARow1546part0 : blocks rTable aTable 1546 1546 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 1546 1546 2 32 34 (-172) (260) (88)
    (by decide) (by decide) (by decide) (ARow1546part1) (by decide)
theorem ARow1546 : checkA 1546 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1546 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1546part0]
  decide
theorem RRow1543part2 : blocks chiPrefix (fun q => (q : Int)) 1543 1479 111 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1543 1479 111 13 1544 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1543 1466 1544 (by decide)) (by decide)
theorem RRow1543part1 : blocks chiPrefix (fun q => (q : Int)) 1543 1511 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1543 1511 33 32 111 (47) (2) (49)
    (by decide) (by decide) (by decide) (RRow1543part2) (by decide)
theorem RRow1543part0 : blocks chiPrefix (fun q => (q : Int)) 1543 1543 1 = (1716 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1543 1543 1 32 33 (1667) (49) (1716)
    (by decide) (by decide) (by decide) (RRow1543part1) (by decide)
theorem RRow1543 : checkR 1543 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1543part0]
  decide
theorem ARow1543part2 : blocks rTable aTable 1543 1479 119 = (615 : Int) := by
  exact blocks_piece rTable aTable 1543 1479 119 12 1544 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1543 1467 1544 (by decide)) (by decide)
theorem ARow1543part1 : blocks rTable aTable 1543 1511 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1543 1511 34 32 119 (-355) (615) (260)
    (by decide) (by decide) (by decide) (ARow1543part2) (by decide)
theorem ARow1543part0 : blocks rTable aTable 1543 1543 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 1543 1543 2 32 34 (-170) (260) (90)
    (by decide) (by decide) (by decide) (ARow1543part1) (by decide)
theorem ARow1543 : checkA 1543 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1543 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1543part0]
  decide
theorem RRow1540part2 : blocks chiPrefix (fun q => (q : Int)) 1540 1476 111 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1540 1476 111 13 1541 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1540 1463 1541 (by decide)) (by decide)
theorem RRow1540part1 : blocks chiPrefix (fun q => (q : Int)) 1540 1508 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1540 1508 33 32 111 (46) (2) (48)
    (by decide) (by decide) (by decide) (RRow1540part2) (by decide)
theorem RRow1540part0 : blocks chiPrefix (fun q => (q : Int)) 1540 1540 1 = (1712 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1540 1540 1 32 33 (1664) (48) (1712)
    (by decide) (by decide) (by decide) (RRow1540part1) (by decide)
theorem RRow1540 : checkR 1540 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1540part0]
  decide
theorem ARow1540part2 : blocks rTable aTable 1540 1476 119 = (615 : Int) := by
  exact blocks_piece rTable aTable 1540 1476 119 12 1541 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1540 1464 1541 (by decide)) (by decide)
theorem ARow1540part1 : blocks rTable aTable 1540 1508 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1540 1508 34 32 119 (-355) (615) (260)
    (by decide) (by decide) (by decide) (ARow1540part2) (by decide)
theorem ARow1540part0 : blocks rTable aTable 1540 1540 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1540 1540 2 32 34 (-174) (260) (86)
    (by decide) (by decide) (by decide) (ARow1540part1) (by decide)
theorem ARow1540 : checkA 1540 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1540 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1540part0]
  decide
theorem RRow1537part2 : blocks chiPrefix (fun q => (q : Int)) 1537 1473 110 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1537 1473 110 13 1538 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1537 1460 1538 (by decide)) (by decide)
theorem RRow1537part1 : blocks chiPrefix (fun q => (q : Int)) 1537 1505 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1537 1505 33 32 110 (45) (-3) (42)
    (by decide) (by decide) (by decide) (RRow1537part2) (by decide)
theorem RRow1537part0 : blocks chiPrefix (fun q => (q : Int)) 1537 1537 1 = (1700 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1537 1537 1 32 33 (1658) (42) (1700)
    (by decide) (by decide) (by decide) (RRow1537part1) (by decide)
theorem RRow1537 : checkR 1537 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1537part0]
  decide
theorem ARow1537part2 : blocks rTable aTable 1537 1473 119 = (603 : Int) := by
  exact blocks_piece rTable aTable 1537 1473 119 12 1538 (603) (0) (603)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1537 1461 1538 (by decide)) (by decide)
theorem ARow1537part1 : blocks rTable aTable 1537 1505 34 = (274 : Int) := by
  exact blocks_piece rTable aTable 1537 1505 34 32 119 (-329) (603) (274)
    (by decide) (by decide) (by decide) (ARow1537part2) (by decide)
theorem ARow1537part0 : blocks rTable aTable 1537 1537 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 1537 1537 2 32 34 (-196) (274) (78)
    (by decide) (by decide) (by decide) (ARow1537part1) (by decide)
theorem ARow1537 : checkA 1537 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1537 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1537part0]
  decide
theorem RRow1534part2 : blocks chiPrefix (fun q => (q : Int)) 1534 1470 110 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1534 1470 110 13 1535 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1534 1457 1535 (by decide)) (by decide)
theorem RRow1534part1 : blocks chiPrefix (fun q => (q : Int)) 1534 1502 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1534 1502 33 32 110 (46) (-4) (42)
    (by decide) (by decide) (by decide) (RRow1534part2) (by decide)
theorem RRow1534part0 : blocks chiPrefix (fun q => (q : Int)) 1534 1534 1 = (1698 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1534 1534 1 32 33 (1656) (42) (1698)
    (by decide) (by decide) (by decide) (RRow1534part1) (by decide)
theorem RRow1534 : checkR 1534 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1534part0]
  decide
theorem ARow1534part2 : blocks rTable aTable 1534 1470 119 = (605 : Int) := by
  exact blocks_piece rTable aTable 1534 1470 119 12 1535 (605) (0) (605)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1534 1458 1535 (by decide)) (by decide)
theorem ARow1534part1 : blocks rTable aTable 1534 1502 34 = (274 : Int) := by
  exact blocks_piece rTable aTable 1534 1502 34 32 119 (-331) (605) (274)
    (by decide) (by decide) (by decide) (ARow1534part2) (by decide)
theorem ARow1534part0 : blocks rTable aTable 1534 1534 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 1534 1534 2 32 34 (-194) (274) (80)
    (by decide) (by decide) (by decide) (ARow1534part1) (by decide)
theorem ARow1534 : checkA 1534 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1534 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1534part0]
  decide
theorem RRow1531part2 : blocks chiPrefix (fun q => (q : Int)) 1531 1467 110 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1531 1467 110 13 1532 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1531 1454 1532 (by decide)) (by decide)
theorem RRow1531part1 : blocks chiPrefix (fun q => (q : Int)) 1531 1499 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1531 1499 33 32 110 (44) (-1) (43)
    (by decide) (by decide) (by decide) (RRow1531part2) (by decide)
theorem RRow1531part0 : blocks chiPrefix (fun q => (q : Int)) 1531 1531 1 = (1698 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1531 1531 1 32 33 (1655) (43) (1698)
    (by decide) (by decide) (by decide) (RRow1531part1) (by decide)
theorem RRow1531 : checkR 1531 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1531part0]
  decide
theorem ARow1531part2 : blocks rTable aTable 1531 1467 118 = (603 : Int) := by
  exact blocks_piece rTable aTable 1531 1467 118 12 1532 (603) (0) (603)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1531 1455 1532 (by decide)) (by decide)
theorem ARow1531part1 : blocks rTable aTable 1531 1499 34 = (274 : Int) := by
  exact blocks_piece rTable aTable 1531 1499 34 32 118 (-329) (603) (274)
    (by decide) (by decide) (by decide) (ARow1531part2) (by decide)
theorem ARow1531part0 : blocks rTable aTable 1531 1531 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 1531 1531 2 32 34 (-194) (274) (80)
    (by decide) (by decide) (by decide) (ARow1531part1) (by decide)
theorem ARow1531 : checkA 1531 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1531 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1531part0]
  decide
theorem RRow1528part2 : blocks chiPrefix (fun q => (q : Int)) 1528 1464 110 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1528 1464 110 13 1529 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1528 1451 1529 (by decide)) (by decide)
theorem RRow1528part1 : blocks chiPrefix (fun q => (q : Int)) 1528 1496 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1528 1496 33 32 110 (45) (-3) (42)
    (by decide) (by decide) (by decide) (RRow1528part2) (by decide)
theorem RRow1528part0 : blocks chiPrefix (fun q => (q : Int)) 1528 1528 1 = (1692 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1528 1528 1 32 33 (1650) (42) (1692)
    (by decide) (by decide) (by decide) (RRow1528part1) (by decide)
theorem RRow1528 : checkR 1528 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1528part0]
  decide
theorem ARow1528part2 : blocks rTable aTable 1528 1464 118 = (601 : Int) := by
  exact blocks_piece rTable aTable 1528 1464 118 12 1529 (601) (0) (601)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1528 1452 1529 (by decide)) (by decide)
theorem ARow1528part1 : blocks rTable aTable 1528 1496 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1528 1496 34 32 118 (-329) (601) (272)
    (by decide) (by decide) (by decide) (ARow1528part2) (by decide)
theorem ARow1528part0 : blocks rTable aTable 1528 1528 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 1528 1528 2 32 34 (-190) (272) (82)
    (by decide) (by decide) (by decide) (ARow1528part1) (by decide)
theorem ARow1528 : checkA 1528 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1528 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1528part0]
  decide
theorem RRow1525part2 : blocks chiPrefix (fun q => (q : Int)) 1525 1461 109 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1525 1461 109 13 1526 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1525 1448 1526 (by decide)) (by decide)
theorem RRow1525part1 : blocks chiPrefix (fun q => (q : Int)) 1525 1493 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1525 1493 33 32 109 (59) (-14) (45)
    (by decide) (by decide) (by decide) (RRow1525part2) (by decide)
theorem RRow1525part0 : blocks chiPrefix (fun q => (q : Int)) 1525 1525 1 = (1692 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1525 1525 1 32 33 (1647) (45) (1692)
    (by decide) (by decide) (by decide) (RRow1525part1) (by decide)
theorem RRow1525 : checkR 1525 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1525part0]
  decide
theorem ARow1525part2 : blocks rTable aTable 1525 1461 118 = (601 : Int) := by
  exact blocks_piece rTable aTable 1525 1461 118 12 1526 (601) (0) (601)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1525 1449 1526 (by decide)) (by decide)
theorem ARow1525part1 : blocks rTable aTable 1525 1493 34 = (272 : Int) := by
  exact blocks_piece rTable aTable 1525 1493 34 32 118 (-329) (601) (272)
    (by decide) (by decide) (by decide) (ARow1525part2) (by decide)
theorem ARow1525part0 : blocks rTable aTable 1525 1525 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 1525 1525 2 32 34 (-190) (272) (82)
    (by decide) (by decide) (by decide) (ARow1525part1) (by decide)
theorem ARow1525 : checkA 1525 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1525 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1525part0]
  decide
theorem RRow1522part2 : blocks chiPrefix (fun q => (q : Int)) 1522 1458 109 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1522 1458 109 13 1523 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1522 1445 1523 (by decide)) (by decide)
theorem RRow1522part1 : blocks chiPrefix (fun q => (q : Int)) 1522 1490 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1522 1490 33 32 109 (60) (-13) (47)
    (by decide) (by decide) (by decide) (RRow1522part2) (by decide)
theorem RRow1522part0 : blocks chiPrefix (fun q => (q : Int)) 1522 1522 1 = (1690 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1522 1522 1 32 33 (1643) (47) (1690)
    (by decide) (by decide) (by decide) (RRow1522part1) (by decide)
theorem RRow1522 : checkR 1522 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1522part0]
  decide
theorem ARow1522part2 : blocks rTable aTable 1522 1458 118 = (599 : Int) := by
  exact blocks_piece rTable aTable 1522 1458 118 12 1523 (599) (0) (599)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1522 1446 1523 (by decide)) (by decide)
theorem ARow1522part1 : blocks rTable aTable 1522 1490 34 = (270 : Int) := by
  exact blocks_piece rTable aTable 1522 1490 34 32 118 (-329) (599) (270)
    (by decide) (by decide) (by decide) (ARow1522part2) (by decide)
theorem ARow1522part0 : blocks rTable aTable 1522 1522 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 1522 1522 2 32 34 (-190) (270) (80)
    (by decide) (by decide) (by decide) (ARow1522part1) (by decide)
theorem ARow1522 : checkA 1522 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1522 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1522part0]
  decide
theorem RHigh31single0 : (List.range' 497 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1568 && true) = true
  simp only [RRow1568, Bool.true_and]
theorem RHigh31prefix0 : (List.range' 497 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh31single0
theorem RHigh31single1 : (List.range' 498 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1565 && true) = true
  simp only [RRow1565, Bool.true_and]
theorem RHigh31prefix1 : (List.range' 497 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 1 1 RHigh31prefix0 RHigh31single1
theorem RHigh31single2 : (List.range' 499 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1561 && true) = true
  simp only [RRow1561, Bool.true_and]
theorem RHigh31prefix2 : (List.range' 497 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 2 1 RHigh31prefix1 RHigh31single2
theorem RHigh31single3 : (List.range' 500 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1558 && true) = true
  simp only [RRow1558, Bool.true_and]
theorem RHigh31prefix3 : (List.range' 497 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 3 1 RHigh31prefix2 RHigh31single3
theorem RHigh31single4 : (List.range' 501 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1555 && true) = true
  simp only [RRow1555, Bool.true_and]
theorem RHigh31prefix4 : (List.range' 497 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 4 1 RHigh31prefix3 RHigh31single4
theorem RHigh31single5 : (List.range' 502 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1552 && true) = true
  simp only [RRow1552, Bool.true_and]
theorem RHigh31prefix5 : (List.range' 497 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 5 1 RHigh31prefix4 RHigh31single5
theorem RHigh31single6 : (List.range' 503 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1549 && true) = true
  simp only [RRow1549, Bool.true_and]
theorem RHigh31prefix6 : (List.range' 497 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 6 1 RHigh31prefix5 RHigh31single6
theorem RHigh31single7 : (List.range' 504 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1546 && true) = true
  simp only [RRow1546, Bool.true_and]
theorem RHigh31prefix7 : (List.range' 497 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 7 1 RHigh31prefix6 RHigh31single7
theorem RHigh31single8 : (List.range' 505 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1543 && true) = true
  simp only [RRow1543, Bool.true_and]
theorem RHigh31prefix8 : (List.range' 497 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 8 1 RHigh31prefix7 RHigh31single8
theorem RHigh31single9 : (List.range' 506 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1540 && true) = true
  simp only [RRow1540, Bool.true_and]
theorem RHigh31prefix9 : (List.range' 497 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 9 1 RHigh31prefix8 RHigh31single9
theorem RHigh31single10 : (List.range' 507 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1537 && true) = true
  simp only [RRow1537, Bool.true_and]
theorem RHigh31prefix10 : (List.range' 497 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 10 1 RHigh31prefix9 RHigh31single10
theorem RHigh31single11 : (List.range' 508 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1534 && true) = true
  simp only [RRow1534, Bool.true_and]
theorem RHigh31prefix11 : (List.range' 497 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 11 1 RHigh31prefix10 RHigh31single11
theorem RHigh31single12 : (List.range' 509 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1531 && true) = true
  simp only [RRow1531, Bool.true_and]
theorem RHigh31prefix12 : (List.range' 497 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 12 1 RHigh31prefix11 RHigh31single12
theorem RHigh31single13 : (List.range' 510 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1528 && true) = true
  simp only [RRow1528, Bool.true_and]
theorem RHigh31prefix13 : (List.range' 497 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 13 1 RHigh31prefix12 RHigh31single13
theorem RHigh31single14 : (List.range' 511 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1525 && true) = true
  simp only [RRow1525, Bool.true_and]
theorem RHigh31prefix14 : (List.range' 497 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 14 1 RHigh31prefix13 RHigh31single14
theorem RHigh31single15 : (List.range' 512 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1522 && true) = true
  simp only [RRow1522, Bool.true_and]
theorem RHigh31prefix15 : (List.range' 497 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 497 15 1 RHigh31prefix14 RHigh31single15
theorem RHigh31 : (List.range' 497 16).all (fun k => checkR (limit/k)) = true := RHigh31prefix15
theorem AHigh31single0 : (List.range' 497 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1568 && true) = true
  simp only [ARow1568, Bool.true_and]
theorem AHigh31prefix0 : (List.range' 497 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh31single0
theorem AHigh31single1 : (List.range' 498 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1565 && true) = true
  simp only [ARow1565, Bool.true_and]
theorem AHigh31prefix1 : (List.range' 497 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 1 1 AHigh31prefix0 AHigh31single1
theorem AHigh31single2 : (List.range' 499 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1561 && true) = true
  simp only [ARow1561, Bool.true_and]
theorem AHigh31prefix2 : (List.range' 497 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 2 1 AHigh31prefix1 AHigh31single2
theorem AHigh31single3 : (List.range' 500 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1558 && true) = true
  simp only [ARow1558, Bool.true_and]
theorem AHigh31prefix3 : (List.range' 497 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 3 1 AHigh31prefix2 AHigh31single3
theorem AHigh31single4 : (List.range' 501 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1555 && true) = true
  simp only [ARow1555, Bool.true_and]
theorem AHigh31prefix4 : (List.range' 497 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 4 1 AHigh31prefix3 AHigh31single4
theorem AHigh31single5 : (List.range' 502 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1552 && true) = true
  simp only [ARow1552, Bool.true_and]
theorem AHigh31prefix5 : (List.range' 497 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 5 1 AHigh31prefix4 AHigh31single5
theorem AHigh31single6 : (List.range' 503 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1549 && true) = true
  simp only [ARow1549, Bool.true_and]
theorem AHigh31prefix6 : (List.range' 497 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 6 1 AHigh31prefix5 AHigh31single6
theorem AHigh31single7 : (List.range' 504 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1546 && true) = true
  simp only [ARow1546, Bool.true_and]
theorem AHigh31prefix7 : (List.range' 497 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 7 1 AHigh31prefix6 AHigh31single7
theorem AHigh31single8 : (List.range' 505 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1543 && true) = true
  simp only [ARow1543, Bool.true_and]
theorem AHigh31prefix8 : (List.range' 497 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 8 1 AHigh31prefix7 AHigh31single8
theorem AHigh31single9 : (List.range' 506 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1540 && true) = true
  simp only [ARow1540, Bool.true_and]
theorem AHigh31prefix9 : (List.range' 497 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 9 1 AHigh31prefix8 AHigh31single9
theorem AHigh31single10 : (List.range' 507 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1537 && true) = true
  simp only [ARow1537, Bool.true_and]
theorem AHigh31prefix10 : (List.range' 497 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 10 1 AHigh31prefix9 AHigh31single10
theorem AHigh31single11 : (List.range' 508 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1534 && true) = true
  simp only [ARow1534, Bool.true_and]
theorem AHigh31prefix11 : (List.range' 497 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 11 1 AHigh31prefix10 AHigh31single11
theorem AHigh31single12 : (List.range' 509 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1531 && true) = true
  simp only [ARow1531, Bool.true_and]
theorem AHigh31prefix12 : (List.range' 497 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 12 1 AHigh31prefix11 AHigh31single12
theorem AHigh31single13 : (List.range' 510 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1528 && true) = true
  simp only [ARow1528, Bool.true_and]
theorem AHigh31prefix13 : (List.range' 497 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 13 1 AHigh31prefix12 AHigh31single13
theorem AHigh31single14 : (List.range' 511 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1525 && true) = true
  simp only [ARow1525, Bool.true_and]
theorem AHigh31prefix14 : (List.range' 497 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 14 1 AHigh31prefix13 AHigh31single14
theorem AHigh31single15 : (List.range' 512 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1522 && true) = true
  simp only [ARow1522, Bool.true_and]
theorem AHigh31prefix15 : (List.range' 497 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 497 15 1 AHigh31prefix14 AHigh31single15
theorem AHigh31 : (List.range' 497 16).all (fun k => checkA (limit/k)) = true := AHigh31prefix15
end SunIdealNumeric

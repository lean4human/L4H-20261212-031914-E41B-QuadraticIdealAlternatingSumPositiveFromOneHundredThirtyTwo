import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1620part2 : blocks chiPrefix (fun q => (q : Int)) 1620 1556 102 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1620 1556 102 15 1621 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1620 1541 1621 (by decide)) (by decide)
theorem RRow1620part1 : blocks chiPrefix (fun q => (q : Int)) 1620 1588 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1620 1588 33 32 102 (50) (6) (56)
    (by decide) (by decide) (by decide) (RRow1620part2) (by decide)
theorem RRow1620part0 : blocks chiPrefix (fun q => (q : Int)) 1620 1620 1 = (1806 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1620 1620 1 32 33 (1750) (56) (1806)
    (by decide) (by decide) (by decide) (RRow1620part1) (by decide)
theorem RRow1620 : checkR 1620 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1620part0]
  decide
theorem ARow1620part2 : blocks rTable aTable 1620 1556 109 = (627 : Int) := by
  exact blocks_piece rTable aTable 1620 1556 109 14 1621 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1620 1542 1621 (by decide)) (by decide)
theorem ARow1620part1 : blocks rTable aTable 1620 1588 34 = (287 : Int) := by
  exact blocks_piece rTable aTable 1620 1588 34 32 109 (-340) (627) (287)
    (by decide) (by decide) (by decide) (ARow1620part2) (by decide)
theorem ARow1620part0 : blocks rTable aTable 1620 1620 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1620 1620 2 32 34 (-185) (287) (102)
    (by decide) (by decide) (by decide) (ARow1620part1) (by decide)
theorem ARow1620 : checkA 1620 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1620 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1620part0]
  decide
theorem RRow1617part2 : blocks chiPrefix (fun q => (q : Int)) 1617 1553 102 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1617 1553 102 15 1618 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1617 1538 1618 (by decide)) (by decide)
theorem RRow1617part1 : blocks chiPrefix (fun q => (q : Int)) 1617 1585 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1617 1585 33 32 102 (50) (6) (56)
    (by decide) (by decide) (by decide) (RRow1617part2) (by decide)
theorem RRow1617part0 : blocks chiPrefix (fun q => (q : Int)) 1617 1617 1 = (1802 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1617 1617 1 32 33 (1746) (56) (1802)
    (by decide) (by decide) (by decide) (RRow1617part1) (by decide)
theorem RRow1617 : checkR 1617 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1617part0]
  decide
theorem ARow1617part2 : blocks rTable aTable 1617 1553 108 = (621 : Int) := by
  exact blocks_piece rTable aTable 1617 1553 108 14 1618 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1617 1539 1618 (by decide)) (by decide)
theorem ARow1617part1 : blocks rTable aTable 1617 1585 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1617 1585 34 32 108 (-336) (621) (285)
    (by decide) (by decide) (by decide) (ARow1617part2) (by decide)
theorem ARow1617part0 : blocks rTable aTable 1617 1617 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1617 1617 2 32 34 (-183) (285) (102)
    (by decide) (by decide) (by decide) (ARow1617part1) (by decide)
theorem ARow1617 : checkA 1617 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1617 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1617part0]
  decide
theorem RRow1613part2 : blocks chiPrefix (fun q => (q : Int)) 1613 1549 101 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1613 1549 101 15 1614 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1613 1534 1614 (by decide)) (by decide)
theorem RRow1613part1 : blocks chiPrefix (fun q => (q : Int)) 1613 1581 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1613 1581 33 32 101 (67) (-9) (58)
    (by decide) (by decide) (by decide) (RRow1613part2) (by decide)
theorem RRow1613part0 : blocks chiPrefix (fun q => (q : Int)) 1613 1613 1 = (1798 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1613 1613 1 32 33 (1740) (58) (1798)
    (by decide) (by decide) (by decide) (RRow1613part1) (by decide)
theorem RRow1613 : checkR 1613 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1613part0]
  decide
theorem ARow1613part2 : blocks rTable aTable 1613 1549 108 = (625 : Int) := by
  exact blocks_piece rTable aTable 1613 1549 108 14 1614 (625) (0) (625)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1613 1535 1614 (by decide)) (by decide)
theorem ARow1613part1 : blocks rTable aTable 1613 1581 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1613 1581 34 32 108 (-340) (625) (285)
    (by decide) (by decide) (by decide) (ARow1613part2) (by decide)
theorem ARow1613part0 : blocks rTable aTable 1613 1613 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 1613 1613 2 32 34 (-187) (285) (98)
    (by decide) (by decide) (by decide) (ARow1613part1) (by decide)
theorem ARow1613 : checkA 1613 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1613 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1613part0]
  decide
theorem RRow1610part2 : blocks chiPrefix (fun q => (q : Int)) 1610 1546 101 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1610 1546 101 15 1611 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1610 1531 1611 (by decide)) (by decide)
theorem RRow1610part1 : blocks chiPrefix (fun q => (q : Int)) 1610 1578 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1610 1578 33 32 101 (67) (-12) (55)
    (by decide) (by decide) (by decide) (RRow1610part2) (by decide)
theorem RRow1610part0 : blocks chiPrefix (fun q => (q : Int)) 1610 1610 1 = (1792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1610 1610 1 32 33 (1737) (55) (1792)
    (by decide) (by decide) (by decide) (RRow1610part1) (by decide)
theorem RRow1610 : checkR 1610 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1610part0]
  decide
theorem ARow1610part2 : blocks rTable aTable 1610 1546 108 = (621 : Int) := by
  exact blocks_piece rTable aTable 1610 1546 108 14 1611 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1610 1532 1611 (by decide)) (by decide)
theorem ARow1610part1 : blocks rTable aTable 1610 1578 34 = (281 : Int) := by
  exact blocks_piece rTable aTable 1610 1578 34 32 108 (-340) (621) (281)
    (by decide) (by decide) (by decide) (ARow1610part2) (by decide)
theorem ARow1610part0 : blocks rTable aTable 1610 1610 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 1610 1610 2 32 34 (-189) (281) (92)
    (by decide) (by decide) (by decide) (ARow1610part1) (by decide)
theorem ARow1610 : checkA 1610 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1610 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1610part0]
  decide
theorem RRow1607part2 : blocks chiPrefix (fun q => (q : Int)) 1607 1543 101 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1607 1543 101 15 1608 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1607 1528 1608 (by decide)) (by decide)
theorem RRow1607part1 : blocks chiPrefix (fun q => (q : Int)) 1607 1575 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1607 1575 33 32 101 (65) (-15) (50)
    (by decide) (by decide) (by decide) (RRow1607part2) (by decide)
theorem RRow1607part0 : blocks chiPrefix (fun q => (q : Int)) 1607 1607 1 = (1786 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1607 1607 1 32 33 (1736) (50) (1786)
    (by decide) (by decide) (by decide) (RRow1607part1) (by decide)
theorem RRow1607 : checkR 1607 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1607part0]
  decide
theorem ARow1607part2 : blocks rTable aTable 1607 1543 108 = (623 : Int) := by
  exact blocks_piece rTable aTable 1607 1543 108 14 1608 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1607 1529 1608 (by decide)) (by decide)
theorem ARow1607part1 : blocks rTable aTable 1607 1575 34 = (279 : Int) := by
  exact blocks_piece rTable aTable 1607 1575 34 32 108 (-344) (623) (279)
    (by decide) (by decide) (by decide) (ARow1607part2) (by decide)
theorem ARow1607part0 : blocks rTable aTable 1607 1607 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1607 1607 2 32 34 (-193) (279) (86)
    (by decide) (by decide) (by decide) (ARow1607part1) (by decide)
theorem ARow1607 : checkA 1607 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1607 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1607part0]
  decide
theorem RRow1603part2 : blocks chiPrefix (fun q => (q : Int)) 1603 1539 101 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1603 1539 101 15 1604 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1603 1524 1604 (by decide)) (by decide)
theorem RRow1603part1 : blocks chiPrefix (fun q => (q : Int)) 1603 1571 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1603 1571 33 32 101 (64) (-16) (48)
    (by decide) (by decide) (by decide) (RRow1603part2) (by decide)
theorem RRow1603part0 : blocks chiPrefix (fun q => (q : Int)) 1603 1603 1 = (1780 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1603 1603 1 32 33 (1732) (48) (1780)
    (by decide) (by decide) (by decide) (RRow1603part1) (by decide)
theorem RRow1603 : checkR 1603 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1603part0]
  decide
theorem ARow1603part2 : blocks rTable aTable 1603 1539 107 = (623 : Int) := by
  exact blocks_piece rTable aTable 1603 1539 107 14 1604 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1603 1525 1604 (by decide)) (by decide)
theorem ARow1603part1 : blocks rTable aTable 1603 1571 34 = (277 : Int) := by
  exact blocks_piece rTable aTable 1603 1571 34 32 107 (-346) (623) (277)
    (by decide) (by decide) (by decide) (ARow1603part2) (by decide)
theorem ARow1603part0 : blocks rTable aTable 1603 1603 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 1603 1603 2 32 34 (-197) (277) (80)
    (by decide) (by decide) (by decide) (ARow1603part1) (by decide)
theorem ARow1603 : checkA 1603 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1603 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1603part0]
  decide
theorem RRow1600part2 : blocks chiPrefix (fun q => (q : Int)) 1600 1536 101 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1600 1536 101 15 1601 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1600 1521 1601 (by decide)) (by decide)
theorem RRow1600part1 : blocks chiPrefix (fun q => (q : Int)) 1600 1568 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1600 1568 33 32 101 (63) (-19) (44)
    (by decide) (by decide) (by decide) (RRow1600part2) (by decide)
theorem RRow1600part0 : blocks chiPrefix (fun q => (q : Int)) 1600 1600 1 = (1772 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1600 1600 1 32 33 (1728) (44) (1772)
    (by decide) (by decide) (by decide) (RRow1600part1) (by decide)
theorem RRow1600 : checkR 1600 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1600part0]
  decide
theorem ARow1600part2 : blocks rTable aTable 1600 1536 107 = (615 : Int) := by
  exact blocks_piece rTable aTable 1600 1536 107 14 1601 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1600 1522 1601 (by decide)) (by decide)
theorem ARow1600part1 : blocks rTable aTable 1600 1568 34 = (275 : Int) := by
  exact blocks_piece rTable aTable 1600 1568 34 32 107 (-340) (615) (275)
    (by decide) (by decide) (by decide) (ARow1600part2) (by decide)
theorem ARow1600part0 : blocks rTable aTable 1600 1600 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1600 1600 2 32 34 (-191) (275) (84)
    (by decide) (by decide) (by decide) (ARow1600part1) (by decide)
theorem ARow1600 : checkA 1600 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1600 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1600part0]
  decide
theorem RRow1597part2 : blocks chiPrefix (fun q => (q : Int)) 1597 1533 107 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1597 1533 107 14 1598 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1597 1519 1598 (by decide)) (by decide)
theorem RRow1597part1 : blocks chiPrefix (fun q => (q : Int)) 1597 1565 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1597 1565 33 32 107 (49) (-2) (47)
    (by decide) (by decide) (by decide) (RRow1597part2) (by decide)
theorem RRow1597part0 : blocks chiPrefix (fun q => (q : Int)) 1597 1597 1 = (1771 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1597 1597 1 32 33 (1724) (47) (1771)
    (by decide) (by decide) (by decide) (RRow1597part1) (by decide)
theorem RRow1597 : checkR 1597 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1597part0]
  decide
theorem ARow1597part2 : blocks rTable aTable 1597 1533 115 = (627 : Int) := by
  exact blocks_piece rTable aTable 1597 1533 115 13 1598 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1597 1520 1598 (by decide)) (by decide)
theorem ARow1597part1 : blocks rTable aTable 1597 1565 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1597 1565 34 32 115 (-351) (627) (276)
    (by decide) (by decide) (by decide) (ARow1597part2) (by decide)
theorem ARow1597part0 : blocks rTable aTable 1597 1597 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1597 1597 2 32 34 (-193) (276) (83)
    (by decide) (by decide) (by decide) (ARow1597part1) (by decide)
theorem ARow1597 : checkA 1597 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1597 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1597part0]
  decide
theorem RRow1593part2 : blocks chiPrefix (fun q => (q : Int)) 1593 1529 107 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1593 1529 107 14 1594 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1593 1515 1594 (by decide)) (by decide)
theorem RRow1593part1 : blocks chiPrefix (fun q => (q : Int)) 1593 1561 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1593 1561 33 32 107 (49) (1) (50)
    (by decide) (by decide) (by decide) (RRow1593part2) (by decide)
theorem RRow1593part0 : blocks chiPrefix (fun q => (q : Int)) 1593 1593 1 = (1771 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1593 1593 1 32 33 (1721) (50) (1771)
    (by decide) (by decide) (by decide) (RRow1593part1) (by decide)
theorem RRow1593 : checkR 1593 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1593part0]
  decide
theorem ARow1593part2 : blocks rTable aTable 1593 1529 114 = (623 : Int) := by
  exact blocks_piece rTable aTable 1593 1529 114 13 1594 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1593 1516 1594 (by decide)) (by decide)
theorem ARow1593part1 : blocks rTable aTable 1593 1561 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1593 1561 34 32 114 (-347) (623) (276)
    (by decide) (by decide) (by decide) (ARow1593part2) (by decide)
theorem ARow1593part0 : blocks rTable aTable 1593 1593 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1593 1593 2 32 34 (-193) (276) (83)
    (by decide) (by decide) (by decide) (ARow1593part1) (by decide)
theorem ARow1593 : checkA 1593 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1593 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1593part0]
  decide
theorem RRow1590part2 : blocks chiPrefix (fun q => (q : Int)) 1590 1526 107 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1590 1526 107 14 1591 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1590 1512 1591 (by decide)) (by decide)
theorem RRow1590part1 : blocks chiPrefix (fun q => (q : Int)) 1590 1558 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1590 1558 33 32 107 (48) (0) (48)
    (by decide) (by decide) (by decide) (RRow1590part2) (by decide)
theorem RRow1590part0 : blocks chiPrefix (fun q => (q : Int)) 1590 1590 1 = (1763 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1590 1590 1 32 33 (1715) (48) (1763)
    (by decide) (by decide) (by decide) (RRow1590part1) (by decide)
theorem RRow1590 : checkR 1590 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1590part0]
  decide
theorem ARow1590part2 : blocks rTable aTable 1590 1526 114 = (615 : Int) := by
  exact blocks_piece rTable aTable 1590 1526 114 13 1591 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1590 1513 1591 (by decide)) (by decide)
theorem ARow1590part1 : blocks rTable aTable 1590 1558 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1590 1558 34 32 114 (-339) (615) (276)
    (by decide) (by decide) (by decide) (ARow1590part2) (by decide)
theorem ARow1590part0 : blocks rTable aTable 1590 1590 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1590 1590 2 32 34 (-185) (276) (91)
    (by decide) (by decide) (by decide) (ARow1590part1) (by decide)
theorem ARow1590 : checkA 1590 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1590 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1590part0]
  decide
theorem RRow1587part2 : blocks chiPrefix (fun q => (q : Int)) 1587 1523 106 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1587 1523 106 14 1588 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1587 1509 1588 (by decide)) (by decide)
theorem RRow1587part1 : blocks chiPrefix (fun q => (q : Int)) 1587 1555 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1587 1555 33 32 106 (49) (0) (49)
    (by decide) (by decide) (by decide) (RRow1587part2) (by decide)
theorem RRow1587part0 : blocks chiPrefix (fun q => (q : Int)) 1587 1587 1 = (1763 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1587 1587 1 32 33 (1714) (49) (1763)
    (by decide) (by decide) (by decide) (RRow1587part1) (by decide)
theorem RRow1587 : checkR 1587 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1587part0]
  decide
theorem ARow1587part2 : blocks rTable aTable 1587 1523 114 = (615 : Int) := by
  exact blocks_piece rTable aTable 1587 1523 114 13 1588 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1587 1510 1588 (by decide)) (by decide)
theorem ARow1587part1 : blocks rTable aTable 1587 1555 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1587 1555 34 32 114 (-339) (615) (276)
    (by decide) (by decide) (by decide) (ARow1587part2) (by decide)
theorem ARow1587part0 : blocks rTable aTable 1587 1587 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1587 1587 2 32 34 (-185) (276) (91)
    (by decide) (by decide) (by decide) (ARow1587part1) (by decide)
theorem ARow1587 : checkA 1587 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1587 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1587part0]
  decide
theorem RRow1584part2 : blocks chiPrefix (fun q => (q : Int)) 1584 1520 106 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1584 1520 106 14 1585 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1584 1506 1585 (by decide)) (by decide)
theorem RRow1584part1 : blocks chiPrefix (fun q => (q : Int)) 1584 1552 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1584 1552 33 32 106 (51) (-3) (48)
    (by decide) (by decide) (by decide) (RRow1584part2) (by decide)
theorem RRow1584part0 : blocks chiPrefix (fun q => (q : Int)) 1584 1584 1 = (1761 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1584 1584 1 32 33 (1713) (48) (1761)
    (by decide) (by decide) (by decide) (RRow1584part1) (by decide)
theorem RRow1584 : checkR 1584 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1584part0]
  decide
theorem ARow1584part2 : blocks rTable aTable 1584 1520 114 = (615 : Int) := by
  exact blocks_piece rTable aTable 1584 1520 114 13 1585 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1584 1507 1585 (by decide)) (by decide)
theorem ARow1584part1 : blocks rTable aTable 1584 1552 34 = (276 : Int) := by
  exact blocks_piece rTable aTable 1584 1552 34 32 114 (-339) (615) (276)
    (by decide) (by decide) (by decide) (ARow1584part2) (by decide)
theorem ARow1584part0 : blocks rTable aTable 1584 1584 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 1584 1584 2 32 34 (-183) (276) (93)
    (by decide) (by decide) (by decide) (ARow1584part1) (by decide)
theorem ARow1584 : checkA 1584 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1584 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1584part0]
  decide
theorem RRow1580part2 : blocks chiPrefix (fun q => (q : Int)) 1580 1516 106 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1580 1516 106 14 1581 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1580 1502 1581 (by decide)) (by decide)
theorem RRow1580part1 : blocks chiPrefix (fun q => (q : Int)) 1580 1548 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1580 1548 33 32 106 (49) (0) (49)
    (by decide) (by decide) (by decide) (RRow1580part2) (by decide)
theorem RRow1580part0 : blocks chiPrefix (fun q => (q : Int)) 1580 1580 1 = (1755 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1580 1580 1 32 33 (1706) (49) (1755)
    (by decide) (by decide) (by decide) (RRow1580part1) (by decide)
theorem RRow1580 : checkR 1580 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1580part0]
  decide
theorem ARow1580part2 : blocks rTable aTable 1580 1516 113 = (621 : Int) := by
  exact blocks_piece rTable aTable 1580 1516 113 13 1581 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1580 1503 1581 (by decide)) (by decide)
theorem ARow1580part1 : blocks rTable aTable 1580 1548 34 = (262 : Int) := by
  exact blocks_piece rTable aTable 1580 1548 34 32 113 (-359) (621) (262)
    (by decide) (by decide) (by decide) (ARow1580part2) (by decide)
theorem ARow1580part0 : blocks rTable aTable 1580 1580 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 1580 1580 2 32 34 (-175) (262) (87)
    (by decide) (by decide) (by decide) (ARow1580part1) (by decide)
theorem ARow1580 : checkA 1580 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1580 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1580part0]
  decide
theorem RRow1577part2 : blocks chiPrefix (fun q => (q : Int)) 1577 1513 106 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1577 1513 106 14 1578 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1577 1499 1578 (by decide)) (by decide)
theorem RRow1577part1 : blocks chiPrefix (fun q => (q : Int)) 1577 1545 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1577 1545 33 32 106 (50) (0) (50)
    (by decide) (by decide) (by decide) (RRow1577part2) (by decide)
theorem RRow1577part0 : blocks chiPrefix (fun q => (q : Int)) 1577 1577 1 = (1753 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1577 1577 1 32 33 (1703) (50) (1753)
    (by decide) (by decide) (by decide) (RRow1577part1) (by decide)
theorem RRow1577 : checkR 1577 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1577part0]
  decide
theorem ARow1577part2 : blocks rTable aTable 1577 1513 113 = (619 : Int) := by
  exact blocks_piece rTable aTable 1577 1513 113 13 1578 (619) (0) (619)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1577 1500 1578 (by decide)) (by decide)
theorem ARow1577part1 : blocks rTable aTable 1577 1545 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1577 1545 34 32 113 (-359) (619) (260)
    (by decide) (by decide) (by decide) (ARow1577part2) (by decide)
theorem ARow1577part0 : blocks rTable aTable 1577 1577 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1577 1577 2 32 34 (-175) (260) (85)
    (by decide) (by decide) (by decide) (ARow1577part1) (by decide)
theorem ARow1577 : checkA 1577 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1577 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1577part0]
  decide
theorem RRow1574part2 : blocks chiPrefix (fun q => (q : Int)) 1574 1510 105 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1574 1510 105 14 1575 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1574 1496 1575 (by decide)) (by decide)
theorem RRow1574part1 : blocks chiPrefix (fun q => (q : Int)) 1574 1542 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1574 1542 33 32 105 (34) (15) (49)
    (by decide) (by decide) (by decide) (RRow1574part2) (by decide)
theorem RRow1574part0 : blocks chiPrefix (fun q => (q : Int)) 1574 1574 1 = (1749 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1574 1574 1 32 33 (1700) (49) (1749)
    (by decide) (by decide) (by decide) (RRow1574part1) (by decide)
theorem RRow1574 : checkR 1574 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1574part0]
  decide
theorem ARow1574part2 : blocks rTable aTable 1574 1510 113 = (615 : Int) := by
  exact blocks_piece rTable aTable 1574 1510 113 13 1575 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1574 1497 1575 (by decide)) (by decide)
theorem ARow1574part1 : blocks rTable aTable 1574 1542 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1574 1542 34 32 113 (-355) (615) (260)
    (by decide) (by decide) (by decide) (ARow1574part2) (by decide)
theorem ARow1574part0 : blocks rTable aTable 1574 1574 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 1574 1574 2 32 34 (-171) (260) (89)
    (by decide) (by decide) (by decide) (ARow1574part1) (by decide)
theorem ARow1574 : checkA 1574 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1574 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1574part0]
  decide
theorem RRow1571part2 : blocks chiPrefix (fun q => (q : Int)) 1571 1507 105 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1571 1507 105 14 1572 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1571 1493 1572 (by decide)) (by decide)
theorem RRow1571part1 : blocks chiPrefix (fun q => (q : Int)) 1571 1539 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1571 1539 33 32 105 (34) (13) (47)
    (by decide) (by decide) (by decide) (RRow1571part2) (by decide)
theorem RRow1571part0 : blocks chiPrefix (fun q => (q : Int)) 1571 1571 1 = (1743 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1571 1571 1 32 33 (1696) (47) (1743)
    (by decide) (by decide) (by decide) (RRow1571part1) (by decide)
theorem RRow1571 : checkR 1571 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1571part0]
  decide
theorem ARow1571part2 : blocks rTable aTable 1571 1507 113 = (615 : Int) := by
  exact blocks_piece rTable aTable 1571 1507 113 13 1572 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1571 1494 1572 (by decide)) (by decide)
theorem ARow1571part1 : blocks rTable aTable 1571 1539 34 = (260 : Int) := by
  exact blocks_piece rTable aTable 1571 1539 34 32 113 (-355) (615) (260)
    (by decide) (by decide) (by decide) (ARow1571part2) (by decide)
theorem ARow1571part0 : blocks rTable aTable 1571 1571 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 1571 1571 2 32 34 (-165) (260) (95)
    (by decide) (by decide) (by decide) (ARow1571part1) (by decide)
theorem ARow1571 : checkA 1571 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1571 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1571part0]
  decide
theorem RHigh30single0 : (List.range' 481 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1620 && true) = true
  simp only [RRow1620, Bool.true_and]
theorem RHigh30prefix0 : (List.range' 481 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh30single0
theorem RHigh30single1 : (List.range' 482 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1617 && true) = true
  simp only [RRow1617, Bool.true_and]
theorem RHigh30prefix1 : (List.range' 481 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 1 1 RHigh30prefix0 RHigh30single1
theorem RHigh30single2 : (List.range' 483 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1613 && true) = true
  simp only [RRow1613, Bool.true_and]
theorem RHigh30prefix2 : (List.range' 481 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 2 1 RHigh30prefix1 RHigh30single2
theorem RHigh30single3 : (List.range' 484 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1610 && true) = true
  simp only [RRow1610, Bool.true_and]
theorem RHigh30prefix3 : (List.range' 481 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 3 1 RHigh30prefix2 RHigh30single3
theorem RHigh30single4 : (List.range' 485 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1607 && true) = true
  simp only [RRow1607, Bool.true_and]
theorem RHigh30prefix4 : (List.range' 481 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 4 1 RHigh30prefix3 RHigh30single4
theorem RHigh30single5 : (List.range' 486 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1603 && true) = true
  simp only [RRow1603, Bool.true_and]
theorem RHigh30prefix5 : (List.range' 481 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 5 1 RHigh30prefix4 RHigh30single5
theorem RHigh30single6 : (List.range' 487 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1600 && true) = true
  simp only [RRow1600, Bool.true_and]
theorem RHigh30prefix6 : (List.range' 481 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 6 1 RHigh30prefix5 RHigh30single6
theorem RHigh30single7 : (List.range' 488 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1597 && true) = true
  simp only [RRow1597, Bool.true_and]
theorem RHigh30prefix7 : (List.range' 481 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 7 1 RHigh30prefix6 RHigh30single7
theorem RHigh30single8 : (List.range' 489 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1593 && true) = true
  simp only [RRow1593, Bool.true_and]
theorem RHigh30prefix8 : (List.range' 481 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 8 1 RHigh30prefix7 RHigh30single8
theorem RHigh30single9 : (List.range' 490 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1590 && true) = true
  simp only [RRow1590, Bool.true_and]
theorem RHigh30prefix9 : (List.range' 481 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 9 1 RHigh30prefix8 RHigh30single9
theorem RHigh30single10 : (List.range' 491 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1587 && true) = true
  simp only [RRow1587, Bool.true_and]
theorem RHigh30prefix10 : (List.range' 481 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 10 1 RHigh30prefix9 RHigh30single10
theorem RHigh30single11 : (List.range' 492 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1584 && true) = true
  simp only [RRow1584, Bool.true_and]
theorem RHigh30prefix11 : (List.range' 481 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 11 1 RHigh30prefix10 RHigh30single11
theorem RHigh30single12 : (List.range' 493 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1580 && true) = true
  simp only [RRow1580, Bool.true_and]
theorem RHigh30prefix12 : (List.range' 481 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 12 1 RHigh30prefix11 RHigh30single12
theorem RHigh30single13 : (List.range' 494 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1577 && true) = true
  simp only [RRow1577, Bool.true_and]
theorem RHigh30prefix13 : (List.range' 481 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 13 1 RHigh30prefix12 RHigh30single13
theorem RHigh30single14 : (List.range' 495 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1574 && true) = true
  simp only [RRow1574, Bool.true_and]
theorem RHigh30prefix14 : (List.range' 481 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 14 1 RHigh30prefix13 RHigh30single14
theorem RHigh30single15 : (List.range' 496 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1571 && true) = true
  simp only [RRow1571, Bool.true_and]
theorem RHigh30prefix15 : (List.range' 481 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 481 15 1 RHigh30prefix14 RHigh30single15
theorem RHigh30 : (List.range' 481 16).all (fun k => checkR (limit/k)) = true := RHigh30prefix15
theorem AHigh30single0 : (List.range' 481 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1620 && true) = true
  simp only [ARow1620, Bool.true_and]
theorem AHigh30prefix0 : (List.range' 481 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh30single0
theorem AHigh30single1 : (List.range' 482 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1617 && true) = true
  simp only [ARow1617, Bool.true_and]
theorem AHigh30prefix1 : (List.range' 481 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 1 1 AHigh30prefix0 AHigh30single1
theorem AHigh30single2 : (List.range' 483 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1613 && true) = true
  simp only [ARow1613, Bool.true_and]
theorem AHigh30prefix2 : (List.range' 481 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 2 1 AHigh30prefix1 AHigh30single2
theorem AHigh30single3 : (List.range' 484 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1610 && true) = true
  simp only [ARow1610, Bool.true_and]
theorem AHigh30prefix3 : (List.range' 481 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 3 1 AHigh30prefix2 AHigh30single3
theorem AHigh30single4 : (List.range' 485 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1607 && true) = true
  simp only [ARow1607, Bool.true_and]
theorem AHigh30prefix4 : (List.range' 481 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 4 1 AHigh30prefix3 AHigh30single4
theorem AHigh30single5 : (List.range' 486 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1603 && true) = true
  simp only [ARow1603, Bool.true_and]
theorem AHigh30prefix5 : (List.range' 481 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 5 1 AHigh30prefix4 AHigh30single5
theorem AHigh30single6 : (List.range' 487 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1600 && true) = true
  simp only [ARow1600, Bool.true_and]
theorem AHigh30prefix6 : (List.range' 481 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 6 1 AHigh30prefix5 AHigh30single6
theorem AHigh30single7 : (List.range' 488 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1597 && true) = true
  simp only [ARow1597, Bool.true_and]
theorem AHigh30prefix7 : (List.range' 481 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 7 1 AHigh30prefix6 AHigh30single7
theorem AHigh30single8 : (List.range' 489 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1593 && true) = true
  simp only [ARow1593, Bool.true_and]
theorem AHigh30prefix8 : (List.range' 481 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 8 1 AHigh30prefix7 AHigh30single8
theorem AHigh30single9 : (List.range' 490 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1590 && true) = true
  simp only [ARow1590, Bool.true_and]
theorem AHigh30prefix9 : (List.range' 481 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 9 1 AHigh30prefix8 AHigh30single9
theorem AHigh30single10 : (List.range' 491 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1587 && true) = true
  simp only [ARow1587, Bool.true_and]
theorem AHigh30prefix10 : (List.range' 481 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 10 1 AHigh30prefix9 AHigh30single10
theorem AHigh30single11 : (List.range' 492 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1584 && true) = true
  simp only [ARow1584, Bool.true_and]
theorem AHigh30prefix11 : (List.range' 481 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 11 1 AHigh30prefix10 AHigh30single11
theorem AHigh30single12 : (List.range' 493 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1580 && true) = true
  simp only [ARow1580, Bool.true_and]
theorem AHigh30prefix12 : (List.range' 481 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 12 1 AHigh30prefix11 AHigh30single12
theorem AHigh30single13 : (List.range' 494 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1577 && true) = true
  simp only [ARow1577, Bool.true_and]
theorem AHigh30prefix13 : (List.range' 481 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 13 1 AHigh30prefix12 AHigh30single13
theorem AHigh30single14 : (List.range' 495 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1574 && true) = true
  simp only [ARow1574, Bool.true_and]
theorem AHigh30prefix14 : (List.range' 481 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 14 1 AHigh30prefix13 AHigh30single14
theorem AHigh30single15 : (List.range' 496 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1571 && true) = true
  simp only [ARow1571, Bool.true_and]
theorem AHigh30prefix15 : (List.range' 481 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 481 15 1 AHigh30prefix14 AHigh30single15
theorem AHigh30 : (List.range' 481 16).all (fun k => checkA (limit/k)) = true := AHigh30prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1676part2 : blocks chiPrefix (fun q => (q : Int)) 1676 1612 99 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1676 1612 99 16 1677 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1676 1596 1677 (by decide)) (by decide)
theorem RRow1676part1 : blocks chiPrefix (fun q => (q : Int)) 1676 1644 33 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1676 1644 33 32 99 (50) (-6) (44)
    (by decide) (by decide) (by decide) (RRow1676part2) (by decide)
theorem RRow1676part0 : blocks chiPrefix (fun q => (q : Int)) 1676 1676 1 = (1856 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1676 1676 1 32 33 (1812) (44) (1856)
    (by decide) (by decide) (by decide) (RRow1676part1) (by decide)
theorem RRow1676 : checkR 1676 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1676part0]
  decide
theorem ARow1676part2 : blocks rTable aTable 1676 1612 105 = (625 : Int) := by
  exact blocks_piece rTable aTable 1676 1612 105 15 1677 (625) (0) (625)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1676 1597 1677 (by decide)) (by decide)
theorem ARow1676part1 : blocks rTable aTable 1676 1644 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1676 1644 34 32 105 (-342) (625) (283)
    (by decide) (by decide) (by decide) (ARow1676part2) (by decide)
theorem ARow1676part0 : blocks rTable aTable 1676 1676 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 1676 1676 2 32 34 (-183) (283) (100)
    (by decide) (by decide) (by decide) (ARow1676part1) (by decide)
theorem ARow1676 : checkA 1676 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1676 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1676part0]
  decide
theorem RRow1672part2 : blocks chiPrefix (fun q => (q : Int)) 1672 1608 99 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1672 1608 99 16 1673 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1672 1592 1673 (by decide)) (by decide)
theorem RRow1672part1 : blocks chiPrefix (fun q => (q : Int)) 1672 1640 33 = (45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1672 1640 33 32 99 (50) (-5) (45)
    (by decide) (by decide) (by decide) (RRow1672part2) (by decide)
theorem RRow1672part0 : blocks chiPrefix (fun q => (q : Int)) 1672 1672 1 = (1852 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1672 1672 1 32 33 (1807) (45) (1852)
    (by decide) (by decide) (by decide) (RRow1672part1) (by decide)
theorem RRow1672 : checkR 1672 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1672part0]
  decide
theorem ARow1672part2 : blocks rTable aTable 1672 1608 105 = (621 : Int) := by
  exact blocks_piece rTable aTable 1672 1608 105 15 1673 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1672 1593 1673 (by decide)) (by decide)
theorem ARow1672part1 : blocks rTable aTable 1672 1640 34 = (281 : Int) := by
  exact blocks_piece rTable aTable 1672 1640 34 32 105 (-340) (621) (281)
    (by decide) (by decide) (by decide) (ARow1672part2) (by decide)
theorem ARow1672part0 : blocks rTable aTable 1672 1672 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 1672 1672 2 32 34 (-181) (281) (100)
    (by decide) (by decide) (by decide) (ARow1672part1) (by decide)
theorem ARow1672 : checkA 1672 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1672 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1672part0]
  decide
theorem RRow1668part2 : blocks chiPrefix (fun q => (q : Int)) 1668 1604 99 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1668 1604 99 16 1669 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1668 1588 1669 (by decide)) (by decide)
theorem RRow1668part1 : blocks chiPrefix (fun q => (q : Int)) 1668 1636 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1668 1636 33 32 99 (50) (-3) (47)
    (by decide) (by decide) (by decide) (RRow1668part2) (by decide)
theorem RRow1668part0 : blocks chiPrefix (fun q => (q : Int)) 1668 1668 1 = (1848 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1668 1668 1 32 33 (1801) (47) (1848)
    (by decide) (by decide) (by decide) (RRow1668part1) (by decide)
theorem RRow1668 : checkR 1668 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1668part0]
  decide
theorem ARow1668part2 : blocks rTable aTable 1668 1604 105 = (625 : Int) := by
  exact blocks_piece rTable aTable 1668 1604 105 15 1669 (625) (0) (625)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1668 1589 1669 (by decide)) (by decide)
theorem ARow1668part1 : blocks rTable aTable 1668 1636 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1668 1636 34 32 105 (-340) (625) (285)
    (by decide) (by decide) (by decide) (ARow1668part2) (by decide)
theorem ARow1668part0 : blocks rTable aTable 1668 1668 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1668 1668 2 32 34 (-189) (285) (96)
    (by decide) (by decide) (by decide) (ARow1668part1) (by decide)
theorem ARow1668 : checkA 1668 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1668 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1668part0]
  decide
theorem RRow1665part2 : blocks chiPrefix (fun q => (q : Int)) 1665 1601 98 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1665 1601 98 16 1666 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1665 1585 1666 (by decide)) (by decide)
theorem RRow1665part1 : blocks chiPrefix (fun q => (q : Int)) 1665 1633 33 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1665 1633 33 32 98 (49) (-6) (43)
    (by decide) (by decide) (by decide) (RRow1665part2) (by decide)
theorem RRow1665part0 : blocks chiPrefix (fun q => (q : Int)) 1665 1665 1 = (1840 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1665 1665 1 32 33 (1797) (43) (1840)
    (by decide) (by decide) (by decide) (RRow1665part1) (by decide)
theorem RRow1665 : checkR 1665 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1665part0]
  decide
theorem ARow1665part2 : blocks rTable aTable 1665 1601 105 = (623 : Int) := by
  exact blocks_piece rTable aTable 1665 1601 105 15 1666 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1665 1586 1666 (by decide)) (by decide)
theorem ARow1665part1 : blocks rTable aTable 1665 1633 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1665 1633 34 32 105 (-338) (623) (285)
    (by decide) (by decide) (by decide) (ARow1665part2) (by decide)
theorem ARow1665part0 : blocks rTable aTable 1665 1665 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1665 1665 2 32 34 (-189) (285) (96)
    (by decide) (by decide) (by decide) (ARow1665part1) (by decide)
theorem ARow1665 : checkA 1665 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1665 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1665part0]
  decide
theorem RRow1661part2 : blocks chiPrefix (fun q => (q : Int)) 1661 1597 98 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1661 1597 98 16 1662 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1661 1581 1662 (by decide)) (by decide)
theorem RRow1661part1 : blocks chiPrefix (fun q => (q : Int)) 1661 1629 33 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1661 1629 33 32 98 (51) (-4) (47)
    (by decide) (by decide) (by decide) (RRow1661part2) (by decide)
theorem RRow1661part0 : blocks chiPrefix (fun q => (q : Int)) 1661 1661 1 = (1840 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1661 1661 1 32 33 (1793) (47) (1840)
    (by decide) (by decide) (by decide) (RRow1661part1) (by decide)
theorem RRow1661 : checkR 1661 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1661part0]
  decide
theorem ARow1661part2 : blocks rTable aTable 1661 1597 104 = (623 : Int) := by
  exact blocks_piece rTable aTable 1661 1597 104 15 1662 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1661 1582 1662 (by decide)) (by decide)
theorem ARow1661part1 : blocks rTable aTable 1661 1629 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1661 1629 34 32 104 (-338) (623) (285)
    (by decide) (by decide) (by decide) (ARow1661part2) (by decide)
theorem ARow1661part0 : blocks rTable aTable 1661 1661 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1661 1661 2 32 34 (-189) (285) (96)
    (by decide) (by decide) (by decide) (ARow1661part1) (by decide)
theorem ARow1661 : checkA 1661 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1661 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1661part0]
  decide
theorem RRow1658part2 : blocks chiPrefix (fun q => (q : Int)) 1658 1594 98 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1658 1594 98 16 1659 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1658 1578 1659 (by decide)) (by decide)
theorem RRow1658part1 : blocks chiPrefix (fun q => (q : Int)) 1658 1626 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1658 1626 33 32 98 (51) (-2) (49)
    (by decide) (by decide) (by decide) (RRow1658part2) (by decide)
theorem RRow1658part0 : blocks chiPrefix (fun q => (q : Int)) 1658 1658 1 = (1840 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1658 1658 1 32 33 (1791) (49) (1840)
    (by decide) (by decide) (by decide) (RRow1658part1) (by decide)
theorem RRow1658 : checkR 1658 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1658part0]
  decide
theorem ARow1658part2 : blocks rTable aTable 1658 1594 104 = (623 : Int) := by
  exact blocks_piece rTable aTable 1658 1594 104 15 1659 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1658 1579 1659 (by decide)) (by decide)
theorem ARow1658part1 : blocks rTable aTable 1658 1626 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1658 1626 34 32 104 (-338) (623) (285)
    (by decide) (by decide) (by decide) (ARow1658part2) (by decide)
theorem ARow1658part0 : blocks rTable aTable 1658 1658 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1658 1658 2 32 34 (-189) (285) (96)
    (by decide) (by decide) (by decide) (ARow1658part1) (by decide)
theorem ARow1658 : checkA 1658 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1658 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1658part0]
  decide
theorem RRow1654part2 : blocks chiPrefix (fun q => (q : Int)) 1654 1590 98 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1654 1590 98 16 1655 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1654 1574 1655 (by decide)) (by decide)
theorem RRow1654part1 : blocks chiPrefix (fun q => (q : Int)) 1654 1622 33 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1654 1622 33 32 98 (52) (-1) (51)
    (by decide) (by decide) (by decide) (RRow1654part2) (by decide)
theorem RRow1654part0 : blocks chiPrefix (fun q => (q : Int)) 1654 1654 1 = (1838 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1654 1654 1 32 33 (1787) (51) (1838)
    (by decide) (by decide) (by decide) (RRow1654part1) (by decide)
theorem RRow1654 : checkR 1654 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1654part0]
  decide
theorem ARow1654part2 : blocks rTable aTable 1654 1590 104 = (621 : Int) := by
  exact blocks_piece rTable aTable 1654 1590 104 15 1655 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1654 1575 1655 (by decide)) (by decide)
theorem ARow1654part1 : blocks rTable aTable 1654 1622 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1654 1622 34 32 104 (-338) (621) (283)
    (by decide) (by decide) (by decide) (ARow1654part2) (by decide)
theorem ARow1654part0 : blocks rTable aTable 1654 1654 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 1654 1654 2 32 34 (-189) (283) (94)
    (by decide) (by decide) (by decide) (ARow1654part1) (by decide)
theorem ARow1654 : checkA 1654 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1654 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1654part0]
  decide
theorem RRow1651part2 : blocks chiPrefix (fun q => (q : Int)) 1651 1587 98 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1651 1587 98 16 1652 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1651 1571 1652 (by decide)) (by decide)
theorem RRow1651part1 : blocks chiPrefix (fun q => (q : Int)) 1651 1619 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1651 1619 33 32 98 (51) (1) (52)
    (by decide) (by decide) (by decide) (RRow1651part2) (by decide)
theorem RRow1651part0 : blocks chiPrefix (fun q => (q : Int)) 1651 1651 1 = (1836 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1651 1651 1 32 33 (1784) (52) (1836)
    (by decide) (by decide) (by decide) (RRow1651part1) (by decide)
theorem RRow1651 : checkR 1651 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1651part0]
  decide
theorem ARow1651part2 : blocks rTable aTable 1651 1587 104 = (621 : Int) := by
  exact blocks_piece rTable aTable 1651 1587 104 15 1652 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1651 1572 1652 (by decide)) (by decide)
theorem ARow1651part1 : blocks rTable aTable 1651 1619 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1651 1619 34 32 104 (-338) (621) (283)
    (by decide) (by decide) (by decide) (ARow1651part2) (by decide)
theorem ARow1651part0 : blocks rTable aTable 1651 1651 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 1651 1651 2 32 34 (-187) (283) (96)
    (by decide) (by decide) (by decide) (ARow1651part1) (by decide)
theorem ARow1651 : checkA 1651 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1651 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1651part0]
  decide
theorem RRow1647part2 : blocks chiPrefix (fun q => (q : Int)) 1647 1583 97 = (16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1647 1583 97 16 1648 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1647 1567 1648 (by decide)) (by decide)
theorem RRow1647part1 : blocks chiPrefix (fun q => (q : Int)) 1647 1615 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1647 1615 33 32 97 (33) (16) (49)
    (by decide) (by decide) (by decide) (RRow1647part2) (by decide)
theorem RRow1647part0 : blocks chiPrefix (fun q => (q : Int)) 1647 1647 1 = (1828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1647 1647 1 32 33 (1779) (49) (1828)
    (by decide) (by decide) (by decide) (RRow1647part1) (by decide)
theorem RRow1647 : checkR 1647 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1647part0]
  decide
theorem ARow1647part2 : blocks rTable aTable 1647 1583 103 = (621 : Int) := by
  exact blocks_piece rTable aTable 1647 1583 103 15 1648 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1647 1568 1648 (by decide)) (by decide)
theorem ARow1647part1 : blocks rTable aTable 1647 1615 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1647 1615 34 32 103 (-338) (621) (283)
    (by decide) (by decide) (by decide) (ARow1647part2) (by decide)
theorem ARow1647part0 : blocks rTable aTable 1647 1647 2 = (104 : Int) := by
  exact blocks_piece rTable aTable 1647 1647 2 32 34 (-179) (283) (104)
    (by decide) (by decide) (by decide) (ARow1647part1) (by decide)
theorem ARow1647 : checkA 1647 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1647 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1647part0]
  decide
theorem RRow1644part2 : blocks chiPrefix (fun q => (q : Int)) 1644 1580 97 = (19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1644 1580 97 16 1645 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1644 1564 1645 (by decide)) (by decide)
theorem RRow1644part1 : blocks chiPrefix (fun q => (q : Int)) 1644 1612 33 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1644 1612 33 32 97 (34) (19) (53)
    (by decide) (by decide) (by decide) (RRow1644part2) (by decide)
theorem RRow1644part0 : blocks chiPrefix (fun q => (q : Int)) 1644 1644 1 = (1828 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1644 1644 1 32 33 (1775) (53) (1828)
    (by decide) (by decide) (by decide) (RRow1644part1) (by decide)
theorem RRow1644 : checkR 1644 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1644part0]
  decide
theorem ARow1644part2 : blocks rTable aTable 1644 1580 103 = (621 : Int) := by
  exact blocks_piece rTable aTable 1644 1580 103 15 1645 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1644 1565 1645 (by decide)) (by decide)
theorem ARow1644part1 : blocks rTable aTable 1644 1612 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1644 1612 34 32 103 (-338) (621) (283)
    (by decide) (by decide) (by decide) (ARow1644part2) (by decide)
theorem ARow1644part0 : blocks rTable aTable 1644 1644 2 = (104 : Int) := by
  exact blocks_piece rTable aTable 1644 1644 2 32 34 (-179) (283) (104)
    (by decide) (by decide) (by decide) (ARow1644part1) (by decide)
theorem ARow1644 : checkA 1644 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1644 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1644part0]
  decide
theorem RRow1640part2 : blocks chiPrefix (fun q => (q : Int)) 1640 1576 97 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1640 1576 97 16 1641 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1640 1560 1641 (by decide)) (by decide)
theorem RRow1640part1 : blocks chiPrefix (fun q => (q : Int)) 1640 1608 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1640 1608 33 32 97 (35) (15) (50)
    (by decide) (by decide) (by decide) (RRow1640part2) (by decide)
theorem RRow1640part0 : blocks chiPrefix (fun q => (q : Int)) 1640 1640 1 = (1820 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1640 1640 1 32 33 (1770) (50) (1820)
    (by decide) (by decide) (by decide) (RRow1640part1) (by decide)
theorem RRow1640 : checkR 1640 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1640part0]
  decide
theorem ARow1640part2 : blocks rTable aTable 1640 1576 103 = (621 : Int) := by
  exact blocks_piece rTable aTable 1640 1576 103 15 1641 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1640 1561 1641 (by decide)) (by decide)
theorem ARow1640part1 : blocks rTable aTable 1640 1608 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1640 1608 34 32 103 (-338) (621) (283)
    (by decide) (by decide) (by decide) (ARow1640part2) (by decide)
theorem ARow1640part0 : blocks rTable aTable 1640 1640 2 = (112 : Int) := by
  exact blocks_piece rTable aTable 1640 1640 2 32 34 (-171) (283) (112)
    (by decide) (by decide) (by decide) (ARow1640part1) (by decide)
theorem ARow1640 : checkA 1640 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1640 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1640part0]
  decide
theorem RRow1637part2 : blocks chiPrefix (fun q => (q : Int)) 1637 1573 103 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1637 1573 103 15 1638 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1637 1558 1638 (by decide)) (by decide)
theorem RRow1637part1 : blocks chiPrefix (fun q => (q : Int)) 1637 1605 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1637 1605 33 32 103 (51) (1) (52)
    (by decide) (by decide) (by decide) (RRow1637part2) (by decide)
theorem RRow1637part0 : blocks chiPrefix (fun q => (q : Int)) 1637 1637 1 = (1820 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1637 1637 1 32 33 (1768) (52) (1820)
    (by decide) (by decide) (by decide) (RRow1637part1) (by decide)
theorem RRow1637 : checkR 1637 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1637part0]
  decide
theorem ARow1637part2 : blocks rTable aTable 1637 1573 110 = (627 : Int) := by
  exact blocks_piece rTable aTable 1637 1573 110 14 1638 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1637 1559 1638 (by decide)) (by decide)
theorem ARow1637part1 : blocks rTable aTable 1637 1605 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1637 1605 34 32 110 (-344) (627) (283)
    (by decide) (by decide) (by decide) (ARow1637part2) (by decide)
theorem ARow1637part0 : blocks rTable aTable 1637 1637 2 = (112 : Int) := by
  exact blocks_piece rTable aTable 1637 1637 2 32 34 (-171) (283) (112)
    (by decide) (by decide) (by decide) (ARow1637part1) (by decide)
theorem ARow1637 : checkA 1637 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1637 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1637part0]
  decide
theorem RRow1633part2 : blocks chiPrefix (fun q => (q : Int)) 1633 1569 103 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1633 1569 103 15 1634 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1633 1554 1634 (by decide)) (by decide)
theorem RRow1633part1 : blocks chiPrefix (fun q => (q : Int)) 1633 1601 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1633 1601 33 32 103 (50) (0) (50)
    (by decide) (by decide) (by decide) (RRow1633part2) (by decide)
theorem RRow1633part0 : blocks chiPrefix (fun q => (q : Int)) 1633 1633 1 = (1814 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1633 1633 1 32 33 (1764) (50) (1814)
    (by decide) (by decide) (by decide) (RRow1633part1) (by decide)
theorem RRow1633 : checkR 1633 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1633part0]
  decide
theorem ARow1633part2 : blocks rTable aTable 1633 1569 109 = (625 : Int) := by
  exact blocks_piece rTable aTable 1633 1569 109 14 1634 (625) (0) (625)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1633 1555 1634 (by decide)) (by decide)
theorem ARow1633part1 : blocks rTable aTable 1633 1601 34 = (285 : Int) := by
  exact blocks_piece rTable aTable 1633 1601 34 32 109 (-340) (625) (285)
    (by decide) (by decide) (by decide) (ARow1633part2) (by decide)
theorem ARow1633part0 : blocks rTable aTable 1633 1633 2 = (106 : Int) := by
  exact blocks_piece rTable aTable 1633 1633 2 32 34 (-179) (285) (106)
    (by decide) (by decide) (by decide) (ARow1633part1) (by decide)
theorem ARow1633 : checkA 1633 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1633 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1633part0]
  decide
theorem RRow1630part2 : blocks chiPrefix (fun q => (q : Int)) 1630 1566 102 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1630 1566 102 15 1631 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1630 1551 1631 (by decide)) (by decide)
theorem RRow1630part1 : blocks chiPrefix (fun q => (q : Int)) 1630 1598 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1630 1598 33 32 102 (50) (-1) (49)
    (by decide) (by decide) (by decide) (RRow1630part2) (by decide)
theorem RRow1630part0 : blocks chiPrefix (fun q => (q : Int)) 1630 1630 1 = (1810 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1630 1630 1 32 33 (1761) (49) (1810)
    (by decide) (by decide) (by decide) (RRow1630part1) (by decide)
theorem RRow1630 : checkR 1630 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1630part0]
  decide
theorem ARow1630part2 : blocks rTable aTable 1630 1566 109 = (629 : Int) := by
  exact blocks_piece rTable aTable 1630 1566 109 14 1631 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1630 1552 1631 (by decide)) (by decide)
theorem ARow1630part1 : blocks rTable aTable 1630 1598 34 = (289 : Int) := by
  exact blocks_piece rTable aTable 1630 1598 34 32 109 (-340) (629) (289)
    (by decide) (by decide) (by decide) (ARow1630part2) (by decide)
theorem ARow1630part0 : blocks rTable aTable 1630 1630 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1630 1630 2 32 34 (-187) (289) (102)
    (by decide) (by decide) (by decide) (ARow1630part1) (by decide)
theorem ARow1630 : checkA 1630 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1630 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1630part0]
  decide
theorem RRow1627part2 : blocks chiPrefix (fun q => (q : Int)) 1627 1563 102 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1627 1563 102 15 1628 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1627 1548 1628 (by decide)) (by decide)
theorem RRow1627part1 : blocks chiPrefix (fun q => (q : Int)) 1627 1595 33 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1627 1595 33 32 102 (51) (3) (54)
    (by decide) (by decide) (by decide) (RRow1627part2) (by decide)
theorem RRow1627part0 : blocks chiPrefix (fun q => (q : Int)) 1627 1627 1 = (1810 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1627 1627 1 32 33 (1756) (54) (1810)
    (by decide) (by decide) (by decide) (RRow1627part1) (by decide)
theorem RRow1627 : checkR 1627 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1627part0]
  decide
theorem ARow1627part2 : blocks rTable aTable 1627 1563 109 = (629 : Int) := by
  exact blocks_piece rTable aTable 1627 1563 109 14 1628 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1627 1549 1628 (by decide)) (by decide)
theorem ARow1627part1 : blocks rTable aTable 1627 1595 34 = (289 : Int) := by
  exact blocks_piece rTable aTable 1627 1595 34 32 109 (-340) (629) (289)
    (by decide) (by decide) (by decide) (ARow1627part2) (by decide)
theorem ARow1627part0 : blocks rTable aTable 1627 1627 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 1627 1627 2 32 34 (-187) (289) (102)
    (by decide) (by decide) (by decide) (ARow1627part1) (by decide)
theorem ARow1627 : checkA 1627 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1627 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1627part0]
  decide
theorem RRow1623part2 : blocks chiPrefix (fun q => (q : Int)) 1623 1559 102 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1623 1559 102 15 1624 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1623 1544 1624 (by decide)) (by decide)
theorem RRow1623part1 : blocks chiPrefix (fun q => (q : Int)) 1623 1591 33 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1623 1591 33 32 102 (50) (4) (54)
    (by decide) (by decide) (by decide) (RRow1623part2) (by decide)
theorem RRow1623part0 : blocks chiPrefix (fun q => (q : Int)) 1623 1623 1 = (1808 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1623 1623 1 32 33 (1754) (54) (1808)
    (by decide) (by decide) (by decide) (RRow1623part1) (by decide)
theorem RRow1623 : checkR 1623 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1623part0]
  decide
theorem ARow1623part2 : blocks rTable aTable 1623 1559 109 = (627 : Int) := by
  exact blocks_piece rTable aTable 1623 1559 109 14 1624 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1623 1545 1624 (by decide)) (by decide)
theorem ARow1623part1 : blocks rTable aTable 1623 1591 34 = (287 : Int) := by
  exact blocks_piece rTable aTable 1623 1591 34 32 109 (-340) (627) (287)
    (by decide) (by decide) (by decide) (ARow1623part2) (by decide)
theorem ARow1623part0 : blocks rTable aTable 1623 1623 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 1623 1623 2 32 34 (-187) (287) (100)
    (by decide) (by decide) (by decide) (ARow1623part1) (by decide)
theorem ARow1623 : checkA 1623 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1623 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1623part0]
  decide
theorem RHigh29single0 : (List.range' 465 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1676 && true) = true
  simp only [RRow1676, Bool.true_and]
theorem RHigh29prefix0 : (List.range' 465 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh29single0
theorem RHigh29single1 : (List.range' 466 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1672 && true) = true
  simp only [RRow1672, Bool.true_and]
theorem RHigh29prefix1 : (List.range' 465 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 1 1 RHigh29prefix0 RHigh29single1
theorem RHigh29single2 : (List.range' 467 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1668 && true) = true
  simp only [RRow1668, Bool.true_and]
theorem RHigh29prefix2 : (List.range' 465 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 2 1 RHigh29prefix1 RHigh29single2
theorem RHigh29single3 : (List.range' 468 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1665 && true) = true
  simp only [RRow1665, Bool.true_and]
theorem RHigh29prefix3 : (List.range' 465 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 3 1 RHigh29prefix2 RHigh29single3
theorem RHigh29single4 : (List.range' 469 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1661 && true) = true
  simp only [RRow1661, Bool.true_and]
theorem RHigh29prefix4 : (List.range' 465 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 4 1 RHigh29prefix3 RHigh29single4
theorem RHigh29single5 : (List.range' 470 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1658 && true) = true
  simp only [RRow1658, Bool.true_and]
theorem RHigh29prefix5 : (List.range' 465 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 5 1 RHigh29prefix4 RHigh29single5
theorem RHigh29single6 : (List.range' 471 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1654 && true) = true
  simp only [RRow1654, Bool.true_and]
theorem RHigh29prefix6 : (List.range' 465 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 6 1 RHigh29prefix5 RHigh29single6
theorem RHigh29single7 : (List.range' 472 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1651 && true) = true
  simp only [RRow1651, Bool.true_and]
theorem RHigh29prefix7 : (List.range' 465 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 7 1 RHigh29prefix6 RHigh29single7
theorem RHigh29single8 : (List.range' 473 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1647 && true) = true
  simp only [RRow1647, Bool.true_and]
theorem RHigh29prefix8 : (List.range' 465 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 8 1 RHigh29prefix7 RHigh29single8
theorem RHigh29single9 : (List.range' 474 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1644 && true) = true
  simp only [RRow1644, Bool.true_and]
theorem RHigh29prefix9 : (List.range' 465 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 9 1 RHigh29prefix8 RHigh29single9
theorem RHigh29single10 : (List.range' 475 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1640 && true) = true
  simp only [RRow1640, Bool.true_and]
theorem RHigh29prefix10 : (List.range' 465 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 10 1 RHigh29prefix9 RHigh29single10
theorem RHigh29single11 : (List.range' 476 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1637 && true) = true
  simp only [RRow1637, Bool.true_and]
theorem RHigh29prefix11 : (List.range' 465 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 11 1 RHigh29prefix10 RHigh29single11
theorem RHigh29single12 : (List.range' 477 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1633 && true) = true
  simp only [RRow1633, Bool.true_and]
theorem RHigh29prefix12 : (List.range' 465 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 12 1 RHigh29prefix11 RHigh29single12
theorem RHigh29single13 : (List.range' 478 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1630 && true) = true
  simp only [RRow1630, Bool.true_and]
theorem RHigh29prefix13 : (List.range' 465 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 13 1 RHigh29prefix12 RHigh29single13
theorem RHigh29single14 : (List.range' 479 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1627 && true) = true
  simp only [RRow1627, Bool.true_and]
theorem RHigh29prefix14 : (List.range' 465 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 14 1 RHigh29prefix13 RHigh29single14
theorem RHigh29single15 : (List.range' 480 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1623 && true) = true
  simp only [RRow1623, Bool.true_and]
theorem RHigh29prefix15 : (List.range' 465 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 465 15 1 RHigh29prefix14 RHigh29single15
theorem RHigh29 : (List.range' 465 16).all (fun k => checkR (limit/k)) = true := RHigh29prefix15
theorem AHigh29single0 : (List.range' 465 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1676 && true) = true
  simp only [ARow1676, Bool.true_and]
theorem AHigh29prefix0 : (List.range' 465 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh29single0
theorem AHigh29single1 : (List.range' 466 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1672 && true) = true
  simp only [ARow1672, Bool.true_and]
theorem AHigh29prefix1 : (List.range' 465 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 1 1 AHigh29prefix0 AHigh29single1
theorem AHigh29single2 : (List.range' 467 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1668 && true) = true
  simp only [ARow1668, Bool.true_and]
theorem AHigh29prefix2 : (List.range' 465 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 2 1 AHigh29prefix1 AHigh29single2
theorem AHigh29single3 : (List.range' 468 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1665 && true) = true
  simp only [ARow1665, Bool.true_and]
theorem AHigh29prefix3 : (List.range' 465 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 3 1 AHigh29prefix2 AHigh29single3
theorem AHigh29single4 : (List.range' 469 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1661 && true) = true
  simp only [ARow1661, Bool.true_and]
theorem AHigh29prefix4 : (List.range' 465 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 4 1 AHigh29prefix3 AHigh29single4
theorem AHigh29single5 : (List.range' 470 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1658 && true) = true
  simp only [ARow1658, Bool.true_and]
theorem AHigh29prefix5 : (List.range' 465 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 5 1 AHigh29prefix4 AHigh29single5
theorem AHigh29single6 : (List.range' 471 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1654 && true) = true
  simp only [ARow1654, Bool.true_and]
theorem AHigh29prefix6 : (List.range' 465 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 6 1 AHigh29prefix5 AHigh29single6
theorem AHigh29single7 : (List.range' 472 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1651 && true) = true
  simp only [ARow1651, Bool.true_and]
theorem AHigh29prefix7 : (List.range' 465 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 7 1 AHigh29prefix6 AHigh29single7
theorem AHigh29single8 : (List.range' 473 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1647 && true) = true
  simp only [ARow1647, Bool.true_and]
theorem AHigh29prefix8 : (List.range' 465 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 8 1 AHigh29prefix7 AHigh29single8
theorem AHigh29single9 : (List.range' 474 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1644 && true) = true
  simp only [ARow1644, Bool.true_and]
theorem AHigh29prefix9 : (List.range' 465 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 9 1 AHigh29prefix8 AHigh29single9
theorem AHigh29single10 : (List.range' 475 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1640 && true) = true
  simp only [ARow1640, Bool.true_and]
theorem AHigh29prefix10 : (List.range' 465 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 10 1 AHigh29prefix9 AHigh29single10
theorem AHigh29single11 : (List.range' 476 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1637 && true) = true
  simp only [ARow1637, Bool.true_and]
theorem AHigh29prefix11 : (List.range' 465 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 11 1 AHigh29prefix10 AHigh29single11
theorem AHigh29single12 : (List.range' 477 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1633 && true) = true
  simp only [ARow1633, Bool.true_and]
theorem AHigh29prefix12 : (List.range' 465 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 12 1 AHigh29prefix11 AHigh29single12
theorem AHigh29single13 : (List.range' 478 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1630 && true) = true
  simp only [ARow1630, Bool.true_and]
theorem AHigh29prefix13 : (List.range' 465 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 13 1 AHigh29prefix12 AHigh29single13
theorem AHigh29single14 : (List.range' 479 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1627 && true) = true
  simp only [ARow1627, Bool.true_and]
theorem AHigh29prefix14 : (List.range' 465 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 14 1 AHigh29prefix13 AHigh29single14
theorem AHigh29single15 : (List.range' 480 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1623 && true) = true
  simp only [ARow1623, Bool.true_and]
theorem AHigh29prefix15 : (List.range' 465 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 465 15 1 AHigh29prefix14 AHigh29single15
theorem AHigh29 : (List.range' 465 16).all (fun k => checkA (limit/k)) = true := AHigh29prefix15
end SunIdealNumeric

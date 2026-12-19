import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1735part2 : blocks chiPrefix (fun q => (q : Int)) 1735 1671 92 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1735 1671 92 18 1736 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1735 1653 1736 (by decide)) (by decide)
theorem RRow1735part1 : blocks chiPrefix (fun q => (q : Int)) 1735 1703 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1735 1703 33 32 92 (74) (-19) (55)
    (by decide) (by decide) (by decide) (RRow1735part2) (by decide)
theorem RRow1735part0 : blocks chiPrefix (fun q => (q : Int)) 1735 1735 1 = (1930 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1735 1735 1 32 33 (1875) (55) (1930)
    (by decide) (by decide) (by decide) (RRow1735part1) (by decide)
theorem RRow1735 : checkR 1735 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1735part0]
  decide
theorem ARow1735part2 : blocks rTable aTable 1735 1671 97 = (618 : Int) := by
  exact blocks_piece rTable aTable 1735 1671 97 17 1736 (618) (0) (618)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1735 1654 1736 (by decide)) (by decide)
theorem ARow1735part1 : blocks rTable aTable 1735 1703 34 = (300 : Int) := by
  exact blocks_piece rTable aTable 1735 1703 34 32 97 (-318) (618) (300)
    (by decide) (by decide) (by decide) (ARow1735part2) (by decide)
theorem ARow1735part0 : blocks rTable aTable 1735 1735 2 = (76 : Int) := by
  exact blocks_piece rTable aTable 1735 1735 2 32 34 (-224) (300) (76)
    (by decide) (by decide) (by decide) (ARow1735part1) (by decide)
theorem ARow1735 : checkA 1735 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1735 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1735part0]
  decide
theorem RRow1732part2 : blocks chiPrefix (fun q => (q : Int)) 1732 1668 92 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1732 1668 92 18 1733 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1732 1650 1733 (by decide)) (by decide)
theorem RRow1732part1 : blocks chiPrefix (fun q => (q : Int)) 1732 1700 33 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1732 1700 33 32 92 (73) (-20) (53)
    (by decide) (by decide) (by decide) (RRow1732part2) (by decide)
theorem RRow1732part0 : blocks chiPrefix (fun q => (q : Int)) 1732 1732 1 = (1924 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1732 1732 1 32 33 (1871) (53) (1924)
    (by decide) (by decide) (by decide) (RRow1732part1) (by decide)
theorem RRow1732 : checkR 1732 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1732part0]
  decide
theorem ARow1732part2 : blocks rTable aTable 1732 1668 97 = (626 : Int) := by
  exact blocks_piece rTable aTable 1732 1668 97 17 1733 (626) (0) (626)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1732 1651 1733 (by decide)) (by decide)
theorem ARow1732part1 : blocks rTable aTable 1732 1700 34 = (292 : Int) := by
  exact blocks_piece rTable aTable 1732 1700 34 32 97 (-334) (626) (292)
    (by decide) (by decide) (by decide) (ARow1732part2) (by decide)
theorem ARow1732part0 : blocks rTable aTable 1732 1732 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 1732 1732 2 32 34 (-210) (292) (82)
    (by decide) (by decide) (by decide) (ARow1732part1) (by decide)
theorem ARow1732 : checkA 1732 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1732 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1732part0]
  decide
theorem RRow1728part2 : blocks chiPrefix (fun q => (q : Int)) 1728 1664 91 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1728 1664 91 18 1729 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1728 1646 1729 (by decide)) (by decide)
theorem RRow1728part1 : blocks chiPrefix (fun q => (q : Int)) 1728 1696 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1728 1696 33 32 91 (54) (-4) (50)
    (by decide) (by decide) (by decide) (RRow1728part2) (by decide)
theorem RRow1728part0 : blocks chiPrefix (fun q => (q : Int)) 1728 1728 1 = (1918 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1728 1728 1 32 33 (1868) (50) (1918)
    (by decide) (by decide) (by decide) (RRow1728part1) (by decide)
theorem RRow1728 : checkR 1728 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1728part0]
  decide
theorem ARow1728part2 : blocks rTable aTable 1728 1664 97 = (624 : Int) := by
  exact blocks_piece rTable aTable 1728 1664 97 17 1729 (624) (0) (624)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1728 1647 1729 (by decide)) (by decide)
theorem ARow1728part1 : blocks rTable aTable 1728 1696 34 = (290 : Int) := by
  exact blocks_piece rTable aTable 1728 1696 34 32 97 (-334) (624) (290)
    (by decide) (by decide) (by decide) (ARow1728part2) (by decide)
theorem ARow1728part0 : blocks rTable aTable 1728 1728 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1728 1728 2 32 34 (-206) (290) (84)
    (by decide) (by decide) (by decide) (ARow1728part1) (by decide)
theorem ARow1728 : checkA 1728 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1728 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1728part0]
  decide
theorem RRow1724part2 : blocks chiPrefix (fun q => (q : Int)) 1724 1660 91 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1724 1660 91 18 1725 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1724 1642 1725 (by decide)) (by decide)
theorem RRow1724part1 : blocks chiPrefix (fun q => (q : Int)) 1724 1692 33 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1724 1692 33 32 91 (54) (-1) (53)
    (by decide) (by decide) (by decide) (RRow1724part2) (by decide)
theorem RRow1724part0 : blocks chiPrefix (fun q => (q : Int)) 1724 1724 1 = (1914 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1724 1724 1 32 33 (1861) (53) (1914)
    (by decide) (by decide) (by decide) (RRow1724part1) (by decide)
theorem RRow1724 : checkR 1724 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1724part0]
  decide
theorem ARow1724part2 : blocks rTable aTable 1724 1660 96 = (616 : Int) := by
  exact blocks_piece rTable aTable 1724 1660 96 17 1725 (616) (0) (616)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1724 1643 1725 (by decide)) (by decide)
theorem ARow1724part1 : blocks rTable aTable 1724 1692 34 = (294 : Int) := by
  exact blocks_piece rTable aTable 1724 1692 34 32 96 (-322) (616) (294)
    (by decide) (by decide) (by decide) (ARow1724part2) (by decide)
theorem ARow1724part0 : blocks rTable aTable 1724 1724 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 1724 1724 2 32 34 (-214) (294) (80)
    (by decide) (by decide) (by decide) (ARow1724part1) (by decide)
theorem ARow1724 : checkA 1724 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1724 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1724part0]
  decide
theorem RRow1720part2 : blocks chiPrefix (fun q => (q : Int)) 1720 1656 96 = (17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1720 1656 96 17 1721 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1720 1639 1721 (by decide)) (by decide)
theorem RRow1720part1 : blocks chiPrefix (fun q => (q : Int)) 1720 1688 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1720 1688 33 32 96 (35) (17) (52)
    (by decide) (by decide) (by decide) (RRow1720part2) (by decide)
theorem RRow1720part0 : blocks chiPrefix (fun q => (q : Int)) 1720 1720 1 = (1910 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1720 1720 1 32 33 (1858) (52) (1910)
    (by decide) (by decide) (by decide) (RRow1720part1) (by decide)
theorem RRow1720 : checkR 1720 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1720part0]
  decide
theorem ARow1720part2 : blocks rTable aTable 1720 1656 102 = (636 : Int) := by
  exact blocks_piece rTable aTable 1720 1656 102 16 1721 (636) (0) (636)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1720 1640 1721 (by decide)) (by decide)
theorem ARow1720part1 : blocks rTable aTable 1720 1688 34 = (290 : Int) := by
  exact blocks_piece rTable aTable 1720 1688 34 32 102 (-346) (636) (290)
    (by decide) (by decide) (by decide) (ARow1720part2) (by decide)
theorem ARow1720part0 : blocks rTable aTable 1720 1720 2 = (76 : Int) := by
  exact blocks_piece rTable aTable 1720 1720 2 32 34 (-214) (290) (76)
    (by decide) (by decide) (by decide) (ARow1720part1) (by decide)
theorem ARow1720 : checkA 1720 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1720 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1720part0]
  decide
theorem RRow1716part2 : blocks chiPrefix (fun q => (q : Int)) 1716 1652 96 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1716 1652 96 17 1717 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1716 1635 1717 (by decide)) (by decide)
theorem RRow1716part1 : blocks chiPrefix (fun q => (q : Int)) 1716 1684 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1716 1684 33 32 96 (34) (22) (56)
    (by decide) (by decide) (by decide) (RRow1716part2) (by decide)
theorem RRow1716part0 : blocks chiPrefix (fun q => (q : Int)) 1716 1716 1 = (1908 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1716 1716 1 32 33 (1852) (56) (1908)
    (by decide) (by decide) (by decide) (RRow1716part1) (by decide)
theorem RRow1716 : checkR 1716 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1716part0]
  decide
theorem ARow1716part2 : blocks rTable aTable 1716 1652 101 = (636 : Int) := by
  exact blocks_piece rTable aTable 1716 1652 101 16 1717 (636) (0) (636)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1716 1636 1717 (by decide)) (by decide)
theorem ARow1716part1 : blocks rTable aTable 1716 1684 34 = (290 : Int) := by
  exact blocks_piece rTable aTable 1716 1684 34 32 101 (-346) (636) (290)
    (by decide) (by decide) (by decide) (ARow1716part2) (by decide)
theorem ARow1716part0 : blocks rTable aTable 1716 1716 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 1716 1716 2 32 34 (-212) (290) (78)
    (by decide) (by decide) (by decide) (ARow1716part1) (by decide)
theorem ARow1716 : checkA 1716 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1716 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1716part0]
  decide
theorem RRow1712part2 : blocks chiPrefix (fun q => (q : Int)) 1712 1648 96 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1712 1648 96 17 1713 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1712 1631 1713 (by decide)) (by decide)
theorem RRow1712part1 : blocks chiPrefix (fun q => (q : Int)) 1712 1680 33 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1712 1680 33 32 96 (32) (22) (54)
    (by decide) (by decide) (by decide) (RRow1712part2) (by decide)
theorem RRow1712part0 : blocks chiPrefix (fun q => (q : Int)) 1712 1712 1 = (1902 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1712 1712 1 32 33 (1848) (54) (1902)
    (by decide) (by decide) (by decide) (RRow1712part1) (by decide)
theorem RRow1712 : checkR 1712 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1712part0]
  decide
theorem ARow1712part2 : blocks rTable aTable 1712 1648 101 = (636 : Int) := by
  exact blocks_piece rTable aTable 1712 1648 101 16 1713 (636) (0) (636)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1712 1632 1713 (by decide)) (by decide)
theorem ARow1712part1 : blocks rTable aTable 1712 1680 34 = (290 : Int) := by
  exact blocks_piece rTable aTable 1712 1680 34 32 101 (-346) (636) (290)
    (by decide) (by decide) (by decide) (ARow1712part2) (by decide)
theorem ARow1712part0 : blocks rTable aTable 1712 1712 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1712 1712 2 32 34 (-206) (290) (84)
    (by decide) (by decide) (by decide) (ARow1712part1) (by decide)
theorem ARow1712 : checkA 1712 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1712 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1712part0]
  decide
theorem RRow1709part2 : blocks chiPrefix (fun q => (q : Int)) 1709 1645 95 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1709 1645 95 17 1710 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1709 1628 1710 (by decide)) (by decide)
theorem RRow1709part1 : blocks chiPrefix (fun q => (q : Int)) 1709 1677 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1709 1677 33 32 95 (49) (6) (55)
    (by decide) (by decide) (by decide) (RRow1709part2) (by decide)
theorem RRow1709part0 : blocks chiPrefix (fun q => (q : Int)) 1709 1709 1 = (1900 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1709 1709 1 32 33 (1845) (55) (1900)
    (by decide) (by decide) (by decide) (RRow1709part1) (by decide)
theorem RRow1709 : checkR 1709 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1709part0]
  decide
theorem ARow1709part2 : blocks rTable aTable 1709 1645 101 = (634 : Int) := by
  exact blocks_piece rTable aTable 1709 1645 101 16 1710 (634) (0) (634)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1709 1629 1710 (by decide)) (by decide)
theorem ARow1709part1 : blocks rTable aTable 1709 1677 34 = (288 : Int) := by
  exact blocks_piece rTable aTable 1709 1677 34 32 101 (-346) (634) (288)
    (by decide) (by decide) (by decide) (ARow1709part2) (by decide)
theorem ARow1709part0 : blocks rTable aTable 1709 1709 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 1709 1709 2 32 34 (-206) (288) (82)
    (by decide) (by decide) (by decide) (ARow1709part1) (by decide)
theorem ARow1709 : checkA 1709 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1709 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1709part0]
  decide
theorem RRow1705part2 : blocks chiPrefix (fun q => (q : Int)) 1705 1641 95 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1705 1641 95 17 1706 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1705 1624 1706 (by decide)) (by decide)
theorem RRow1705part1 : blocks chiPrefix (fun q => (q : Int)) 1705 1673 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1705 1673 33 32 95 (50) (5) (55)
    (by decide) (by decide) (by decide) (RRow1705part2) (by decide)
theorem RRow1705part0 : blocks chiPrefix (fun q => (q : Int)) 1705 1705 1 = (1896 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1705 1705 1 32 33 (1841) (55) (1896)
    (by decide) (by decide) (by decide) (RRow1705part1) (by decide)
theorem RRow1705 : checkR 1705 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1705part0]
  decide
theorem ARow1705part2 : blocks rTable aTable 1705 1641 101 = (634 : Int) := by
  exact blocks_piece rTable aTable 1705 1641 101 16 1706 (634) (0) (634)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1705 1625 1706 (by decide)) (by decide)
theorem ARow1705part1 : blocks rTable aTable 1705 1673 34 = (288 : Int) := by
  exact blocks_piece rTable aTable 1705 1673 34 32 101 (-346) (634) (288)
    (by decide) (by decide) (by decide) (ARow1705part2) (by decide)
theorem ARow1705part0 : blocks rTable aTable 1705 1705 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1705 1705 2 32 34 (-202) (288) (86)
    (by decide) (by decide) (by decide) (ARow1705part1) (by decide)
theorem ARow1705 : checkA 1705 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1705 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1705part0]
  decide
theorem RRow1701part2 : blocks chiPrefix (fun q => (q : Int)) 1701 1637 95 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1701 1637 95 17 1702 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1701 1620 1702 (by decide)) (by decide)
theorem RRow1701part1 : blocks chiPrefix (fun q => (q : Int)) 1701 1669 33 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1701 1669 33 32 95 (53) (4) (57)
    (by decide) (by decide) (by decide) (RRow1701part2) (by decide)
theorem RRow1701part0 : blocks chiPrefix (fun q => (q : Int)) 1701 1701 1 = (1896 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1701 1701 1 32 33 (1839) (57) (1896)
    (by decide) (by decide) (by decide) (RRow1701part1) (by decide)
theorem RRow1701 : checkR 1701 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1701part0]
  decide
theorem ARow1701part2 : blocks rTable aTable 1701 1637 101 = (634 : Int) := by
  exact blocks_piece rTable aTable 1701 1637 101 16 1702 (634) (0) (634)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1701 1621 1702 (by decide)) (by decide)
theorem ARow1701part1 : blocks rTable aTable 1701 1669 34 = (288 : Int) := by
  exact blocks_piece rTable aTable 1701 1669 34 32 101 (-346) (634) (288)
    (by decide) (by decide) (by decide) (ARow1701part2) (by decide)
theorem ARow1701part0 : blocks rTable aTable 1701 1701 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1701 1701 2 32 34 (-202) (288) (86)
    (by decide) (by decide) (by decide) (ARow1701part1) (by decide)
theorem ARow1701 : checkA 1701 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1701 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1701part0]
  decide
theorem RRow1698part2 : blocks chiPrefix (fun q => (q : Int)) 1698 1634 95 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1698 1634 95 17 1699 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1698 1617 1699 (by decide)) (by decide)
theorem RRow1698part1 : blocks chiPrefix (fun q => (q : Int)) 1698 1666 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1698 1666 33 32 95 (54) (4) (58)
    (by decide) (by decide) (by decide) (RRow1698part2) (by decide)
theorem RRow1698part0 : blocks chiPrefix (fun q => (q : Int)) 1698 1698 1 = (1892 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1698 1698 1 32 33 (1834) (58) (1892)
    (by decide) (by decide) (by decide) (RRow1698part1) (by decide)
theorem RRow1698 : checkR 1698 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1698part0]
  decide
theorem ARow1698part2 : blocks rTable aTable 1698 1634 100 = (630 : Int) := by
  exact blocks_piece rTable aTable 1698 1634 100 16 1699 (630) (0) (630)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1698 1618 1699 (by decide)) (by decide)
theorem ARow1698part1 : blocks rTable aTable 1698 1666 34 = (284 : Int) := by
  exact blocks_piece rTable aTable 1698 1666 34 32 100 (-346) (630) (284)
    (by decide) (by decide) (by decide) (ARow1698part2) (by decide)
theorem ARow1698part0 : blocks rTable aTable 1698 1698 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1698 1698 2 32 34 (-198) (284) (86)
    (by decide) (by decide) (by decide) (ARow1698part1) (by decide)
theorem ARow1698 : checkA 1698 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1698 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1698part0]
  decide
theorem RRow1694part2 : blocks chiPrefix (fun q => (q : Int)) 1694 1630 95 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1694 1630 95 17 1695 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1694 1613 1695 (by decide)) (by decide)
theorem RRow1694part1 : blocks chiPrefix (fun q => (q : Int)) 1694 1662 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1694 1662 33 32 95 (55) (1) (56)
    (by decide) (by decide) (by decide) (RRow1694part2) (by decide)
theorem RRow1694part0 : blocks chiPrefix (fun q => (q : Int)) 1694 1694 1 = (1886 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1694 1694 1 32 33 (1830) (56) (1886)
    (by decide) (by decide) (by decide) (RRow1694part1) (by decide)
theorem RRow1694 : checkR 1694 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1694part0]
  decide
theorem ARow1694part2 : blocks rTable aTable 1694 1630 100 = (628 : Int) := by
  exact blocks_piece rTable aTable 1694 1630 100 16 1695 (628) (0) (628)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1694 1614 1695 (by decide)) (by decide)
theorem ARow1694part1 : blocks rTable aTable 1694 1662 34 = (282 : Int) := by
  exact blocks_piece rTable aTable 1694 1662 34 32 100 (-346) (628) (282)
    (by decide) (by decide) (by decide) (ARow1694part2) (by decide)
theorem ARow1694part0 : blocks rTable aTable 1694 1694 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 1694 1694 2 32 34 (-202) (282) (80)
    (by decide) (by decide) (by decide) (ARow1694part1) (by decide)
theorem ARow1694 : checkA 1694 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1694 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1694part0]
  decide
theorem RRow1690part2 : blocks chiPrefix (fun q => (q : Int)) 1690 1626 94 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1690 1626 94 17 1691 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1690 1609 1691 (by decide)) (by decide)
theorem RRow1690part1 : blocks chiPrefix (fun q => (q : Int)) 1690 1658 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1690 1658 33 32 94 (56) (3) (59)
    (by decide) (by decide) (by decide) (RRow1690part2) (by decide)
theorem RRow1690part0 : blocks chiPrefix (fun q => (q : Int)) 1690 1690 1 = (1882 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1690 1690 1 32 33 (1823) (59) (1882)
    (by decide) (by decide) (by decide) (RRow1690part1) (by decide)
theorem RRow1690 : checkR 1690 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1690part0]
  decide
theorem ARow1690part2 : blocks rTable aTable 1690 1626 100 = (624 : Int) := by
  exact blocks_piece rTable aTable 1690 1626 100 16 1691 (624) (0) (624)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1690 1610 1691 (by decide)) (by decide)
theorem ARow1690part1 : blocks rTable aTable 1690 1658 34 = (282 : Int) := by
  exact blocks_piece rTable aTable 1690 1658 34 32 100 (-342) (624) (282)
    (by decide) (by decide) (by decide) (ARow1690part2) (by decide)
theorem ARow1690part0 : blocks rTable aTable 1690 1690 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1690 1690 2 32 34 (-198) (282) (84)
    (by decide) (by decide) (by decide) (ARow1690part1) (by decide)
theorem ARow1690 : checkA 1690 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1690 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1690part0]
  decide
theorem RRow1687part2 : blocks chiPrefix (fun q => (q : Int)) 1687 1623 94 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1687 1623 94 17 1688 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1687 1606 1688 (by decide)) (by decide)
theorem RRow1687part1 : blocks chiPrefix (fun q => (q : Int)) 1687 1655 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1687 1655 33 32 94 (55) (0) (55)
    (by decide) (by decide) (by decide) (RRow1687part2) (by decide)
theorem RRow1687part0 : blocks chiPrefix (fun q => (q : Int)) 1687 1687 1 = (1876 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1687 1687 1 32 33 (1821) (55) (1876)
    (by decide) (by decide) (by decide) (RRow1687part1) (by decide)
theorem RRow1687 : checkR 1687 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1687part0]
  decide
theorem ARow1687part2 : blocks rTable aTable 1687 1623 100 = (624 : Int) := by
  exact blocks_piece rTable aTable 1687 1623 100 16 1688 (624) (0) (624)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1687 1607 1688 (by decide)) (by decide)
theorem ARow1687part1 : blocks rTable aTable 1687 1655 34 = (282 : Int) := by
  exact blocks_piece rTable aTable 1687 1655 34 32 100 (-342) (624) (282)
    (by decide) (by decide) (by decide) (ARow1687part2) (by decide)
theorem ARow1687part0 : blocks rTable aTable 1687 1687 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 1687 1687 2 32 34 (-192) (282) (90)
    (by decide) (by decide) (by decide) (ARow1687part1) (by decide)
theorem ARow1687 : checkA 1687 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1687 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1687part0]
  decide
theorem RRow1683part2 : blocks chiPrefix (fun q => (q : Int)) 1683 1619 94 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1683 1619 94 17 1684 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1683 1602 1684 (by decide)) (by decide)
theorem RRow1683part1 : blocks chiPrefix (fun q => (q : Int)) 1683 1651 33 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1683 1651 33 32 94 (55) (-1) (54)
    (by decide) (by decide) (by decide) (RRow1683part2) (by decide)
theorem RRow1683part0 : blocks chiPrefix (fun q => (q : Int)) 1683 1683 1 = (1872 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1683 1683 1 32 33 (1818) (54) (1872)
    (by decide) (by decide) (by decide) (RRow1683part1) (by decide)
theorem RRow1683 : checkR 1683 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1683part0]
  decide
theorem ARow1683part2 : blocks rTable aTable 1683 1619 100 = (624 : Int) := by
  exact blocks_piece rTable aTable 1683 1619 100 16 1684 (624) (0) (624)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1683 1603 1684 (by decide)) (by decide)
theorem ARow1683part1 : blocks rTable aTable 1683 1651 34 = (282 : Int) := by
  exact blocks_piece rTable aTable 1683 1651 34 32 100 (-342) (624) (282)
    (by decide) (by decide) (by decide) (ARow1683part2) (by decide)
theorem ARow1683part0 : blocks rTable aTable 1683 1683 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 1683 1683 2 32 34 (-196) (282) (86)
    (by decide) (by decide) (by decide) (ARow1683part1) (by decide)
theorem ARow1683 : checkA 1683 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1683 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1683part0]
  decide
theorem RRow1679part2 : blocks chiPrefix (fun q => (q : Int)) 1679 1615 99 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1679 1615 99 16 1680 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1679 1599 1680 (by decide)) (by decide)
theorem RRow1679part1 : blocks chiPrefix (fun q => (q : Int)) 1679 1647 33 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1679 1647 33 32 99 (51) (-9) (42)
    (by decide) (by decide) (by decide) (RRow1679part2) (by decide)
theorem RRow1679part0 : blocks chiPrefix (fun q => (q : Int)) 1679 1679 1 = (1856 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1679 1679 1 32 33 (1814) (42) (1856)
    (by decide) (by decide) (by decide) (RRow1679part1) (by decide)
theorem RRow1679 : checkR 1679 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1679part0]
  decide
theorem ARow1679part2 : blocks rTable aTable 1679 1615 105 = (625 : Int) := by
  exact blocks_piece rTable aTable 1679 1615 105 15 1680 (625) (0) (625)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1679 1600 1680 (by decide)) (by decide)
theorem ARow1679part1 : blocks rTable aTable 1679 1647 34 = (283 : Int) := by
  exact blocks_piece rTable aTable 1679 1647 34 32 105 (-342) (625) (283)
    (by decide) (by decide) (by decide) (ARow1679part2) (by decide)
theorem ARow1679part0 : blocks rTable aTable 1679 1679 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 1679 1679 2 32 34 (-183) (283) (100)
    (by decide) (by decide) (by decide) (ARow1679part1) (by decide)
theorem ARow1679 : checkA 1679 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1679 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1679part0]
  decide
theorem RHigh28single0 : (List.range' 449 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1735 && true) = true
  simp only [RRow1735, Bool.true_and]
theorem RHigh28prefix0 : (List.range' 449 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh28single0
theorem RHigh28single1 : (List.range' 450 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1732 && true) = true
  simp only [RRow1732, Bool.true_and]
theorem RHigh28prefix1 : (List.range' 449 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 1 1 RHigh28prefix0 RHigh28single1
theorem RHigh28single2 : (List.range' 451 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1728 && true) = true
  simp only [RRow1728, Bool.true_and]
theorem RHigh28prefix2 : (List.range' 449 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 2 1 RHigh28prefix1 RHigh28single2
theorem RHigh28single3 : (List.range' 452 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1724 && true) = true
  simp only [RRow1724, Bool.true_and]
theorem RHigh28prefix3 : (List.range' 449 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 3 1 RHigh28prefix2 RHigh28single3
theorem RHigh28single4 : (List.range' 453 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1720 && true) = true
  simp only [RRow1720, Bool.true_and]
theorem RHigh28prefix4 : (List.range' 449 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 4 1 RHigh28prefix3 RHigh28single4
theorem RHigh28single5 : (List.range' 454 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1716 && true) = true
  simp only [RRow1716, Bool.true_and]
theorem RHigh28prefix5 : (List.range' 449 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 5 1 RHigh28prefix4 RHigh28single5
theorem RHigh28single6 : (List.range' 455 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1712 && true) = true
  simp only [RRow1712, Bool.true_and]
theorem RHigh28prefix6 : (List.range' 449 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 6 1 RHigh28prefix5 RHigh28single6
theorem RHigh28single7 : (List.range' 456 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1709 && true) = true
  simp only [RRow1709, Bool.true_and]
theorem RHigh28prefix7 : (List.range' 449 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 7 1 RHigh28prefix6 RHigh28single7
theorem RHigh28single8 : (List.range' 457 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1705 && true) = true
  simp only [RRow1705, Bool.true_and]
theorem RHigh28prefix8 : (List.range' 449 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 8 1 RHigh28prefix7 RHigh28single8
theorem RHigh28single9 : (List.range' 458 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1701 && true) = true
  simp only [RRow1701, Bool.true_and]
theorem RHigh28prefix9 : (List.range' 449 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 9 1 RHigh28prefix8 RHigh28single9
theorem RHigh28single10 : (List.range' 459 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1698 && true) = true
  simp only [RRow1698, Bool.true_and]
theorem RHigh28prefix10 : (List.range' 449 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 10 1 RHigh28prefix9 RHigh28single10
theorem RHigh28single11 : (List.range' 460 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1694 && true) = true
  simp only [RRow1694, Bool.true_and]
theorem RHigh28prefix11 : (List.range' 449 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 11 1 RHigh28prefix10 RHigh28single11
theorem RHigh28single12 : (List.range' 461 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1690 && true) = true
  simp only [RRow1690, Bool.true_and]
theorem RHigh28prefix12 : (List.range' 449 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 12 1 RHigh28prefix11 RHigh28single12
theorem RHigh28single13 : (List.range' 462 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1687 && true) = true
  simp only [RRow1687, Bool.true_and]
theorem RHigh28prefix13 : (List.range' 449 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 13 1 RHigh28prefix12 RHigh28single13
theorem RHigh28single14 : (List.range' 463 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1683 && true) = true
  simp only [RRow1683, Bool.true_and]
theorem RHigh28prefix14 : (List.range' 449 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 14 1 RHigh28prefix13 RHigh28single14
theorem RHigh28single15 : (List.range' 464 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1679 && true) = true
  simp only [RRow1679, Bool.true_and]
theorem RHigh28prefix15 : (List.range' 449 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 449 15 1 RHigh28prefix14 RHigh28single15
theorem RHigh28 : (List.range' 449 16).all (fun k => checkR (limit/k)) = true := RHigh28prefix15
theorem AHigh28single0 : (List.range' 449 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1735 && true) = true
  simp only [ARow1735, Bool.true_and]
theorem AHigh28prefix0 : (List.range' 449 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh28single0
theorem AHigh28single1 : (List.range' 450 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1732 && true) = true
  simp only [ARow1732, Bool.true_and]
theorem AHigh28prefix1 : (List.range' 449 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 1 1 AHigh28prefix0 AHigh28single1
theorem AHigh28single2 : (List.range' 451 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1728 && true) = true
  simp only [ARow1728, Bool.true_and]
theorem AHigh28prefix2 : (List.range' 449 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 2 1 AHigh28prefix1 AHigh28single2
theorem AHigh28single3 : (List.range' 452 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1724 && true) = true
  simp only [ARow1724, Bool.true_and]
theorem AHigh28prefix3 : (List.range' 449 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 3 1 AHigh28prefix2 AHigh28single3
theorem AHigh28single4 : (List.range' 453 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1720 && true) = true
  simp only [ARow1720, Bool.true_and]
theorem AHigh28prefix4 : (List.range' 449 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 4 1 AHigh28prefix3 AHigh28single4
theorem AHigh28single5 : (List.range' 454 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1716 && true) = true
  simp only [ARow1716, Bool.true_and]
theorem AHigh28prefix5 : (List.range' 449 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 5 1 AHigh28prefix4 AHigh28single5
theorem AHigh28single6 : (List.range' 455 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1712 && true) = true
  simp only [ARow1712, Bool.true_and]
theorem AHigh28prefix6 : (List.range' 449 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 6 1 AHigh28prefix5 AHigh28single6
theorem AHigh28single7 : (List.range' 456 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1709 && true) = true
  simp only [ARow1709, Bool.true_and]
theorem AHigh28prefix7 : (List.range' 449 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 7 1 AHigh28prefix6 AHigh28single7
theorem AHigh28single8 : (List.range' 457 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1705 && true) = true
  simp only [ARow1705, Bool.true_and]
theorem AHigh28prefix8 : (List.range' 449 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 8 1 AHigh28prefix7 AHigh28single8
theorem AHigh28single9 : (List.range' 458 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1701 && true) = true
  simp only [ARow1701, Bool.true_and]
theorem AHigh28prefix9 : (List.range' 449 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 9 1 AHigh28prefix8 AHigh28single9
theorem AHigh28single10 : (List.range' 459 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1698 && true) = true
  simp only [ARow1698, Bool.true_and]
theorem AHigh28prefix10 : (List.range' 449 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 10 1 AHigh28prefix9 AHigh28single10
theorem AHigh28single11 : (List.range' 460 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1694 && true) = true
  simp only [ARow1694, Bool.true_and]
theorem AHigh28prefix11 : (List.range' 449 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 11 1 AHigh28prefix10 AHigh28single11
theorem AHigh28single12 : (List.range' 461 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1690 && true) = true
  simp only [ARow1690, Bool.true_and]
theorem AHigh28prefix12 : (List.range' 449 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 12 1 AHigh28prefix11 AHigh28single12
theorem AHigh28single13 : (List.range' 462 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1687 && true) = true
  simp only [ARow1687, Bool.true_and]
theorem AHigh28prefix13 : (List.range' 449 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 13 1 AHigh28prefix12 AHigh28single13
theorem AHigh28single14 : (List.range' 463 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1683 && true) = true
  simp only [ARow1683, Bool.true_and]
theorem AHigh28prefix14 : (List.range' 449 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 14 1 AHigh28prefix13 AHigh28single14
theorem AHigh28single15 : (List.range' 464 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1679 && true) = true
  simp only [ARow1679, Bool.true_and]
theorem AHigh28prefix15 : (List.range' 449 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 449 15 1 AHigh28prefix14 AHigh28single15
theorem AHigh28 : (List.range' 449 16).all (fun k => checkA (limit/k)) = true := AHigh28prefix15
end SunIdealNumeric

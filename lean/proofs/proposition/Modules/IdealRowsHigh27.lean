import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1800part2 : blocks chiPrefix (fun q => (q : Int)) 1800 1736 91 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1800 1736 91 19 1801 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1800 1717 1801 (by decide)) (by decide)
theorem RRow1800part1 : blocks chiPrefix (fun q => (q : Int)) 1800 1768 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1800 1768 33 32 91 (54) (-2) (52)
    (by decide) (by decide) (by decide) (RRow1800part2) (by decide)
theorem RRow1800part0 : blocks chiPrefix (fun q => (q : Int)) 1800 1800 1 = (1994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1800 1800 1 32 33 (1942) (52) (1994)
    (by decide) (by decide) (by decide) (RRow1800part1) (by decide)
theorem RRow1800 : checkR 1800 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1800part0]
  decide
theorem ARow1800part2 : blocks rTable aTable 1800 1736 95 = (609 : Int) := by
  exact blocks_piece rTable aTable 1800 1736 95 18 1801 (609) (0) (609)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1800 1718 1801 (by decide)) (by decide)
theorem ARow1800part1 : blocks rTable aTable 1800 1768 34 = (314 : Int) := by
  exact blocks_piece rTable aTable 1800 1768 34 32 95 (-295) (609) (314)
    (by decide) (by decide) (by decide) (ARow1800part2) (by decide)
theorem ARow1800part0 : blocks rTable aTable 1800 1800 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 1800 1800 2 32 34 (-252) (314) (62)
    (by decide) (by decide) (by decide) (ARow1800part1) (by decide)
theorem ARow1800 : checkA 1800 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1800 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1800part0]
  decide
theorem RRow1795part2 : blocks chiPrefix (fun q => (q : Int)) 1795 1731 90 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1795 1731 90 19 1796 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1795 1712 1796 (by decide)) (by decide)
theorem RRow1795part1 : blocks chiPrefix (fun q => (q : Int)) 1795 1763 33 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1795 1763 33 32 90 (54) (-3) (51)
    (by decide) (by decide) (by decide) (RRow1795part2) (by decide)
theorem RRow1795part0 : blocks chiPrefix (fun q => (q : Int)) 1795 1795 1 = (1989 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1795 1795 1 32 33 (1938) (51) (1989)
    (by decide) (by decide) (by decide) (RRow1795part1) (by decide)
theorem RRow1795 : checkR 1795 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1795part0]
  decide
theorem ARow1795part2 : blocks rTable aTable 1795 1731 95 = (611 : Int) := by
  exact blocks_piece rTable aTable 1795 1731 95 18 1796 (611) (0) (611)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1795 1713 1796 (by decide)) (by decide)
theorem ARow1795part1 : blocks rTable aTable 1795 1763 34 = (309 : Int) := by
  exact blocks_piece rTable aTable 1795 1763 34 32 95 (-302) (611) (309)
    (by decide) (by decide) (by decide) (ARow1795part2) (by decide)
theorem ARow1795part0 : blocks rTable aTable 1795 1795 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 1795 1795 2 32 34 (-246) (309) (63)
    (by decide) (by decide) (by decide) (ARow1795part1) (by decide)
theorem ARow1795 : checkA 1795 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1795 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1795part0]
  decide
theorem RRow1791part2 : blocks chiPrefix (fun q => (q : Int)) 1791 1727 90 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1791 1727 90 19 1792 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1791 1708 1792 (by decide)) (by decide)
theorem RRow1791part1 : blocks chiPrefix (fun q => (q : Int)) 1791 1759 33 = (49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1791 1759 33 32 90 (56) (-7) (49)
    (by decide) (by decide) (by decide) (RRow1791part2) (by decide)
theorem RRow1791part0 : blocks chiPrefix (fun q => (q : Int)) 1791 1791 1 = (1985 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1791 1791 1 32 33 (1936) (49) (1985)
    (by decide) (by decide) (by decide) (RRow1791part1) (by decide)
theorem RRow1791 : checkR 1791 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1791part0]
  decide
theorem ARow1791part2 : blocks rTable aTable 1791 1727 95 = (611 : Int) := by
  exact blocks_piece rTable aTable 1791 1727 95 18 1792 (611) (0) (611)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1791 1709 1792 (by decide)) (by decide)
theorem ARow1791part1 : blocks rTable aTable 1791 1759 34 = (309 : Int) := by
  exact blocks_piece rTable aTable 1791 1759 34 32 95 (-302) (611) (309)
    (by decide) (by decide) (by decide) (ARow1791part2) (by decide)
theorem ARow1791part0 : blocks rTable aTable 1791 1791 2 = (67 : Int) := by
  exact blocks_piece rTable aTable 1791 1791 2 32 34 (-242) (309) (67)
    (by decide) (by decide) (by decide) (ARow1791part1) (by decide)
theorem ARow1791 : checkA 1791 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1791 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1791part0]
  decide
theorem RRow1787part2 : blocks chiPrefix (fun q => (q : Int)) 1787 1723 90 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1787 1723 90 19 1788 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1787 1704 1788 (by decide)) (by decide)
theorem RRow1787part1 : blocks chiPrefix (fun q => (q : Int)) 1787 1755 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1787 1755 33 32 90 (56) (-1) (55)
    (by decide) (by decide) (by decide) (RRow1787part2) (by decide)
theorem RRow1787part0 : blocks chiPrefix (fun q => (q : Int)) 1787 1787 1 = (1985 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1787 1787 1 32 33 (1930) (55) (1985)
    (by decide) (by decide) (by decide) (RRow1787part1) (by decide)
theorem RRow1787 : checkR 1787 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1787part0]
  decide
theorem ARow1787part2 : blocks rTable aTable 1787 1723 95 = (611 : Int) := by
  exact blocks_piece rTable aTable 1787 1723 95 18 1788 (611) (0) (611)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1787 1705 1788 (by decide)) (by decide)
theorem ARow1787part1 : blocks rTable aTable 1787 1755 34 = (309 : Int) := by
  exact blocks_piece rTable aTable 1787 1755 34 32 95 (-302) (611) (309)
    (by decide) (by decide) (by decide) (ARow1787part2) (by decide)
theorem ARow1787part0 : blocks rTable aTable 1787 1787 2 = (67 : Int) := by
  exact blocks_piece rTable aTable 1787 1787 2 32 34 (-242) (309) (67)
    (by decide) (by decide) (by decide) (ARow1787part1) (by decide)
theorem ARow1787 : checkA 1787 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1787 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1787part0]
  decide
theorem RRow1783part2 : blocks chiPrefix (fun q => (q : Int)) 1783 1719 90 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1783 1719 90 19 1784 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1783 1700 1784 (by decide)) (by decide)
theorem RRow1783part1 : blocks chiPrefix (fun q => (q : Int)) 1783 1751 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1783 1751 33 32 90 (56) (0) (56)
    (by decide) (by decide) (by decide) (RRow1783part2) (by decide)
theorem RRow1783part0 : blocks chiPrefix (fun q => (q : Int)) 1783 1783 1 = (1983 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1783 1783 1 32 33 (1927) (56) (1983)
    (by decide) (by decide) (by decide) (RRow1783part1) (by decide)
theorem RRow1783 : checkR 1783 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1783part0]
  decide
theorem ARow1783part2 : blocks rTable aTable 1783 1719 94 = (609 : Int) := by
  exact blocks_piece rTable aTable 1783 1719 94 18 1784 (609) (0) (609)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1783 1701 1784 (by decide)) (by decide)
theorem ARow1783part1 : blocks rTable aTable 1783 1751 34 = (307 : Int) := by
  exact blocks_piece rTable aTable 1783 1751 34 32 94 (-302) (609) (307)
    (by decide) (by decide) (by decide) (ARow1783part2) (by decide)
theorem ARow1783part0 : blocks rTable aTable 1783 1783 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 1783 1783 2 32 34 (-242) (307) (65)
    (by decide) (by decide) (by decide) (ARow1783part1) (by decide)
theorem ARow1783 : checkA 1783 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1783 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1783part0]
  decide
theorem RRow1779part2 : blocks chiPrefix (fun q => (q : Int)) 1779 1715 89 = (18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1779 1715 89 19 1780 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1779 1696 1780 (by decide)) (by decide)
theorem RRow1779part1 : blocks chiPrefix (fun q => (q : Int)) 1779 1747 33 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1779 1747 33 32 89 (34) (18) (52)
    (by decide) (by decide) (by decide) (RRow1779part2) (by decide)
theorem RRow1779part0 : blocks chiPrefix (fun q => (q : Int)) 1779 1779 1 = (1973 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1779 1779 1 32 33 (1921) (52) (1973)
    (by decide) (by decide) (by decide) (RRow1779part1) (by decide)
theorem RRow1779 : checkR 1779 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1779part0]
  decide
theorem ARow1779part2 : blocks rTable aTable 1779 1715 94 = (619 : Int) := by
  exact blocks_piece rTable aTable 1779 1715 94 18 1780 (619) (0) (619)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1779 1697 1780 (by decide)) (by decide)
theorem ARow1779part1 : blocks rTable aTable 1779 1747 34 = (307 : Int) := by
  exact blocks_piece rTable aTable 1779 1747 34 32 94 (-312) (619) (307)
    (by decide) (by decide) (by decide) (ARow1779part2) (by decide)
theorem ARow1779part0 : blocks rTable aTable 1779 1779 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 1779 1779 2 32 34 (-232) (307) (75)
    (by decide) (by decide) (by decide) (ARow1779part1) (by decide)
theorem ARow1779 : checkA 1779 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1779 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1779part0]
  decide
theorem RRow1775part2 : blocks chiPrefix (fun q => (q : Int)) 1775 1711 89 = (16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1775 1711 89 19 1776 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1775 1692 1776 (by decide)) (by decide)
theorem RRow1775part1 : blocks chiPrefix (fun q => (q : Int)) 1775 1743 33 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1775 1743 33 32 89 (35) (16) (51)
    (by decide) (by decide) (by decide) (RRow1775part2) (by decide)
theorem RRow1775part0 : blocks chiPrefix (fun q => (q : Int)) 1775 1775 1 = (1967 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1775 1775 1 32 33 (1916) (51) (1967)
    (by decide) (by decide) (by decide) (RRow1775part1) (by decide)
theorem RRow1775 : checkR 1775 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1775part0]
  decide
theorem ARow1775part2 : blocks rTable aTable 1775 1711 94 = (617 : Int) := by
  exact blocks_piece rTable aTable 1775 1711 94 18 1776 (617) (0) (617)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1775 1693 1776 (by decide)) (by decide)
theorem ARow1775part1 : blocks rTable aTable 1775 1743 34 = (305 : Int) := by
  exact blocks_piece rTable aTable 1775 1743 34 32 94 (-312) (617) (305)
    (by decide) (by decide) (by decide) (ARow1775part2) (by decide)
theorem ARow1775part0 : blocks rTable aTable 1775 1775 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 1775 1775 2 32 34 (-228) (305) (77)
    (by decide) (by decide) (by decide) (ARow1775part1) (by decide)
theorem ARow1775 : checkA 1775 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1775 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1775part0]
  decide
theorem RRow1771part2 : blocks chiPrefix (fun q => (q : Int)) 1771 1707 89 = (19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1771 1707 89 19 1772 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1771 1688 1772 (by decide)) (by decide)
theorem RRow1771part1 : blocks chiPrefix (fun q => (q : Int)) 1771 1739 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1771 1739 33 32 89 (36) (19) (55)
    (by decide) (by decide) (by decide) (RRow1771part2) (by decide)
theorem RRow1771part0 : blocks chiPrefix (fun q => (q : Int)) 1771 1771 1 = (1965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1771 1771 1 32 33 (1910) (55) (1965)
    (by decide) (by decide) (by decide) (RRow1771part1) (by decide)
theorem RRow1771 : checkR 1771 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1771part0]
  decide
theorem ARow1771part2 : blocks rTable aTable 1771 1707 94 = (615 : Int) := by
  exact blocks_piece rTable aTable 1771 1707 94 18 1772 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1771 1689 1772 (by decide)) (by decide)
theorem ARow1771part1 : blocks rTable aTable 1771 1739 34 = (303 : Int) := by
  exact blocks_piece rTable aTable 1771 1739 34 32 94 (-312) (615) (303)
    (by decide) (by decide) (by decide) (ARow1771part2) (by decide)
theorem ARow1771part0 : blocks rTable aTable 1771 1771 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 1771 1771 2 32 34 (-228) (303) (75)
    (by decide) (by decide) (by decide) (ARow1771part1) (by decide)
theorem ARow1771 : checkA 1771 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1771 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1771part0]
  decide
theorem RRow1767part2 : blocks chiPrefix (fun q => (q : Int)) 1767 1703 89 = (19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1767 1703 89 19 1768 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1767 1684 1768 (by decide)) (by decide)
theorem RRow1767part1 : blocks chiPrefix (fun q => (q : Int)) 1767 1735 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1767 1735 33 32 89 (37) (19) (56)
    (by decide) (by decide) (by decide) (RRow1767part2) (by decide)
theorem RRow1767part0 : blocks chiPrefix (fun q => (q : Int)) 1767 1767 1 = (1965 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1767 1767 1 32 33 (1909) (56) (1965)
    (by decide) (by decide) (by decide) (RRow1767part1) (by decide)
theorem RRow1767 : checkR 1767 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1767part0]
  decide
theorem ARow1767part2 : blocks rTable aTable 1767 1703 94 = (615 : Int) := by
  exact blocks_piece rTable aTable 1767 1703 94 18 1768 (615) (0) (615)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1767 1685 1768 (by decide)) (by decide)
theorem ARow1767part1 : blocks rTable aTable 1767 1735 34 = (303 : Int) := by
  exact blocks_piece rTable aTable 1767 1735 34 32 94 (-312) (615) (303)
    (by decide) (by decide) (by decide) (ARow1767part2) (by decide)
theorem ARow1767part0 : blocks rTable aTable 1767 1767 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 1767 1767 2 32 34 (-228) (303) (75)
    (by decide) (by decide) (by decide) (ARow1767part1) (by decide)
theorem ARow1767 : checkA 1767 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1767 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1767part0]
  decide
theorem RRow1763part2 : blocks chiPrefix (fun q => (q : Int)) 1763 1699 93 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1763 1699 93 18 1764 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1763 1681 1764 (by decide)) (by decide)
theorem RRow1763part1 : blocks chiPrefix (fun q => (q : Int)) 1763 1731 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1763 1731 33 32 93 (74) (-19) (55)
    (by decide) (by decide) (by decide) (RRow1763part2) (by decide)
theorem RRow1763part0 : blocks chiPrefix (fun q => (q : Int)) 1763 1763 1 = (1960 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1763 1763 1 32 33 (1905) (55) (1960)
    (by decide) (by decide) (by decide) (RRow1763part1) (by decide)
theorem RRow1763 : checkR 1763 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1763part0]
  decide
theorem ARow1763part2 : blocks rTable aTable 1763 1699 98 = (636 : Int) := by
  exact blocks_piece rTable aTable 1763 1699 98 17 1764 (636) (0) (636)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1763 1682 1764 (by decide)) (by decide)
theorem ARow1763part1 : blocks rTable aTable 1763 1731 34 = (304 : Int) := by
  exact blocks_piece rTable aTable 1763 1731 34 32 98 (-332) (636) (304)
    (by decide) (by decide) (by decide) (ARow1763part2) (by decide)
theorem ARow1763part0 : blocks rTable aTable 1763 1763 2 = (74 : Int) := by
  exact blocks_piece rTable aTable 1763 1763 2 32 34 (-230) (304) (74)
    (by decide) (by decide) (by decide) (ARow1763part1) (by decide)
theorem ARow1763 : checkA 1763 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1763 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1763part0]
  decide
theorem RRow1759part2 : blocks chiPrefix (fun q => (q : Int)) 1759 1695 93 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1759 1695 93 18 1760 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1759 1677 1760 (by decide)) (by decide)
theorem RRow1759part1 : blocks chiPrefix (fun q => (q : Int)) 1759 1727 33 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1759 1727 33 32 93 (73) (-23) (50)
    (by decide) (by decide) (by decide) (RRow1759part2) (by decide)
theorem RRow1759part0 : blocks chiPrefix (fun q => (q : Int)) 1759 1759 1 = (1950 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1759 1759 1 32 33 (1900) (50) (1950)
    (by decide) (by decide) (by decide) (RRow1759part1) (by decide)
theorem RRow1759 : checkR 1759 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1759part0]
  decide
theorem ARow1759part2 : blocks rTable aTable 1759 1695 98 = (632 : Int) := by
  exact blocks_piece rTable aTable 1759 1695 98 17 1760 (632) (0) (632)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1759 1678 1760 (by decide)) (by decide)
theorem ARow1759part1 : blocks rTable aTable 1759 1727 34 = (308 : Int) := by
  exact blocks_piece rTable aTable 1759 1727 34 32 98 (-324) (632) (308)
    (by decide) (by decide) (by decide) (ARow1759part2) (by decide)
theorem ARow1759part0 : blocks rTable aTable 1759 1759 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1759 1759 2 32 34 (-224) (308) (84)
    (by decide) (by decide) (by decide) (ARow1759part1) (by decide)
theorem ARow1759 : checkA 1759 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1759 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1759part0]
  decide
theorem RRow1755part2 : blocks chiPrefix (fun q => (q : Int)) 1755 1691 93 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1755 1691 93 18 1756 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1755 1673 1756 (by decide)) (by decide)
theorem RRow1755part1 : blocks chiPrefix (fun q => (q : Int)) 1755 1723 33 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1755 1723 33 32 93 (73) (-19) (54)
    (by decide) (by decide) (by decide) (RRow1755part2) (by decide)
theorem RRow1755part0 : blocks chiPrefix (fun q => (q : Int)) 1755 1755 1 = (1950 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1755 1755 1 32 33 (1896) (54) (1950)
    (by decide) (by decide) (by decide) (RRow1755part1) (by decide)
theorem RRow1755 : checkR 1755 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1755part0]
  decide
theorem ARow1755part2 : blocks rTable aTable 1755 1691 98 = (632 : Int) := by
  exact blocks_piece rTable aTable 1755 1691 98 17 1756 (632) (0) (632)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1755 1674 1756 (by decide)) (by decide)
theorem ARow1755part1 : blocks rTable aTable 1755 1723 34 = (308 : Int) := by
  exact blocks_piece rTable aTable 1755 1723 34 32 98 (-324) (632) (308)
    (by decide) (by decide) (by decide) (ARow1755part2) (by decide)
theorem ARow1755part0 : blocks rTable aTable 1755 1755 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 1755 1755 2 32 34 (-224) (308) (84)
    (by decide) (by decide) (by decide) (ARow1755part1) (by decide)
theorem ARow1755 : checkA 1755 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1755 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1755part0]
  decide
theorem RRow1751part2 : blocks chiPrefix (fun q => (q : Int)) 1751 1687 93 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1751 1687 93 18 1752 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1751 1669 1752 (by decide)) (by decide)
theorem RRow1751part1 : blocks chiPrefix (fun q => (q : Int)) 1751 1719 33 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1751 1719 33 32 93 (73) (-20) (53)
    (by decide) (by decide) (by decide) (RRow1751part2) (by decide)
theorem RRow1751part0 : blocks chiPrefix (fun q => (q : Int)) 1751 1751 1 = (1944 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1751 1751 1 32 33 (1891) (53) (1944)
    (by decide) (by decide) (by decide) (RRow1751part1) (by decide)
theorem RRow1751 : checkR 1751 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1751part0]
  decide
theorem ARow1751part2 : blocks rTable aTable 1751 1687 98 = (634 : Int) := by
  exact blocks_piece rTable aTable 1751 1687 98 17 1752 (634) (0) (634)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1751 1670 1752 (by decide)) (by decide)
theorem ARow1751part1 : blocks rTable aTable 1751 1719 34 = (306 : Int) := by
  exact blocks_piece rTable aTable 1751 1719 34 32 98 (-328) (634) (306)
    (by decide) (by decide) (by decide) (ARow1751part2) (by decide)
theorem ARow1751part0 : blocks rTable aTable 1751 1751 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 1751 1751 2 32 34 (-228) (306) (78)
    (by decide) (by decide) (by decide) (ARow1751part1) (by decide)
theorem ARow1751 : checkA 1751 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1751 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1751part0]
  decide
theorem RRow1747part2 : blocks chiPrefix (fun q => (q : Int)) 1747 1683 92 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1747 1683 92 18 1748 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1747 1665 1748 (by decide)) (by decide)
theorem RRow1747part1 : blocks chiPrefix (fun q => (q : Int)) 1747 1715 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1747 1715 33 32 92 (72) (-13) (59)
    (by decide) (by decide) (by decide) (RRow1747part2) (by decide)
theorem RRow1747part0 : blocks chiPrefix (fun q => (q : Int)) 1747 1747 1 = (1944 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1747 1747 1 32 33 (1885) (59) (1944)
    (by decide) (by decide) (by decide) (RRow1747part1) (by decide)
theorem RRow1747 : checkR 1747 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1747part0]
  decide
theorem ARow1747part2 : blocks rTable aTable 1747 1683 98 = (634 : Int) := by
  exact blocks_piece rTable aTable 1747 1683 98 17 1748 (634) (0) (634)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1747 1666 1748 (by decide)) (by decide)
theorem ARow1747part1 : blocks rTable aTable 1747 1715 34 = (306 : Int) := by
  exact blocks_piece rTable aTable 1747 1715 34 32 98 (-328) (634) (306)
    (by decide) (by decide) (by decide) (ARow1747part2) (by decide)
theorem ARow1747part0 : blocks rTable aTable 1747 1747 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 1747 1747 2 32 34 (-228) (306) (78)
    (by decide) (by decide) (by decide) (ARow1747part1) (by decide)
theorem ARow1747 : checkA 1747 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1747 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1747part0]
  decide
theorem RRow1743part2 : blocks chiPrefix (fun q => (q : Int)) 1743 1679 92 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1743 1679 92 18 1744 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1743 1661 1744 (by decide)) (by decide)
theorem RRow1743part1 : blocks chiPrefix (fun q => (q : Int)) 1743 1711 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1743 1711 33 32 92 (72) (-16) (56)
    (by decide) (by decide) (by decide) (RRow1743part2) (by decide)
theorem RRow1743part0 : blocks chiPrefix (fun q => (q : Int)) 1743 1743 1 = (1936 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1743 1743 1 32 33 (1880) (56) (1936)
    (by decide) (by decide) (by decide) (RRow1743part1) (by decide)
theorem RRow1743 : checkR 1743 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1743part0]
  decide
theorem ARow1743part2 : blocks rTable aTable 1743 1679 97 = (622 : Int) := by
  exact blocks_piece rTable aTable 1743 1679 97 17 1744 (622) (0) (622)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1743 1662 1744 (by decide)) (by decide)
theorem ARow1743part1 : blocks rTable aTable 1743 1711 34 = (304 : Int) := by
  exact blocks_piece rTable aTable 1743 1711 34 32 97 (-318) (622) (304)
    (by decide) (by decide) (by decide) (ARow1743part2) (by decide)
theorem ARow1743part0 : blocks rTable aTable 1743 1743 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 1743 1743 2 32 34 (-222) (304) (82)
    (by decide) (by decide) (by decide) (ARow1743part1) (by decide)
theorem ARow1743 : checkA 1743 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1743 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1743part0]
  decide
theorem RRow1739part2 : blocks chiPrefix (fun q => (q : Int)) 1739 1675 92 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1739 1675 92 18 1740 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1739 1657 1740 (by decide)) (by decide)
theorem RRow1739part1 : blocks chiPrefix (fun q => (q : Int)) 1739 1707 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1739 1707 33 32 92 (71) (-15) (56)
    (by decide) (by decide) (by decide) (RRow1739part2) (by decide)
theorem RRow1739part0 : blocks chiPrefix (fun q => (q : Int)) 1739 1739 1 = (1936 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1739 1739 1 32 33 (1880) (56) (1936)
    (by decide) (by decide) (by decide) (RRow1739part1) (by decide)
theorem RRow1739 : checkR 1739 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1739part0]
  decide
theorem ARow1739part2 : blocks rTable aTable 1739 1675 97 = (622 : Int) := by
  exact blocks_piece rTable aTable 1739 1675 97 17 1740 (622) (0) (622)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1739 1658 1740 (by decide)) (by decide)
theorem ARow1739part1 : blocks rTable aTable 1739 1707 34 = (304 : Int) := by
  exact blocks_piece rTable aTable 1739 1707 34 32 97 (-318) (622) (304)
    (by decide) (by decide) (by decide) (ARow1739part2) (by decide)
theorem ARow1739part0 : blocks rTable aTable 1739 1739 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 1739 1739 2 32 34 (-222) (304) (82)
    (by decide) (by decide) (by decide) (ARow1739part1) (by decide)
theorem ARow1739 : checkA 1739 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1739 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1739part0]
  decide
theorem RHigh27single0 : (List.range' 433 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1800 && true) = true
  simp only [RRow1800, Bool.true_and]
theorem RHigh27prefix0 : (List.range' 433 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh27single0
theorem RHigh27single1 : (List.range' 434 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1795 && true) = true
  simp only [RRow1795, Bool.true_and]
theorem RHigh27prefix1 : (List.range' 433 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 1 1 RHigh27prefix0 RHigh27single1
theorem RHigh27single2 : (List.range' 435 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1791 && true) = true
  simp only [RRow1791, Bool.true_and]
theorem RHigh27prefix2 : (List.range' 433 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 2 1 RHigh27prefix1 RHigh27single2
theorem RHigh27single3 : (List.range' 436 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1787 && true) = true
  simp only [RRow1787, Bool.true_and]
theorem RHigh27prefix3 : (List.range' 433 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 3 1 RHigh27prefix2 RHigh27single3
theorem RHigh27single4 : (List.range' 437 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1783 && true) = true
  simp only [RRow1783, Bool.true_and]
theorem RHigh27prefix4 : (List.range' 433 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 4 1 RHigh27prefix3 RHigh27single4
theorem RHigh27single5 : (List.range' 438 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1779 && true) = true
  simp only [RRow1779, Bool.true_and]
theorem RHigh27prefix5 : (List.range' 433 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 5 1 RHigh27prefix4 RHigh27single5
theorem RHigh27single6 : (List.range' 439 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1775 && true) = true
  simp only [RRow1775, Bool.true_and]
theorem RHigh27prefix6 : (List.range' 433 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 6 1 RHigh27prefix5 RHigh27single6
theorem RHigh27single7 : (List.range' 440 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1771 && true) = true
  simp only [RRow1771, Bool.true_and]
theorem RHigh27prefix7 : (List.range' 433 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 7 1 RHigh27prefix6 RHigh27single7
theorem RHigh27single8 : (List.range' 441 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1767 && true) = true
  simp only [RRow1767, Bool.true_and]
theorem RHigh27prefix8 : (List.range' 433 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 8 1 RHigh27prefix7 RHigh27single8
theorem RHigh27single9 : (List.range' 442 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1763 && true) = true
  simp only [RRow1763, Bool.true_and]
theorem RHigh27prefix9 : (List.range' 433 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 9 1 RHigh27prefix8 RHigh27single9
theorem RHigh27single10 : (List.range' 443 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1759 && true) = true
  simp only [RRow1759, Bool.true_and]
theorem RHigh27prefix10 : (List.range' 433 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 10 1 RHigh27prefix9 RHigh27single10
theorem RHigh27single11 : (List.range' 444 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1755 && true) = true
  simp only [RRow1755, Bool.true_and]
theorem RHigh27prefix11 : (List.range' 433 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 11 1 RHigh27prefix10 RHigh27single11
theorem RHigh27single12 : (List.range' 445 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1751 && true) = true
  simp only [RRow1751, Bool.true_and]
theorem RHigh27prefix12 : (List.range' 433 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 12 1 RHigh27prefix11 RHigh27single12
theorem RHigh27single13 : (List.range' 446 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1747 && true) = true
  simp only [RRow1747, Bool.true_and]
theorem RHigh27prefix13 : (List.range' 433 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 13 1 RHigh27prefix12 RHigh27single13
theorem RHigh27single14 : (List.range' 447 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1743 && true) = true
  simp only [RRow1743, Bool.true_and]
theorem RHigh27prefix14 : (List.range' 433 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 14 1 RHigh27prefix13 RHigh27single14
theorem RHigh27single15 : (List.range' 448 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1739 && true) = true
  simp only [RRow1739, Bool.true_and]
theorem RHigh27prefix15 : (List.range' 433 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 433 15 1 RHigh27prefix14 RHigh27single15
theorem RHigh27 : (List.range' 433 16).all (fun k => checkR (limit/k)) = true := RHigh27prefix15
theorem AHigh27single0 : (List.range' 433 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1800 && true) = true
  simp only [ARow1800, Bool.true_and]
theorem AHigh27prefix0 : (List.range' 433 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh27single0
theorem AHigh27single1 : (List.range' 434 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1795 && true) = true
  simp only [ARow1795, Bool.true_and]
theorem AHigh27prefix1 : (List.range' 433 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 1 1 AHigh27prefix0 AHigh27single1
theorem AHigh27single2 : (List.range' 435 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1791 && true) = true
  simp only [ARow1791, Bool.true_and]
theorem AHigh27prefix2 : (List.range' 433 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 2 1 AHigh27prefix1 AHigh27single2
theorem AHigh27single3 : (List.range' 436 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1787 && true) = true
  simp only [ARow1787, Bool.true_and]
theorem AHigh27prefix3 : (List.range' 433 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 3 1 AHigh27prefix2 AHigh27single3
theorem AHigh27single4 : (List.range' 437 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1783 && true) = true
  simp only [ARow1783, Bool.true_and]
theorem AHigh27prefix4 : (List.range' 433 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 4 1 AHigh27prefix3 AHigh27single4
theorem AHigh27single5 : (List.range' 438 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1779 && true) = true
  simp only [ARow1779, Bool.true_and]
theorem AHigh27prefix5 : (List.range' 433 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 5 1 AHigh27prefix4 AHigh27single5
theorem AHigh27single6 : (List.range' 439 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1775 && true) = true
  simp only [ARow1775, Bool.true_and]
theorem AHigh27prefix6 : (List.range' 433 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 6 1 AHigh27prefix5 AHigh27single6
theorem AHigh27single7 : (List.range' 440 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1771 && true) = true
  simp only [ARow1771, Bool.true_and]
theorem AHigh27prefix7 : (List.range' 433 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 7 1 AHigh27prefix6 AHigh27single7
theorem AHigh27single8 : (List.range' 441 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1767 && true) = true
  simp only [ARow1767, Bool.true_and]
theorem AHigh27prefix8 : (List.range' 433 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 8 1 AHigh27prefix7 AHigh27single8
theorem AHigh27single9 : (List.range' 442 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1763 && true) = true
  simp only [ARow1763, Bool.true_and]
theorem AHigh27prefix9 : (List.range' 433 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 9 1 AHigh27prefix8 AHigh27single9
theorem AHigh27single10 : (List.range' 443 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1759 && true) = true
  simp only [ARow1759, Bool.true_and]
theorem AHigh27prefix10 : (List.range' 433 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 10 1 AHigh27prefix9 AHigh27single10
theorem AHigh27single11 : (List.range' 444 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1755 && true) = true
  simp only [ARow1755, Bool.true_and]
theorem AHigh27prefix11 : (List.range' 433 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 11 1 AHigh27prefix10 AHigh27single11
theorem AHigh27single12 : (List.range' 445 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1751 && true) = true
  simp only [ARow1751, Bool.true_and]
theorem AHigh27prefix12 : (List.range' 433 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 12 1 AHigh27prefix11 AHigh27single12
theorem AHigh27single13 : (List.range' 446 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1747 && true) = true
  simp only [ARow1747, Bool.true_and]
theorem AHigh27prefix13 : (List.range' 433 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 13 1 AHigh27prefix12 AHigh27single13
theorem AHigh27single14 : (List.range' 447 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1743 && true) = true
  simp only [ARow1743, Bool.true_and]
theorem AHigh27prefix14 : (List.range' 433 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 14 1 AHigh27prefix13 AHigh27single14
theorem AHigh27single15 : (List.range' 448 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1739 && true) = true
  simp only [ARow1739, Bool.true_and]
theorem AHigh27prefix15 : (List.range' 433 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 433 15 1 AHigh27prefix14 AHigh27single15
theorem AHigh27 : (List.range' 433 16).all (fun k => checkA (limit/k)) = true := AHigh27prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1869part2 : blocks chiPrefix (fun q => (q : Int)) 1869 1805 85 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1869 1805 85 21 1870 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1869 1784 1870 (by decide)) (by decide)
theorem RRow1869part1 : blocks chiPrefix (fun q => (q : Int)) 1869 1837 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1869 1837 33 32 85 (79) (-21) (58)
    (by decide) (by decide) (by decide) (RRow1869part2) (by decide)
theorem RRow1869part0 : blocks chiPrefix (fun q => (q : Int)) 1869 1869 1 = (2075 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1869 1869 1 32 33 (2017) (58) (2075)
    (by decide) (by decide) (by decide) (RRow1869part1) (by decide)
theorem RRow1869 : checkR 1869 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1869part0]
  decide
theorem ARow1869part2 : blocks rTable aTable 1869 1805 90 = (612 : Int) := by
  exact blocks_piece rTable aTable 1869 1805 90 20 1870 (612) (0) (612)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1869 1785 1870 (by decide)) (by decide)
theorem ARow1869part1 : blocks rTable aTable 1869 1837 34 = (335 : Int) := by
  exact blocks_piece rTable aTable 1869 1837 34 32 90 (-277) (612) (335)
    (by decide) (by decide) (by decide) (ARow1869part2) (by decide)
theorem ARow1869part0 : blocks rTable aTable 1869 1869 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 1869 1869 2 32 34 (-300) (335) (35)
    (by decide) (by decide) (by decide) (ARow1869part1) (by decide)
theorem ARow1869 : checkA 1869 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1869 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1869part0]
  decide
theorem RRow1864part2 : blocks chiPrefix (fun q => (q : Int)) 1864 1800 85 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1864 1800 85 21 1865 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1864 1779 1865 (by decide)) (by decide)
theorem RRow1864part1 : blocks chiPrefix (fun q => (q : Int)) 1864 1832 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1864 1832 33 32 85 (79) (-21) (58)
    (by decide) (by decide) (by decide) (RRow1864part2) (by decide)
theorem RRow1864part0 : blocks chiPrefix (fun q => (q : Int)) 1864 1864 1 = (2071 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1864 1864 1 32 33 (2013) (58) (2071)
    (by decide) (by decide) (by decide) (RRow1864part1) (by decide)
theorem RRow1864 : checkR 1864 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1864part0]
  decide
theorem ARow1864part2 : blocks rTable aTable 1864 1800 89 = (594 : Int) := by
  exact blocks_piece rTable aTable 1864 1800 89 20 1865 (594) (0) (594)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1864 1780 1865 (by decide)) (by decide)
theorem ARow1864part1 : blocks rTable aTable 1864 1832 34 = (331 : Int) := by
  exact blocks_piece rTable aTable 1864 1832 34 32 89 (-263) (594) (331)
    (by decide) (by decide) (by decide) (ARow1864part2) (by decide)
theorem ARow1864part0 : blocks rTable aTable 1864 1864 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 1864 1864 2 32 34 (-300) (331) (31)
    (by decide) (by decide) (by decide) (ARow1864part1) (by decide)
theorem ARow1864 : checkA 1864 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1864 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1864part0]
  decide
theorem RRow1860part2 : blocks chiPrefix (fun q => (q : Int)) 1860 1796 85 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1860 1796 85 21 1861 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1860 1775 1861 (by decide)) (by decide)
theorem RRow1860part1 : blocks chiPrefix (fun q => (q : Int)) 1860 1828 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1860 1828 33 32 85 (78) (-18) (60)
    (by decide) (by decide) (by decide) (RRow1860part2) (by decide)
theorem RRow1860part0 : blocks chiPrefix (fun q => (q : Int)) 1860 1860 1 = (2067 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1860 1860 1 32 33 (2007) (60) (2067)
    (by decide) (by decide) (by decide) (RRow1860part1) (by decide)
theorem RRow1860 : checkR 1860 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1860part0]
  decide
theorem ARow1860part2 : blocks rTable aTable 1860 1796 89 = (596 : Int) := by
  exact blocks_piece rTable aTable 1860 1796 89 20 1861 (596) (0) (596)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1860 1776 1861 (by decide)) (by decide)
theorem ARow1860part1 : blocks rTable aTable 1860 1828 34 = (333 : Int) := by
  exact blocks_piece rTable aTable 1860 1828 34 32 89 (-263) (596) (333)
    (by decide) (by decide) (by decide) (ARow1860part2) (by decide)
theorem ARow1860part0 : blocks rTable aTable 1860 1860 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 1860 1860 2 32 34 (-302) (333) (31)
    (by decide) (by decide) (by decide) (ARow1860part1) (by decide)
theorem ARow1860 : checkA 1860 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1860 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1860part0]
  decide
theorem RRow1855part2 : blocks chiPrefix (fun q => (q : Int)) 1855 1791 85 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1855 1791 85 21 1856 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1855 1770 1856 (by decide)) (by decide)
theorem RRow1855part1 : blocks chiPrefix (fun q => (q : Int)) 1855 1823 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1855 1823 33 32 85 (78) (-23) (55)
    (by decide) (by decide) (by decide) (RRow1855part2) (by decide)
theorem RRow1855part0 : blocks chiPrefix (fun q => (q : Int)) 1855 1855 1 = (2059 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1855 1855 1 32 33 (2004) (55) (2059)
    (by decide) (by decide) (by decide) (RRow1855part1) (by decide)
theorem RRow1855 : checkR 1855 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1855part0]
  decide
theorem ARow1855part2 : blocks rTable aTable 1855 1791 89 = (596 : Int) := by
  exact blocks_piece rTable aTable 1855 1791 89 20 1856 (596) (0) (596)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1855 1771 1856 (by decide)) (by decide)
theorem ARow1855part1 : blocks rTable aTable 1855 1823 34 = (333 : Int) := by
  exact blocks_piece rTable aTable 1855 1823 34 32 89 (-263) (596) (333)
    (by decide) (by decide) (by decide) (ARow1855part2) (by decide)
theorem ARow1855part0 : blocks rTable aTable 1855 1855 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 1855 1855 2 32 34 (-294) (333) (39)
    (by decide) (by decide) (by decide) (ARow1855part1) (by decide)
theorem ARow1855 : checkA 1855 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1855 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1855part0]
  decide
theorem RRow1851part2 : blocks chiPrefix (fun q => (q : Int)) 1851 1787 85 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1851 1787 85 21 1852 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1851 1766 1852 (by decide)) (by decide)
theorem RRow1851part1 : blocks chiPrefix (fun q => (q : Int)) 1851 1819 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1851 1819 33 32 85 (78) (-18) (60)
    (by decide) (by decide) (by decide) (RRow1851part2) (by decide)
theorem RRow1851part0 : blocks chiPrefix (fun q => (q : Int)) 1851 1851 1 = (2059 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1851 1851 1 32 33 (1999) (60) (2059)
    (by decide) (by decide) (by decide) (RRow1851part1) (by decide)
theorem RRow1851 : checkR 1851 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1851part0]
  decide
theorem ARow1851part2 : blocks rTable aTable 1851 1787 89 = (596 : Int) := by
  exact blocks_piece rTable aTable 1851 1787 89 20 1852 (596) (0) (596)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1851 1767 1852 (by decide)) (by decide)
theorem ARow1851part1 : blocks rTable aTable 1851 1819 34 = (333 : Int) := by
  exact blocks_piece rTable aTable 1851 1819 34 32 89 (-263) (596) (333)
    (by decide) (by decide) (by decide) (ARow1851part2) (by decide)
theorem ARow1851part0 : blocks rTable aTable 1851 1851 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 1851 1851 2 32 34 (-294) (333) (39)
    (by decide) (by decide) (by decide) (ARow1851part1) (by decide)
theorem ARow1851 : checkA 1851 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1851 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1851part0]
  decide
theorem RRow1846part2 : blocks chiPrefix (fun q => (q : Int)) 1846 1782 88 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1846 1782 88 20 1847 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1846 1762 1847 (by decide)) (by decide)
theorem RRow1846part1 : blocks chiPrefix (fun q => (q : Int)) 1846 1814 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1846 1814 33 32 88 (36) (23) (59)
    (by decide) (by decide) (by decide) (RRow1846part2) (by decide)
theorem RRow1846part0 : blocks chiPrefix (fun q => (q : Int)) 1846 1846 1 = (2052 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1846 1846 1 32 33 (1993) (59) (2052)
    (by decide) (by decide) (by decide) (RRow1846part1) (by decide)
theorem RRow1846 : checkR 1846 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1846part0]
  decide
theorem ARow1846part2 : blocks rTable aTable 1846 1782 93 = (607 : Int) := by
  exact blocks_piece rTable aTable 1846 1782 93 19 1847 (607) (0) (607)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1846 1763 1847 (by decide)) (by decide)
theorem ARow1846part1 : blocks rTable aTable 1846 1814 34 = (334 : Int) := by
  exact blocks_piece rTable aTable 1846 1814 34 32 93 (-273) (607) (334)
    (by decide) (by decide) (by decide) (ARow1846part2) (by decide)
theorem ARow1846part0 : blocks rTable aTable 1846 1846 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 1846 1846 2 32 34 (-290) (334) (44)
    (by decide) (by decide) (by decide) (ARow1846part1) (by decide)
theorem ARow1846 : checkA 1846 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1846 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1846part0]
  decide
theorem RRow1842part2 : blocks chiPrefix (fun q => (q : Int)) 1842 1778 88 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1842 1778 88 20 1843 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1842 1758 1843 (by decide)) (by decide)
theorem RRow1842part1 : blocks chiPrefix (fun q => (q : Int)) 1842 1810 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1842 1810 33 32 88 (37) (22) (59)
    (by decide) (by decide) (by decide) (RRow1842part2) (by decide)
theorem RRow1842part0 : blocks chiPrefix (fun q => (q : Int)) 1842 1842 1 = (2048 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1842 1842 1 32 33 (1989) (59) (2048)
    (by decide) (by decide) (by decide) (RRow1842part1) (by decide)
theorem RRow1842 : checkR 1842 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1842part0]
  decide
theorem ARow1842part2 : blocks rTable aTable 1842 1778 93 = (607 : Int) := by
  exact blocks_piece rTable aTable 1842 1778 93 19 1843 (607) (0) (607)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1842 1759 1843 (by decide)) (by decide)
theorem ARow1842part1 : blocks rTable aTable 1842 1810 34 = (334 : Int) := by
  exact blocks_piece rTable aTable 1842 1810 34 32 93 (-273) (607) (334)
    (by decide) (by decide) (by decide) (ARow1842part2) (by decide)
theorem ARow1842part0 : blocks rTable aTable 1842 1842 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 1842 1842 2 32 34 (-286) (334) (48)
    (by decide) (by decide) (by decide) (ARow1842part1) (by decide)
theorem ARow1842 : checkA 1842 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1842 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1842part0]
  decide
theorem RRow1838part2 : blocks chiPrefix (fun q => (q : Int)) 1838 1774 88 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1838 1774 88 20 1839 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1838 1754 1839 (by decide)) (by decide)
theorem RRow1838part1 : blocks chiPrefix (fun q => (q : Int)) 1838 1806 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1838 1806 33 32 88 (37) (21) (58)
    (by decide) (by decide) (by decide) (RRow1838part2) (by decide)
theorem RRow1838part0 : blocks chiPrefix (fun q => (q : Int)) 1838 1838 1 = (2044 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1838 1838 1 32 33 (1986) (58) (2044)
    (by decide) (by decide) (by decide) (RRow1838part1) (by decide)
theorem RRow1838 : checkR 1838 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1838part0]
  decide
theorem ARow1838part2 : blocks rTable aTable 1838 1774 92 = (607 : Int) := by
  exact blocks_piece rTable aTable 1838 1774 92 19 1839 (607) (0) (607)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1838 1755 1839 (by decide)) (by decide)
theorem ARow1838part1 : blocks rTable aTable 1838 1806 34 = (334 : Int) := by
  exact blocks_piece rTable aTable 1838 1806 34 32 92 (-273) (607) (334)
    (by decide) (by decide) (by decide) (ARow1838part2) (by decide)
theorem ARow1838part0 : blocks rTable aTable 1838 1838 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 1838 1838 2 32 34 (-290) (334) (44)
    (by decide) (by decide) (by decide) (ARow1838part1) (by decide)
theorem ARow1838 : checkA 1838 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1838 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1838part0]
  decide
theorem RRow1833part2 : blocks chiPrefix (fun q => (q : Int)) 1833 1769 88 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1833 1769 88 20 1834 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1833 1749 1834 (by decide)) (by decide)
theorem RRow1833part1 : blocks chiPrefix (fun q => (q : Int)) 1833 1801 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1833 1801 33 32 88 (36) (22) (58)
    (by decide) (by decide) (by decide) (RRow1833part2) (by decide)
theorem RRow1833part0 : blocks chiPrefix (fun q => (q : Int)) 1833 1833 1 = (2036 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1833 1833 1 32 33 (1978) (58) (2036)
    (by decide) (by decide) (by decide) (RRow1833part1) (by decide)
theorem RRow1833 : checkR 1833 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1833part0]
  decide
theorem ARow1833part2 : blocks rTable aTable 1833 1769 92 = (619 : Int) := by
  exact blocks_piece rTable aTable 1833 1769 92 19 1834 (619) (0) (619)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1833 1750 1834 (by decide)) (by decide)
theorem ARow1833part1 : blocks rTable aTable 1833 1801 34 = (314 : Int) := by
  exact blocks_piece rTable aTable 1833 1801 34 32 92 (-305) (619) (314)
    (by decide) (by decide) (by decide) (ARow1833part2) (by decide)
theorem ARow1833part0 : blocks rTable aTable 1833 1833 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 1833 1833 2 32 34 (-262) (314) (52)
    (by decide) (by decide) (by decide) (ARow1833part1) (by decide)
theorem ARow1833 : checkA 1833 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1833 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1833part0]
  decide
theorem RRow1829part2 : blocks chiPrefix (fun q => (q : Int)) 1829 1765 88 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1829 1765 88 20 1830 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1829 1745 1830 (by decide)) (by decide)
theorem RRow1829part1 : blocks chiPrefix (fun q => (q : Int)) 1829 1797 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1829 1797 33 32 88 (39) (22) (61)
    (by decide) (by decide) (by decide) (RRow1829part2) (by decide)
theorem RRow1829part0 : blocks chiPrefix (fun q => (q : Int)) 1829 1829 1 = (2036 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1829 1829 1 32 33 (1975) (61) (2036)
    (by decide) (by decide) (by decide) (RRow1829part1) (by decide)
theorem RRow1829 : checkR 1829 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1829part0]
  decide
theorem ARow1829part2 : blocks rTable aTable 1829 1765 92 = (619 : Int) := by
  exact blocks_piece rTable aTable 1829 1765 92 19 1830 (619) (0) (619)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1829 1746 1830 (by decide)) (by decide)
theorem ARow1829part1 : blocks rTable aTable 1829 1797 34 = (314 : Int) := by
  exact blocks_piece rTable aTable 1829 1797 34 32 92 (-305) (619) (314)
    (by decide) (by decide) (by decide) (ARow1829part2) (by decide)
theorem ARow1829part0 : blocks rTable aTable 1829 1829 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 1829 1829 2 32 34 (-262) (314) (52)
    (by decide) (by decide) (by decide) (ARow1829part1) (by decide)
theorem ARow1829 : checkA 1829 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1829 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1829part0]
  decide
theorem RRow1825part2 : blocks chiPrefix (fun q => (q : Int)) 1825 1761 87 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1825 1761 87 20 1826 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1825 1741 1826 (by decide)) (by decide)
theorem RRow1825part1 : blocks chiPrefix (fun q => (q : Int)) 1825 1793 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1825 1793 33 32 87 (59) (-1) (58)
    (by decide) (by decide) (by decide) (RRow1825part2) (by decide)
theorem RRow1825part0 : blocks chiPrefix (fun q => (q : Int)) 1825 1825 1 = (2030 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1825 1825 1 32 33 (1972) (58) (2030)
    (by decide) (by decide) (by decide) (RRow1825part1) (by decide)
theorem RRow1825 : checkR 1825 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1825part0]
  decide
theorem ARow1825part2 : blocks rTable aTable 1825 1761 92 = (621 : Int) := by
  exact blocks_piece rTable aTable 1825 1761 92 19 1826 (621) (0) (621)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1825 1742 1826 (by decide)) (by decide)
theorem ARow1825part1 : blocks rTable aTable 1825 1793 34 = (312 : Int) := by
  exact blocks_piece rTable aTable 1825 1793 34 32 92 (-309) (621) (312)
    (by decide) (by decide) (by decide) (ARow1825part2) (by decide)
theorem ARow1825part0 : blocks rTable aTable 1825 1825 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 1825 1825 2 32 34 (-266) (312) (46)
    (by decide) (by decide) (by decide) (ARow1825part1) (by decide)
theorem ARow1825 : checkA 1825 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1825 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1825part0]
  decide
theorem RRow1821part2 : blocks chiPrefix (fun q => (q : Int)) 1821 1757 87 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1821 1757 87 20 1822 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1821 1737 1822 (by decide)) (by decide)
theorem RRow1821part1 : blocks chiPrefix (fun q => (q : Int)) 1821 1789 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1821 1789 33 32 87 (57) (1) (58)
    (by decide) (by decide) (by decide) (RRow1821part2) (by decide)
theorem RRow1821part0 : blocks chiPrefix (fun q => (q : Int)) 1821 1821 1 = (2024 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1821 1821 1 32 33 (1966) (58) (2024)
    (by decide) (by decide) (by decide) (RRow1821part1) (by decide)
theorem RRow1821 : checkR 1821 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1821part0]
  decide
theorem ARow1821part2 : blocks rTable aTable 1821 1757 92 = (623 : Int) := by
  exact blocks_piece rTable aTable 1821 1757 92 19 1822 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1821 1738 1822 (by decide)) (by decide)
theorem ARow1821part1 : blocks rTable aTable 1821 1789 34 = (316 : Int) := by
  exact blocks_piece rTable aTable 1821 1789 34 32 92 (-307) (623) (316)
    (by decide) (by decide) (by decide) (ARow1821part2) (by decide)
theorem ARow1821part0 : blocks rTable aTable 1821 1821 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 1821 1821 2 32 34 (-272) (316) (44)
    (by decide) (by decide) (by decide) (ARow1821part1) (by decide)
theorem ARow1821 : checkA 1821 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1821 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1821part0]
  decide
theorem RRow1816part2 : blocks chiPrefix (fun q => (q : Int)) 1816 1752 87 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1816 1752 87 20 1817 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1816 1732 1817 (by decide)) (by decide)
theorem RRow1816part1 : blocks chiPrefix (fun q => (q : Int)) 1816 1784 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1816 1784 33 32 87 (56) (3) (59)
    (by decide) (by decide) (by decide) (RRow1816part2) (by decide)
theorem RRow1816part0 : blocks chiPrefix (fun q => (q : Int)) 1816 1816 1 = (2020 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1816 1816 1 32 33 (1961) (59) (2020)
    (by decide) (by decide) (by decide) (RRow1816part1) (by decide)
theorem RRow1816 : checkR 1816 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1816part0]
  decide
theorem ARow1816part2 : blocks rTable aTable 1816 1752 91 = (623 : Int) := by
  exact blocks_piece rTable aTable 1816 1752 91 19 1817 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1816 1733 1817 (by decide)) (by decide)
theorem ARow1816part1 : blocks rTable aTable 1816 1784 34 = (316 : Int) := by
  exact blocks_piece rTable aTable 1816 1784 34 32 91 (-307) (623) (316)
    (by decide) (by decide) (by decide) (ARow1816part2) (by decide)
theorem ARow1816part0 : blocks rTable aTable 1816 1816 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 1816 1816 2 32 34 (-268) (316) (48)
    (by decide) (by decide) (by decide) (ARow1816part1) (by decide)
theorem ARow1816 : checkA 1816 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1816 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1816part0]
  decide
theorem RRow1812part2 : blocks chiPrefix (fun q => (q : Int)) 1812 1748 87 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1812 1748 87 20 1813 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1812 1728 1813 (by decide)) (by decide)
theorem RRow1812part1 : blocks chiPrefix (fun q => (q : Int)) 1812 1780 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1812 1780 33 32 87 (56) (2) (58)
    (by decide) (by decide) (by decide) (RRow1812part2) (by decide)
theorem RRow1812part0 : blocks chiPrefix (fun q => (q : Int)) 1812 1812 1 = (2016 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1812 1812 1 32 33 (1958) (58) (2016)
    (by decide) (by decide) (by decide) (RRow1812part1) (by decide)
theorem RRow1812 : checkR 1812 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1812part0]
  decide
theorem ARow1812part2 : blocks rTable aTable 1812 1748 91 = (623 : Int) := by
  exact blocks_piece rTable aTable 1812 1748 91 19 1813 (623) (0) (623)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1812 1729 1813 (by decide)) (by decide)
theorem ARow1812part1 : blocks rTable aTable 1812 1780 34 = (316 : Int) := by
  exact blocks_piece rTable aTable 1812 1780 34 32 91 (-307) (623) (316)
    (by decide) (by decide) (by decide) (ARow1812part2) (by decide)
theorem ARow1812part0 : blocks rTable aTable 1812 1812 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 1812 1812 2 32 34 (-264) (316) (52)
    (by decide) (by decide) (by decide) (ARow1812part1) (by decide)
theorem ARow1812 : checkA 1812 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1812 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1812part0]
  decide
theorem RRow1808part2 : blocks chiPrefix (fun q => (q : Int)) 1808 1744 87 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1808 1744 87 20 1809 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1808 1724 1809 (by decide)) (by decide)
theorem RRow1808part1 : blocks chiPrefix (fun q => (q : Int)) 1808 1776 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1808 1776 33 32 87 (55) (0) (55)
    (by decide) (by decide) (by decide) (RRow1808part2) (by decide)
theorem RRow1808part0 : blocks chiPrefix (fun q => (q : Int)) 1808 1808 1 = (2006 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1808 1808 1 32 33 (1951) (55) (2006)
    (by decide) (by decide) (by decide) (RRow1808part1) (by decide)
theorem RRow1808 : checkR 1808 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1808part0]
  decide
theorem ARow1808part2 : blocks rTable aTable 1808 1744 91 = (613 : Int) := by
  exact blocks_piece rTable aTable 1808 1744 91 19 1809 (613) (0) (613)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1808 1725 1809 (by decide)) (by decide)
theorem ARow1808part1 : blocks rTable aTable 1808 1776 34 = (314 : Int) := by
  exact blocks_piece rTable aTable 1808 1776 34 32 91 (-299) (613) (314)
    (by decide) (by decide) (by decide) (ARow1808part2) (by decide)
theorem ARow1808part0 : blocks rTable aTable 1808 1808 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 1808 1808 2 32 34 (-256) (314) (58)
    (by decide) (by decide) (by decide) (ARow1808part1) (by decide)
theorem ARow1808 : checkA 1808 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1808 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1808part0]
  decide
theorem RRow1804part2 : blocks chiPrefix (fun q => (q : Int)) 1804 1740 91 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1804 1740 91 19 1805 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1804 1721 1805 (by decide)) (by decide)
theorem RRow1804part1 : blocks chiPrefix (fun q => (q : Int)) 1804 1772 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1804 1772 33 32 91 (54) (1) (55)
    (by decide) (by decide) (by decide) (RRow1804part2) (by decide)
theorem RRow1804part0 : blocks chiPrefix (fun q => (q : Int)) 1804 1804 1 = (2004 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1804 1804 1 32 33 (1949) (55) (2004)
    (by decide) (by decide) (by decide) (RRow1804part1) (by decide)
theorem RRow1804 : checkR 1804 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1804part0]
  decide
theorem ARow1804part2 : blocks rTable aTable 1804 1740 95 = (611 : Int) := by
  exact blocks_piece rTable aTable 1804 1740 95 18 1805 (611) (0) (611)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1804 1722 1805 (by decide)) (by decide)
theorem ARow1804part1 : blocks rTable aTable 1804 1772 34 = (312 : Int) := by
  exact blocks_piece rTable aTable 1804 1772 34 32 95 (-299) (611) (312)
    (by decide) (by decide) (by decide) (ARow1804part2) (by decide)
theorem ARow1804part0 : blocks rTable aTable 1804 1804 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 1804 1804 2 32 34 (-256) (312) (56)
    (by decide) (by decide) (by decide) (ARow1804part1) (by decide)
theorem ARow1804 : checkA 1804 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1804 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1804part0]
  decide
theorem RHigh26single0 : (List.range' 417 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1869 && true) = true
  simp only [RRow1869, Bool.true_and]
theorem RHigh26prefix0 : (List.range' 417 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh26single0
theorem RHigh26single1 : (List.range' 418 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1864 && true) = true
  simp only [RRow1864, Bool.true_and]
theorem RHigh26prefix1 : (List.range' 417 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 1 1 RHigh26prefix0 RHigh26single1
theorem RHigh26single2 : (List.range' 419 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1860 && true) = true
  simp only [RRow1860, Bool.true_and]
theorem RHigh26prefix2 : (List.range' 417 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 2 1 RHigh26prefix1 RHigh26single2
theorem RHigh26single3 : (List.range' 420 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1855 && true) = true
  simp only [RRow1855, Bool.true_and]
theorem RHigh26prefix3 : (List.range' 417 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 3 1 RHigh26prefix2 RHigh26single3
theorem RHigh26single4 : (List.range' 421 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1851 && true) = true
  simp only [RRow1851, Bool.true_and]
theorem RHigh26prefix4 : (List.range' 417 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 4 1 RHigh26prefix3 RHigh26single4
theorem RHigh26single5 : (List.range' 422 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1846 && true) = true
  simp only [RRow1846, Bool.true_and]
theorem RHigh26prefix5 : (List.range' 417 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 5 1 RHigh26prefix4 RHigh26single5
theorem RHigh26single6 : (List.range' 423 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1842 && true) = true
  simp only [RRow1842, Bool.true_and]
theorem RHigh26prefix6 : (List.range' 417 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 6 1 RHigh26prefix5 RHigh26single6
theorem RHigh26single7 : (List.range' 424 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1838 && true) = true
  simp only [RRow1838, Bool.true_and]
theorem RHigh26prefix7 : (List.range' 417 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 7 1 RHigh26prefix6 RHigh26single7
theorem RHigh26single8 : (List.range' 425 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1833 && true) = true
  simp only [RRow1833, Bool.true_and]
theorem RHigh26prefix8 : (List.range' 417 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 8 1 RHigh26prefix7 RHigh26single8
theorem RHigh26single9 : (List.range' 426 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1829 && true) = true
  simp only [RRow1829, Bool.true_and]
theorem RHigh26prefix9 : (List.range' 417 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 9 1 RHigh26prefix8 RHigh26single9
theorem RHigh26single10 : (List.range' 427 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1825 && true) = true
  simp only [RRow1825, Bool.true_and]
theorem RHigh26prefix10 : (List.range' 417 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 10 1 RHigh26prefix9 RHigh26single10
theorem RHigh26single11 : (List.range' 428 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1821 && true) = true
  simp only [RRow1821, Bool.true_and]
theorem RHigh26prefix11 : (List.range' 417 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 11 1 RHigh26prefix10 RHigh26single11
theorem RHigh26single12 : (List.range' 429 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1816 && true) = true
  simp only [RRow1816, Bool.true_and]
theorem RHigh26prefix12 : (List.range' 417 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 12 1 RHigh26prefix11 RHigh26single12
theorem RHigh26single13 : (List.range' 430 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1812 && true) = true
  simp only [RRow1812, Bool.true_and]
theorem RHigh26prefix13 : (List.range' 417 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 13 1 RHigh26prefix12 RHigh26single13
theorem RHigh26single14 : (List.range' 431 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1808 && true) = true
  simp only [RRow1808, Bool.true_and]
theorem RHigh26prefix14 : (List.range' 417 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 14 1 RHigh26prefix13 RHigh26single14
theorem RHigh26single15 : (List.range' 432 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1804 && true) = true
  simp only [RRow1804, Bool.true_and]
theorem RHigh26prefix15 : (List.range' 417 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 417 15 1 RHigh26prefix14 RHigh26single15
theorem RHigh26 : (List.range' 417 16).all (fun k => checkR (limit/k)) = true := RHigh26prefix15
theorem AHigh26single0 : (List.range' 417 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1869 && true) = true
  simp only [ARow1869, Bool.true_and]
theorem AHigh26prefix0 : (List.range' 417 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh26single0
theorem AHigh26single1 : (List.range' 418 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1864 && true) = true
  simp only [ARow1864, Bool.true_and]
theorem AHigh26prefix1 : (List.range' 417 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 1 1 AHigh26prefix0 AHigh26single1
theorem AHigh26single2 : (List.range' 419 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1860 && true) = true
  simp only [ARow1860, Bool.true_and]
theorem AHigh26prefix2 : (List.range' 417 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 2 1 AHigh26prefix1 AHigh26single2
theorem AHigh26single3 : (List.range' 420 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1855 && true) = true
  simp only [ARow1855, Bool.true_and]
theorem AHigh26prefix3 : (List.range' 417 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 3 1 AHigh26prefix2 AHigh26single3
theorem AHigh26single4 : (List.range' 421 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1851 && true) = true
  simp only [ARow1851, Bool.true_and]
theorem AHigh26prefix4 : (List.range' 417 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 4 1 AHigh26prefix3 AHigh26single4
theorem AHigh26single5 : (List.range' 422 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1846 && true) = true
  simp only [ARow1846, Bool.true_and]
theorem AHigh26prefix5 : (List.range' 417 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 5 1 AHigh26prefix4 AHigh26single5
theorem AHigh26single6 : (List.range' 423 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1842 && true) = true
  simp only [ARow1842, Bool.true_and]
theorem AHigh26prefix6 : (List.range' 417 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 6 1 AHigh26prefix5 AHigh26single6
theorem AHigh26single7 : (List.range' 424 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1838 && true) = true
  simp only [ARow1838, Bool.true_and]
theorem AHigh26prefix7 : (List.range' 417 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 7 1 AHigh26prefix6 AHigh26single7
theorem AHigh26single8 : (List.range' 425 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1833 && true) = true
  simp only [ARow1833, Bool.true_and]
theorem AHigh26prefix8 : (List.range' 417 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 8 1 AHigh26prefix7 AHigh26single8
theorem AHigh26single9 : (List.range' 426 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1829 && true) = true
  simp only [ARow1829, Bool.true_and]
theorem AHigh26prefix9 : (List.range' 417 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 9 1 AHigh26prefix8 AHigh26single9
theorem AHigh26single10 : (List.range' 427 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1825 && true) = true
  simp only [ARow1825, Bool.true_and]
theorem AHigh26prefix10 : (List.range' 417 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 10 1 AHigh26prefix9 AHigh26single10
theorem AHigh26single11 : (List.range' 428 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1821 && true) = true
  simp only [ARow1821, Bool.true_and]
theorem AHigh26prefix11 : (List.range' 417 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 11 1 AHigh26prefix10 AHigh26single11
theorem AHigh26single12 : (List.range' 429 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1816 && true) = true
  simp only [ARow1816, Bool.true_and]
theorem AHigh26prefix12 : (List.range' 417 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 12 1 AHigh26prefix11 AHigh26single12
theorem AHigh26single13 : (List.range' 430 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1812 && true) = true
  simp only [ARow1812, Bool.true_and]
theorem AHigh26prefix13 : (List.range' 417 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 13 1 AHigh26prefix12 AHigh26single13
theorem AHigh26single14 : (List.range' 431 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1808 && true) = true
  simp only [ARow1808, Bool.true_and]
theorem AHigh26prefix14 : (List.range' 417 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 14 1 AHigh26prefix13 AHigh26single14
theorem AHigh26single15 : (List.range' 432 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1804 && true) = true
  simp only [ARow1804, Bool.true_and]
theorem AHigh26prefix15 : (List.range' 417 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 417 15 1 AHigh26prefix14 AHigh26single15
theorem AHigh26 : (List.range' 417 16).all (fun k => checkA (limit/k)) = true := AHigh26prefix15
end SunIdealNumeric

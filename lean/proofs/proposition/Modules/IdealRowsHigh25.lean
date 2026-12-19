import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1943part2 : blocks chiPrefix (fun q => (q : Int)) 1943 1879 81 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1943 1879 81 23 1944 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1943 1856 1944 (by decide)) (by decide)
theorem RRow1943part1 : blocks chiPrefix (fun q => (q : Int)) 1943 1911 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1943 1911 33 32 81 (36) (24) (60)
    (by decide) (by decide) (by decide) (RRow1943part2) (by decide)
theorem RRow1943part0 : blocks chiPrefix (fun q => (q : Int)) 1943 1943 1 = (2157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1943 1943 1 32 33 (2097) (60) (2157)
    (by decide) (by decide) (by decide) (RRow1943part1) (by decide)
theorem RRow1943 : checkR 1943 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1943part0]
  decide
theorem ARow1943part2 : blocks rTable aTable 1943 1879 85 = (561 : Int) := by
  exact blocks_piece rTable aTable 1943 1879 85 22 1944 (561) (0) (561)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1943 1857 1944 (by decide)) (by decide)
theorem ARow1943part1 : blocks rTable aTable 1943 1911 34 = (360 : Int) := by
  exact blocks_piece rTable aTable 1943 1911 34 32 85 (-201) (561) (360)
    (by decide) (by decide) (by decide) (ARow1943part2) (by decide)
theorem ARow1943part0 : blocks rTable aTable 1943 1943 2 = (-1 : Int) := by
  exact blocks_piece rTable aTable 1943 1943 2 32 34 (-361) (360) (-1)
    (by decide) (by decide) (by decide) (ARow1943part1) (by decide)
theorem ARow1943 : checkA 1943 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1943 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1943part0]
  decide
theorem RRow1938part2 : blocks chiPrefix (fun q => (q : Int)) 1938 1874 81 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1938 1874 81 23 1939 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1938 1851 1939 (by decide)) (by decide)
theorem RRow1938part1 : blocks chiPrefix (fun q => (q : Int)) 1938 1906 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1938 1906 33 32 81 (35) (26) (61)
    (by decide) (by decide) (by decide) (RRow1938part2) (by decide)
theorem RRow1938part0 : blocks chiPrefix (fun q => (q : Int)) 1938 1938 1 = (2155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1938 1938 1 32 33 (2094) (61) (2155)
    (by decide) (by decide) (by decide) (RRow1938part1) (by decide)
theorem RRow1938 : checkR 1938 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1938part0]
  decide
theorem ARow1938part2 : blocks rTable aTable 1938 1874 85 = (561 : Int) := by
  exact blocks_piece rTable aTable 1938 1874 85 22 1939 (561) (0) (561)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1938 1852 1939 (by decide)) (by decide)
theorem ARow1938part1 : blocks rTable aTable 1938 1906 34 = (360 : Int) := by
  exact blocks_piece rTable aTable 1938 1906 34 32 85 (-201) (561) (360)
    (by decide) (by decide) (by decide) (ARow1938part2) (by decide)
theorem ARow1938part0 : blocks rTable aTable 1938 1938 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 1938 1938 2 32 34 (-359) (360) (1)
    (by decide) (by decide) (by decide) (ARow1938part1) (by decide)
theorem ARow1938 : checkA 1938 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1938 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1938part0]
  decide
theorem RRow1934part2 : blocks chiPrefix (fun q => (q : Int)) 1934 1870 85 = (-22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1934 1870 85 22 1935 (-22) (0) (-22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1934 1848 1935 (by decide)) (by decide)
theorem RRow1934part1 : blocks chiPrefix (fun q => (q : Int)) 1934 1902 33 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1934 1902 33 32 85 (79) (-22) (57)
    (by decide) (by decide) (by decide) (RRow1934part2) (by decide)
theorem RRow1934part0 : blocks chiPrefix (fun q => (q : Int)) 1934 1934 1 = (2144 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1934 1934 1 32 33 (2087) (57) (2144)
    (by decide) (by decide) (by decide) (RRow1934part1) (by decide)
theorem RRow1934 : checkR 1934 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1934part0]
  decide
theorem ARow1934part2 : blocks rTable aTable 1934 1870 88 = (584 : Int) := by
  exact blocks_piece rTable aTable 1934 1870 88 21 1935 (584) (0) (584)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1934 1849 1935 (by decide)) (by decide)
theorem ARow1934part1 : blocks rTable aTable 1934 1902 34 = (345 : Int) := by
  exact blocks_piece rTable aTable 1934 1902 34 32 88 (-239) (584) (345)
    (by decide) (by decide) (by decide) (ARow1934part2) (by decide)
theorem ARow1934part0 : blocks rTable aTable 1934 1934 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 1934 1934 2 32 34 (-335) (345) (10)
    (by decide) (by decide) (by decide) (ARow1934part1) (by decide)
theorem ARow1934 : checkA 1934 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1934 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1934part0]
  decide
theorem RRow1929part2 : blocks chiPrefix (fun q => (q : Int)) 1929 1865 84 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1929 1865 84 22 1930 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1929 1843 1930 (by decide)) (by decide)
theorem RRow1929part1 : blocks chiPrefix (fun q => (q : Int)) 1929 1897 33 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1929 1897 33 32 84 (80) (-23) (57)
    (by decide) (by decide) (by decide) (RRow1929part2) (by decide)
theorem RRow1929part0 : blocks chiPrefix (fun q => (q : Int)) 1929 1929 1 = (2142 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1929 1929 1 32 33 (2085) (57) (2142)
    (by decide) (by decide) (by decide) (RRow1929part1) (by decide)
theorem RRow1929 : checkR 1929 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1929part0]
  decide
theorem ARow1929part2 : blocks rTable aTable 1929 1865 88 = (582 : Int) := by
  exact blocks_piece rTable aTable 1929 1865 88 21 1930 (582) (0) (582)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1929 1844 1930 (by decide)) (by decide)
theorem ARow1929part1 : blocks rTable aTable 1929 1897 34 = (343 : Int) := by
  exact blocks_piece rTable aTable 1929 1897 34 32 88 (-239) (582) (343)
    (by decide) (by decide) (by decide) (ARow1929part2) (by decide)
theorem ARow1929part0 : blocks rTable aTable 1929 1929 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 1929 1929 2 32 34 (-335) (343) (8)
    (by decide) (by decide) (by decide) (ARow1929part1) (by decide)
theorem ARow1929 : checkA 1929 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1929 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1929part0]
  decide
theorem RRow1924part2 : blocks chiPrefix (fun q => (q : Int)) 1924 1860 84 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1924 1860 84 22 1925 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1924 1838 1925 (by decide)) (by decide)
theorem RRow1924part1 : blocks chiPrefix (fun q => (q : Int)) 1924 1892 33 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1924 1892 33 32 84 (81) (-28) (53)
    (by decide) (by decide) (by decide) (RRow1924part2) (by decide)
theorem RRow1924part0 : blocks chiPrefix (fun q => (q : Int)) 1924 1924 1 = (2130 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1924 1924 1 32 33 (2077) (53) (2130)
    (by decide) (by decide) (by decide) (RRow1924part1) (by decide)
theorem RRow1924 : checkR 1924 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1924part0]
  decide
theorem ARow1924part2 : blocks rTable aTable 1924 1860 88 = (582 : Int) := by
  exact blocks_piece rTable aTable 1924 1860 88 21 1925 (582) (0) (582)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1924 1839 1925 (by decide)) (by decide)
theorem ARow1924part1 : blocks rTable aTable 1924 1892 34 = (343 : Int) := by
  exact blocks_piece rTable aTable 1924 1892 34 32 88 (-239) (582) (343)
    (by decide) (by decide) (by decide) (ARow1924part2) (by decide)
theorem ARow1924part0 : blocks rTable aTable 1924 1924 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 1924 1924 2 32 34 (-323) (343) (20)
    (by decide) (by decide) (by decide) (ARow1924part1) (by decide)
theorem ARow1924 : checkA 1924 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1924 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1924part0]
  decide
theorem RRow1919part2 : blocks chiPrefix (fun q => (q : Int)) 1919 1855 84 = (-34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1919 1855 84 22 1920 (-34) (0) (-34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1919 1833 1920 (by decide)) (by decide)
theorem RRow1919part1 : blocks chiPrefix (fun q => (q : Int)) 1919 1887 33 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1919 1887 33 32 84 (82) (-34) (48)
    (by decide) (by decide) (by decide) (RRow1919part2) (by decide)
theorem RRow1919part0 : blocks chiPrefix (fun q => (q : Int)) 1919 1919 1 = (2121 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1919 1919 1 32 33 (2073) (48) (2121)
    (by decide) (by decide) (by decide) (RRow1919part1) (by decide)
theorem RRow1919 : checkR 1919 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1919part0]
  decide
theorem ARow1919part2 : blocks rTable aTable 1919 1855 88 = (582 : Int) := by
  exact blocks_piece rTable aTable 1919 1855 88 21 1920 (582) (0) (582)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1919 1834 1920 (by decide)) (by decide)
theorem ARow1919part1 : blocks rTable aTable 1919 1887 34 = (343 : Int) := by
  exact blocks_piece rTable aTable 1919 1887 34 32 88 (-239) (582) (343)
    (by decide) (by decide) (by decide) (ARow1919part2) (by decide)
theorem ARow1919part0 : blocks rTable aTable 1919 1919 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1919 1919 2 32 34 (-314) (343) (29)
    (by decide) (by decide) (by decide) (ARow1919part1) (by decide)
theorem ARow1919 : checkA 1919 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1919 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1919part0]
  decide
theorem RRow1915part2 : blocks chiPrefix (fun q => (q : Int)) 1915 1851 84 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1915 1851 84 22 1916 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1915 1829 1916 (by decide)) (by decide)
theorem RRow1915part1 : blocks chiPrefix (fun q => (q : Int)) 1915 1883 33 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1915 1883 33 32 84 (83) (-28) (55)
    (by decide) (by decide) (by decide) (RRow1915part2) (by decide)
theorem RRow1915part0 : blocks chiPrefix (fun q => (q : Int)) 1915 1915 1 = (2121 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1915 1915 1 32 33 (2066) (55) (2121)
    (by decide) (by decide) (by decide) (RRow1915part1) (by decide)
theorem RRow1915 : checkR 1915 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1915part0]
  decide
theorem ARow1915part2 : blocks rTable aTable 1915 1851 88 = (582 : Int) := by
  exact blocks_piece rTable aTable 1915 1851 88 21 1916 (582) (0) (582)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1915 1830 1916 (by decide)) (by decide)
theorem ARow1915part1 : blocks rTable aTable 1915 1883 34 = (343 : Int) := by
  exact blocks_piece rTable aTable 1915 1883 34 32 88 (-239) (582) (343)
    (by decide) (by decide) (by decide) (ARow1915part2) (by decide)
theorem ARow1915part0 : blocks rTable aTable 1915 1915 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1915 1915 2 32 34 (-314) (343) (29)
    (by decide) (by decide) (by decide) (ARow1915part1) (by decide)
theorem ARow1915 : checkA 1915 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1915 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1915part0]
  decide
theorem RRow1910part2 : blocks chiPrefix (fun q => (q : Int)) 1910 1846 84 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1910 1846 84 22 1911 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1910 1824 1911 (by decide)) (by decide)
theorem RRow1910part1 : blocks chiPrefix (fun q => (q : Int)) 1910 1878 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1910 1878 33 32 84 (82) (-26) (56)
    (by decide) (by decide) (by decide) (RRow1910part2) (by decide)
theorem RRow1910part0 : blocks chiPrefix (fun q => (q : Int)) 1910 1910 1 = (2119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1910 1910 1 32 33 (2063) (56) (2119)
    (by decide) (by decide) (by decide) (RRow1910part1) (by decide)
theorem RRow1910 : checkR 1910 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1910part0]
  decide
theorem ARow1910part2 : blocks rTable aTable 1910 1846 87 = (580 : Int) := by
  exact blocks_piece rTable aTable 1910 1846 87 21 1911 (580) (0) (580)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1910 1825 1911 (by decide)) (by decide)
theorem ARow1910part1 : blocks rTable aTable 1910 1878 34 = (341 : Int) := by
  exact blocks_piece rTable aTable 1910 1878 34 32 87 (-239) (580) (341)
    (by decide) (by decide) (by decide) (ARow1910part2) (by decide)
theorem ARow1910part0 : blocks rTable aTable 1910 1910 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1910 1910 2 32 34 (-314) (341) (27)
    (by decide) (by decide) (by decide) (ARow1910part1) (by decide)
theorem ARow1910 : checkA 1910 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1910 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1910part0]
  decide
theorem RRow1905part2 : blocks chiPrefix (fun q => (q : Int)) 1905 1841 83 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1905 1841 83 22 1906 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1905 1819 1906 (by decide)) (by decide)
theorem RRow1905part1 : blocks chiPrefix (fun q => (q : Int)) 1905 1873 33 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1905 1873 33 32 83 (60) (-3) (57)
    (by decide) (by decide) (by decide) (RRow1905part2) (by decide)
theorem RRow1905part0 : blocks chiPrefix (fun q => (q : Int)) 1905 1905 1 = (2115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1905 1905 1 32 33 (2058) (57) (2115)
    (by decide) (by decide) (by decide) (RRow1905part1) (by decide)
theorem RRow1905 : checkR 1905 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1905part0]
  decide
theorem ARow1905part2 : blocks rTable aTable 1905 1841 87 = (578 : Int) := by
  exact blocks_piece rTable aTable 1905 1841 87 21 1906 (578) (0) (578)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1905 1820 1906 (by decide)) (by decide)
theorem ARow1905part1 : blocks rTable aTable 1905 1873 34 = (339 : Int) := by
  exact blocks_piece rTable aTable 1905 1873 34 32 87 (-239) (578) (339)
    (by decide) (by decide) (by decide) (ARow1905part2) (by decide)
theorem ARow1905part0 : blocks rTable aTable 1905 1905 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1905 1905 2 32 34 (-312) (339) (27)
    (by decide) (by decide) (by decide) (ARow1905part1) (by decide)
theorem ARow1905 : checkA 1905 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1905 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1905part0]
  decide
theorem RRow1901part2 : blocks chiPrefix (fun q => (q : Int)) 1901 1837 83 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1901 1837 83 22 1902 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1901 1815 1902 (by decide)) (by decide)
theorem RRow1901part1 : blocks chiPrefix (fun q => (q : Int)) 1901 1869 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1901 1869 33 32 83 (60) (2) (62)
    (by decide) (by decide) (by decide) (RRow1901part2) (by decide)
theorem RRow1901part0 : blocks chiPrefix (fun q => (q : Int)) 1901 1901 1 = (2115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1901 1901 1 32 33 (2053) (62) (2115)
    (by decide) (by decide) (by decide) (RRow1901part1) (by decide)
theorem RRow1901 : checkR 1901 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1901part0]
  decide
theorem ARow1901part2 : blocks rTable aTable 1901 1837 87 = (578 : Int) := by
  exact blocks_piece rTable aTable 1901 1837 87 21 1902 (578) (0) (578)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1901 1816 1902 (by decide)) (by decide)
theorem ARow1901part1 : blocks rTable aTable 1901 1869 34 = (339 : Int) := by
  exact blocks_piece rTable aTable 1901 1869 34 32 87 (-239) (578) (339)
    (by decide) (by decide) (by decide) (ARow1901part2) (by decide)
theorem ARow1901part0 : blocks rTable aTable 1901 1901 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 1901 1901 2 32 34 (-312) (339) (27)
    (by decide) (by decide) (by decide) (ARow1901part1) (by decide)
theorem ARow1901 : checkA 1901 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1901 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1901part0]
  decide
theorem RRow1896part2 : blocks chiPrefix (fun q => (q : Int)) 1896 1832 83 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1896 1832 83 22 1897 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1896 1810 1897 (by decide)) (by decide)
theorem RRow1896part1 : blocks chiPrefix (fun q => (q : Int)) 1896 1864 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1896 1864 33 32 83 (59) (1) (60)
    (by decide) (by decide) (by decide) (RRow1896part2) (by decide)
theorem RRow1896part0 : blocks chiPrefix (fun q => (q : Int)) 1896 1896 1 = (2107 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1896 1896 1 32 33 (2047) (60) (2107)
    (by decide) (by decide) (by decide) (RRow1896part1) (by decide)
theorem RRow1896 : checkR 1896 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1896part0]
  decide
theorem ARow1896part2 : blocks rTable aTable 1896 1832 87 = (574 : Int) := by
  exact blocks_piece rTable aTable 1896 1832 87 21 1897 (574) (0) (574)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1896 1811 1897 (by decide)) (by decide)
theorem ARow1896part1 : blocks rTable aTable 1896 1864 34 = (333 : Int) := by
  exact blocks_piece rTable aTable 1896 1864 34 32 87 (-241) (574) (333)
    (by decide) (by decide) (by decide) (ARow1896part2) (by decide)
theorem ARow1896part0 : blocks rTable aTable 1896 1896 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 1896 1896 2 32 34 (-310) (333) (23)
    (by decide) (by decide) (by decide) (ARow1896part1) (by decide)
theorem ARow1896 : checkA 1896 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1896 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1896part0]
  decide
theorem RRow1891part2 : blocks chiPrefix (fun q => (q : Int)) 1891 1827 86 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1891 1827 86 21 1892 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1891 1806 1892 (by decide)) (by decide)
theorem RRow1891part1 : blocks chiPrefix (fun q => (q : Int)) 1891 1859 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1891 1859 33 32 86 (59) (2) (61)
    (by decide) (by decide) (by decide) (RRow1891part2) (by decide)
theorem RRow1891part0 : blocks chiPrefix (fun q => (q : Int)) 1891 1891 1 = (2101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1891 1891 1 32 33 (2040) (61) (2101)
    (by decide) (by decide) (by decide) (RRow1891part1) (by decide)
theorem RRow1891 : checkR 1891 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1891part0]
  decide
theorem ARow1891part2 : blocks rTable aTable 1891 1827 91 = (602 : Int) := by
  exact blocks_piece rTable aTable 1891 1827 91 20 1892 (602) (0) (602)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1891 1807 1892 (by decide)) (by decide)
theorem ARow1891part1 : blocks rTable aTable 1891 1859 34 = (337 : Int) := by
  exact blocks_piece rTable aTable 1891 1859 34 32 91 (-265) (602) (337)
    (by decide) (by decide) (by decide) (ARow1891part2) (by decide)
theorem ARow1891part0 : blocks rTable aTable 1891 1891 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1891 1891 2 32 34 (-308) (337) (29)
    (by decide) (by decide) (by decide) (ARow1891part1) (by decide)
theorem ARow1891 : checkA 1891 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1891 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1891part0]
  decide
theorem RRow1887part2 : blocks chiPrefix (fun q => (q : Int)) 1887 1823 86 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1887 1823 86 21 1888 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1887 1802 1888 (by decide)) (by decide)
theorem RRow1887part1 : blocks chiPrefix (fun q => (q : Int)) 1887 1855 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1887 1855 33 32 86 (60) (-1) (59)
    (by decide) (by decide) (by decide) (RRow1887part2) (by decide)
theorem RRow1887part0 : blocks chiPrefix (fun q => (q : Int)) 1887 1887 1 = (2097 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1887 1887 1 32 33 (2038) (59) (2097)
    (by decide) (by decide) (by decide) (RRow1887part1) (by decide)
theorem RRow1887 : checkR 1887 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1887part0]
  decide
theorem ARow1887part2 : blocks rTable aTable 1887 1823 90 = (598 : Int) := by
  exact blocks_piece rTable aTable 1887 1823 90 20 1888 (598) (0) (598)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1887 1803 1888 (by decide)) (by decide)
theorem ARow1887part1 : blocks rTable aTable 1887 1855 34 = (335 : Int) := by
  exact blocks_piece rTable aTable 1887 1855 34 32 90 (-263) (598) (335)
    (by decide) (by decide) (by decide) (ARow1887part2) (by decide)
theorem ARow1887part0 : blocks rTable aTable 1887 1887 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1887 1887 2 32 34 (-306) (335) (29)
    (by decide) (by decide) (by decide) (ARow1887part1) (by decide)
theorem ARow1887 : checkA 1887 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1887 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1887part0]
  decide
theorem RRow1882part2 : blocks chiPrefix (fun q => (q : Int)) 1882 1818 86 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1882 1818 86 21 1883 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1882 1797 1883 (by decide)) (by decide)
theorem RRow1882part1 : blocks chiPrefix (fun q => (q : Int)) 1882 1850 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1882 1850 33 32 86 (58) (4) (62)
    (by decide) (by decide) (by decide) (RRow1882part2) (by decide)
theorem RRow1882part0 : blocks chiPrefix (fun q => (q : Int)) 1882 1882 1 = (2097 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1882 1882 1 32 33 (2035) (62) (2097)
    (by decide) (by decide) (by decide) (RRow1882part1) (by decide)
theorem RRow1882 : checkR 1882 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1882part0]
  decide
theorem ARow1882part2 : blocks rTable aTable 1882 1818 90 = (598 : Int) := by
  exact blocks_piece rTable aTable 1882 1818 90 20 1883 (598) (0) (598)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1882 1798 1883 (by decide)) (by decide)
theorem ARow1882part1 : blocks rTable aTable 1882 1850 34 = (335 : Int) := by
  exact blocks_piece rTable aTable 1882 1850 34 32 90 (-263) (598) (335)
    (by decide) (by decide) (by decide) (ARow1882part2) (by decide)
theorem ARow1882part0 : blocks rTable aTable 1882 1882 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 1882 1882 2 32 34 (-306) (335) (29)
    (by decide) (by decide) (by decide) (ARow1882part1) (by decide)
theorem ARow1882 : checkA 1882 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1882 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1882part0]
  decide
theorem RRow1878part2 : blocks chiPrefix (fun q => (q : Int)) 1878 1814 86 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1878 1814 86 21 1879 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1878 1793 1879 (by decide)) (by decide)
theorem RRow1878part1 : blocks chiPrefix (fun q => (q : Int)) 1878 1846 33 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1878 1846 33 32 86 (57) (0) (57)
    (by decide) (by decide) (by decide) (RRow1878part2) (by decide)
theorem RRow1878part0 : blocks chiPrefix (fun q => (q : Int)) 1878 1878 1 = (2085 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1878 1878 1 32 33 (2028) (57) (2085)
    (by decide) (by decide) (by decide) (RRow1878part1) (by decide)
theorem RRow1878 : checkR 1878 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1878part0]
  decide
theorem ARow1878part2 : blocks rTable aTable 1878 1814 90 = (614 : Int) := by
  exact blocks_piece rTable aTable 1878 1814 90 20 1879 (614) (0) (614)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1878 1794 1879 (by decide)) (by decide)
theorem ARow1878part1 : blocks rTable aTable 1878 1846 34 = (335 : Int) := by
  exact blocks_piece rTable aTable 1878 1846 34 32 90 (-279) (614) (335)
    (by decide) (by decide) (by decide) (ARow1878part2) (by decide)
theorem ARow1878part0 : blocks rTable aTable 1878 1878 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 1878 1878 2 32 34 (-294) (335) (41)
    (by decide) (by decide) (by decide) (ARow1878part1) (by decide)
theorem ARow1878 : checkA 1878 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1878 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1878part0]
  decide
theorem RRow1873part2 : blocks chiPrefix (fun q => (q : Int)) 1873 1809 86 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1873 1809 86 21 1874 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1873 1788 1874 (by decide)) (by decide)
theorem RRow1873part1 : blocks chiPrefix (fun q => (q : Int)) 1873 1841 33 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1873 1841 33 32 86 (55) (-1) (54)
    (by decide) (by decide) (by decide) (RRow1873part2) (by decide)
theorem RRow1873part0 : blocks chiPrefix (fun q => (q : Int)) 1873 1873 1 = (2077 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1873 1873 1 32 33 (2023) (54) (2077)
    (by decide) (by decide) (by decide) (RRow1873part1) (by decide)
theorem RRow1873 : checkR 1873 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1873part0]
  decide
theorem ARow1873part2 : blocks rTable aTable 1873 1809 90 = (614 : Int) := by
  exact blocks_piece rTable aTable 1873 1809 90 20 1874 (614) (0) (614)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1873 1789 1874 (by decide)) (by decide)
theorem ARow1873part1 : blocks rTable aTable 1873 1841 34 = (337 : Int) := by
  exact blocks_piece rTable aTable 1873 1841 34 32 90 (-277) (614) (337)
    (by decide) (by decide) (by decide) (ARow1873part2) (by decide)
theorem ARow1873part0 : blocks rTable aTable 1873 1873 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 1873 1873 2 32 34 (-300) (337) (37)
    (by decide) (by decide) (by decide) (ARow1873part1) (by decide)
theorem ARow1873 : checkA 1873 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1873 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1873part0]
  decide
theorem RHigh25single0 : (List.range' 401 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1943 && true) = true
  simp only [RRow1943, Bool.true_and]
theorem RHigh25prefix0 : (List.range' 401 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh25single0
theorem RHigh25single1 : (List.range' 402 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1938 && true) = true
  simp only [RRow1938, Bool.true_and]
theorem RHigh25prefix1 : (List.range' 401 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 1 1 RHigh25prefix0 RHigh25single1
theorem RHigh25single2 : (List.range' 403 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1934 && true) = true
  simp only [RRow1934, Bool.true_and]
theorem RHigh25prefix2 : (List.range' 401 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 2 1 RHigh25prefix1 RHigh25single2
theorem RHigh25single3 : (List.range' 404 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1929 && true) = true
  simp only [RRow1929, Bool.true_and]
theorem RHigh25prefix3 : (List.range' 401 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 3 1 RHigh25prefix2 RHigh25single3
theorem RHigh25single4 : (List.range' 405 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1924 && true) = true
  simp only [RRow1924, Bool.true_and]
theorem RHigh25prefix4 : (List.range' 401 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 4 1 RHigh25prefix3 RHigh25single4
theorem RHigh25single5 : (List.range' 406 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1919 && true) = true
  simp only [RRow1919, Bool.true_and]
theorem RHigh25prefix5 : (List.range' 401 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 5 1 RHigh25prefix4 RHigh25single5
theorem RHigh25single6 : (List.range' 407 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1915 && true) = true
  simp only [RRow1915, Bool.true_and]
theorem RHigh25prefix6 : (List.range' 401 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 6 1 RHigh25prefix5 RHigh25single6
theorem RHigh25single7 : (List.range' 408 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1910 && true) = true
  simp only [RRow1910, Bool.true_and]
theorem RHigh25prefix7 : (List.range' 401 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 7 1 RHigh25prefix6 RHigh25single7
theorem RHigh25single8 : (List.range' 409 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1905 && true) = true
  simp only [RRow1905, Bool.true_and]
theorem RHigh25prefix8 : (List.range' 401 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 8 1 RHigh25prefix7 RHigh25single8
theorem RHigh25single9 : (List.range' 410 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1901 && true) = true
  simp only [RRow1901, Bool.true_and]
theorem RHigh25prefix9 : (List.range' 401 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 9 1 RHigh25prefix8 RHigh25single9
theorem RHigh25single10 : (List.range' 411 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1896 && true) = true
  simp only [RRow1896, Bool.true_and]
theorem RHigh25prefix10 : (List.range' 401 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 10 1 RHigh25prefix9 RHigh25single10
theorem RHigh25single11 : (List.range' 412 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1891 && true) = true
  simp only [RRow1891, Bool.true_and]
theorem RHigh25prefix11 : (List.range' 401 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 11 1 RHigh25prefix10 RHigh25single11
theorem RHigh25single12 : (List.range' 413 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1887 && true) = true
  simp only [RRow1887, Bool.true_and]
theorem RHigh25prefix12 : (List.range' 401 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 12 1 RHigh25prefix11 RHigh25single12
theorem RHigh25single13 : (List.range' 414 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1882 && true) = true
  simp only [RRow1882, Bool.true_and]
theorem RHigh25prefix13 : (List.range' 401 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 13 1 RHigh25prefix12 RHigh25single13
theorem RHigh25single14 : (List.range' 415 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1878 && true) = true
  simp only [RRow1878, Bool.true_and]
theorem RHigh25prefix14 : (List.range' 401 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 14 1 RHigh25prefix13 RHigh25single14
theorem RHigh25single15 : (List.range' 416 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1873 && true) = true
  simp only [RRow1873, Bool.true_and]
theorem RHigh25prefix15 : (List.range' 401 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 401 15 1 RHigh25prefix14 RHigh25single15
theorem RHigh25 : (List.range' 401 16).all (fun k => checkR (limit/k)) = true := RHigh25prefix15
theorem AHigh25single0 : (List.range' 401 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1943 && true) = true
  simp only [ARow1943, Bool.true_and]
theorem AHigh25prefix0 : (List.range' 401 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh25single0
theorem AHigh25single1 : (List.range' 402 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1938 && true) = true
  simp only [ARow1938, Bool.true_and]
theorem AHigh25prefix1 : (List.range' 401 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 1 1 AHigh25prefix0 AHigh25single1
theorem AHigh25single2 : (List.range' 403 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1934 && true) = true
  simp only [ARow1934, Bool.true_and]
theorem AHigh25prefix2 : (List.range' 401 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 2 1 AHigh25prefix1 AHigh25single2
theorem AHigh25single3 : (List.range' 404 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1929 && true) = true
  simp only [ARow1929, Bool.true_and]
theorem AHigh25prefix3 : (List.range' 401 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 3 1 AHigh25prefix2 AHigh25single3
theorem AHigh25single4 : (List.range' 405 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1924 && true) = true
  simp only [ARow1924, Bool.true_and]
theorem AHigh25prefix4 : (List.range' 401 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 4 1 AHigh25prefix3 AHigh25single4
theorem AHigh25single5 : (List.range' 406 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1919 && true) = true
  simp only [ARow1919, Bool.true_and]
theorem AHigh25prefix5 : (List.range' 401 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 5 1 AHigh25prefix4 AHigh25single5
theorem AHigh25single6 : (List.range' 407 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1915 && true) = true
  simp only [ARow1915, Bool.true_and]
theorem AHigh25prefix6 : (List.range' 401 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 6 1 AHigh25prefix5 AHigh25single6
theorem AHigh25single7 : (List.range' 408 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1910 && true) = true
  simp only [ARow1910, Bool.true_and]
theorem AHigh25prefix7 : (List.range' 401 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 7 1 AHigh25prefix6 AHigh25single7
theorem AHigh25single8 : (List.range' 409 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1905 && true) = true
  simp only [ARow1905, Bool.true_and]
theorem AHigh25prefix8 : (List.range' 401 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 8 1 AHigh25prefix7 AHigh25single8
theorem AHigh25single9 : (List.range' 410 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1901 && true) = true
  simp only [ARow1901, Bool.true_and]
theorem AHigh25prefix9 : (List.range' 401 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 9 1 AHigh25prefix8 AHigh25single9
theorem AHigh25single10 : (List.range' 411 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1896 && true) = true
  simp only [ARow1896, Bool.true_and]
theorem AHigh25prefix10 : (List.range' 401 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 10 1 AHigh25prefix9 AHigh25single10
theorem AHigh25single11 : (List.range' 412 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1891 && true) = true
  simp only [ARow1891, Bool.true_and]
theorem AHigh25prefix11 : (List.range' 401 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 11 1 AHigh25prefix10 AHigh25single11
theorem AHigh25single12 : (List.range' 413 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1887 && true) = true
  simp only [ARow1887, Bool.true_and]
theorem AHigh25prefix12 : (List.range' 401 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 12 1 AHigh25prefix11 AHigh25single12
theorem AHigh25single13 : (List.range' 414 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1882 && true) = true
  simp only [ARow1882, Bool.true_and]
theorem AHigh25prefix13 : (List.range' 401 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 13 1 AHigh25prefix12 AHigh25single13
theorem AHigh25single14 : (List.range' 415 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1878 && true) = true
  simp only [ARow1878, Bool.true_and]
theorem AHigh25prefix14 : (List.range' 401 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 14 1 AHigh25prefix13 AHigh25single14
theorem AHigh25single15 : (List.range' 416 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1873 && true) = true
  simp only [ARow1873, Bool.true_and]
theorem AHigh25prefix15 : (List.range' 401 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 401 15 1 AHigh25prefix14 AHigh25single15
theorem AHigh25 : (List.range' 401 16).all (fun k => checkA (limit/k)) = true := AHigh25prefix15
end SunIdealNumeric

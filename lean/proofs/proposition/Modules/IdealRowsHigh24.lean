import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2024part2 : blocks chiPrefix (fun q => (q : Int)) 2024 1960 81 = (20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2024 1960 81 24 2025 (20) (0) (20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2024 1936 2025 (by decide)) (by decide)
theorem RRow2024part1 : blocks chiPrefix (fun q => (q : Int)) 2024 1992 33 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2024 1992 33 32 81 (38) (20) (58)
    (by decide) (by decide) (by decide) (RRow2024part2) (by decide)
theorem RRow2024part0 : blocks chiPrefix (fun q => (q : Int)) 2024 2024 1 = (2243 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2024 2024 1 32 33 (2185) (58) (2243)
    (by decide) (by decide) (by decide) (RRow2024part1) (by decide)
theorem RRow2024 : checkR 2024 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2024part0]
  decide
theorem ARow2024part2 : blocks rTable aTable 2024 1960 85 = (561 : Int) := by
  exact blocks_piece rTable aTable 2024 1960 85 23 2025 (561) (0) (561)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2024 1937 2025 (by decide)) (by decide)
theorem ARow2024part1 : blocks rTable aTable 2024 1992 34 = (378 : Int) := by
  exact blocks_piece rTable aTable 2024 1992 34 32 85 (-183) (561) (378)
    (by decide) (by decide) (by decide) (ARow2024part2) (by decide)
theorem ARow2024part0 : blocks rTable aTable 2024 2024 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 2024 2024 2 32 34 (-377) (378) (1)
    (by decide) (by decide) (by decide) (ARow2024part1) (by decide)
theorem ARow2024 : checkA 2024 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2024 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2024part0]
  decide
theorem RRow2019part2 : blocks chiPrefix (fun q => (q : Int)) 2019 1955 81 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2019 1955 81 24 2020 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2019 1931 2020 (by decide)) (by decide)
theorem RRow2019part1 : blocks chiPrefix (fun q => (q : Int)) 2019 1987 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2019 1987 33 32 81 (38) (21) (59)
    (by decide) (by decide) (by decide) (RRow2019part2) (by decide)
theorem RRow2019part0 : blocks chiPrefix (fun q => (q : Int)) 2019 2019 1 = (2239 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2019 2019 1 32 33 (2180) (59) (2239)
    (by decide) (by decide) (by decide) (RRow2019part1) (by decide)
theorem RRow2019 : checkR 2019 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2019part0]
  decide
theorem ARow2019part2 : blocks rTable aTable 2019 1955 85 = (561 : Int) := by
  exact blocks_piece rTable aTable 2019 1955 85 23 2020 (561) (0) (561)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2019 1932 2020 (by decide)) (by decide)
theorem ARow2019part1 : blocks rTable aTable 2019 1987 34 = (378 : Int) := by
  exact blocks_piece rTable aTable 2019 1987 34 32 85 (-183) (561) (378)
    (by decide) (by decide) (by decide) (ARow2019part2) (by decide)
theorem ARow2019part0 : blocks rTable aTable 2019 2019 2 = (-3 : Int) := by
  exact blocks_piece rTable aTable 2019 2019 2 32 34 (-381) (378) (-3)
    (by decide) (by decide) (by decide) (ARow2019part1) (by decide)
theorem ARow2019 : checkA 2019 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2019 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2019part0]
  decide
theorem RRow2013part2 : blocks chiPrefix (fun q => (q : Int)) 2013 1949 81 = (17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2013 1949 81 24 2014 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2013 1925 2014 (by decide)) (by decide)
theorem RRow2013part1 : blocks chiPrefix (fun q => (q : Int)) 2013 1981 33 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2013 1981 33 32 81 (39) (17) (56)
    (by decide) (by decide) (by decide) (RRow2013part2) (by decide)
theorem RRow2013part0 : blocks chiPrefix (fun q => (q : Int)) 2013 2013 1 = (2231 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2013 2013 1 32 33 (2175) (56) (2231)
    (by decide) (by decide) (by decide) (RRow2013part1) (by decide)
theorem RRow2013 : checkR 2013 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2013part0]
  decide
theorem ARow2013part2 : blocks rTable aTable 2013 1949 84 = (559 : Int) := by
  exact blocks_piece rTable aTable 2013 1949 84 23 2014 (559) (0) (559)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2013 1926 2014 (by decide)) (by decide)
theorem ARow2013part1 : blocks rTable aTable 2013 1981 34 = (376 : Int) := by
  exact blocks_piece rTable aTable 2013 1981 34 32 84 (-183) (559) (376)
    (by decide) (by decide) (by decide) (ARow2013part2) (by decide)
theorem ARow2013part0 : blocks rTable aTable 2013 2013 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 2013 2013 2 32 34 (-375) (376) (1)
    (by decide) (by decide) (by decide) (ARow2013part1) (by decide)
theorem ARow2013 : checkA 2013 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2013 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2013part0]
  decide
theorem RRow2008part2 : blocks chiPrefix (fun q => (q : Int)) 2008 1944 81 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2008 1944 81 24 2009 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2008 1920 2009 (by decide)) (by decide)
theorem RRow2008part1 : blocks chiPrefix (fun q => (q : Int)) 2008 1976 33 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2008 1976 33 32 81 (36) (21) (57)
    (by decide) (by decide) (by decide) (RRow2008part2) (by decide)
theorem RRow2008part0 : blocks chiPrefix (fun q => (q : Int)) 2008 2008 1 = (2227 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2008 2008 1 32 33 (2170) (57) (2227)
    (by decide) (by decide) (by decide) (RRow2008part1) (by decide)
theorem RRow2008 : checkR 2008 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2008part0]
  decide
theorem ARow2008part2 : blocks rTable aTable 2008 1944 84 = (555 : Int) := by
  exact blocks_piece rTable aTable 2008 1944 84 23 2009 (555) (0) (555)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2008 1921 2009 (by decide)) (by decide)
theorem ARow2008part1 : blocks rTable aTable 2008 1976 34 = (376 : Int) := by
  exact blocks_piece rTable aTable 2008 1976 34 32 84 (-179) (555) (376)
    (by decide) (by decide) (by decide) (ARow2008part2) (by decide)
theorem ARow2008part0 : blocks rTable aTable 2008 2008 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 2008 2008 2 32 34 (-375) (376) (1)
    (by decide) (by decide) (by decide) (ARow2008part1) (by decide)
theorem ARow2008 : checkA 2008 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2008 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2008part0]
  decide
theorem RRow2003part2 : blocks chiPrefix (fun q => (q : Int)) 2003 1939 81 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2003 1939 81 24 2004 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2003 1915 2004 (by decide)) (by decide)
theorem RRow2003part1 : blocks chiPrefix (fun q => (q : Int)) 2003 1971 33 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2003 1971 33 32 81 (35) (24) (59)
    (by decide) (by decide) (by decide) (RRow2003part2) (by decide)
theorem RRow2003part0 : blocks chiPrefix (fun q => (q : Int)) 2003 2003 1 = (2221 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2003 2003 1 32 33 (2162) (59) (2221)
    (by decide) (by decide) (by decide) (RRow2003part1) (by decide)
theorem RRow2003 : checkR 2003 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2003part0]
  decide
theorem ARow2003part2 : blocks rTable aTable 2003 1939 84 = (559 : Int) := by
  exact blocks_piece rTable aTable 2003 1939 84 23 2004 (559) (0) (559)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2003 1916 2004 (by decide)) (by decide)
theorem ARow2003part1 : blocks rTable aTable 2003 1971 34 = (380 : Int) := by
  exact blocks_piece rTable aTable 2003 1971 34 32 84 (-179) (559) (380)
    (by decide) (by decide) (by decide) (ARow2003part2) (by decide)
theorem ARow2003part0 : blocks rTable aTable 2003 2003 2 = (-1 : Int) := by
  exact blocks_piece rTable aTable 2003 2003 2 32 34 (-381) (380) (-1)
    (by decide) (by decide) (by decide) (ARow2003part1) (by decide)
theorem ARow2003 : checkA 2003 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2003 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2003part0]
  decide
theorem RRow1998part2 : blocks chiPrefix (fun q => (q : Int)) 1998 1934 80 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1998 1934 80 24 1999 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1998 1910 1999 (by decide)) (by decide)
theorem RRow1998part1 : blocks chiPrefix (fun q => (q : Int)) 1998 1966 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1998 1966 33 32 80 (37) (23) (60)
    (by decide) (by decide) (by decide) (RRow1998part2) (by decide)
theorem RRow1998part0 : blocks chiPrefix (fun q => (q : Int)) 1998 1998 1 = (2219 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1998 1998 1 32 33 (2159) (60) (2219)
    (by decide) (by decide) (by decide) (RRow1998part1) (by decide)
theorem RRow1998 : checkR 1998 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1998part0]
  decide
theorem ARow1998part2 : blocks rTable aTable 1998 1934 84 = (557 : Int) := by
  exact blocks_piece rTable aTable 1998 1934 84 23 1999 (557) (0) (557)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1998 1911 1999 (by decide)) (by decide)
theorem ARow1998part1 : blocks rTable aTable 1998 1966 34 = (378 : Int) := by
  exact blocks_piece rTable aTable 1998 1966 34 32 84 (-179) (557) (378)
    (by decide) (by decide) (by decide) (ARow1998part2) (by decide)
theorem ARow1998part0 : blocks rTable aTable 1998 1998 2 = (-3 : Int) := by
  exact blocks_piece rTable aTable 1998 1998 2 32 34 (-381) (378) (-3)
    (by decide) (by decide) (by decide) (ARow1998part1) (by decide)
theorem ARow1998 : checkA 1998 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1998 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1998part0]
  decide
theorem RRow1993part2 : blocks chiPrefix (fun q => (q : Int)) 1993 1929 80 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1993 1929 80 24 1994 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1993 1905 1994 (by decide)) (by decide)
theorem RRow1993part1 : blocks chiPrefix (fun q => (q : Int)) 1993 1961 33 = (64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1993 1961 33 32 80 (36) (28) (64)
    (by decide) (by decide) (by decide) (RRow1993part2) (by decide)
theorem RRow1993part0 : blocks chiPrefix (fun q => (q : Int)) 1993 1993 1 = (2217 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1993 1993 1 32 33 (2153) (64) (2217)
    (by decide) (by decide) (by decide) (RRow1993part1) (by decide)
theorem RRow1993 : checkR 1993 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1993part0]
  decide
theorem ARow1993part2 : blocks rTable aTable 1993 1929 84 = (555 : Int) := by
  exact blocks_piece rTable aTable 1993 1929 84 23 1994 (555) (0) (555)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1993 1906 1994 (by decide)) (by decide)
theorem ARow1993part1 : blocks rTable aTable 1993 1961 34 = (376 : Int) := by
  exact blocks_piece rTable aTable 1993 1961 34 32 84 (-179) (555) (376)
    (by decide) (by decide) (by decide) (ARow1993part2) (by decide)
theorem ARow1993part0 : blocks rTable aTable 1993 1993 2 = (-5 : Int) := by
  exact blocks_piece rTable aTable 1993 1993 2 32 34 (-381) (376) (-5)
    (by decide) (by decide) (by decide) (ARow1993part1) (by decide)
theorem ARow1993 : checkA 1993 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1993 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1993part0]
  decide
theorem RRow1988part2 : blocks chiPrefix (fun q => (q : Int)) 1988 1924 80 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1988 1924 80 24 1989 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1988 1900 1989 (by decide)) (by decide)
theorem RRow1988part1 : blocks chiPrefix (fun q => (q : Int)) 1988 1956 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1988 1956 33 32 80 (36) (30) (66)
    (by decide) (by decide) (by decide) (RRow1988part2) (by decide)
theorem RRow1988part0 : blocks chiPrefix (fun q => (q : Int)) 1988 1988 1 = (2211 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1988 1988 1 32 33 (2145) (66) (2211)
    (by decide) (by decide) (by decide) (RRow1988part1) (by decide)
theorem RRow1988 : checkR 1988 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1988part0]
  decide
theorem ARow1988part2 : blocks rTable aTable 1988 1924 83 = (547 : Int) := by
  exact blocks_piece rTable aTable 1988 1924 83 23 1989 (547) (0) (547)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1988 1901 1989 (by decide)) (by decide)
theorem ARow1988part1 : blocks rTable aTable 1988 1956 34 = (374 : Int) := by
  exact blocks_piece rTable aTable 1988 1956 34 32 83 (-173) (547) (374)
    (by decide) (by decide) (by decide) (ARow1988part2) (by decide)
theorem ARow1988part0 : blocks rTable aTable 1988 1988 2 = (-11 : Int) := by
  exact blocks_piece rTable aTable 1988 1988 2 32 34 (-385) (374) (-11)
    (by decide) (by decide) (by decide) (ARow1988part1) (by decide)
theorem ARow1988 : checkA 1988 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1988 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1988part0]
  decide
theorem RRow1983part2 : blocks chiPrefix (fun q => (q : Int)) 1983 1919 80 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1983 1919 80 24 1984 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1983 1895 1984 (by decide)) (by decide)
theorem RRow1983part1 : blocks chiPrefix (fun q => (q : Int)) 1983 1951 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1983 1951 33 32 80 (37) (26) (63)
    (by decide) (by decide) (by decide) (RRow1983part2) (by decide)
theorem RRow1983part0 : blocks chiPrefix (fun q => (q : Int)) 1983 1983 1 = (2205 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1983 1983 1 32 33 (2142) (63) (2205)
    (by decide) (by decide) (by decide) (RRow1983part1) (by decide)
theorem RRow1983 : checkR 1983 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1983part0]
  decide
theorem ARow1983part2 : blocks rTable aTable 1983 1919 83 = (545 : Int) := by
  exact blocks_piece rTable aTable 1983 1919 83 23 1984 (545) (0) (545)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1983 1896 1984 (by decide)) (by decide)
theorem ARow1983part1 : blocks rTable aTable 1983 1951 34 = (372 : Int) := by
  exact blocks_piece rTable aTable 1983 1951 34 32 83 (-173) (545) (372)
    (by decide) (by decide) (by decide) (ARow1983part2) (by decide)
theorem ARow1983part0 : blocks rTable aTable 1983 1983 2 = (-17 : Int) := by
  exact blocks_piece rTable aTable 1983 1983 2 32 34 (-389) (372) (-17)
    (by decide) (by decide) (by decide) (ARow1983part1) (by decide)
theorem ARow1983 : checkA 1983 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1983 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1983part0]
  decide
theorem RRow1978part2 : blocks chiPrefix (fun q => (q : Int)) 1978 1914 83 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1978 1914 83 23 1979 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1978 1891 1979 (by decide)) (by decide)
theorem RRow1978part1 : blocks chiPrefix (fun q => (q : Int)) 1978 1946 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1978 1946 33 32 83 (62) (5) (67)
    (by decide) (by decide) (by decide) (RRow1978part2) (by decide)
theorem RRow1978part0 : blocks chiPrefix (fun q => (q : Int)) 1978 1978 1 = (2203 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1978 1978 1 32 33 (2136) (67) (2203)
    (by decide) (by decide) (by decide) (RRow1978part1) (by decide)
theorem RRow1978 : checkR 1978 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1978part0]
  decide
theorem ARow1978part2 : blocks rTable aTable 1978 1914 87 = (563 : Int) := by
  exact blocks_piece rTable aTable 1978 1914 87 22 1979 (563) (0) (563)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1978 1892 1979 (by decide)) (by decide)
theorem ARow1978part1 : blocks rTable aTable 1978 1946 34 = (370 : Int) := by
  exact blocks_piece rTable aTable 1978 1946 34 32 87 (-193) (563) (370)
    (by decide) (by decide) (by decide) (ARow1978part2) (by decide)
theorem ARow1978part0 : blocks rTable aTable 1978 1978 2 = (-19 : Int) := by
  exact blocks_piece rTable aTable 1978 1978 2 32 34 (-389) (370) (-19)
    (by decide) (by decide) (by decide) (ARow1978part1) (by decide)
theorem ARow1978 : checkA 1978 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1978 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1978part0]
  decide
theorem RRow1973part2 : blocks chiPrefix (fun q => (q : Int)) 1973 1909 83 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1973 1909 83 23 1974 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1973 1886 1974 (by decide)) (by decide)
theorem RRow1973part1 : blocks chiPrefix (fun q => (q : Int)) 1973 1941 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1973 1941 33 32 83 (63) (4) (67)
    (by decide) (by decide) (by decide) (RRow1973part2) (by decide)
theorem RRow1973part0 : blocks chiPrefix (fun q => (q : Int)) 1973 1973 1 = (2199 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1973 1973 1 32 33 (2132) (67) (2199)
    (by decide) (by decide) (by decide) (RRow1973part1) (by decide)
theorem RRow1973 : checkR 1973 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1973part0]
  decide
theorem ARow1973part2 : blocks rTable aTable 1973 1909 86 = (553 : Int) := by
  exact blocks_piece rTable aTable 1973 1909 86 22 1974 (553) (0) (553)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1973 1887 1974 (by decide)) (by decide)
theorem ARow1973part1 : blocks rTable aTable 1973 1941 34 = (370 : Int) := by
  exact blocks_piece rTable aTable 1973 1941 34 32 86 (-183) (553) (370)
    (by decide) (by decide) (by decide) (ARow1973part2) (by decide)
theorem ARow1973part0 : blocks rTable aTable 1973 1973 2 = (-15 : Int) := by
  exact blocks_piece rTable aTable 1973 1973 2 32 34 (-385) (370) (-15)
    (by decide) (by decide) (by decide) (ARow1973part1) (by decide)
theorem ARow1973 : checkA 1973 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1973 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1973part0]
  decide
theorem RRow1968part2 : blocks chiPrefix (fun q => (q : Int)) 1968 1904 83 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1968 1904 83 23 1969 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1968 1881 1969 (by decide)) (by decide)
theorem RRow1968part1 : blocks chiPrefix (fun q => (q : Int)) 1968 1936 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1968 1936 33 32 83 (62) (1) (63)
    (by decide) (by decide) (by decide) (RRow1968part2) (by decide)
theorem RRow1968part0 : blocks chiPrefix (fun q => (q : Int)) 1968 1968 1 = (2187 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1968 1968 1 32 33 (2124) (63) (2187)
    (by decide) (by decide) (by decide) (RRow1968part1) (by decide)
theorem RRow1968 : checkR 1968 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1968part0]
  decide
theorem ARow1968part2 : blocks rTable aTable 1968 1904 86 = (545 : Int) := by
  exact blocks_piece rTable aTable 1968 1904 86 22 1969 (545) (0) (545)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1968 1882 1969 (by decide)) (by decide)
theorem ARow1968part1 : blocks rTable aTable 1968 1936 34 = (370 : Int) := by
  exact blocks_piece rTable aTable 1968 1936 34 32 86 (-175) (545) (370)
    (by decide) (by decide) (by decide) (ARow1968part2) (by decide)
theorem ARow1968part0 : blocks rTable aTable 1968 1968 2 = (-3 : Int) := by
  exact blocks_piece rTable aTable 1968 1968 2 32 34 (-373) (370) (-3)
    (by decide) (by decide) (by decide) (ARow1968part1) (by decide)
theorem ARow1968 : checkA 1968 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1968 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1968part0]
  decide
theorem RRow1963part2 : blocks chiPrefix (fun q => (q : Int)) 1963 1899 82 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1963 1899 82 23 1964 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1963 1876 1964 (by decide)) (by decide)
theorem RRow1963part1 : blocks chiPrefix (fun q => (q : Int)) 1963 1931 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1963 1931 33 32 82 (61) (0) (61)
    (by decide) (by decide) (by decide) (RRow1963part2) (by decide)
theorem RRow1963part0 : blocks chiPrefix (fun q => (q : Int)) 1963 1963 1 = (2181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1963 1963 1 32 33 (2120) (61) (2181)
    (by decide) (by decide) (by decide) (RRow1963part1) (by decide)
theorem RRow1963 : checkR 1963 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1963part0]
  decide
theorem ARow1963part2 : blocks rTable aTable 1963 1899 86 = (543 : Int) := by
  exact blocks_piece rTable aTable 1963 1899 86 22 1964 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1963 1877 1964 (by decide)) (by decide)
theorem ARow1963part1 : blocks rTable aTable 1963 1931 34 = (372 : Int) := by
  exact blocks_piece rTable aTable 1963 1931 34 32 86 (-171) (543) (372)
    (by decide) (by decide) (by decide) (ARow1963part2) (by decide)
theorem ARow1963part0 : blocks rTable aTable 1963 1963 2 = (-1 : Int) := by
  exact blocks_piece rTable aTable 1963 1963 2 32 34 (-373) (372) (-1)
    (by decide) (by decide) (by decide) (ARow1963part1) (by decide)
theorem ARow1963 : checkA 1963 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1963 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1963part0]
  decide
theorem RRow1958part2 : blocks chiPrefix (fun q => (q : Int)) 1958 1894 82 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1958 1894 82 23 1959 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1958 1871 1959 (by decide)) (by decide)
theorem RRow1958part1 : blocks chiPrefix (fun q => (q : Int)) 1958 1926 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1958 1926 33 32 82 (61) (5) (66)
    (by decide) (by decide) (by decide) (RRow1958part2) (by decide)
theorem RRow1958part0 : blocks chiPrefix (fun q => (q : Int)) 1958 1958 1 = (2181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1958 1958 1 32 33 (2115) (66) (2181)
    (by decide) (by decide) (by decide) (RRow1958part1) (by decide)
theorem RRow1958 : checkR 1958 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1958part0]
  decide
theorem ARow1958part2 : blocks rTable aTable 1958 1894 86 = (543 : Int) := by
  exact blocks_piece rTable aTable 1958 1894 86 22 1959 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1958 1872 1959 (by decide)) (by decide)
theorem ARow1958part1 : blocks rTable aTable 1958 1926 34 = (372 : Int) := by
  exact blocks_piece rTable aTable 1958 1926 34 32 86 (-171) (543) (372)
    (by decide) (by decide) (by decide) (ARow1958part2) (by decide)
theorem ARow1958part0 : blocks rTable aTable 1958 1958 2 = (-1 : Int) := by
  exact blocks_piece rTable aTable 1958 1958 2 32 34 (-373) (372) (-1)
    (by decide) (by decide) (by decide) (ARow1958part1) (by decide)
theorem ARow1958 : checkA 1958 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1958 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1958part0]
  decide
theorem RRow1953part2 : blocks chiPrefix (fun q => (q : Int)) 1953 1889 82 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1953 1889 82 23 1954 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1953 1866 1954 (by decide)) (by decide)
theorem RRow1953part1 : blocks chiPrefix (fun q => (q : Int)) 1953 1921 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1953 1921 33 32 82 (61) (2) (63)
    (by decide) (by decide) (by decide) (RRow1953part2) (by decide)
theorem RRow1953part0 : blocks chiPrefix (fun q => (q : Int)) 1953 1953 1 = (2171 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1953 1953 1 32 33 (2108) (63) (2171)
    (by decide) (by decide) (by decide) (RRow1953part1) (by decide)
theorem RRow1953 : checkR 1953 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1953part0]
  decide
theorem ARow1953part2 : blocks rTable aTable 1953 1889 85 = (543 : Int) := by
  exact blocks_piece rTable aTable 1953 1889 85 22 1954 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1953 1867 1954 (by decide)) (by decide)
theorem ARow1953part1 : blocks rTable aTable 1953 1921 34 = (372 : Int) := by
  exact blocks_piece rTable aTable 1953 1921 34 32 85 (-171) (543) (372)
    (by decide) (by decide) (by decide) (ARow1953part2) (by decide)
theorem ARow1953part0 : blocks rTable aTable 1953 1953 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 1953 1953 2 32 34 (-371) (372) (1)
    (by decide) (by decide) (by decide) (ARow1953part1) (by decide)
theorem ARow1953 : checkA 1953 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1953 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1953part0]
  decide
theorem RRow1948part2 : blocks chiPrefix (fun q => (q : Int)) 1948 1884 82 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1948 1884 82 23 1949 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1948 1861 1949 (by decide)) (by decide)
theorem RRow1948part1 : blocks chiPrefix (fun q => (q : Int)) 1948 1916 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1948 1916 33 32 82 (62) (4) (66)
    (by decide) (by decide) (by decide) (RRow1948part2) (by decide)
theorem RRow1948part0 : blocks chiPrefix (fun q => (q : Int)) 1948 1948 1 = (2171 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1948 1948 1 32 33 (2105) (66) (2171)
    (by decide) (by decide) (by decide) (RRow1948part1) (by decide)
theorem RRow1948 : checkR 1948 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1948part0]
  decide
theorem ARow1948part2 : blocks rTable aTable 1948 1884 85 = (543 : Int) := by
  exact blocks_piece rTable aTable 1948 1884 85 22 1949 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1948 1862 1949 (by decide)) (by decide)
theorem ARow1948part1 : blocks rTable aTable 1948 1916 34 = (372 : Int) := by
  exact blocks_piece rTable aTable 1948 1916 34 32 85 (-171) (543) (372)
    (by decide) (by decide) (by decide) (ARow1948part2) (by decide)
theorem ARow1948part0 : blocks rTable aTable 1948 1948 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 1948 1948 2 32 34 (-371) (372) (1)
    (by decide) (by decide) (by decide) (ARow1948part1) (by decide)
theorem ARow1948 : checkA 1948 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1948 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1948part0]
  decide
theorem RHigh24single0 : (List.range' 385 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2024 && true) = true
  simp only [RRow2024, Bool.true_and]
theorem RHigh24prefix0 : (List.range' 385 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh24single0
theorem RHigh24single1 : (List.range' 386 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2019 && true) = true
  simp only [RRow2019, Bool.true_and]
theorem RHigh24prefix1 : (List.range' 385 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 1 1 RHigh24prefix0 RHigh24single1
theorem RHigh24single2 : (List.range' 387 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2013 && true) = true
  simp only [RRow2013, Bool.true_and]
theorem RHigh24prefix2 : (List.range' 385 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 2 1 RHigh24prefix1 RHigh24single2
theorem RHigh24single3 : (List.range' 388 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2008 && true) = true
  simp only [RRow2008, Bool.true_and]
theorem RHigh24prefix3 : (List.range' 385 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 3 1 RHigh24prefix2 RHigh24single3
theorem RHigh24single4 : (List.range' 389 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2003 && true) = true
  simp only [RRow2003, Bool.true_and]
theorem RHigh24prefix4 : (List.range' 385 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 4 1 RHigh24prefix3 RHigh24single4
theorem RHigh24single5 : (List.range' 390 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1998 && true) = true
  simp only [RRow1998, Bool.true_and]
theorem RHigh24prefix5 : (List.range' 385 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 5 1 RHigh24prefix4 RHigh24single5
theorem RHigh24single6 : (List.range' 391 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1993 && true) = true
  simp only [RRow1993, Bool.true_and]
theorem RHigh24prefix6 : (List.range' 385 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 6 1 RHigh24prefix5 RHigh24single6
theorem RHigh24single7 : (List.range' 392 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1988 && true) = true
  simp only [RRow1988, Bool.true_and]
theorem RHigh24prefix7 : (List.range' 385 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 7 1 RHigh24prefix6 RHigh24single7
theorem RHigh24single8 : (List.range' 393 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1983 && true) = true
  simp only [RRow1983, Bool.true_and]
theorem RHigh24prefix8 : (List.range' 385 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 8 1 RHigh24prefix7 RHigh24single8
theorem RHigh24single9 : (List.range' 394 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1978 && true) = true
  simp only [RRow1978, Bool.true_and]
theorem RHigh24prefix9 : (List.range' 385 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 9 1 RHigh24prefix8 RHigh24single9
theorem RHigh24single10 : (List.range' 395 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1973 && true) = true
  simp only [RRow1973, Bool.true_and]
theorem RHigh24prefix10 : (List.range' 385 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 10 1 RHigh24prefix9 RHigh24single10
theorem RHigh24single11 : (List.range' 396 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1968 && true) = true
  simp only [RRow1968, Bool.true_and]
theorem RHigh24prefix11 : (List.range' 385 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 11 1 RHigh24prefix10 RHigh24single11
theorem RHigh24single12 : (List.range' 397 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1963 && true) = true
  simp only [RRow1963, Bool.true_and]
theorem RHigh24prefix12 : (List.range' 385 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 12 1 RHigh24prefix11 RHigh24single12
theorem RHigh24single13 : (List.range' 398 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1958 && true) = true
  simp only [RRow1958, Bool.true_and]
theorem RHigh24prefix13 : (List.range' 385 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 13 1 RHigh24prefix12 RHigh24single13
theorem RHigh24single14 : (List.range' 399 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1953 && true) = true
  simp only [RRow1953, Bool.true_and]
theorem RHigh24prefix14 : (List.range' 385 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 14 1 RHigh24prefix13 RHigh24single14
theorem RHigh24single15 : (List.range' 400 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1948 && true) = true
  simp only [RRow1948, Bool.true_and]
theorem RHigh24prefix15 : (List.range' 385 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 385 15 1 RHigh24prefix14 RHigh24single15
theorem RHigh24 : (List.range' 385 16).all (fun k => checkR (limit/k)) = true := RHigh24prefix15
theorem AHigh24single0 : (List.range' 385 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2024 && true) = true
  simp only [ARow2024, Bool.true_and]
theorem AHigh24prefix0 : (List.range' 385 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh24single0
theorem AHigh24single1 : (List.range' 386 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2019 && true) = true
  simp only [ARow2019, Bool.true_and]
theorem AHigh24prefix1 : (List.range' 385 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 1 1 AHigh24prefix0 AHigh24single1
theorem AHigh24single2 : (List.range' 387 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2013 && true) = true
  simp only [ARow2013, Bool.true_and]
theorem AHigh24prefix2 : (List.range' 385 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 2 1 AHigh24prefix1 AHigh24single2
theorem AHigh24single3 : (List.range' 388 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2008 && true) = true
  simp only [ARow2008, Bool.true_and]
theorem AHigh24prefix3 : (List.range' 385 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 3 1 AHigh24prefix2 AHigh24single3
theorem AHigh24single4 : (List.range' 389 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2003 && true) = true
  simp only [ARow2003, Bool.true_and]
theorem AHigh24prefix4 : (List.range' 385 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 4 1 AHigh24prefix3 AHigh24single4
theorem AHigh24single5 : (List.range' 390 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1998 && true) = true
  simp only [ARow1998, Bool.true_and]
theorem AHigh24prefix5 : (List.range' 385 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 5 1 AHigh24prefix4 AHigh24single5
theorem AHigh24single6 : (List.range' 391 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1993 && true) = true
  simp only [ARow1993, Bool.true_and]
theorem AHigh24prefix6 : (List.range' 385 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 6 1 AHigh24prefix5 AHigh24single6
theorem AHigh24single7 : (List.range' 392 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1988 && true) = true
  simp only [ARow1988, Bool.true_and]
theorem AHigh24prefix7 : (List.range' 385 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 7 1 AHigh24prefix6 AHigh24single7
theorem AHigh24single8 : (List.range' 393 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1983 && true) = true
  simp only [ARow1983, Bool.true_and]
theorem AHigh24prefix8 : (List.range' 385 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 8 1 AHigh24prefix7 AHigh24single8
theorem AHigh24single9 : (List.range' 394 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1978 && true) = true
  simp only [ARow1978, Bool.true_and]
theorem AHigh24prefix9 : (List.range' 385 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 9 1 AHigh24prefix8 AHigh24single9
theorem AHigh24single10 : (List.range' 395 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1973 && true) = true
  simp only [ARow1973, Bool.true_and]
theorem AHigh24prefix10 : (List.range' 385 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 10 1 AHigh24prefix9 AHigh24single10
theorem AHigh24single11 : (List.range' 396 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1968 && true) = true
  simp only [ARow1968, Bool.true_and]
theorem AHigh24prefix11 : (List.range' 385 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 11 1 AHigh24prefix10 AHigh24single11
theorem AHigh24single12 : (List.range' 397 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1963 && true) = true
  simp only [ARow1963, Bool.true_and]
theorem AHigh24prefix12 : (List.range' 385 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 12 1 AHigh24prefix11 AHigh24single12
theorem AHigh24single13 : (List.range' 398 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1958 && true) = true
  simp only [ARow1958, Bool.true_and]
theorem AHigh24prefix13 : (List.range' 385 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 13 1 AHigh24prefix12 AHigh24single13
theorem AHigh24single14 : (List.range' 399 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1953 && true) = true
  simp only [ARow1953, Bool.true_and]
theorem AHigh24prefix14 : (List.range' 385 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 14 1 AHigh24prefix13 AHigh24single14
theorem AHigh24single15 : (List.range' 400 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1948 && true) = true
  simp only [ARow1948, Bool.true_and]
theorem AHigh24prefix15 : (List.range' 385 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 385 15 1 AHigh24prefix14 AHigh24single15
theorem AHigh24 : (List.range' 385 16).all (fun k => checkA (limit/k)) = true := AHigh24prefix15
end SunIdealNumeric

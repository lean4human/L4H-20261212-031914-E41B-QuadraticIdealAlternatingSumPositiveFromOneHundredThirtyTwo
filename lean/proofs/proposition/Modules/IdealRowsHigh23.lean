import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2112part2 : blocks chiPrefix (fun q => (q : Int)) 2112 2048 79 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2112 2048 79 26 2113 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2112 2022 2113 (by decide)) (by decide)
theorem RRow2112part1 : blocks chiPrefix (fun q => (q : Int)) 2112 2080 33 = (64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2112 2080 33 32 79 (68) (-4) (64)
    (by decide) (by decide) (by decide) (RRow2112part2) (by decide)
theorem RRow2112part0 : blocks chiPrefix (fun q => (q : Int)) 2112 2112 1 = (2347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2112 2112 1 32 33 (2283) (64) (2347)
    (by decide) (by decide) (by decide) (RRow2112part1) (by decide)
theorem RRow2112 : checkR 2112 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2112part0]
  decide
theorem ARow2112part2 : blocks rTable aTable 2112 2048 82 = (560 : Int) := by
  exact blocks_piece rTable aTable 2112 2048 82 25 2113 (560) (0) (560)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2112 2023 2113 (by decide)) (by decide)
theorem ARow2112part1 : blocks rTable aTable 2112 2080 34 = (387 : Int) := by
  exact blocks_piece rTable aTable 2112 2080 34 32 82 (-173) (560) (387)
    (by decide) (by decide) (by decide) (ARow2112part2) (by decide)
theorem ARow2112part0 : blocks rTable aTable 2112 2112 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 2112 2112 2 32 34 (-382) (387) (5)
    (by decide) (by decide) (by decide) (ARow2112part1) (by decide)
theorem ARow2112 : checkA 2112 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2112 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2112part0]
  decide
theorem RRow2106part2 : blocks chiPrefix (fun q => (q : Int)) 2106 2042 79 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2106 2042 79 26 2107 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2106 2016 2107 (by decide)) (by decide)
theorem RRow2106part1 : blocks chiPrefix (fun q => (q : Int)) 2106 2074 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2106 2074 33 32 79 (65) (1) (66)
    (by decide) (by decide) (by decide) (RRow2106part2) (by decide)
theorem RRow2106part0 : blocks chiPrefix (fun q => (q : Int)) 2106 2106 1 = (2341 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2106 2106 1 32 33 (2275) (66) (2341)
    (by decide) (by decide) (by decide) (RRow2106part1) (by decide)
theorem RRow2106 : checkR 2106 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2106part0]
  decide
theorem ARow2106part2 : blocks rTable aTable 2106 2042 82 = (554 : Int) := by
  exact blocks_piece rTable aTable 2106 2042 82 25 2107 (554) (0) (554)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2106 2017 2107 (by decide)) (by decide)
theorem ARow2106part1 : blocks rTable aTable 2106 2074 34 = (393 : Int) := by
  exact blocks_piece rTable aTable 2106 2074 34 32 82 (-161) (554) (393)
    (by decide) (by decide) (by decide) (ARow2106part2) (by decide)
theorem ARow2106part0 : blocks rTable aTable 2106 2106 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 2106 2106 2 32 34 (-382) (393) (11)
    (by decide) (by decide) (by decide) (ARow2106part1) (by decide)
theorem ARow2106 : checkA 2106 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2106 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2106part0]
  decide
theorem RRow2100part2 : blocks chiPrefix (fun q => (q : Int)) 2100 2036 78 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2100 2036 78 26 2101 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2100 2010 2101 (by decide)) (by decide)
theorem RRow2100part1 : blocks chiPrefix (fun q => (q : Int)) 2100 2068 33 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2100 2068 33 32 78 (66) (7) (73)
    (by decide) (by decide) (by decide) (RRow2100part2) (by decide)
theorem RRow2100part0 : blocks chiPrefix (fun q => (q : Int)) 2100 2100 1 = (2339 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2100 2100 1 32 33 (2266) (73) (2339)
    (by decide) (by decide) (by decide) (RRow2100part1) (by decide)
theorem RRow2100 : checkR 2100 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2100part0]
  decide
theorem ARow2100part2 : blocks rTable aTable 2100 2036 81 = (534 : Int) := by
  exact blocks_piece rTable aTable 2100 2036 81 25 2101 (534) (0) (534)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2100 2011 2101 (by decide)) (by decide)
theorem ARow2100part1 : blocks rTable aTable 2100 2068 34 = (393 : Int) := by
  exact blocks_piece rTable aTable 2100 2068 34 32 81 (-141) (534) (393)
    (by decide) (by decide) (by decide) (ARow2100part2) (by decide)
theorem ARow2100part0 : blocks rTable aTable 2100 2100 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 2100 2100 2 32 34 (-380) (393) (13)
    (by decide) (by decide) (by decide) (ARow2100part1) (by decide)
theorem ARow2100 : checkA 2100 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2100 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2100part0]
  decide
theorem RRow2095part2 : blocks chiPrefix (fun q => (q : Int)) 2095 2031 78 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2095 2031 78 26 2096 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2095 2005 2096 (by decide)) (by decide)
theorem RRow2095part1 : blocks chiPrefix (fun q => (q : Int)) 2095 2063 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2095 2063 33 32 78 (64) (2) (66)
    (by decide) (by decide) (by decide) (RRow2095part2) (by decide)
theorem RRow2095part0 : blocks chiPrefix (fun q => (q : Int)) 2095 2095 1 = (2327 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2095 2095 1 32 33 (2261) (66) (2327)
    (by decide) (by decide) (by decide) (RRow2095part1) (by decide)
theorem RRow2095 : checkR 2095 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2095part0]
  decide
theorem ARow2095part2 : blocks rTable aTable 2095 2031 81 = (526 : Int) := by
  exact blocks_piece rTable aTable 2095 2031 81 25 2096 (526) (0) (526)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2095 2006 2096 (by decide)) (by decide)
theorem ARow2095part1 : blocks rTable aTable 2095 2063 34 = (385 : Int) := by
  exact blocks_piece rTable aTable 2095 2063 34 32 81 (-141) (526) (385)
    (by decide) (by decide) (by decide) (ARow2095part2) (by decide)
theorem ARow2095part0 : blocks rTable aTable 2095 2095 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 2095 2095 2 32 34 (-380) (385) (5)
    (by decide) (by decide) (by decide) (ARow2095part1) (by decide)
theorem ARow2095 : checkA 2095 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2095 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2095part0]
  decide
theorem RRow2089part2 : blocks chiPrefix (fun q => (q : Int)) 2089 2025 78 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2089 2025 78 26 2090 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2089 1999 2090 (by decide)) (by decide)
theorem RRow2089part1 : blocks chiPrefix (fun q => (q : Int)) 2089 2057 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2089 2057 33 32 78 (63) (-1) (62)
    (by decide) (by decide) (by decide) (RRow2089part2) (by decide)
theorem RRow2089part0 : blocks chiPrefix (fun q => (q : Int)) 2089 2089 1 = (2317 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2089 2089 1 32 33 (2255) (62) (2317)
    (by decide) (by decide) (by decide) (RRow2089part1) (by decide)
theorem RRow2089 : checkR 2089 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2089part0]
  decide
theorem ARow2089part2 : blocks rTable aTable 2089 2025 81 = (532 : Int) := by
  exact blocks_piece rTable aTable 2089 2025 81 25 2090 (532) (0) (532)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2089 2000 2090 (by decide)) (by decide)
theorem ARow2089part1 : blocks rTable aTable 2089 2057 34 = (391 : Int) := by
  exact blocks_piece rTable aTable 2089 2057 34 32 81 (-141) (532) (391)
    (by decide) (by decide) (by decide) (ARow2089part2) (by decide)
theorem ARow2089part0 : blocks rTable aTable 2089 2089 2 = (-5 : Int) := by
  exact blocks_piece rTable aTable 2089 2089 2 32 34 (-396) (391) (-5)
    (by decide) (by decide) (by decide) (ARow2089part1) (by decide)
theorem ARow2089 : checkA 2089 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2089 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2089part0]
  decide
theorem RRow2083part2 : blocks chiPrefix (fun q => (q : Int)) 2083 2019 78 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2083 2019 78 26 2084 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2083 1993 2084 (by decide)) (by decide)
theorem RRow2083part1 : blocks chiPrefix (fun q => (q : Int)) 2083 2051 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2083 2051 33 32 78 (63) (0) (63)
    (by decide) (by decide) (by decide) (RRow2083part2) (by decide)
theorem RRow2083part0 : blocks chiPrefix (fun q => (q : Int)) 2083 2083 1 = (2313 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2083 2083 1 32 33 (2250) (63) (2313)
    (by decide) (by decide) (by decide) (RRow2083part1) (by decide)
theorem RRow2083 : checkR 2083 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2083part0]
  decide
theorem ARow2083part2 : blocks rTable aTable 2083 2019 81 = (528 : Int) := by
  exact blocks_piece rTable aTable 2083 2019 81 25 2084 (528) (0) (528)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2083 1994 2084 (by decide)) (by decide)
theorem ARow2083part1 : blocks rTable aTable 2083 2051 34 = (387 : Int) := by
  exact blocks_piece rTable aTable 2083 2051 34 32 81 (-141) (528) (387)
    (by decide) (by decide) (by decide) (ARow2083part2) (by decide)
theorem ARow2083part0 : blocks rTable aTable 2083 2083 2 = (-9 : Int) := by
  exact blocks_piece rTable aTable 2083 2083 2 32 34 (-396) (387) (-9)
    (by decide) (by decide) (by decide) (ARow2083part1) (by decide)
theorem ARow2083 : checkA 2083 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2083 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2083part0]
  decide
theorem RRow2078part2 : blocks chiPrefix (fun q => (q : Int)) 2078 2014 77 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2078 2014 77 26 2079 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2078 1988 2079 (by decide)) (by decide)
theorem RRow2078part1 : blocks chiPrefix (fun q => (q : Int)) 2078 2046 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2078 2046 33 32 77 (89) (-28) (61)
    (by decide) (by decide) (by decide) (RRow2078part2) (by decide)
theorem RRow2078part0 : blocks chiPrefix (fun q => (q : Int)) 2078 2078 1 = (2305 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2078 2078 1 32 33 (2244) (61) (2305)
    (by decide) (by decide) (by decide) (RRow2078part1) (by decide)
theorem RRow2078 : checkR 2078 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2078part0]
  decide
theorem ARow2078part2 : blocks rTable aTable 2078 2014 80 = (524 : Int) := by
  exact blocks_piece rTable aTable 2078 2014 80 25 2079 (524) (0) (524)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2078 1989 2079 (by decide)) (by decide)
theorem ARow2078part1 : blocks rTable aTable 2078 2046 34 = (383 : Int) := by
  exact blocks_piece rTable aTable 2078 2046 34 32 80 (-141) (524) (383)
    (by decide) (by decide) (by decide) (ARow2078part2) (by decide)
theorem ARow2078part0 : blocks rTable aTable 2078 2078 2 = (-17 : Int) := by
  exact blocks_piece rTable aTable 2078 2078 2 32 34 (-400) (383) (-17)
    (by decide) (by decide) (by decide) (ARow2078part1) (by decide)
theorem ARow2078 : checkA 2078 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2078 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2078part0]
  decide
theorem RRow2072part2 : blocks chiPrefix (fun q => (q : Int)) 2072 2008 77 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2072 2008 77 26 2073 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2072 1982 2073 (by decide)) (by decide)
theorem RRow2072part1 : blocks chiPrefix (fun q => (q : Int)) 2072 2040 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2072 2040 33 32 77 (89) (-26) (63)
    (by decide) (by decide) (by decide) (RRow2072part2) (by decide)
theorem RRow2072part0 : blocks chiPrefix (fun q => (q : Int)) 2072 2072 1 = (2299 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2072 2072 1 32 33 (2236) (63) (2299)
    (by decide) (by decide) (by decide) (RRow2072part1) (by decide)
theorem RRow2072 : checkR 2072 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2072part0]
  decide
theorem ARow2072part2 : blocks rTable aTable 2072 2008 80 = (524 : Int) := by
  exact blocks_piece rTable aTable 2072 2008 80 25 2073 (524) (0) (524)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2072 1983 2073 (by decide)) (by decide)
theorem ARow2072part1 : blocks rTable aTable 2072 2040 34 = (383 : Int) := by
  exact blocks_piece rTable aTable 2072 2040 34 32 80 (-141) (524) (383)
    (by decide) (by decide) (by decide) (ARow2072part2) (by decide)
theorem ARow2072part0 : blocks rTable aTable 2072 2072 2 = (-11 : Int) := by
  exact blocks_piece rTable aTable 2072 2072 2 32 34 (-394) (383) (-11)
    (by decide) (by decide) (by decide) (ARow2072part1) (by decide)
theorem ARow2072 : checkA 2072 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2072 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2072part0]
  decide
theorem RRow2067part2 : blocks chiPrefix (fun q => (q : Int)) 2067 2003 80 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2067 2003 80 25 2068 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2067 1978 2068 (by decide)) (by decide)
theorem RRow2067part1 : blocks chiPrefix (fun q => (q : Int)) 2067 2035 33 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2067 2035 33 32 80 (41) (27) (68)
    (by decide) (by decide) (by decide) (RRow2067part2) (by decide)
theorem RRow2067part0 : blocks chiPrefix (fun q => (q : Int)) 2067 2067 1 = (2299 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2067 2067 1 32 33 (2231) (68) (2299)
    (by decide) (by decide) (by decide) (RRow2067part1) (by decide)
theorem RRow2067 : checkR 2067 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2067part0]
  decide
theorem ARow2067part2 : blocks rTable aTable 2067 2003 83 = (552 : Int) := by
  exact blocks_piece rTable aTable 2067 2003 83 24 2068 (552) (0) (552)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2067 1979 2068 (by decide)) (by decide)
theorem ARow2067part1 : blocks rTable aTable 2067 2035 34 = (383 : Int) := by
  exact blocks_piece rTable aTable 2067 2035 34 32 83 (-169) (552) (383)
    (by decide) (by decide) (by decide) (ARow2067part2) (by decide)
theorem ARow2067part0 : blocks rTable aTable 2067 2067 2 = (-11 : Int) := by
  exact blocks_piece rTable aTable 2067 2067 2 32 34 (-394) (383) (-11)
    (by decide) (by decide) (by decide) (ARow2067part1) (by decide)
theorem ARow2067 : checkA 2067 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2067 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2067part0]
  decide
theorem RRow2061part2 : blocks chiPrefix (fun q => (q : Int)) 2061 1997 80 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2061 1997 80 25 2062 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2061 1972 2062 (by decide)) (by decide)
theorem RRow2061part1 : blocks chiPrefix (fun q => (q : Int)) 2061 2029 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2061 2029 33 32 80 (40) (27) (67)
    (by decide) (by decide) (by decide) (RRow2061part2) (by decide)
theorem RRow2061part0 : blocks chiPrefix (fun q => (q : Int)) 2061 2061 1 = (2293 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2061 2061 1 32 33 (2226) (67) (2293)
    (by decide) (by decide) (by decide) (RRow2061part1) (by decide)
theorem RRow2061 : checkR 2061 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2061part0]
  decide
theorem ARow2061part2 : blocks rTable aTable 2061 1997 83 = (548 : Int) := by
  exact blocks_piece rTable aTable 2061 1997 83 24 2062 (548) (0) (548)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2061 1973 2062 (by decide)) (by decide)
theorem ARow2061part1 : blocks rTable aTable 2061 2029 34 = (387 : Int) := by
  exact blocks_piece rTable aTable 2061 2029 34 32 83 (-161) (548) (387)
    (by decide) (by decide) (by decide) (ARow2061part2) (by decide)
theorem ARow2061part0 : blocks rTable aTable 2061 2061 2 = (-5 : Int) := by
  exact blocks_piece rTable aTable 2061 2061 2 32 34 (-392) (387) (-5)
    (by decide) (by decide) (by decide) (ARow2061part1) (by decide)
theorem ARow2061 : checkA 2061 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2061 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2061part0]
  decide
theorem RRow2056part2 : blocks chiPrefix (fun q => (q : Int)) 2056 1992 80 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2056 1992 80 25 2057 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2056 1967 2057 (by decide)) (by decide)
theorem RRow2056part1 : blocks chiPrefix (fun q => (q : Int)) 2056 2024 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2056 2024 33 32 80 (40) (27) (67)
    (by decide) (by decide) (by decide) (RRow2056part2) (by decide)
theorem RRow2056part0 : blocks chiPrefix (fun q => (q : Int)) 2056 2056 1 = (2287 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2056 2056 1 32 33 (2220) (67) (2287)
    (by decide) (by decide) (by decide) (RRow2056part1) (by decide)
theorem RRow2056 : checkR 2056 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2056part0]
  decide
theorem ARow2056part2 : blocks rTable aTable 2056 1992 83 = (556 : Int) := by
  exact blocks_piece rTable aTable 2056 1992 83 24 2057 (556) (0) (556)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2056 1968 2057 (by decide)) (by decide)
theorem ARow2056part1 : blocks rTable aTable 2056 2024 34 = (395 : Int) := by
  exact blocks_piece rTable aTable 2056 2024 34 32 83 (-161) (556) (395)
    (by decide) (by decide) (by decide) (ARow2056part2) (by decide)
theorem ARow2056part0 : blocks rTable aTable 2056 2056 2 = (-11 : Int) := by
  exact blocks_piece rTable aTable 2056 2056 2 32 34 (-406) (395) (-11)
    (by decide) (by decide) (by decide) (ARow2056part1) (by decide)
theorem ARow2056 : checkA 2056 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2056 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2056part0]
  decide
theorem RRow2051part2 : blocks chiPrefix (fun q => (q : Int)) 2051 1987 79 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2051 1987 79 25 2052 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2051 1962 2052 (by decide)) (by decide)
theorem RRow2051part1 : blocks chiPrefix (fun q => (q : Int)) 2051 2019 33 = (64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2051 2019 33 32 79 (65) (-1) (64)
    (by decide) (by decide) (by decide) (RRow2051part2) (by decide)
theorem RRow2051part0 : blocks chiPrefix (fun q => (q : Int)) 2051 2051 1 = (2277 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2051 2051 1 32 33 (2213) (64) (2277)
    (by decide) (by decide) (by decide) (RRow2051part1) (by decide)
theorem RRow2051 : checkR 2051 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2051part0]
  decide
theorem ARow2051part2 : blocks rTable aTable 2051 1987 83 = (568 : Int) := by
  exact blocks_piece rTable aTable 2051 1987 83 24 2052 (568) (0) (568)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2051 1963 2052 (by decide)) (by decide)
theorem ARow2051part1 : blocks rTable aTable 2051 2019 34 = (375 : Int) := by
  exact blocks_piece rTable aTable 2051 2019 34 32 83 (-193) (568) (375)
    (by decide) (by decide) (by decide) (ARow2051part2) (by decide)
theorem ARow2051part0 : blocks rTable aTable 2051 2051 2 = (-1 : Int) := by
  exact blocks_piece rTable aTable 2051 2051 2 32 34 (-376) (375) (-1)
    (by decide) (by decide) (by decide) (ARow2051part1) (by decide)
theorem ARow2051 : checkA 2051 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2051 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2051part0]
  decide
theorem RRow2045part2 : blocks chiPrefix (fun q => (q : Int)) 2045 1981 79 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2045 1981 79 25 2046 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2045 1956 2046 (by decide)) (by decide)
theorem RRow2045part1 : blocks chiPrefix (fun q => (q : Int)) 2045 2013 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2045 2013 33 32 79 (63) (0) (63)
    (by decide) (by decide) (by decide) (RRow2045part2) (by decide)
theorem RRow2045part0 : blocks chiPrefix (fun q => (q : Int)) 2045 2045 1 = (2270 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2045 2045 1 32 33 (2207) (63) (2270)
    (by decide) (by decide) (by decide) (RRow2045part1) (by decide)
theorem RRow2045 : checkR 2045 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2045part0]
  decide
theorem ARow2045part2 : blocks rTable aTable 2045 1981 82 = (561 : Int) := by
  exact blocks_piece rTable aTable 2045 1981 82 24 2046 (561) (0) (561)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2045 1957 2046 (by decide)) (by decide)
theorem ARow2045part1 : blocks rTable aTable 2045 2013 34 = (377 : Int) := by
  exact blocks_piece rTable aTable 2045 2013 34 32 82 (-184) (561) (377)
    (by decide) (by decide) (by decide) (ARow2045part2) (by decide)
theorem ARow2045part0 : blocks rTable aTable 2045 2045 2 = (0 : Int) := by
  exact blocks_piece rTable aTable 2045 2045 2 32 34 (-377) (377) (0)
    (by decide) (by decide) (by decide) (ARow2045part1) (by decide)
theorem ARow2045 : checkA 2045 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2045 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2045part0]
  decide
theorem RRow2040part2 : blocks chiPrefix (fun q => (q : Int)) 2040 1976 79 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2040 1976 79 25 2041 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2040 1951 2041 (by decide)) (by decide)
theorem RRow2040part1 : blocks chiPrefix (fun q => (q : Int)) 2040 2008 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2040 2008 33 32 79 (62) (-1) (61)
    (by decide) (by decide) (by decide) (RRow2040part2) (by decide)
theorem RRow2040part0 : blocks chiPrefix (fun q => (q : Int)) 2040 2040 1 = (2264 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2040 2040 1 32 33 (2203) (61) (2264)
    (by decide) (by decide) (by decide) (RRow2040part1) (by decide)
theorem RRow2040 : checkR 2040 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2040part0]
  decide
theorem ARow2040part2 : blocks rTable aTable 2040 1976 82 = (557 : Int) := by
  exact blocks_piece rTable aTable 2040 1976 82 24 2041 (557) (0) (557)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2040 1952 2041 (by decide)) (by decide)
theorem ARow2040part1 : blocks rTable aTable 2040 2008 34 = (373 : Int) := by
  exact blocks_piece rTable aTable 2040 2008 34 32 82 (-184) (557) (373)
    (by decide) (by decide) (by decide) (ARow2040part2) (by decide)
theorem ARow2040part0 : blocks rTable aTable 2040 2040 2 = (-6 : Int) := by
  exact blocks_piece rTable aTable 2040 2040 2 32 34 (-379) (373) (-6)
    (by decide) (by decide) (by decide) (ARow2040part1) (by decide)
theorem ARow2040 : checkA 2040 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2040 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2040part0]
  decide
theorem RRow2035part2 : blocks chiPrefix (fun q => (q : Int)) 2035 1971 79 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2035 1971 79 25 2036 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2035 1946 2036 (by decide)) (by decide)
theorem RRow2035part1 : blocks chiPrefix (fun q => (q : Int)) 2035 2003 33 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2035 2003 33 32 79 (61) (2) (63)
    (by decide) (by decide) (by decide) (RRow2035part2) (by decide)
theorem RRow2035part0 : blocks chiPrefix (fun q => (q : Int)) 2035 2035 1 = (2262 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2035 2035 1 32 33 (2199) (63) (2262)
    (by decide) (by decide) (by decide) (RRow2035part1) (by decide)
theorem RRow2035 : checkR 2035 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2035part0]
  decide
theorem ARow2035part2 : blocks rTable aTable 2035 1971 82 = (557 : Int) := by
  exact blocks_piece rTable aTable 2035 1971 82 24 2036 (557) (0) (557)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2035 1947 2036 (by decide)) (by decide)
theorem ARow2035part1 : blocks rTable aTable 2035 2003 34 = (373 : Int) := by
  exact blocks_piece rTable aTable 2035 2003 34 32 82 (-184) (557) (373)
    (by decide) (by decide) (by decide) (ARow2035part2) (by decide)
theorem ARow2035part0 : blocks rTable aTable 2035 2035 2 = (-4 : Int) := by
  exact blocks_piece rTable aTable 2035 2035 2 32 34 (-377) (373) (-4)
    (by decide) (by decide) (by decide) (ARow2035part1) (by decide)
theorem ARow2035 : checkA 2035 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2035 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2035part0]
  decide
theorem RRow2029part2 : blocks chiPrefix (fun q => (q : Int)) 2029 1965 79 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2029 1965 79 25 2030 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2029 1940 2030 (by decide)) (by decide)
theorem RRow2029part1 : blocks chiPrefix (fun q => (q : Int)) 2029 1997 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2029 1997 33 32 79 (62) (-2) (60)
    (by decide) (by decide) (by decide) (RRow2029part2) (by decide)
theorem RRow2029part0 : blocks chiPrefix (fun q => (q : Int)) 2029 2029 1 = (2252 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2029 2029 1 32 33 (2192) (60) (2252)
    (by decide) (by decide) (by decide) (RRow2029part1) (by decide)
theorem RRow2029 : checkR 2029 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2029part0]
  decide
theorem ARow2029part2 : blocks rTable aTable 2029 1965 82 = (557 : Int) := by
  exact blocks_piece rTable aTable 2029 1965 82 24 2030 (557) (0) (557)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2029 1941 2030 (by decide)) (by decide)
theorem ARow2029part1 : blocks rTable aTable 2029 1997 34 = (373 : Int) := by
  exact blocks_piece rTable aTable 2029 1997 34 32 82 (-184) (557) (373)
    (by decide) (by decide) (by decide) (ARow2029part2) (by decide)
theorem ARow2029part0 : blocks rTable aTable 2029 2029 2 = (6 : Int) := by
  exact blocks_piece rTable aTable 2029 2029 2 32 34 (-367) (373) (6)
    (by decide) (by decide) (by decide) (ARow2029part1) (by decide)
theorem ARow2029 : checkA 2029 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2029 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2029part0]
  decide
theorem RHigh23single0 : (List.range' 369 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2112 && true) = true
  simp only [RRow2112, Bool.true_and]
theorem RHigh23prefix0 : (List.range' 369 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh23single0
theorem RHigh23single1 : (List.range' 370 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2106 && true) = true
  simp only [RRow2106, Bool.true_and]
theorem RHigh23prefix1 : (List.range' 369 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 1 1 RHigh23prefix0 RHigh23single1
theorem RHigh23single2 : (List.range' 371 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2100 && true) = true
  simp only [RRow2100, Bool.true_and]
theorem RHigh23prefix2 : (List.range' 369 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 2 1 RHigh23prefix1 RHigh23single2
theorem RHigh23single3 : (List.range' 372 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2095 && true) = true
  simp only [RRow2095, Bool.true_and]
theorem RHigh23prefix3 : (List.range' 369 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 3 1 RHigh23prefix2 RHigh23single3
theorem RHigh23single4 : (List.range' 373 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2089 && true) = true
  simp only [RRow2089, Bool.true_and]
theorem RHigh23prefix4 : (List.range' 369 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 4 1 RHigh23prefix3 RHigh23single4
theorem RHigh23single5 : (List.range' 374 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2083 && true) = true
  simp only [RRow2083, Bool.true_and]
theorem RHigh23prefix5 : (List.range' 369 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 5 1 RHigh23prefix4 RHigh23single5
theorem RHigh23single6 : (List.range' 375 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2078 && true) = true
  simp only [RRow2078, Bool.true_and]
theorem RHigh23prefix6 : (List.range' 369 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 6 1 RHigh23prefix5 RHigh23single6
theorem RHigh23single7 : (List.range' 376 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2072 && true) = true
  simp only [RRow2072, Bool.true_and]
theorem RHigh23prefix7 : (List.range' 369 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 7 1 RHigh23prefix6 RHigh23single7
theorem RHigh23single8 : (List.range' 377 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2067 && true) = true
  simp only [RRow2067, Bool.true_and]
theorem RHigh23prefix8 : (List.range' 369 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 8 1 RHigh23prefix7 RHigh23single8
theorem RHigh23single9 : (List.range' 378 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2061 && true) = true
  simp only [RRow2061, Bool.true_and]
theorem RHigh23prefix9 : (List.range' 369 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 9 1 RHigh23prefix8 RHigh23single9
theorem RHigh23single10 : (List.range' 379 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2056 && true) = true
  simp only [RRow2056, Bool.true_and]
theorem RHigh23prefix10 : (List.range' 369 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 10 1 RHigh23prefix9 RHigh23single10
theorem RHigh23single11 : (List.range' 380 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2051 && true) = true
  simp only [RRow2051, Bool.true_and]
theorem RHigh23prefix11 : (List.range' 369 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 11 1 RHigh23prefix10 RHigh23single11
theorem RHigh23single12 : (List.range' 381 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2045 && true) = true
  simp only [RRow2045, Bool.true_and]
theorem RHigh23prefix12 : (List.range' 369 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 12 1 RHigh23prefix11 RHigh23single12
theorem RHigh23single13 : (List.range' 382 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2040 && true) = true
  simp only [RRow2040, Bool.true_and]
theorem RHigh23prefix13 : (List.range' 369 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 13 1 RHigh23prefix12 RHigh23single13
theorem RHigh23single14 : (List.range' 383 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2035 && true) = true
  simp only [RRow2035, Bool.true_and]
theorem RHigh23prefix14 : (List.range' 369 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 14 1 RHigh23prefix13 RHigh23single14
theorem RHigh23single15 : (List.range' 384 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2029 && true) = true
  simp only [RRow2029, Bool.true_and]
theorem RHigh23prefix15 : (List.range' 369 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 369 15 1 RHigh23prefix14 RHigh23single15
theorem RHigh23 : (List.range' 369 16).all (fun k => checkR (limit/k)) = true := RHigh23prefix15
theorem AHigh23single0 : (List.range' 369 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2112 && true) = true
  simp only [ARow2112, Bool.true_and]
theorem AHigh23prefix0 : (List.range' 369 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh23single0
theorem AHigh23single1 : (List.range' 370 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2106 && true) = true
  simp only [ARow2106, Bool.true_and]
theorem AHigh23prefix1 : (List.range' 369 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 1 1 AHigh23prefix0 AHigh23single1
theorem AHigh23single2 : (List.range' 371 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2100 && true) = true
  simp only [ARow2100, Bool.true_and]
theorem AHigh23prefix2 : (List.range' 369 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 2 1 AHigh23prefix1 AHigh23single2
theorem AHigh23single3 : (List.range' 372 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2095 && true) = true
  simp only [ARow2095, Bool.true_and]
theorem AHigh23prefix3 : (List.range' 369 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 3 1 AHigh23prefix2 AHigh23single3
theorem AHigh23single4 : (List.range' 373 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2089 && true) = true
  simp only [ARow2089, Bool.true_and]
theorem AHigh23prefix4 : (List.range' 369 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 4 1 AHigh23prefix3 AHigh23single4
theorem AHigh23single5 : (List.range' 374 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2083 && true) = true
  simp only [ARow2083, Bool.true_and]
theorem AHigh23prefix5 : (List.range' 369 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 5 1 AHigh23prefix4 AHigh23single5
theorem AHigh23single6 : (List.range' 375 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2078 && true) = true
  simp only [ARow2078, Bool.true_and]
theorem AHigh23prefix6 : (List.range' 369 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 6 1 AHigh23prefix5 AHigh23single6
theorem AHigh23single7 : (List.range' 376 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2072 && true) = true
  simp only [ARow2072, Bool.true_and]
theorem AHigh23prefix7 : (List.range' 369 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 7 1 AHigh23prefix6 AHigh23single7
theorem AHigh23single8 : (List.range' 377 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2067 && true) = true
  simp only [ARow2067, Bool.true_and]
theorem AHigh23prefix8 : (List.range' 369 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 8 1 AHigh23prefix7 AHigh23single8
theorem AHigh23single9 : (List.range' 378 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2061 && true) = true
  simp only [ARow2061, Bool.true_and]
theorem AHigh23prefix9 : (List.range' 369 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 9 1 AHigh23prefix8 AHigh23single9
theorem AHigh23single10 : (List.range' 379 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2056 && true) = true
  simp only [ARow2056, Bool.true_and]
theorem AHigh23prefix10 : (List.range' 369 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 10 1 AHigh23prefix9 AHigh23single10
theorem AHigh23single11 : (List.range' 380 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2051 && true) = true
  simp only [ARow2051, Bool.true_and]
theorem AHigh23prefix11 : (List.range' 369 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 11 1 AHigh23prefix10 AHigh23single11
theorem AHigh23single12 : (List.range' 381 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2045 && true) = true
  simp only [ARow2045, Bool.true_and]
theorem AHigh23prefix12 : (List.range' 369 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 12 1 AHigh23prefix11 AHigh23single12
theorem AHigh23single13 : (List.range' 382 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2040 && true) = true
  simp only [ARow2040, Bool.true_and]
theorem AHigh23prefix13 : (List.range' 369 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 13 1 AHigh23prefix12 AHigh23single13
theorem AHigh23single14 : (List.range' 383 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2035 && true) = true
  simp only [ARow2035, Bool.true_and]
theorem AHigh23prefix14 : (List.range' 369 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 14 1 AHigh23prefix13 AHigh23single14
theorem AHigh23single15 : (List.range' 384 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2029 && true) = true
  simp only [ARow2029, Bool.true_and]
theorem AHigh23prefix15 : (List.range' 369 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 369 15 1 AHigh23prefix14 AHigh23single15
theorem AHigh23 : (List.range' 369 16).all (fun k => checkA (limit/k)) = true := AHigh23prefix15
end SunIdealNumeric

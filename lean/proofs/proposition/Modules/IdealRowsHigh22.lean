import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2207part2 : blocks chiPrefix (fun q => (q : Int)) 2207 2143 77 = (-29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2207 2143 77 28 2208 (-29) (0) (-29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2207 2115 2208 (by decide)) (by decide)
theorem RRow2207part1 : blocks chiPrefix (fun q => (q : Int)) 2207 2175 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2207 2175 33 32 77 (96) (-29) (67)
    (by decide) (by decide) (by decide) (RRow2207part2) (by decide)
theorem RRow2207part0 : blocks chiPrefix (fun q => (q : Int)) 2207 2207 1 = (2449 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2207 2207 1 32 33 (2382) (67) (2449)
    (by decide) (by decide) (by decide) (RRow2207part1) (by decide)
theorem RRow2207 : checkR 2207 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2207part0]
  decide
theorem ARow2207part2 : blocks rTable aTable 2207 2143 79 = (539 : Int) := by
  exact blocks_piece rTable aTable 2207 2143 79 27 2208 (539) (0) (539)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2207 2116 2208 (by decide)) (by decide)
theorem ARow2207part1 : blocks rTable aTable 2207 2175 34 = (414 : Int) := by
  exact blocks_piece rTable aTable 2207 2175 34 32 79 (-125) (539) (414)
    (by decide) (by decide) (by decide) (ARow2207part2) (by decide)
theorem ARow2207part0 : blocks rTable aTable 2207 2207 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 2207 2207 2 32 34 (-363) (414) (51)
    (by decide) (by decide) (by decide) (ARow2207part1) (by decide)
theorem ARow2207 : checkA 2207 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2207 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2207part0]
  decide
theorem RRow2201part2 : blocks chiPrefix (fun q => (q : Int)) 2201 2137 76 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2201 2137 76 28 2202 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2201 2109 2202 (by decide)) (by decide)
theorem RRow2201part1 : blocks chiPrefix (fun q => (q : Int)) 2201 2169 33 = (70 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2201 2169 33 32 76 (96) (-26) (70)
    (by decide) (by decide) (by decide) (RRow2201part2) (by decide)
theorem RRow2201part0 : blocks chiPrefix (fun q => (q : Int)) 2201 2201 1 = (2447 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2201 2201 1 32 33 (2377) (70) (2447)
    (by decide) (by decide) (by decide) (RRow2201part1) (by decide)
theorem RRow2201 : checkR 2201 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2201part0]
  decide
theorem ARow2201part2 : blocks rTable aTable 2201 2137 79 = (537 : Int) := by
  exact blocks_piece rTable aTable 2201 2137 79 27 2202 (537) (0) (537)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2201 2110 2202 (by decide)) (by decide)
theorem ARow2201part1 : blocks rTable aTable 2201 2169 34 = (412 : Int) := by
  exact blocks_piece rTable aTable 2201 2169 34 32 79 (-125) (537) (412)
    (by decide) (by decide) (by decide) (ARow2201part2) (by decide)
theorem ARow2201part0 : blocks rTable aTable 2201 2201 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 2201 2201 2 32 34 (-363) (412) (49)
    (by decide) (by decide) (by decide) (ARow2201part1) (by decide)
theorem ARow2201 : checkA 2201 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2201 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2201part0]
  decide
theorem RRow2195part2 : blocks chiPrefix (fun q => (q : Int)) 2195 2131 76 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2195 2131 76 28 2196 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2195 2103 2196 (by decide)) (by decide)
theorem RRow2195part1 : blocks chiPrefix (fun q => (q : Int)) 2195 2163 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2195 2163 33 32 76 (99) (-24) (75)
    (by decide) (by decide) (by decide) (RRow2195part2) (by decide)
theorem RRow2195part0 : blocks chiPrefix (fun q => (q : Int)) 2195 2195 1 = (2445 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2195 2195 1 32 33 (2370) (75) (2445)
    (by decide) (by decide) (by decide) (RRow2195part1) (by decide)
theorem RRow2195 : checkR 2195 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2195part0]
  decide
theorem ARow2195part2 : blocks rTable aTable 2195 2131 79 = (539 : Int) := by
  exact blocks_piece rTable aTable 2195 2131 79 27 2196 (539) (0) (539)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2195 2104 2196 (by decide)) (by decide)
theorem ARow2195part1 : blocks rTable aTable 2195 2163 34 = (414 : Int) := by
  exact blocks_piece rTable aTable 2195 2163 34 32 79 (-125) (539) (414)
    (by decide) (by decide) (by decide) (ARow2195part2) (by decide)
theorem ARow2195part0 : blocks rTable aTable 2195 2195 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 2195 2195 2 32 34 (-367) (414) (47)
    (by decide) (by decide) (by decide) (ARow2195part1) (by decide)
theorem ARow2195 : checkA 2195 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2195 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2195part0]
  decide
theorem RRow2189part2 : blocks chiPrefix (fun q => (q : Int)) 2189 2125 76 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2189 2125 76 28 2190 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2189 2097 2190 (by decide)) (by decide)
theorem RRow2189part1 : blocks chiPrefix (fun q => (q : Int)) 2189 2157 33 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2189 2157 33 32 76 (96) (-28) (68)
    (by decide) (by decide) (by decide) (RRow2189part2) (by decide)
theorem RRow2189part0 : blocks chiPrefix (fun q => (q : Int)) 2189 2189 1 = (2433 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2189 2189 1 32 33 (2365) (68) (2433)
    (by decide) (by decide) (by decide) (RRow2189part1) (by decide)
theorem RRow2189 : checkR 2189 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2189part0]
  decide
theorem ARow2189part2 : blocks rTable aTable 2189 2125 79 = (545 : Int) := by
  exact blocks_piece rTable aTable 2189 2125 79 27 2190 (545) (0) (545)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2189 2098 2190 (by decide)) (by decide)
theorem ARow2189part1 : blocks rTable aTable 2189 2157 34 = (420 : Int) := by
  exact blocks_piece rTable aTable 2189 2157 34 32 79 (-125) (545) (420)
    (by decide) (by decide) (by decide) (ARow2189part2) (by decide)
theorem ARow2189part0 : blocks rTable aTable 2189 2189 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 2189 2189 2 32 34 (-381) (420) (39)
    (by decide) (by decide) (by decide) (ARow2189part1) (by decide)
theorem ARow2189 : checkA 2189 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2189 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2189part0]
  decide
theorem RRow2183part2 : blocks chiPrefix (fun q => (q : Int)) 2183 2119 76 = (-32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2183 2119 76 28 2184 (-32) (0) (-32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2183 2091 2184 (by decide)) (by decide)
theorem RRow2183part1 : blocks chiPrefix (fun q => (q : Int)) 2183 2151 33 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2183 2151 33 32 76 (97) (-32) (65)
    (by decide) (by decide) (by decide) (RRow2183part2) (by decide)
theorem RRow2183part0 : blocks chiPrefix (fun q => (q : Int)) 2183 2183 1 = (2423 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2183 2183 1 32 33 (2358) (65) (2423)
    (by decide) (by decide) (by decide) (RRow2183part1) (by decide)
theorem RRow2183 : checkR 2183 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2183part0]
  decide
theorem ARow2183part2 : blocks rTable aTable 2183 2119 78 = (551 : Int) := by
  exact blocks_piece rTable aTable 2183 2119 78 27 2184 (551) (0) (551)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2183 2092 2184 (by decide)) (by decide)
theorem ARow2183part1 : blocks rTable aTable 2183 2151 34 = (426 : Int) := by
  exact blocks_piece rTable aTable 2183 2151 34 32 78 (-125) (551) (426)
    (by decide) (by decide) (by decide) (ARow2183part2) (by decide)
theorem ARow2183part0 : blocks rTable aTable 2183 2183 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 2183 2183 2 32 34 (-397) (426) (29)
    (by decide) (by decide) (by decide) (ARow2183part1) (by decide)
theorem ARow2183 : checkA 2183 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2183 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2183part0]
  decide
theorem RRow2177part2 : blocks chiPrefix (fun q => (q : Int)) 2177 2113 76 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2177 2113 76 28 2178 (-35) (0) (-35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2177 2085 2178 (by decide)) (by decide)
theorem RRow2177part1 : blocks chiPrefix (fun q => (q : Int)) 2177 2145 33 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2177 2145 33 32 76 (96) (-35) (61)
    (by decide) (by decide) (by decide) (RRow2177part2) (by decide)
theorem RRow2177part0 : blocks chiPrefix (fun q => (q : Int)) 2177 2177 1 = (2410 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2177 2177 1 32 33 (2349) (61) (2410)
    (by decide) (by decide) (by decide) (RRow2177part1) (by decide)
theorem RRow2177 : checkR 2177 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2177part0]
  decide
theorem ARow2177part2 : blocks rTable aTable 2177 2113 78 = (549 : Int) := by
  exact blocks_piece rTable aTable 2177 2113 78 27 2178 (549) (0) (549)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2177 2086 2178 (by decide)) (by decide)
theorem ARow2177part1 : blocks rTable aTable 2177 2145 34 = (408 : Int) := by
  exact blocks_piece rTable aTable 2177 2145 34 32 78 (-141) (549) (408)
    (by decide) (by decide) (by decide) (ARow2177part2) (by decide)
theorem ARow2177part0 : blocks rTable aTable 2177 2177 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 2177 2177 2 32 34 (-388) (408) (20)
    (by decide) (by decide) (by decide) (ARow2177part1) (by decide)
theorem ARow2177 : checkA 2177 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2177 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2177part0]
  decide
theorem RRow2171part2 : blocks chiPrefix (fun q => (q : Int)) 2171 2107 75 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2171 2107 75 28 2172 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2171 2079 2172 (by decide)) (by decide)
theorem RRow2171part1 : blocks chiPrefix (fun q => (q : Int)) 2171 2139 33 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2171 2139 33 32 75 (67) (-2) (65)
    (by decide) (by decide) (by decide) (RRow2171part2) (by decide)
theorem RRow2171part0 : blocks chiPrefix (fun q => (q : Int)) 2171 2171 1 = (2408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2171 2171 1 32 33 (2343) (65) (2408)
    (by decide) (by decide) (by decide) (RRow2171part1) (by decide)
theorem RRow2171 : checkR 2171 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2171part0]
  decide
theorem ARow2171part2 : blocks rTable aTable 2171 2107 78 = (549 : Int) := by
  exact blocks_piece rTable aTable 2171 2107 78 27 2172 (549) (0) (549)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2171 2080 2172 (by decide)) (by decide)
theorem ARow2171part1 : blocks rTable aTable 2171 2139 34 = (406 : Int) := by
  exact blocks_piece rTable aTable 2171 2139 34 32 78 (-143) (549) (406)
    (by decide) (by decide) (by decide) (ARow2171part2) (by decide)
theorem ARow2171part0 : blocks rTable aTable 2171 2171 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 2171 2171 2 32 34 (-384) (406) (22)
    (by decide) (by decide) (by decide) (ARow2171part1) (by decide)
theorem ARow2171 : checkA 2171 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2171 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2171part0]
  decide
theorem RRow2165part2 : blocks chiPrefix (fun q => (q : Int)) 2165 2101 75 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2165 2101 75 28 2166 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2165 2073 2166 (by decide)) (by decide)
theorem RRow2165part1 : blocks chiPrefix (fun q => (q : Int)) 2165 2133 33 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2165 2133 33 32 75 (65) (-5) (60)
    (by decide) (by decide) (by decide) (RRow2165part2) (by decide)
theorem RRow2165part0 : blocks chiPrefix (fun q => (q : Int)) 2165 2165 1 = (2396 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2165 2165 1 32 33 (2336) (60) (2396)
    (by decide) (by decide) (by decide) (RRow2165part1) (by decide)
theorem RRow2165 : checkR 2165 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2165part0]
  decide
theorem ARow2165part2 : blocks rTable aTable 2165 2101 78 = (553 : Int) := by
  exact blocks_piece rTable aTable 2165 2101 78 27 2166 (553) (0) (553)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2165 2074 2166 (by decide)) (by decide)
theorem ARow2165part1 : blocks rTable aTable 2165 2133 34 = (394 : Int) := by
  exact blocks_piece rTable aTable 2165 2133 34 32 78 (-159) (553) (394)
    (by decide) (by decide) (by decide) (ARow2165part2) (by decide)
theorem ARow2165part0 : blocks rTable aTable 2165 2165 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 2165 2165 2 32 34 (-372) (394) (22)
    (by decide) (by decide) (by decide) (ARow2165part1) (by decide)
theorem ARow2165 : checkA 2165 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2165 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2165part0]
  decide
theorem RRow2159part2 : blocks chiPrefix (fun q => (q : Int)) 2159 2095 78 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2159 2095 78 27 2160 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2159 2068 2160 (by decide)) (by decide)
theorem RRow2159part1 : blocks chiPrefix (fun q => (q : Int)) 2159 2127 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2159 2127 33 32 78 (67) (-5) (62)
    (by decide) (by decide) (by decide) (RRow2159part2) (by decide)
theorem RRow2159part0 : blocks chiPrefix (fun q => (q : Int)) 2159 2159 1 = (2394 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2159 2159 1 32 33 (2332) (62) (2394)
    (by decide) (by decide) (by decide) (RRow2159part1) (by decide)
theorem RRow2159 : checkR 2159 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2159part0]
  decide
theorem ARow2159part2 : blocks rTable aTable 2159 2095 80 = (551 : Int) := by
  exact blocks_piece rTable aTable 2159 2095 80 26 2160 (551) (0) (551)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2159 2069 2160 (by decide)) (by decide)
theorem ARow2159part1 : blocks rTable aTable 2159 2127 34 = (392 : Int) := by
  exact blocks_piece rTable aTable 2159 2127 34 32 80 (-159) (551) (392)
    (by decide) (by decide) (by decide) (ARow2159part2) (by decide)
theorem ARow2159part0 : blocks rTable aTable 2159 2159 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 2159 2159 2 32 34 (-372) (392) (20)
    (by decide) (by decide) (by decide) (ARow2159part1) (by decide)
theorem ARow2159 : checkA 2159 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2159 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2159part0]
  decide
theorem RRow2153part2 : blocks chiPrefix (fun q => (q : Int)) 2153 2089 77 = (-27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2153 2089 77 27 2154 (-27) (0) (-27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2153 2062 2154 (by decide)) (by decide)
theorem RRow2153part1 : blocks chiPrefix (fun q => (q : Int)) 2153 2121 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2153 2121 33 32 77 (94) (-27) (67)
    (by decide) (by decide) (by decide) (RRow2153part2) (by decide)
theorem RRow2153part0 : blocks chiPrefix (fun q => (q : Int)) 2153 2153 1 = (2392 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2153 2153 1 32 33 (2325) (67) (2392)
    (by decide) (by decide) (by decide) (RRow2153part1) (by decide)
theorem RRow2153 : checkR 2153 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2153part0]
  decide
theorem ARow2153part2 : blocks rTable aTable 2153 2089 80 = (549 : Int) := by
  exact blocks_piece rTable aTable 2153 2089 80 26 2154 (549) (0) (549)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2153 2063 2154 (by decide)) (by decide)
theorem ARow2153part1 : blocks rTable aTable 2153 2121 34 = (394 : Int) := by
  exact blocks_piece rTable aTable 2153 2121 34 32 80 (-155) (549) (394)
    (by decide) (by decide) (by decide) (ARow2153part2) (by decide)
theorem ARow2153part0 : blocks rTable aTable 2153 2153 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 2153 2153 2 32 34 (-372) (394) (22)
    (by decide) (by decide) (by decide) (ARow2153part1) (by decide)
theorem ARow2153 : checkA 2153 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2153 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2153part0]
  decide
theorem RRow2147part2 : blocks chiPrefix (fun q => (q : Int)) 2147 2083 77 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2147 2083 77 27 2148 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2147 2056 2148 (by decide)) (by decide)
theorem RRow2147part1 : blocks chiPrefix (fun q => (q : Int)) 2147 2115 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2147 2115 33 32 77 (93) (-26) (67)
    (by decide) (by decide) (by decide) (RRow2147part2) (by decide)
theorem RRow2147part0 : blocks chiPrefix (fun q => (q : Int)) 2147 2147 1 = (2384 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2147 2147 1 32 33 (2317) (67) (2384)
    (by decide) (by decide) (by decide) (RRow2147part1) (by decide)
theorem RRow2147 : checkR 2147 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2147part0]
  decide
theorem ARow2147part2 : blocks rTable aTable 2147 2083 80 = (549 : Int) := by
  exact blocks_piece rTable aTable 2147 2083 80 26 2148 (549) (0) (549)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2147 2057 2148 (by decide)) (by decide)
theorem ARow2147part1 : blocks rTable aTable 2147 2115 34 = (394 : Int) := by
  exact blocks_piece rTable aTable 2147 2115 34 32 80 (-155) (549) (394)
    (by decide) (by decide) (by decide) (ARow2147part2) (by decide)
theorem ARow2147part0 : blocks rTable aTable 2147 2147 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 2147 2147 2 32 34 (-372) (394) (22)
    (by decide) (by decide) (by decide) (ARow2147part1) (by decide)
theorem ARow2147 : checkA 2147 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2147 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2147part0]
  decide
theorem RRow2141part2 : blocks chiPrefix (fun q => (q : Int)) 2141 2077 77 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2141 2077 77 27 2142 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2141 2050 2142 (by decide)) (by decide)
theorem RRow2141part1 : blocks chiPrefix (fun q => (q : Int)) 2141 2109 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2141 2109 33 32 77 (93) (-26) (67)
    (by decide) (by decide) (by decide) (RRow2141part2) (by decide)
theorem RRow2141part0 : blocks chiPrefix (fun q => (q : Int)) 2141 2141 1 = (2378 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2141 2141 1 32 33 (2311) (67) (2378)
    (by decide) (by decide) (by decide) (RRow2141part1) (by decide)
theorem RRow2141 : checkR 2141 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2141part0]
  decide
theorem ARow2141part2 : blocks rTable aTable 2141 2077 80 = (547 : Int) := by
  exact blocks_piece rTable aTable 2141 2077 80 26 2142 (547) (0) (547)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2141 2051 2142 (by decide)) (by decide)
theorem ARow2141part1 : blocks rTable aTable 2141 2109 34 = (394 : Int) := by
  exact blocks_piece rTable aTable 2141 2109 34 32 80 (-153) (547) (394)
    (by decide) (by decide) (by decide) (ARow2141part2) (by decide)
theorem ARow2141part0 : blocks rTable aTable 2141 2141 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 2141 2141 2 32 34 (-366) (394) (28)
    (by decide) (by decide) (by decide) (ARow2141part1) (by decide)
theorem ARow2141 : checkA 2141 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2141 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2141part0]
  decide
theorem RRow2135part2 : blocks chiPrefix (fun q => (q : Int)) 2135 2071 77 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2135 2071 77 27 2136 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2135 2044 2136 (by decide)) (by decide)
theorem RRow2135part1 : blocks chiPrefix (fun q => (q : Int)) 2135 2103 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2135 2103 33 32 77 (94) (-28) (66)
    (by decide) (by decide) (by decide) (RRow2135part2) (by decide)
theorem RRow2135part0 : blocks chiPrefix (fun q => (q : Int)) 2135 2135 1 = (2372 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2135 2135 1 32 33 (2306) (66) (2372)
    (by decide) (by decide) (by decide) (RRow2135part1) (by decide)
theorem RRow2135 : checkR 2135 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2135part0]
  decide
theorem ARow2135part2 : blocks rTable aTable 2135 2071 80 = (545 : Int) := by
  exact blocks_piece rTable aTable 2135 2071 80 26 2136 (545) (0) (545)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2135 2045 2136 (by decide)) (by decide)
theorem ARow2135part1 : blocks rTable aTable 2135 2103 34 = (392 : Int) := by
  exact blocks_piece rTable aTable 2135 2103 34 32 80 (-153) (545) (392)
    (by decide) (by decide) (by decide) (ARow2135part2) (by decide)
theorem ARow2135part0 : blocks rTable aTable 2135 2135 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 2135 2135 2 32 34 (-370) (392) (22)
    (by decide) (by decide) (by decide) (ARow2135part1) (by decide)
theorem ARow2135 : checkA 2135 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2135 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2135part0]
  decide
theorem RRow2129part2 : blocks chiPrefix (fun q => (q : Int)) 2129 2065 77 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2129 2065 77 27 2130 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2129 2038 2130 (by decide)) (by decide)
theorem RRow2129part1 : blocks chiPrefix (fun q => (q : Int)) 2129 2097 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2129 2097 33 32 77 (94) (-28) (66)
    (by decide) (by decide) (by decide) (RRow2129part2) (by decide)
theorem RRow2129part0 : blocks chiPrefix (fun q => (q : Int)) 2129 2129 1 = (2366 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2129 2129 1 32 33 (2300) (66) (2366)
    (by decide) (by decide) (by decide) (RRow2129part1) (by decide)
theorem RRow2129 : checkR 2129 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2129part0]
  decide
theorem ARow2129part2 : blocks rTable aTable 2129 2065 79 = (543 : Int) := by
  exact blocks_piece rTable aTable 2129 2065 79 26 2130 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2129 2039 2130 (by decide)) (by decide)
theorem ARow2129part1 : blocks rTable aTable 2129 2097 34 = (390 : Int) := by
  exact blocks_piece rTable aTable 2129 2097 34 32 79 (-153) (543) (390)
    (by decide) (by decide) (by decide) (ARow2129part2) (by decide)
theorem ARow2129part0 : blocks rTable aTable 2129 2129 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 2129 2129 2 32 34 (-374) (390) (16)
    (by decide) (by decide) (by decide) (ARow2129part1) (by decide)
theorem ARow2129 : checkA 2129 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2129 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2129part0]
  decide
theorem RRow2123part2 : blocks chiPrefix (fun q => (q : Int)) 2123 2059 76 = (-25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2123 2059 76 27 2124 (-25) (0) (-25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2123 2032 2124 (by decide)) (by decide)
theorem RRow2123part1 : blocks chiPrefix (fun q => (q : Int)) 2123 2091 33 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2123 2091 33 32 76 (93) (-25) (68)
    (by decide) (by decide) (by decide) (RRow2123part2) (by decide)
theorem RRow2123part0 : blocks chiPrefix (fun q => (q : Int)) 2123 2123 1 = (2358 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2123 2123 1 32 33 (2290) (68) (2358)
    (by decide) (by decide) (by decide) (RRow2123part1) (by decide)
theorem RRow2123 : checkR 2123 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2123part0]
  decide
theorem ARow2123part2 : blocks rTable aTable 2123 2059 79 = (543 : Int) := by
  exact blocks_piece rTable aTable 2123 2059 79 26 2124 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2123 2033 2124 (by decide)) (by decide)
theorem ARow2123part1 : blocks rTable aTable 2123 2091 34 = (390 : Int) := by
  exact blocks_piece rTable aTable 2123 2091 34 32 79 (-153) (543) (390)
    (by decide) (by decide) (by decide) (ARow2123part2) (by decide)
theorem ARow2123part0 : blocks rTable aTable 2123 2123 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 2123 2123 2 32 34 (-382) (390) (8)
    (by decide) (by decide) (by decide) (ARow2123part1) (by decide)
theorem ARow2123 : checkA 2123 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2123 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2123part0]
  decide
theorem RRow2117part2 : blocks chiPrefix (fun q => (q : Int)) 2117 2053 76 = (-29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2117 2053 76 27 2118 (-29) (0) (-29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2117 2026 2118 (by decide)) (by decide)
theorem RRow2117part1 : blocks chiPrefix (fun q => (q : Int)) 2117 2085 33 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2117 2085 33 32 76 (94) (-29) (65)
    (by decide) (by decide) (by decide) (RRow2117part2) (by decide)
theorem RRow2117part0 : blocks chiPrefix (fun q => (q : Int)) 2117 2117 1 = (2350 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2117 2117 1 32 33 (2285) (65) (2350)
    (by decide) (by decide) (by decide) (RRow2117part1) (by decide)
theorem RRow2117 : checkR 2117 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2117part0]
  decide
theorem ARow2117part2 : blocks rTable aTable 2117 2053 79 = (543 : Int) := by
  exact blocks_piece rTable aTable 2117 2053 79 26 2118 (543) (0) (543)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2117 2027 2118 (by decide)) (by decide)
theorem ARow2117part1 : blocks rTable aTable 2117 2085 34 = (390 : Int) := by
  exact blocks_piece rTable aTable 2117 2085 34 32 79 (-153) (543) (390)
    (by decide) (by decide) (by decide) (ARow2117part2) (by decide)
theorem ARow2117part0 : blocks rTable aTable 2117 2117 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 2117 2117 2 32 34 (-382) (390) (8)
    (by decide) (by decide) (by decide) (ARow2117part1) (by decide)
theorem ARow2117 : checkA 2117 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2117 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2117part0]
  decide
theorem RHigh22single0 : (List.range' 353 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2207 && true) = true
  simp only [RRow2207, Bool.true_and]
theorem RHigh22prefix0 : (List.range' 353 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh22single0
theorem RHigh22single1 : (List.range' 354 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2201 && true) = true
  simp only [RRow2201, Bool.true_and]
theorem RHigh22prefix1 : (List.range' 353 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 1 1 RHigh22prefix0 RHigh22single1
theorem RHigh22single2 : (List.range' 355 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2195 && true) = true
  simp only [RRow2195, Bool.true_and]
theorem RHigh22prefix2 : (List.range' 353 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 2 1 RHigh22prefix1 RHigh22single2
theorem RHigh22single3 : (List.range' 356 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2189 && true) = true
  simp only [RRow2189, Bool.true_and]
theorem RHigh22prefix3 : (List.range' 353 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 3 1 RHigh22prefix2 RHigh22single3
theorem RHigh22single4 : (List.range' 357 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2183 && true) = true
  simp only [RRow2183, Bool.true_and]
theorem RHigh22prefix4 : (List.range' 353 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 4 1 RHigh22prefix3 RHigh22single4
theorem RHigh22single5 : (List.range' 358 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2177 && true) = true
  simp only [RRow2177, Bool.true_and]
theorem RHigh22prefix5 : (List.range' 353 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 5 1 RHigh22prefix4 RHigh22single5
theorem RHigh22single6 : (List.range' 359 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2171 && true) = true
  simp only [RRow2171, Bool.true_and]
theorem RHigh22prefix6 : (List.range' 353 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 6 1 RHigh22prefix5 RHigh22single6
theorem RHigh22single7 : (List.range' 360 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2165 && true) = true
  simp only [RRow2165, Bool.true_and]
theorem RHigh22prefix7 : (List.range' 353 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 7 1 RHigh22prefix6 RHigh22single7
theorem RHigh22single8 : (List.range' 361 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2159 && true) = true
  simp only [RRow2159, Bool.true_and]
theorem RHigh22prefix8 : (List.range' 353 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 8 1 RHigh22prefix7 RHigh22single8
theorem RHigh22single9 : (List.range' 362 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2153 && true) = true
  simp only [RRow2153, Bool.true_and]
theorem RHigh22prefix9 : (List.range' 353 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 9 1 RHigh22prefix8 RHigh22single9
theorem RHigh22single10 : (List.range' 363 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2147 && true) = true
  simp only [RRow2147, Bool.true_and]
theorem RHigh22prefix10 : (List.range' 353 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 10 1 RHigh22prefix9 RHigh22single10
theorem RHigh22single11 : (List.range' 364 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2141 && true) = true
  simp only [RRow2141, Bool.true_and]
theorem RHigh22prefix11 : (List.range' 353 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 11 1 RHigh22prefix10 RHigh22single11
theorem RHigh22single12 : (List.range' 365 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2135 && true) = true
  simp only [RRow2135, Bool.true_and]
theorem RHigh22prefix12 : (List.range' 353 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 12 1 RHigh22prefix11 RHigh22single12
theorem RHigh22single13 : (List.range' 366 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2129 && true) = true
  simp only [RRow2129, Bool.true_and]
theorem RHigh22prefix13 : (List.range' 353 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 13 1 RHigh22prefix12 RHigh22single13
theorem RHigh22single14 : (List.range' 367 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2123 && true) = true
  simp only [RRow2123, Bool.true_and]
theorem RHigh22prefix14 : (List.range' 353 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 14 1 RHigh22prefix13 RHigh22single14
theorem RHigh22single15 : (List.range' 368 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2117 && true) = true
  simp only [RRow2117, Bool.true_and]
theorem RHigh22prefix15 : (List.range' 353 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 353 15 1 RHigh22prefix14 RHigh22single15
theorem RHigh22 : (List.range' 353 16).all (fun k => checkR (limit/k)) = true := RHigh22prefix15
theorem AHigh22single0 : (List.range' 353 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2207 && true) = true
  simp only [ARow2207, Bool.true_and]
theorem AHigh22prefix0 : (List.range' 353 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh22single0
theorem AHigh22single1 : (List.range' 354 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2201 && true) = true
  simp only [ARow2201, Bool.true_and]
theorem AHigh22prefix1 : (List.range' 353 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 1 1 AHigh22prefix0 AHigh22single1
theorem AHigh22single2 : (List.range' 355 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2195 && true) = true
  simp only [ARow2195, Bool.true_and]
theorem AHigh22prefix2 : (List.range' 353 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 2 1 AHigh22prefix1 AHigh22single2
theorem AHigh22single3 : (List.range' 356 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2189 && true) = true
  simp only [ARow2189, Bool.true_and]
theorem AHigh22prefix3 : (List.range' 353 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 3 1 AHigh22prefix2 AHigh22single3
theorem AHigh22single4 : (List.range' 357 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2183 && true) = true
  simp only [ARow2183, Bool.true_and]
theorem AHigh22prefix4 : (List.range' 353 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 4 1 AHigh22prefix3 AHigh22single4
theorem AHigh22single5 : (List.range' 358 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2177 && true) = true
  simp only [ARow2177, Bool.true_and]
theorem AHigh22prefix5 : (List.range' 353 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 5 1 AHigh22prefix4 AHigh22single5
theorem AHigh22single6 : (List.range' 359 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2171 && true) = true
  simp only [ARow2171, Bool.true_and]
theorem AHigh22prefix6 : (List.range' 353 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 6 1 AHigh22prefix5 AHigh22single6
theorem AHigh22single7 : (List.range' 360 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2165 && true) = true
  simp only [ARow2165, Bool.true_and]
theorem AHigh22prefix7 : (List.range' 353 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 7 1 AHigh22prefix6 AHigh22single7
theorem AHigh22single8 : (List.range' 361 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2159 && true) = true
  simp only [ARow2159, Bool.true_and]
theorem AHigh22prefix8 : (List.range' 353 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 8 1 AHigh22prefix7 AHigh22single8
theorem AHigh22single9 : (List.range' 362 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2153 && true) = true
  simp only [ARow2153, Bool.true_and]
theorem AHigh22prefix9 : (List.range' 353 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 9 1 AHigh22prefix8 AHigh22single9
theorem AHigh22single10 : (List.range' 363 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2147 && true) = true
  simp only [ARow2147, Bool.true_and]
theorem AHigh22prefix10 : (List.range' 353 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 10 1 AHigh22prefix9 AHigh22single10
theorem AHigh22single11 : (List.range' 364 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2141 && true) = true
  simp only [ARow2141, Bool.true_and]
theorem AHigh22prefix11 : (List.range' 353 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 11 1 AHigh22prefix10 AHigh22single11
theorem AHigh22single12 : (List.range' 365 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2135 && true) = true
  simp only [ARow2135, Bool.true_and]
theorem AHigh22prefix12 : (List.range' 353 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 12 1 AHigh22prefix11 AHigh22single12
theorem AHigh22single13 : (List.range' 366 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2129 && true) = true
  simp only [ARow2129, Bool.true_and]
theorem AHigh22prefix13 : (List.range' 353 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 13 1 AHigh22prefix12 AHigh22single13
theorem AHigh22single14 : (List.range' 367 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2123 && true) = true
  simp only [ARow2123, Bool.true_and]
theorem AHigh22prefix14 : (List.range' 353 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 14 1 AHigh22prefix13 AHigh22single14
theorem AHigh22single15 : (List.range' 368 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2117 && true) = true
  simp only [ARow2117, Bool.true_and]
theorem AHigh22prefix15 : (List.range' 353 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 353 15 1 AHigh22prefix14 AHigh22single15
theorem AHigh22 : (List.range' 353 16).all (fun k => checkA (limit/k)) = true := AHigh22prefix15
end SunIdealNumeric

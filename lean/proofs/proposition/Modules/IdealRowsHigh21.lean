import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2312part2 : blocks chiPrefix (fun q => (q : Int)) 2312 2248 73 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2312 2248 73 31 2313 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2312 2217 2313 (by decide)) (by decide)
theorem RRow2312part1 : blocks chiPrefix (fun q => (q : Int)) 2312 2280 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2312 2280 33 32 73 (41) (25) (66)
    (by decide) (by decide) (by decide) (RRow2312part2) (by decide)
theorem RRow2312part0 : blocks chiPrefix (fun q => (q : Int)) 2312 2312 1 = (2562 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2312 2312 1 32 33 (2496) (66) (2562)
    (by decide) (by decide) (by decide) (RRow2312part1) (by decide)
theorem RRow2312 : checkR 2312 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2312part0]
  decide
theorem ARow2312part2 : blocks rTable aTable 2312 2248 75 = (493 : Int) := by
  exact blocks_piece rTable aTable 2312 2248 75 30 2313 (493) (0) (493)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2312 2218 2313 (by decide)) (by decide)
theorem ARow2312part1 : blocks rTable aTable 2312 2280 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2312 2280 34 32 75 (-78) (493) (415)
    (by decide) (by decide) (by decide) (ARow2312part2) (by decide)
theorem ARow2312part0 : blocks rTable aTable 2312 2312 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 2312 2312 2 32 34 (-327) (415) (88)
    (by decide) (by decide) (by decide) (ARow2312part1) (by decide)
theorem ARow2312 : checkA 2312 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2312 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2312part0]
  decide
theorem RRow2305part2 : blocks chiPrefix (fun q => (q : Int)) 2305 2241 73 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2305 2241 73 31 2306 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2305 2210 2306 (by decide)) (by decide)
theorem RRow2305part1 : blocks chiPrefix (fun q => (q : Int)) 2305 2273 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2305 2273 33 32 73 (40) (22) (62)
    (by decide) (by decide) (by decide) (RRow2305part2) (by decide)
theorem RRow2305part0 : blocks chiPrefix (fun q => (q : Int)) 2305 2305 1 = (2551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2305 2305 1 32 33 (2489) (62) (2551)
    (by decide) (by decide) (by decide) (RRow2305part1) (by decide)
theorem RRow2305 : checkR 2305 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2305part0]
  decide
theorem ARow2305part2 : blocks rTable aTable 2305 2241 75 = (495 : Int) := by
  exact blocks_piece rTable aTable 2305 2241 75 30 2306 (495) (0) (495)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2305 2211 2306 (by decide)) (by decide)
theorem ARow2305part1 : blocks rTable aTable 2305 2273 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2305 2273 34 32 75 (-78) (495) (417)
    (by decide) (by decide) (by decide) (ARow2305part2) (by decide)
theorem ARow2305part0 : blocks rTable aTable 2305 2305 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 2305 2305 2 32 34 (-328) (417) (89)
    (by decide) (by decide) (by decide) (ARow2305part1) (by decide)
theorem ARow2305 : checkA 2305 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2305 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2305part0]
  decide
theorem RRow2299part2 : blocks chiPrefix (fun q => (q : Int)) 2299 2235 75 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2299 2235 75 30 2300 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2299 2205 2300 (by decide)) (by decide)
theorem RRow2299part1 : blocks chiPrefix (fun q => (q : Int)) 2299 2267 33 = (64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2299 2267 33 32 75 (71) (-7) (64)
    (by decide) (by decide) (by decide) (RRow2299part2) (by decide)
theorem RRow2299part0 : blocks chiPrefix (fun q => (q : Int)) 2299 2299 1 = (2548 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2299 2299 1 32 33 (2484) (64) (2548)
    (by decide) (by decide) (by decide) (RRow2299part1) (by decide)
theorem RRow2299 : checkR 2299 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2299part0]
  decide
theorem ARow2299part2 : blocks rTable aTable 2299 2235 77 = (524 : Int) := by
  exact blocks_piece rTable aTable 2299 2235 77 29 2300 (524) (0) (524)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2299 2206 2300 (by decide)) (by decide)
theorem ARow2299part1 : blocks rTable aTable 2299 2267 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2299 2267 34 32 77 (-109) (524) (415)
    (by decide) (by decide) (by decide) (ARow2299part2) (by decide)
theorem ARow2299part0 : blocks rTable aTable 2299 2299 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 2299 2299 2 32 34 (-325) (415) (90)
    (by decide) (by decide) (by decide) (ARow2299part1) (by decide)
theorem ARow2299 : checkA 2299 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2299 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2299part0]
  decide
theorem RRow2292part2 : blocks chiPrefix (fun q => (q : Int)) 2292 2228 74 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2292 2228 74 30 2293 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2292 2198 2293 (by decide)) (by decide)
theorem RRow2292part1 : blocks chiPrefix (fun q => (q : Int)) 2292 2260 33 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2292 2260 33 32 74 (71) (-5) (66)
    (by decide) (by decide) (by decide) (RRow2292part2) (by decide)
theorem RRow2292part0 : blocks chiPrefix (fun q => (q : Int)) 2292 2292 1 = (2540 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2292 2292 1 32 33 (2474) (66) (2540)
    (by decide) (by decide) (by decide) (RRow2292part1) (by decide)
theorem RRow2292 : checkR 2292 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2292part0]
  decide
theorem ARow2292part2 : blocks rTable aTable 2292 2228 77 = (530 : Int) := by
  exact blocks_piece rTable aTable 2292 2228 77 29 2293 (530) (0) (530)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2292 2199 2293 (by decide)) (by decide)
theorem ARow2292part1 : blocks rTable aTable 2292 2260 34 = (421 : Int) := by
  exact blocks_piece rTable aTable 2292 2260 34 32 77 (-109) (530) (421)
    (by decide) (by decide) (by decide) (ARow2292part2) (by decide)
theorem ARow2292part0 : blocks rTable aTable 2292 2292 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 2292 2292 2 32 34 (-339) (421) (82)
    (by decide) (by decide) (by decide) (ARow2292part1) (by decide)
theorem ARow2292 : checkA 2292 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2292 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2292part0]
  decide
theorem RRow2285part2 : blocks chiPrefix (fun q => (q : Int)) 2285 2221 74 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2285 2221 74 30 2286 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2285 2191 2286 (by decide)) (by decide)
theorem RRow2285part1 : blocks chiPrefix (fun q => (q : Int)) 2285 2253 33 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2285 2253 33 32 74 (71) (2) (73)
    (by decide) (by decide) (by decide) (RRow2285part2) (by decide)
theorem RRow2285part0 : blocks chiPrefix (fun q => (q : Int)) 2285 2285 1 = (2540 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2285 2285 1 32 33 (2467) (73) (2540)
    (by decide) (by decide) (by decide) (RRow2285part1) (by decide)
theorem RRow2285 : checkR 2285 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2285part0]
  decide
theorem ARow2285part2 : blocks rTable aTable 2285 2221 77 = (530 : Int) := by
  exact blocks_piece rTable aTable 2285 2221 77 29 2286 (530) (0) (530)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2285 2192 2286 (by decide)) (by decide)
theorem ARow2285part1 : blocks rTable aTable 2285 2253 34 = (421 : Int) := by
  exact blocks_piece rTable aTable 2285 2253 34 32 77 (-109) (530) (421)
    (by decide) (by decide) (by decide) (ARow2285part2) (by decide)
theorem ARow2285part0 : blocks rTable aTable 2285 2285 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 2285 2285 2 32 34 (-339) (421) (82)
    (by decide) (by decide) (by decide) (ARow2285part1) (by decide)
theorem ARow2285 : checkA 2285 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2285 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2285part0]
  decide
theorem RRow2278part2 : blocks chiPrefix (fun q => (q : Int)) 2278 2214 74 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2278 2214 74 30 2279 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2278 2184 2279 (by decide)) (by decide)
theorem RRow2278part1 : blocks chiPrefix (fun q => (q : Int)) 2278 2246 33 = (71 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2278 2246 33 32 74 (70) (1) (71)
    (by decide) (by decide) (by decide) (RRow2278part2) (by decide)
theorem RRow2278part0 : blocks chiPrefix (fun q => (q : Int)) 2278 2278 1 = (2532 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2278 2278 1 32 33 (2461) (71) (2532)
    (by decide) (by decide) (by decide) (RRow2278part1) (by decide)
theorem RRow2278 : checkR 2278 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2278part0]
  decide
theorem ARow2278part2 : blocks rTable aTable 2278 2214 76 = (510 : Int) := by
  exact blocks_piece rTable aTable 2278 2214 76 29 2279 (510) (0) (510)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2278 2185 2279 (by decide)) (by decide)
theorem ARow2278part1 : blocks rTable aTable 2278 2246 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2278 2246 34 32 76 (-93) (510) (417)
    (by decide) (by decide) (by decide) (ARow2278part2) (by decide)
theorem ARow2278part0 : blocks rTable aTable 2278 2278 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 2278 2278 2 32 34 (-335) (417) (82)
    (by decide) (by decide) (by decide) (ARow2278part1) (by decide)
theorem ARow2278 : checkA 2278 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2278 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2278part0]
  decide
theorem RRow2272part2 : blocks chiPrefix (fun q => (q : Int)) 2272 2208 74 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2272 2208 74 30 2273 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2272 2178 2273 (by decide)) (by decide)
theorem RRow2272part1 : blocks chiPrefix (fun q => (q : Int)) 2272 2240 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2272 2240 33 32 74 (67) (0) (67)
    (by decide) (by decide) (by decide) (RRow2272part2) (by decide)
theorem RRow2272part0 : blocks chiPrefix (fun q => (q : Int)) 2272 2272 1 = (2520 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2272 2272 1 32 33 (2453) (67) (2520)
    (by decide) (by decide) (by decide) (RRow2272part1) (by decide)
theorem RRow2272 : checkR 2272 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2272part0]
  decide
theorem ARow2272part2 : blocks rTable aTable 2272 2208 76 = (510 : Int) := by
  exact blocks_piece rTable aTable 2272 2208 76 29 2273 (510) (0) (510)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2272 2179 2273 (by decide)) (by decide)
theorem ARow2272part1 : blocks rTable aTable 2272 2240 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2272 2240 34 32 76 (-93) (510) (417)
    (by decide) (by decide) (by decide) (ARow2272part2) (by decide)
theorem ARow2272part0 : blocks rTable aTable 2272 2272 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 2272 2272 2 32 34 (-347) (417) (70)
    (by decide) (by decide) (by decide) (ARow2272part1) (by decide)
theorem ARow2272 : checkA 2272 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2272 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2272part0]
  decide
theorem RRow2265part2 : blocks chiPrefix (fun q => (q : Int)) 2265 2201 74 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2265 2201 74 30 2266 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2265 2171 2266 (by decide)) (by decide)
theorem RRow2265part1 : blocks chiPrefix (fun q => (q : Int)) 2265 2233 33 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2265 2233 33 32 74 (69) (5) (74)
    (by decide) (by decide) (by decide) (RRow2265part2) (by decide)
theorem RRow2265part0 : blocks chiPrefix (fun q => (q : Int)) 2265 2265 1 = (2518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2265 2265 1 32 33 (2444) (74) (2518)
    (by decide) (by decide) (by decide) (RRow2265part1) (by decide)
theorem RRow2265 : checkR 2265 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2265part0]
  decide
theorem ARow2265part2 : blocks rTable aTable 2265 2201 76 = (508 : Int) := by
  exact blocks_piece rTable aTable 2265 2201 76 29 2266 (508) (0) (508)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2265 2172 2266 (by decide)) (by decide)
theorem ARow2265part1 : blocks rTable aTable 2265 2233 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2265 2233 34 32 76 (-93) (508) (415)
    (by decide) (by decide) (by decide) (ARow2265part2) (by decide)
theorem ARow2265part0 : blocks rTable aTable 2265 2265 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 2265 2265 2 32 34 (-347) (415) (68)
    (by decide) (by decide) (by decide) (ARow2265part1) (by decide)
theorem ARow2265 : checkA 2265 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2265 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2265part0]
  decide
theorem RRow2259part2 : blocks chiPrefix (fun q => (q : Int)) 2259 2195 73 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2259 2195 73 30 2260 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2259 2165 2260 (by decide)) (by decide)
theorem RRow2259part1 : blocks chiPrefix (fun q => (q : Int)) 2259 2227 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2259 2227 33 32 73 (39) (36) (75)
    (by decide) (by decide) (by decide) (RRow2259part2) (by decide)
theorem RRow2259part0 : blocks chiPrefix (fun q => (q : Int)) 2259 2259 1 = (2516 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2259 2259 1 32 33 (2441) (75) (2516)
    (by decide) (by decide) (by decide) (RRow2259part1) (by decide)
theorem RRow2259 : checkR 2259 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2259part0]
  decide
theorem ARow2259part2 : blocks rTable aTable 2259 2195 76 = (508 : Int) := by
  exact blocks_piece rTable aTable 2259 2195 76 29 2260 (508) (0) (508)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2259 2166 2260 (by decide)) (by decide)
theorem ARow2259part1 : blocks rTable aTable 2259 2227 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2259 2227 34 32 76 (-93) (508) (415)
    (by decide) (by decide) (by decide) (ARow2259part2) (by decide)
theorem ARow2259part0 : blocks rTable aTable 2259 2259 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 2259 2259 2 32 34 (-345) (415) (70)
    (by decide) (by decide) (by decide) (ARow2259part1) (by decide)
theorem ARow2259 : checkA 2259 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2259 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2259part0]
  decide
theorem RRow2252part2 : blocks chiPrefix (fun q => (q : Int)) 2252 2188 76 = (-25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2252 2188 76 29 2253 (-25) (0) (-25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2252 2159 2253 (by decide)) (by decide)
theorem RRow2252part1 : blocks chiPrefix (fun q => (q : Int)) 2252 2220 33 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2252 2220 33 32 76 (101) (-25) (76)
    (by decide) (by decide) (by decide) (RRow2252part2) (by decide)
theorem RRow2252part0 : blocks chiPrefix (fun q => (q : Int)) 2252 2252 1 = (2508 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2252 2252 1 32 33 (2432) (76) (2508)
    (by decide) (by decide) (by decide) (RRow2252part1) (by decide)
theorem RRow2252 : checkR 2252 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2252part0]
  decide
theorem ARow2252part2 : blocks rTable aTable 2252 2188 78 = (520 : Int) := by
  exact blocks_piece rTable aTable 2252 2188 78 28 2253 (520) (0) (520)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2252 2160 2253 (by decide)) (by decide)
theorem ARow2252part1 : blocks rTable aTable 2252 2220 34 = (411 : Int) := by
  exact blocks_piece rTable aTable 2252 2220 34 32 78 (-109) (520) (411)
    (by decide) (by decide) (by decide) (ARow2252part2) (by decide)
theorem ARow2252part0 : blocks rTable aTable 2252 2252 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 2252 2252 2 32 34 (-345) (411) (66)
    (by decide) (by decide) (by decide) (ARow2252part1) (by decide)
theorem ARow2252 : checkA 2252 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2252 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2252part0]
  decide
theorem RRow2246part2 : blocks chiPrefix (fun q => (q : Int)) 2246 2182 75 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2246 2182 75 29 2247 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2246 2153 2247 (by decide)) (by decide)
theorem RRow2246part1 : blocks chiPrefix (fun q => (q : Int)) 2246 2214 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2246 2214 33 32 75 (72) (3) (75)
    (by decide) (by decide) (by decide) (RRow2246part2) (by decide)
theorem RRow2246part0 : blocks chiPrefix (fun q => (q : Int)) 2246 2246 1 = (2502 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2246 2246 1 32 33 (2427) (75) (2502)
    (by decide) (by decide) (by decide) (RRow2246part1) (by decide)
theorem RRow2246 : checkR 2246 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2246part0]
  decide
theorem ARow2246part2 : blocks rTable aTable 2246 2182 78 = (516 : Int) := by
  exact blocks_piece rTable aTable 2246 2182 78 28 2247 (516) (0) (516)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2246 2154 2247 (by decide)) (by decide)
theorem ARow2246part1 : blocks rTable aTable 2246 2214 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2246 2214 34 32 78 (-109) (516) (407)
    (by decide) (by decide) (by decide) (ARow2246part2) (by decide)
theorem ARow2246part0 : blocks rTable aTable 2246 2246 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 2246 2246 2 32 34 (-343) (407) (64)
    (by decide) (by decide) (by decide) (ARow2246part1) (by decide)
theorem ARow2246 : checkA 2246 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2246 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2246part0]
  decide
theorem RRow2239part2 : blocks chiPrefix (fun q => (q : Int)) 2239 2175 75 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2239 2175 75 29 2240 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2239 2146 2240 (by decide)) (by decide)
theorem RRow2239part1 : blocks chiPrefix (fun q => (q : Int)) 2239 2207 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2239 2207 33 32 75 (68) (-6) (62)
    (by decide) (by decide) (by decide) (RRow2239part2) (by decide)
theorem RRow2239part0 : blocks chiPrefix (fun q => (q : Int)) 2239 2239 1 = (2478 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2239 2239 1 32 33 (2416) (62) (2478)
    (by decide) (by decide) (by decide) (RRow2239part1) (by decide)
theorem RRow2239 : checkR 2239 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2239part0]
  decide
theorem ARow2239part2 : blocks rTable aTable 2239 2175 78 = (526 : Int) := by
  exact blocks_piece rTable aTable 2239 2175 78 28 2240 (526) (0) (526)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2239 2147 2240 (by decide)) (by decide)
theorem ARow2239part1 : blocks rTable aTable 2239 2207 34 = (409 : Int) := by
  exact blocks_piece rTable aTable 2239 2207 34 32 78 (-117) (526) (409)
    (by decide) (by decide) (by decide) (ARow2239part2) (by decide)
theorem ARow2239part0 : blocks rTable aTable 2239 2239 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 2239 2239 2 32 34 (-349) (409) (60)
    (by decide) (by decide) (by decide) (ARow2239part1) (by decide)
theorem ARow2239 : checkA 2239 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2239 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2239part0]
  decide
theorem RRow2233part2 : blocks chiPrefix (fun q => (q : Int)) 2233 2169 75 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2233 2169 75 29 2234 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2233 2140 2234 (by decide)) (by decide)
theorem RRow2233part1 : blocks chiPrefix (fun q => (q : Int)) 2233 2201 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2233 2201 33 32 75 (67) (0) (67)
    (by decide) (by decide) (by decide) (RRow2233part2) (by decide)
theorem RRow2233part0 : blocks chiPrefix (fun q => (q : Int)) 2233 2233 1 = (2478 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2233 2233 1 32 33 (2411) (67) (2478)
    (by decide) (by decide) (by decide) (RRow2233part1) (by decide)
theorem RRow2233 : checkR 2233 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2233part0]
  decide
theorem ARow2233part2 : blocks rTable aTable 2233 2169 78 = (526 : Int) := by
  exact blocks_piece rTable aTable 2233 2169 78 28 2234 (526) (0) (526)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2233 2141 2234 (by decide)) (by decide)
theorem ARow2233part1 : blocks rTable aTable 2233 2201 34 = (409 : Int) := by
  exact blocks_piece rTable aTable 2233 2201 34 32 78 (-117) (526) (409)
    (by decide) (by decide) (by decide) (ARow2233part2) (by decide)
theorem ARow2233part0 : blocks rTable aTable 2233 2233 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 2233 2233 2 32 34 (-349) (409) (60)
    (by decide) (by decide) (by decide) (ARow2233part1) (by decide)
theorem ARow2233 : checkA 2233 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2233 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2233part0]
  decide
theorem RRow2226part2 : blocks chiPrefix (fun q => (q : Int)) 2226 2162 75 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2226 2162 75 29 2227 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2226 2133 2227 (by decide)) (by decide)
theorem RRow2226part1 : blocks chiPrefix (fun q => (q : Int)) 2226 2194 33 = (70 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2226 2194 33 32 75 (67) (3) (70)
    (by decide) (by decide) (by decide) (RRow2226part2) (by decide)
theorem RRow2226part0 : blocks chiPrefix (fun q => (q : Int)) 2226 2226 1 = (2474 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2226 2226 1 32 33 (2404) (70) (2474)
    (by decide) (by decide) (by decide) (RRow2226part1) (by decide)
theorem RRow2226 : checkR 2226 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2226part0]
  decide
theorem ARow2226part2 : blocks rTable aTable 2226 2162 77 = (526 : Int) := by
  exact blocks_piece rTable aTable 2226 2162 77 28 2227 (526) (0) (526)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2226 2134 2227 (by decide)) (by decide)
theorem ARow2226part1 : blocks rTable aTable 2226 2194 34 = (409 : Int) := by
  exact blocks_piece rTable aTable 2226 2194 34 32 77 (-117) (526) (409)
    (by decide) (by decide) (by decide) (ARow2226part2) (by decide)
theorem ARow2226part0 : blocks rTable aTable 2226 2226 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 2226 2226 2 32 34 (-345) (409) (64)
    (by decide) (by decide) (by decide) (ARow2226part1) (by decide)
theorem ARow2226 : checkA 2226 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2226 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2226part0]
  decide
theorem RRow2220part2 : blocks chiPrefix (fun q => (q : Int)) 2220 2156 75 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2220 2156 75 29 2221 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2220 2127 2221 (by decide)) (by decide)
theorem RRow2220part1 : blocks chiPrefix (fun q => (q : Int)) 2220 2188 33 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2220 2188 33 32 75 (68) (6) (74)
    (by decide) (by decide) (by decide) (RRow2220part2) (by decide)
theorem RRow2220part0 : blocks chiPrefix (fun q => (q : Int)) 2220 2220 1 = (2470 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2220 2220 1 32 33 (2396) (74) (2470)
    (by decide) (by decide) (by decide) (RRow2220part1) (by decide)
theorem RRow2220 : checkR 2220 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2220part0]
  decide
theorem ARow2220part2 : blocks rTable aTable 2220 2156 77 = (524 : Int) := by
  exact blocks_piece rTable aTable 2220 2156 77 28 2221 (524) (0) (524)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2220 2128 2221 (by decide)) (by decide)
theorem ARow2220part1 : blocks rTable aTable 2220 2188 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2220 2188 34 32 77 (-117) (524) (407)
    (by decide) (by decide) (by decide) (ARow2220part2) (by decide)
theorem ARow2220part0 : blocks rTable aTable 2220 2220 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 2220 2220 2 32 34 (-343) (407) (64)
    (by decide) (by decide) (by decide) (ARow2220part1) (by decide)
theorem ARow2220 : checkA 2220 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2220 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2220part0]
  decide
theorem RRow2214part2 : blocks chiPrefix (fun q => (q : Int)) 2214 2150 74 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2214 2150 74 29 2215 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2214 2121 2215 (by decide)) (by decide)
theorem RRow2214part1 : blocks chiPrefix (fun q => (q : Int)) 2214 2182 33 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2214 2182 33 32 74 (69) (5) (74)
    (by decide) (by decide) (by decide) (RRow2214part2) (by decide)
theorem RRow2214part0 : blocks chiPrefix (fun q => (q : Int)) 2214 2214 1 = (2466 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2214 2214 1 32 33 (2392) (74) (2466)
    (by decide) (by decide) (by decide) (RRow2214part1) (by decide)
theorem RRow2214 : checkR 2214 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2214part0]
  decide
theorem ARow2214part2 : blocks rTable aTable 2214 2150 77 = (524 : Int) := by
  exact blocks_piece rTable aTable 2214 2150 77 28 2215 (524) (0) (524)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2214 2122 2215 (by decide)) (by decide)
theorem ARow2214part1 : blocks rTable aTable 2214 2182 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2214 2182 34 32 77 (-117) (524) (407)
    (by decide) (by decide) (by decide) (ARow2214part2) (by decide)
theorem ARow2214part0 : blocks rTable aTable 2214 2214 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 2214 2214 2 32 34 (-339) (407) (68)
    (by decide) (by decide) (by decide) (ARow2214part1) (by decide)
theorem ARow2214 : checkA 2214 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2214 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2214part0]
  decide
theorem RHigh21single0 : (List.range' 337 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2312 && true) = true
  simp only [RRow2312, Bool.true_and]
theorem RHigh21prefix0 : (List.range' 337 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh21single0
theorem RHigh21single1 : (List.range' 338 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2305 && true) = true
  simp only [RRow2305, Bool.true_and]
theorem RHigh21prefix1 : (List.range' 337 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 1 1 RHigh21prefix0 RHigh21single1
theorem RHigh21single2 : (List.range' 339 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2299 && true) = true
  simp only [RRow2299, Bool.true_and]
theorem RHigh21prefix2 : (List.range' 337 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 2 1 RHigh21prefix1 RHigh21single2
theorem RHigh21single3 : (List.range' 340 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2292 && true) = true
  simp only [RRow2292, Bool.true_and]
theorem RHigh21prefix3 : (List.range' 337 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 3 1 RHigh21prefix2 RHigh21single3
theorem RHigh21single4 : (List.range' 341 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2285 && true) = true
  simp only [RRow2285, Bool.true_and]
theorem RHigh21prefix4 : (List.range' 337 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 4 1 RHigh21prefix3 RHigh21single4
theorem RHigh21single5 : (List.range' 342 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2278 && true) = true
  simp only [RRow2278, Bool.true_and]
theorem RHigh21prefix5 : (List.range' 337 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 5 1 RHigh21prefix4 RHigh21single5
theorem RHigh21single6 : (List.range' 343 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2272 && true) = true
  simp only [RRow2272, Bool.true_and]
theorem RHigh21prefix6 : (List.range' 337 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 6 1 RHigh21prefix5 RHigh21single6
theorem RHigh21single7 : (List.range' 344 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2265 && true) = true
  simp only [RRow2265, Bool.true_and]
theorem RHigh21prefix7 : (List.range' 337 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 7 1 RHigh21prefix6 RHigh21single7
theorem RHigh21single8 : (List.range' 345 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2259 && true) = true
  simp only [RRow2259, Bool.true_and]
theorem RHigh21prefix8 : (List.range' 337 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 8 1 RHigh21prefix7 RHigh21single8
theorem RHigh21single9 : (List.range' 346 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2252 && true) = true
  simp only [RRow2252, Bool.true_and]
theorem RHigh21prefix9 : (List.range' 337 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 9 1 RHigh21prefix8 RHigh21single9
theorem RHigh21single10 : (List.range' 347 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2246 && true) = true
  simp only [RRow2246, Bool.true_and]
theorem RHigh21prefix10 : (List.range' 337 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 10 1 RHigh21prefix9 RHigh21single10
theorem RHigh21single11 : (List.range' 348 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2239 && true) = true
  simp only [RRow2239, Bool.true_and]
theorem RHigh21prefix11 : (List.range' 337 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 11 1 RHigh21prefix10 RHigh21single11
theorem RHigh21single12 : (List.range' 349 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2233 && true) = true
  simp only [RRow2233, Bool.true_and]
theorem RHigh21prefix12 : (List.range' 337 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 12 1 RHigh21prefix11 RHigh21single12
theorem RHigh21single13 : (List.range' 350 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2226 && true) = true
  simp only [RRow2226, Bool.true_and]
theorem RHigh21prefix13 : (List.range' 337 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 13 1 RHigh21prefix12 RHigh21single13
theorem RHigh21single14 : (List.range' 351 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2220 && true) = true
  simp only [RRow2220, Bool.true_and]
theorem RHigh21prefix14 : (List.range' 337 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 14 1 RHigh21prefix13 RHigh21single14
theorem RHigh21single15 : (List.range' 352 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2214 && true) = true
  simp only [RRow2214, Bool.true_and]
theorem RHigh21prefix15 : (List.range' 337 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 337 15 1 RHigh21prefix14 RHigh21single15
theorem RHigh21 : (List.range' 337 16).all (fun k => checkR (limit/k)) = true := RHigh21prefix15
theorem AHigh21single0 : (List.range' 337 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2312 && true) = true
  simp only [ARow2312, Bool.true_and]
theorem AHigh21prefix0 : (List.range' 337 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh21single0
theorem AHigh21single1 : (List.range' 338 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2305 && true) = true
  simp only [ARow2305, Bool.true_and]
theorem AHigh21prefix1 : (List.range' 337 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 1 1 AHigh21prefix0 AHigh21single1
theorem AHigh21single2 : (List.range' 339 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2299 && true) = true
  simp only [ARow2299, Bool.true_and]
theorem AHigh21prefix2 : (List.range' 337 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 2 1 AHigh21prefix1 AHigh21single2
theorem AHigh21single3 : (List.range' 340 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2292 && true) = true
  simp only [ARow2292, Bool.true_and]
theorem AHigh21prefix3 : (List.range' 337 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 3 1 AHigh21prefix2 AHigh21single3
theorem AHigh21single4 : (List.range' 341 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2285 && true) = true
  simp only [ARow2285, Bool.true_and]
theorem AHigh21prefix4 : (List.range' 337 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 4 1 AHigh21prefix3 AHigh21single4
theorem AHigh21single5 : (List.range' 342 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2278 && true) = true
  simp only [ARow2278, Bool.true_and]
theorem AHigh21prefix5 : (List.range' 337 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 5 1 AHigh21prefix4 AHigh21single5
theorem AHigh21single6 : (List.range' 343 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2272 && true) = true
  simp only [ARow2272, Bool.true_and]
theorem AHigh21prefix6 : (List.range' 337 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 6 1 AHigh21prefix5 AHigh21single6
theorem AHigh21single7 : (List.range' 344 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2265 && true) = true
  simp only [ARow2265, Bool.true_and]
theorem AHigh21prefix7 : (List.range' 337 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 7 1 AHigh21prefix6 AHigh21single7
theorem AHigh21single8 : (List.range' 345 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2259 && true) = true
  simp only [ARow2259, Bool.true_and]
theorem AHigh21prefix8 : (List.range' 337 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 8 1 AHigh21prefix7 AHigh21single8
theorem AHigh21single9 : (List.range' 346 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2252 && true) = true
  simp only [ARow2252, Bool.true_and]
theorem AHigh21prefix9 : (List.range' 337 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 9 1 AHigh21prefix8 AHigh21single9
theorem AHigh21single10 : (List.range' 347 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2246 && true) = true
  simp only [ARow2246, Bool.true_and]
theorem AHigh21prefix10 : (List.range' 337 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 10 1 AHigh21prefix9 AHigh21single10
theorem AHigh21single11 : (List.range' 348 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2239 && true) = true
  simp only [ARow2239, Bool.true_and]
theorem AHigh21prefix11 : (List.range' 337 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 11 1 AHigh21prefix10 AHigh21single11
theorem AHigh21single12 : (List.range' 349 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2233 && true) = true
  simp only [ARow2233, Bool.true_and]
theorem AHigh21prefix12 : (List.range' 337 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 12 1 AHigh21prefix11 AHigh21single12
theorem AHigh21single13 : (List.range' 350 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2226 && true) = true
  simp only [ARow2226, Bool.true_and]
theorem AHigh21prefix13 : (List.range' 337 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 13 1 AHigh21prefix12 AHigh21single13
theorem AHigh21single14 : (List.range' 351 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2220 && true) = true
  simp only [ARow2220, Bool.true_and]
theorem AHigh21prefix14 : (List.range' 337 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 14 1 AHigh21prefix13 AHigh21single14
theorem AHigh21single15 : (List.range' 352 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2214 && true) = true
  simp only [ARow2214, Bool.true_and]
theorem AHigh21prefix15 : (List.range' 337 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 337 15 1 AHigh21prefix14 AHigh21single15
theorem AHigh21 : (List.range' 337 16).all (fun k => checkA (limit/k)) = true := AHigh21prefix15
end SunIdealNumeric

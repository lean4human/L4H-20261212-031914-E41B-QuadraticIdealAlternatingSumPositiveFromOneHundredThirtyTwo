import IdealNumericParts
namespace SunIdealNumeric
theorem RRow2428part3 : blocks chiPrefix (fun q => (q : Int)) 2428 2332 1215 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2428 2332 1215 1 2429 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2428 2331 2429 (by decide)) (by decide)
theorem RRow2428part2 : blocks chiPrefix (fun q => (q : Int)) 2428 2364 72 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2428 2364 72 32 1215 (33) (1) (34)
    (by decide) (by decide) (by decide) (RRow2428part3) (by decide)
theorem RRow2428part1 : blocks chiPrefix (fun q => (q : Int)) 2428 2396 33 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2428 2396 33 32 72 (43) (34) (77)
    (by decide) (by decide) (by decide) (RRow2428part2) (by decide)
theorem RRow2428part0 : blocks chiPrefix (fun q => (q : Int)) 2428 2428 1 = (2699 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2428 2428 1 32 33 (2622) (77) (2699)
    (by decide) (by decide) (by decide) (RRow2428part1) (by decide)
theorem RRow2428 : checkR 2428 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2428part0]
  decide
theorem ARow2428part2 : blocks rTable aTable 2428 2364 74 = (490 : Int) := by
  exact blocks_piece rTable aTable 2428 2364 74 32 2429 (490) (0) (490)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2428 2332 2429 (by decide)) (by decide)
theorem ARow2428part1 : blocks rTable aTable 2428 2396 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2428 2396 34 32 74 (-73) (490) (417)
    (by decide) (by decide) (by decide) (ARow2428part2) (by decide)
theorem ARow2428part0 : blocks rTable aTable 2428 2428 2 = (108 : Int) := by
  exact blocks_piece rTable aTable 2428 2428 2 32 34 (-309) (417) (108)
    (by decide) (by decide) (by decide) (ARow2428part1) (by decide)
theorem ARow2428 : checkA 2428 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2428 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2428part0]
  decide
theorem RRow2420part3 : blocks chiPrefix (fun q => (q : Int)) 2420 2324 1211 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2420 2324 1211 1 2421 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2420 2323 2421 (by decide)) (by decide)
theorem RRow2420part2 : blocks chiPrefix (fun q => (q : Int)) 2420 2356 72 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2420 2356 72 32 1211 (38) (1) (39)
    (by decide) (by decide) (by decide) (RRow2420part3) (by decide)
theorem RRow2420part1 : blocks chiPrefix (fun q => (q : Int)) 2420 2388 33 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2420 2388 33 32 72 (43) (39) (82)
    (by decide) (by decide) (by decide) (RRow2420part2) (by decide)
theorem RRow2420part0 : blocks chiPrefix (fun q => (q : Int)) 2420 2420 1 = (2693 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2420 2420 1 32 33 (2611) (82) (2693)
    (by decide) (by decide) (by decide) (RRow2420part1) (by decide)
theorem RRow2420 : checkR 2420 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2420part0]
  decide
theorem ARow2420part2 : blocks rTable aTable 2420 2356 74 = (490 : Int) := by
  exact blocks_piece rTable aTable 2420 2356 74 32 2421 (490) (0) (490)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2420 2324 2421 (by decide)) (by decide)
theorem ARow2420part1 : blocks rTable aTable 2420 2388 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2420 2388 34 32 74 (-73) (490) (417)
    (by decide) (by decide) (by decide) (ARow2420part2) (by decide)
theorem ARow2420part0 : blocks rTable aTable 2420 2420 2 = (114 : Int) := by
  exact blocks_piece rTable aTable 2420 2420 2 32 34 (-303) (417) (114)
    (by decide) (by decide) (by decide) (ARow2420part1) (by decide)
theorem ARow2420 : checkA 2420 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2420 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2420part0]
  decide
theorem RRow2413part3 : blocks chiPrefix (fun q => (q : Int)) 2413 2317 1207 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2413 2317 1207 1 2414 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2413 2316 2414 (by decide)) (by decide)
theorem RRow2413part2 : blocks chiPrefix (fun q => (q : Int)) 2413 2349 71 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2413 2349 71 32 1207 (2) (0) (2)
    (by decide) (by decide) (by decide) (RRow2413part3) (by decide)
theorem RRow2413part1 : blocks chiPrefix (fun q => (q : Int)) 2413 2381 33 = (79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2413 2381 33 32 71 (77) (2) (79)
    (by decide) (by decide) (by decide) (RRow2413part2) (by decide)
theorem RRow2413part0 : blocks chiPrefix (fun q => (q : Int)) 2413 2413 1 = (2687 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2413 2413 1 32 33 (2608) (79) (2687)
    (by decide) (by decide) (by decide) (RRow2413part1) (by decide)
theorem RRow2413 : checkR 2413 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2413part0]
  decide
theorem ARow2413part2 : blocks rTable aTable 2413 2349 74 = (484 : Int) := by
  exact blocks_piece rTable aTable 2413 2349 74 32 2414 (484) (0) (484)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2413 2317 2414 (by decide)) (by decide)
theorem ARow2413part1 : blocks rTable aTable 2413 2381 34 = (419 : Int) := by
  exact blocks_piece rTable aTable 2413 2381 34 32 74 (-65) (484) (419)
    (by decide) (by decide) (by decide) (ARow2413part2) (by decide)
theorem ARow2413part0 : blocks rTable aTable 2413 2413 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 2413 2413 2 32 34 (-303) (419) (116)
    (by decide) (by decide) (by decide) (ARow2413part1) (by decide)
theorem ARow2413 : checkA 2413 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2413 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2413part0]
  decide
theorem RRow2405part3 : blocks chiPrefix (fun q => (q : Int)) 2405 2309 1203 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2405 2309 1203 1 2406 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2405 2308 2406 (by decide)) (by decide)
theorem RRow2405part2 : blocks chiPrefix (fun q => (q : Int)) 2405 2341 71 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2405 2341 71 32 1203 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (RRow2405part3) (by decide)
theorem RRow2405part1 : blocks chiPrefix (fun q => (q : Int)) 2405 2373 33 = (70 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2405 2373 33 32 71 (74) (-4) (70)
    (by decide) (by decide) (by decide) (RRow2405part2) (by decide)
theorem RRow2405part0 : blocks chiPrefix (fun q => (q : Int)) 2405 2405 1 = (2667 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2405 2405 1 32 33 (2597) (70) (2667)
    (by decide) (by decide) (by decide) (RRow2405part1) (by decide)
theorem RRow2405 : checkR 2405 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2405part0]
  decide
theorem ARow2405part2 : blocks rTable aTable 2405 2341 73 = (474 : Int) := by
  exact blocks_piece rTable aTable 2405 2341 73 32 2406 (474) (0) (474)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2405 2309 2406 (by decide)) (by decide)
theorem ARow2405part1 : blocks rTable aTable 2405 2373 34 = (419 : Int) := by
  exact blocks_piece rTable aTable 2405 2373 34 32 73 (-55) (474) (419)
    (by decide) (by decide) (by decide) (ARow2405part2) (by decide)
theorem ARow2405part0 : blocks rTable aTable 2405 2405 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 2405 2405 2 32 34 (-323) (419) (96)
    (by decide) (by decide) (by decide) (ARow2405part1) (by decide)
theorem ARow2405 : checkA 2405 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2405 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2405part0]
  decide
theorem RRow2398part2 : blocks chiPrefix (fun q => (q : Int)) 2398 2334 73 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2398 2334 73 32 2399 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2398 2302 2399 (by decide)) (by decide)
theorem RRow2398part1 : blocks chiPrefix (fun q => (q : Int)) 2398 2366 33 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2398 2366 33 32 73 (40) (22) (62)
    (by decide) (by decide) (by decide) (RRow2398part2) (by decide)
theorem RRow2398part0 : blocks chiPrefix (fun q => (q : Int)) 2398 2398 1 = (2652 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2398 2398 1 32 33 (2590) (62) (2652)
    (by decide) (by decide) (by decide) (RRow2398part1) (by decide)
theorem RRow2398 : checkR 2398 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2398part0]
  decide
theorem ARow2398part2 : blocks rTable aTable 2398 2334 75 = (491 : Int) := by
  exact blocks_piece rTable aTable 2398 2334 75 31 2399 (491) (0) (491)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2398 2303 2399 (by decide)) (by decide)
theorem ARow2398part1 : blocks rTable aTable 2398 2366 34 = (419 : Int) := by
  exact blocks_piece rTable aTable 2398 2366 34 32 75 (-72) (491) (419)
    (by decide) (by decide) (by decide) (ARow2398part2) (by decide)
theorem ARow2398part0 : blocks rTable aTable 2398 2398 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 2398 2398 2 32 34 (-317) (419) (102)
    (by decide) (by decide) (by decide) (ARow2398part1) (by decide)
theorem ARow2398 : checkA 2398 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2398 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2398part0]
  decide
theorem RRow2390part2 : blocks chiPrefix (fun q => (q : Int)) 2390 2326 73 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2390 2326 73 32 2391 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2390 2294 2391 (by decide)) (by decide)
theorem RRow2390part1 : blocks chiPrefix (fun q => (q : Int)) 2390 2358 33 = (70 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2390 2358 33 32 73 (40) (30) (70)
    (by decide) (by decide) (by decide) (RRow2390part2) (by decide)
theorem RRow2390part0 : blocks chiPrefix (fun q => (q : Int)) 2390 2390 1 = (2650 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2390 2390 1 32 33 (2580) (70) (2650)
    (by decide) (by decide) (by decide) (RRow2390part1) (by decide)
theorem RRow2390 : checkR 2390 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2390part0]
  decide
theorem ARow2390part2 : blocks rTable aTable 2390 2326 75 = (489 : Int) := by
  exact blocks_piece rTable aTable 2390 2326 75 31 2391 (489) (0) (489)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2390 2295 2391 (by decide)) (by decide)
theorem ARow2390part1 : blocks rTable aTable 2390 2358 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2390 2358 34 32 75 (-72) (489) (417)
    (by decide) (by decide) (by decide) (ARow2390part2) (by decide)
theorem ARow2390part0 : blocks rTable aTable 2390 2390 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2390 2390 2 32 34 (-317) (417) (100)
    (by decide) (by decide) (by decide) (ARow2390part1) (by decide)
theorem ARow2390 : checkA 2390 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2390 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2390part0]
  decide
theorem RRow2383part2 : blocks chiPrefix (fun q => (q : Int)) 2383 2319 73 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2383 2319 73 32 2384 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2383 2287 2384 (by decide)) (by decide)
theorem RRow2383part1 : blocks chiPrefix (fun q => (q : Int)) 2383 2351 33 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2383 2351 33 32 73 (42) (32) (74)
    (by decide) (by decide) (by decide) (RRow2383part2) (by decide)
theorem RRow2383part0 : blocks chiPrefix (fun q => (q : Int)) 2383 2383 1 = (2648 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2383 2383 1 32 33 (2574) (74) (2648)
    (by decide) (by decide) (by decide) (RRow2383part1) (by decide)
theorem RRow2383 : checkR 2383 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2383part0]
  decide
theorem ARow2383part2 : blocks rTable aTable 2383 2319 75 = (489 : Int) := by
  exact blocks_piece rTable aTable 2383 2319 75 31 2384 (489) (0) (489)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2383 2288 2384 (by decide)) (by decide)
theorem ARow2383part1 : blocks rTable aTable 2383 2351 34 = (417 : Int) := by
  exact blocks_piece rTable aTable 2383 2351 34 32 75 (-72) (489) (417)
    (by decide) (by decide) (by decide) (ARow2383part2) (by decide)
theorem ARow2383part0 : blocks rTable aTable 2383 2383 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 2383 2383 2 32 34 (-315) (417) (102)
    (by decide) (by decide) (by decide) (ARow2383part1) (by decide)
theorem ARow2383 : checkA 2383 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2383 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2383part0]
  decide
theorem RRow2376part2 : blocks chiPrefix (fun q => (q : Int)) 2376 2312 73 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2376 2312 73 32 2377 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2376 2280 2377 (by decide)) (by decide)
theorem RRow2376part1 : blocks chiPrefix (fun q => (q : Int)) 2376 2344 33 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2376 2344 33 32 73 (42) (36) (78)
    (by decide) (by decide) (by decide) (RRow2376part2) (by decide)
theorem RRow2376part0 : blocks chiPrefix (fun q => (q : Int)) 2376 2376 1 = (2646 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2376 2376 1 32 33 (2568) (78) (2646)
    (by decide) (by decide) (by decide) (RRow2376part1) (by decide)
theorem RRow2376 : checkR 2376 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2376part0]
  decide
theorem ARow2376part2 : blocks rTable aTable 2376 2312 75 = (487 : Int) := by
  exact blocks_piece rTable aTable 2376 2312 75 31 2377 (487) (0) (487)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2376 2281 2377 (by decide)) (by decide)
theorem ARow2376part1 : blocks rTable aTable 2376 2344 34 = (415 : Int) := by
  exact blocks_piece rTable aTable 2376 2344 34 32 75 (-72) (487) (415)
    (by decide) (by decide) (by decide) (ARow2376part2) (by decide)
theorem ARow2376part0 : blocks rTable aTable 2376 2376 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2376 2376 2 32 34 (-315) (415) (100)
    (by decide) (by decide) (by decide) (ARow2376part1) (by decide)
theorem ARow2376 : checkA 2376 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2376 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2376part0]
  decide
theorem RRow2369part2 : blocks chiPrefix (fun q => (q : Int)) 2369 2305 72 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2369 2305 72 32 2370 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2369 2273 2370 (by decide)) (by decide)
theorem RRow2369part1 : blocks chiPrefix (fun q => (q : Int)) 2369 2337 33 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2369 2337 33 32 72 (41) (33) (74)
    (by decide) (by decide) (by decide) (RRow2369part2) (by decide)
theorem RRow2369part0 : blocks chiPrefix (fun q => (q : Int)) 2369 2369 1 = (2632 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2369 2369 1 32 33 (2558) (74) (2632)
    (by decide) (by decide) (by decide) (RRow2369part1) (by decide)
theorem RRow2369 : checkR 2369 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2369part0]
  decide
theorem ARow2369part2 : blocks rTable aTable 2369 2305 75 = (491 : Int) := by
  exact blocks_piece rTable aTable 2369 2305 75 31 2370 (491) (0) (491)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2369 2274 2370 (by decide)) (by decide)
theorem ARow2369part1 : blocks rTable aTable 2369 2337 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2369 2337 34 32 75 (-84) (491) (407)
    (by decide) (by decide) (by decide) (ARow2369part2) (by decide)
theorem ARow2369part0 : blocks rTable aTable 2369 2369 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 2369 2369 2 32 34 (-317) (407) (90)
    (by decide) (by decide) (by decide) (ARow2369part1) (by decide)
theorem ARow2369 : checkA 2369 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2369 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2369part0]
  decide
theorem RRow2361part2 : blocks chiPrefix (fun q => (q : Int)) 2361 2297 72 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2361 2297 72 32 2362 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2361 2265 2362 (by decide)) (by decide)
theorem RRow2361part1 : blocks chiPrefix (fun q => (q : Int)) 2361 2329 33 = (79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2361 2329 33 32 72 (42) (37) (79)
    (by decide) (by decide) (by decide) (RRow2361part2) (by decide)
theorem RRow2361part0 : blocks chiPrefix (fun q => (q : Int)) 2361 2361 1 = (2628 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2361 2361 1 32 33 (2549) (79) (2628)
    (by decide) (by decide) (by decide) (RRow2361part1) (by decide)
theorem RRow2361 : checkR 2361 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2361part0]
  decide
theorem ARow2361part2 : blocks rTable aTable 2361 2297 74 = (491 : Int) := by
  exact blocks_piece rTable aTable 2361 2297 74 31 2362 (491) (0) (491)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2361 2266 2362 (by decide)) (by decide)
theorem ARow2361part1 : blocks rTable aTable 2361 2329 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2361 2329 34 32 74 (-84) (491) (407)
    (by decide) (by decide) (by decide) (ARow2361part2) (by decide)
theorem ARow2361part0 : blocks rTable aTable 2361 2361 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 2361 2361 2 32 34 (-313) (407) (94)
    (by decide) (by decide) (by decide) (ARow2361part1) (by decide)
theorem ARow2361 : checkA 2361 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2361 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2361part0]
  decide
theorem RRow2354part2 : blocks chiPrefix (fun q => (q : Int)) 2354 2290 72 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2354 2290 72 32 2355 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2354 2258 2355 (by decide)) (by decide)
theorem RRow2354part1 : blocks chiPrefix (fun q => (q : Int)) 2354 2322 33 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2354 2322 33 32 72 (41) (35) (76)
    (by decide) (by decide) (by decide) (RRow2354part2) (by decide)
theorem RRow2354part0 : blocks chiPrefix (fun q => (q : Int)) 2354 2354 1 = (2618 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2354 2354 1 32 33 (2542) (76) (2618)
    (by decide) (by decide) (by decide) (RRow2354part1) (by decide)
theorem RRow2354 : checkR 2354 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2354part0]
  decide
theorem ARow2354part2 : blocks rTable aTable 2354 2290 74 = (491 : Int) := by
  exact blocks_piece rTable aTable 2354 2290 74 31 2355 (491) (0) (491)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2354 2259 2355 (by decide)) (by decide)
theorem ARow2354part1 : blocks rTable aTable 2354 2322 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2354 2322 34 32 74 (-84) (491) (407)
    (by decide) (by decide) (by decide) (ARow2354part2) (by decide)
theorem ARow2354part0 : blocks rTable aTable 2354 2354 2 = (104 : Int) := by
  exact blocks_piece rTable aTable 2354 2354 2 32 34 (-303) (407) (104)
    (by decide) (by decide) (by decide) (ARow2354part1) (by decide)
theorem ARow2354 : checkA 2354 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2354 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2354part0]
  decide
theorem RRow2347part2 : blocks chiPrefix (fun q => (q : Int)) 2347 2283 74 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2347 2283 74 31 2348 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2347 2252 2348 (by decide)) (by decide)
theorem RRow2347part1 : blocks chiPrefix (fun q => (q : Int)) 2347 2315 33 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2347 2315 33 32 74 (73) (3) (76)
    (by decide) (by decide) (by decide) (RRow2347part2) (by decide)
theorem RRow2347part0 : blocks chiPrefix (fun q => (q : Int)) 2347 2347 1 = (2610 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2347 2347 1 32 33 (2534) (76) (2610)
    (by decide) (by decide) (by decide) (RRow2347part1) (by decide)
theorem RRow2347 : checkR 2347 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2347part0]
  decide
theorem ARow2347part2 : blocks rTable aTable 2347 2283 76 = (503 : Int) := by
  exact blocks_piece rTable aTable 2347 2283 76 30 2348 (503) (0) (503)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2347 2253 2348 (by decide)) (by decide)
theorem ARow2347part1 : blocks rTable aTable 2347 2315 34 = (407 : Int) := by
  exact blocks_piece rTable aTable 2347 2315 34 32 76 (-96) (503) (407)
    (by decide) (by decide) (by decide) (ARow2347part2) (by decide)
theorem ARow2347part0 : blocks rTable aTable 2347 2347 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2347 2347 2 32 34 (-307) (407) (100)
    (by decide) (by decide) (by decide) (ARow2347part1) (by decide)
theorem ARow2347 : checkA 2347 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2347 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2347part0]
  decide
theorem RRow2340part2 : blocks chiPrefix (fun q => (q : Int)) 2340 2276 74 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2340 2276 74 31 2341 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2340 2245 2341 (by decide)) (by decide)
theorem RRow2340part1 : blocks chiPrefix (fun q => (q : Int)) 2340 2308 33 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2340 2308 33 32 74 (71) (9) (80)
    (by decide) (by decide) (by decide) (RRow2340part2) (by decide)
theorem RRow2340part0 : blocks chiPrefix (fun q => (q : Int)) 2340 2340 1 = (2606 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2340 2340 1 32 33 (2526) (80) (2606)
    (by decide) (by decide) (by decide) (RRow2340part1) (by decide)
theorem RRow2340 : checkR 2340 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2340part0]
  decide
theorem ARow2340part2 : blocks rTable aTable 2340 2276 76 = (501 : Int) := by
  exact blocks_piece rTable aTable 2340 2276 76 30 2341 (501) (0) (501)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2340 2246 2341 (by decide)) (by decide)
theorem ARow2340part1 : blocks rTable aTable 2340 2308 34 = (405 : Int) := by
  exact blocks_piece rTable aTable 2340 2308 34 32 76 (-96) (501) (405)
    (by decide) (by decide) (by decide) (ARow2340part2) (by decide)
theorem ARow2340part0 : blocks rTable aTable 2340 2340 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 2340 2340 2 32 34 (-305) (405) (100)
    (by decide) (by decide) (by decide) (ARow2340part1) (by decide)
theorem ARow2340 : checkA 2340 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2340 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2340part0]
  decide
theorem RRow2333part2 : blocks chiPrefix (fun q => (q : Int)) 2333 2269 73 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2333 2269 73 31 2334 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2333 2238 2334 (by decide)) (by decide)
theorem RRow2333part1 : blocks chiPrefix (fun q => (q : Int)) 2333 2301 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2333 2301 33 32 73 (38) (37) (75)
    (by decide) (by decide) (by decide) (RRow2333part2) (by decide)
theorem RRow2333part0 : blocks chiPrefix (fun q => (q : Int)) 2333 2333 1 = (2594 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2333 2333 1 32 33 (2519) (75) (2594)
    (by decide) (by decide) (by decide) (RRow2333part1) (by decide)
theorem RRow2333 : checkR 2333 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2333part0]
  decide
theorem ARow2333part2 : blocks rTable aTable 2333 2269 76 = (505 : Int) := by
  exact blocks_piece rTable aTable 2333 2269 76 30 2334 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2333 2239 2334 (by decide)) (by decide)
theorem ARow2333part1 : blocks rTable aTable 2333 2301 34 = (411 : Int) := by
  exact blocks_piece rTable aTable 2333 2301 34 32 76 (-94) (505) (411)
    (by decide) (by decide) (by decide) (ARow2333part2) (by decide)
theorem ARow2333part0 : blocks rTable aTable 2333 2333 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 2333 2333 2 32 34 (-319) (411) (92)
    (by decide) (by decide) (by decide) (ARow2333part1) (by decide)
theorem ARow2333 : checkA 2333 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2333 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2333part0]
  decide
theorem RRow2326part2 : blocks chiPrefix (fun q => (q : Int)) 2326 2262 73 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2326 2262 73 31 2327 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2326 2231 2327 (by decide)) (by decide)
theorem RRow2326part1 : blocks chiPrefix (fun q => (q : Int)) 2326 2294 33 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2326 2294 33 32 73 (41) (34) (75)
    (by decide) (by decide) (by decide) (RRow2326part2) (by decide)
theorem RRow2326part0 : blocks chiPrefix (fun q => (q : Int)) 2326 2326 1 = (2586 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2326 2326 1 32 33 (2511) (75) (2586)
    (by decide) (by decide) (by decide) (RRow2326part1) (by decide)
theorem RRow2326 : checkR 2326 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2326part0]
  decide
theorem ARow2326part2 : blocks rTable aTable 2326 2262 76 = (505 : Int) := by
  exact blocks_piece rTable aTable 2326 2262 76 30 2327 (505) (0) (505)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2326 2232 2327 (by decide)) (by decide)
theorem ARow2326part1 : blocks rTable aTable 2326 2294 34 = (411 : Int) := by
  exact blocks_piece rTable aTable 2326 2294 34 32 76 (-94) (505) (411)
    (by decide) (by decide) (by decide) (ARow2326part2) (by decide)
theorem ARow2326part0 : blocks rTable aTable 2326 2326 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 2326 2326 2 32 34 (-319) (411) (92)
    (by decide) (by decide) (by decide) (ARow2326part1) (by decide)
theorem ARow2326 : checkA 2326 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2326 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2326part0]
  decide
theorem RRow2319part2 : blocks chiPrefix (fun q => (q : Int)) 2319 2255 73 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2319 2255 73 31 2320 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2319 2224 2320 (by decide)) (by decide)
theorem RRow2319part1 : blocks chiPrefix (fun q => (q : Int)) 2319 2287 33 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2319 2287 33 32 73 (40) (27) (67)
    (by decide) (by decide) (by decide) (RRow2319part2) (by decide)
theorem RRow2319part0 : blocks chiPrefix (fun q => (q : Int)) 2319 2319 1 = (2572 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2319 2319 1 32 33 (2505) (67) (2572)
    (by decide) (by decide) (by decide) (RRow2319part1) (by decide)
theorem RRow2319 : checkR 2319 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2319part0]
  decide
theorem ARow2319part2 : blocks rTable aTable 2319 2255 75 = (497 : Int) := by
  exact blocks_piece rTable aTable 2319 2255 75 30 2320 (497) (0) (497)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2319 2225 2320 (by decide)) (by decide)
theorem ARow2319part1 : blocks rTable aTable 2319 2287 34 = (419 : Int) := by
  exact blocks_piece rTable aTable 2319 2287 34 32 75 (-78) (497) (419)
    (by decide) (by decide) (by decide) (ARow2319part2) (by decide)
theorem ARow2319part0 : blocks rTable aTable 2319 2319 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 2319 2319 2 32 34 (-329) (419) (90)
    (by decide) (by decide) (by decide) (ARow2319part1) (by decide)
theorem ARow2319 : checkA 2319 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2319 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2319part0]
  decide
theorem RHigh20single0 : (List.range' 321 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2428 && true) = true
  simp only [RRow2428, Bool.true_and]
theorem RHigh20prefix0 : (List.range' 321 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh20single0
theorem RHigh20single1 : (List.range' 322 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2420 && true) = true
  simp only [RRow2420, Bool.true_and]
theorem RHigh20prefix1 : (List.range' 321 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 1 1 RHigh20prefix0 RHigh20single1
theorem RHigh20single2 : (List.range' 323 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2413 && true) = true
  simp only [RRow2413, Bool.true_and]
theorem RHigh20prefix2 : (List.range' 321 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 2 1 RHigh20prefix1 RHigh20single2
theorem RHigh20single3 : (List.range' 324 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2405 && true) = true
  simp only [RRow2405, Bool.true_and]
theorem RHigh20prefix3 : (List.range' 321 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 3 1 RHigh20prefix2 RHigh20single3
theorem RHigh20single4 : (List.range' 325 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2398 && true) = true
  simp only [RRow2398, Bool.true_and]
theorem RHigh20prefix4 : (List.range' 321 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 4 1 RHigh20prefix3 RHigh20single4
theorem RHigh20single5 : (List.range' 326 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2390 && true) = true
  simp only [RRow2390, Bool.true_and]
theorem RHigh20prefix5 : (List.range' 321 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 5 1 RHigh20prefix4 RHigh20single5
theorem RHigh20single6 : (List.range' 327 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2383 && true) = true
  simp only [RRow2383, Bool.true_and]
theorem RHigh20prefix6 : (List.range' 321 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 6 1 RHigh20prefix5 RHigh20single6
theorem RHigh20single7 : (List.range' 328 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2376 && true) = true
  simp only [RRow2376, Bool.true_and]
theorem RHigh20prefix7 : (List.range' 321 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 7 1 RHigh20prefix6 RHigh20single7
theorem RHigh20single8 : (List.range' 329 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2369 && true) = true
  simp only [RRow2369, Bool.true_and]
theorem RHigh20prefix8 : (List.range' 321 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 8 1 RHigh20prefix7 RHigh20single8
theorem RHigh20single9 : (List.range' 330 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2361 && true) = true
  simp only [RRow2361, Bool.true_and]
theorem RHigh20prefix9 : (List.range' 321 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 9 1 RHigh20prefix8 RHigh20single9
theorem RHigh20single10 : (List.range' 331 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2354 && true) = true
  simp only [RRow2354, Bool.true_and]
theorem RHigh20prefix10 : (List.range' 321 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 10 1 RHigh20prefix9 RHigh20single10
theorem RHigh20single11 : (List.range' 332 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2347 && true) = true
  simp only [RRow2347, Bool.true_and]
theorem RHigh20prefix11 : (List.range' 321 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 11 1 RHigh20prefix10 RHigh20single11
theorem RHigh20single12 : (List.range' 333 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2340 && true) = true
  simp only [RRow2340, Bool.true_and]
theorem RHigh20prefix12 : (List.range' 321 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 12 1 RHigh20prefix11 RHigh20single12
theorem RHigh20single13 : (List.range' 334 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2333 && true) = true
  simp only [RRow2333, Bool.true_and]
theorem RHigh20prefix13 : (List.range' 321 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 13 1 RHigh20prefix12 RHigh20single13
theorem RHigh20single14 : (List.range' 335 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2326 && true) = true
  simp only [RRow2326, Bool.true_and]
theorem RHigh20prefix14 : (List.range' 321 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 14 1 RHigh20prefix13 RHigh20single14
theorem RHigh20single15 : (List.range' 336 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2319 && true) = true
  simp only [RRow2319, Bool.true_and]
theorem RHigh20prefix15 : (List.range' 321 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 321 15 1 RHigh20prefix14 RHigh20single15
theorem RHigh20 : (List.range' 321 16).all (fun k => checkR (limit/k)) = true := RHigh20prefix15
theorem AHigh20single0 : (List.range' 321 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2428 && true) = true
  simp only [ARow2428, Bool.true_and]
theorem AHigh20prefix0 : (List.range' 321 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh20single0
theorem AHigh20single1 : (List.range' 322 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2420 && true) = true
  simp only [ARow2420, Bool.true_and]
theorem AHigh20prefix1 : (List.range' 321 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 1 1 AHigh20prefix0 AHigh20single1
theorem AHigh20single2 : (List.range' 323 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2413 && true) = true
  simp only [ARow2413, Bool.true_and]
theorem AHigh20prefix2 : (List.range' 321 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 2 1 AHigh20prefix1 AHigh20single2
theorem AHigh20single3 : (List.range' 324 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2405 && true) = true
  simp only [ARow2405, Bool.true_and]
theorem AHigh20prefix3 : (List.range' 321 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 3 1 AHigh20prefix2 AHigh20single3
theorem AHigh20single4 : (List.range' 325 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2398 && true) = true
  simp only [ARow2398, Bool.true_and]
theorem AHigh20prefix4 : (List.range' 321 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 4 1 AHigh20prefix3 AHigh20single4
theorem AHigh20single5 : (List.range' 326 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2390 && true) = true
  simp only [ARow2390, Bool.true_and]
theorem AHigh20prefix5 : (List.range' 321 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 5 1 AHigh20prefix4 AHigh20single5
theorem AHigh20single6 : (List.range' 327 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2383 && true) = true
  simp only [ARow2383, Bool.true_and]
theorem AHigh20prefix6 : (List.range' 321 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 6 1 AHigh20prefix5 AHigh20single6
theorem AHigh20single7 : (List.range' 328 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2376 && true) = true
  simp only [ARow2376, Bool.true_and]
theorem AHigh20prefix7 : (List.range' 321 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 7 1 AHigh20prefix6 AHigh20single7
theorem AHigh20single8 : (List.range' 329 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2369 && true) = true
  simp only [ARow2369, Bool.true_and]
theorem AHigh20prefix8 : (List.range' 321 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 8 1 AHigh20prefix7 AHigh20single8
theorem AHigh20single9 : (List.range' 330 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2361 && true) = true
  simp only [ARow2361, Bool.true_and]
theorem AHigh20prefix9 : (List.range' 321 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 9 1 AHigh20prefix8 AHigh20single9
theorem AHigh20single10 : (List.range' 331 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2354 && true) = true
  simp only [ARow2354, Bool.true_and]
theorem AHigh20prefix10 : (List.range' 321 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 10 1 AHigh20prefix9 AHigh20single10
theorem AHigh20single11 : (List.range' 332 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2347 && true) = true
  simp only [ARow2347, Bool.true_and]
theorem AHigh20prefix11 : (List.range' 321 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 11 1 AHigh20prefix10 AHigh20single11
theorem AHigh20single12 : (List.range' 333 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2340 && true) = true
  simp only [ARow2340, Bool.true_and]
theorem AHigh20prefix12 : (List.range' 321 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 12 1 AHigh20prefix11 AHigh20single12
theorem AHigh20single13 : (List.range' 334 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2333 && true) = true
  simp only [ARow2333, Bool.true_and]
theorem AHigh20prefix13 : (List.range' 321 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 13 1 AHigh20prefix12 AHigh20single13
theorem AHigh20single14 : (List.range' 335 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2326 && true) = true
  simp only [ARow2326, Bool.true_and]
theorem AHigh20prefix14 : (List.range' 321 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 14 1 AHigh20prefix13 AHigh20single14
theorem AHigh20single15 : (List.range' 336 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2319 && true) = true
  simp only [ARow2319, Bool.true_and]
theorem AHigh20prefix15 : (List.range' 321 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 321 15 1 AHigh20prefix14 AHigh20single15
theorem AHigh20 : (List.range' 321 16).all (fun k => checkA (limit/k)) = true := AHigh20prefix15
end SunIdealNumeric

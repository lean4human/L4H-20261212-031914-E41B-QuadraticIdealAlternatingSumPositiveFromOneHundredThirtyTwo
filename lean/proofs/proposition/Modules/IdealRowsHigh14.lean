import IdealNumericParts
namespace SunIdealNumeric
theorem RRow3464part3 : blocks chiPrefix (fun q => (q : Int)) 3464 3368 165 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3464 3368 165 20 3465 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3464 3348 3465 (by decide)) (by decide)
theorem RRow3464part2 : blocks chiPrefix (fun q => (q : Int)) 3464 3400 66 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3464 3400 66 32 165 (20) (-23) (-3)
    (by decide) (by decide) (by decide) (RRow3464part3) (by decide)
theorem RRow3464part1 : blocks chiPrefix (fun q => (q : Int)) 3464 3432 33 = (104 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3464 3432 33 32 66 (107) (-3) (104)
    (by decide) (by decide) (by decide) (RRow3464part2) (by decide)
theorem RRow3464part0 : blocks chiPrefix (fun q => (q : Int)) 3464 3464 1 = (3845 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3464 3464 1 32 33 (3741) (104) (3845)
    (by decide) (by decide) (by decide) (RRow3464part1) (by decide)
theorem RRow3464 : checkR 3464 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3464part0]
  decide
theorem ARow3464part3 : blocks rTable aTable 3464 3368 174 = (1166 : Int) := by
  exact blocks_piece rTable aTable 3464 3368 174 19 3465 (1166) (0) (1166)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3464 3349 3465 (by decide)) (by decide)
theorem ARow3464part2 : blocks rTable aTable 3464 3400 67 = (599 : Int) := by
  exact blocks_piece rTable aTable 3464 3400 67 32 174 (-567) (1166) (599)
    (by decide) (by decide) (by decide) (ARow3464part3) (by decide)
theorem ARow3464part1 : blocks rTable aTable 3464 3432 34 = (568 : Int) := by
  exact blocks_piece rTable aTable 3464 3432 34 32 67 (-31) (599) (568)
    (by decide) (by decide) (by decide) (ARow3464part2) (by decide)
theorem ARow3464part0 : blocks rTable aTable 3464 3464 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 3464 3464 2 32 34 (-459) (568) (109)
    (by decide) (by decide) (by decide) (ARow3464part1) (by decide)
theorem ARow3464 : checkA 3464 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3464 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3464part0]
  decide
theorem RRow3448part3 : blocks chiPrefix (fun q => (q : Int)) 3448 3352 165 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3448 3352 165 20 3449 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3448 3332 3449 (by decide)) (by decide)
theorem RRow3448part2 : blocks chiPrefix (fun q => (q : Int)) 3448 3384 66 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3448 3384 66 32 165 (21) (-24) (-3)
    (by decide) (by decide) (by decide) (RRow3448part3) (by decide)
theorem RRow3448part1 : blocks chiPrefix (fun q => (q : Int)) 3448 3416 33 = (104 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3448 3416 33 32 66 (107) (-3) (104)
    (by decide) (by decide) (by decide) (RRow3448part2) (by decide)
theorem RRow3448part0 : blocks chiPrefix (fun q => (q : Int)) 3448 3448 1 = (3827 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3448 3448 1 32 33 (3723) (104) (3827)
    (by decide) (by decide) (by decide) (RRow3448part1) (by decide)
theorem RRow3448 : checkR 3448 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3448part0]
  decide
theorem ARow3448part3 : blocks rTable aTable 3448 3352 173 = (1164 : Int) := by
  exact blocks_piece rTable aTable 3448 3352 173 19 3449 (1164) (0) (1164)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3448 3333 3449 (by decide)) (by decide)
theorem ARow3448part2 : blocks rTable aTable 3448 3384 67 = (599 : Int) := by
  exact blocks_piece rTable aTable 3448 3384 67 32 173 (-565) (1164) (599)
    (by decide) (by decide) (by decide) (ARow3448part3) (by decide)
theorem ARow3448part1 : blocks rTable aTable 3448 3416 34 = (560 : Int) := by
  exact blocks_piece rTable aTable 3448 3416 34 32 67 (-39) (599) (560)
    (by decide) (by decide) (by decide) (ARow3448part2) (by decide)
theorem ARow3448part0 : blocks rTable aTable 3448 3448 2 = (111 : Int) := by
  exact blocks_piece rTable aTable 3448 3448 2 32 34 (-449) (560) (111)
    (by decide) (by decide) (by decide) (ARow3448part1) (by decide)
theorem ARow3448 : checkA 3448 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3448 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3448part0]
  decide
theorem RRow3433part3 : blocks chiPrefix (fun q => (q : Int)) 3433 3337 164 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3433 3337 164 20 3434 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3433 3317 3434 (by decide)) (by decide)
theorem RRow3433part2 : blocks chiPrefix (fun q => (q : Int)) 3433 3369 65 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3433 3369 65 32 164 (75) (-19) (56)
    (by decide) (by decide) (by decide) (RRow3433part3) (by decide)
theorem RRow3433part1 : blocks chiPrefix (fun q => (q : Int)) 3433 3401 33 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3433 3401 33 32 65 (54) (56) (110)
    (by decide) (by decide) (by decide) (RRow3433part2) (by decide)
theorem RRow3433part0 : blocks chiPrefix (fun q => (q : Int)) 3433 3433 1 = (3817 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3433 3433 1 32 33 (3707) (110) (3817)
    (by decide) (by decide) (by decide) (RRow3433part1) (by decide)
theorem RRow3433 : checkR 3433 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3433part0]
  decide
theorem ARow3433part3 : blocks rTable aTable 3433 3337 172 = (1148 : Int) := by
  exact blocks_piece rTable aTable 3433 3337 172 19 3434 (1148) (0) (1148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3433 3318 3434 (by decide)) (by decide)
theorem ARow3433part2 : blocks rTable aTable 3433 3369 67 = (597 : Int) := by
  exact blocks_piece rTable aTable 3433 3369 67 32 172 (-551) (1148) (597)
    (by decide) (by decide) (by decide) (ARow3433part3) (by decide)
theorem ARow3433part1 : blocks rTable aTable 3433 3401 34 = (558 : Int) := by
  exact blocks_piece rTable aTable 3433 3401 34 32 67 (-39) (597) (558)
    (by decide) (by decide) (by decide) (ARow3433part2) (by decide)
theorem ARow3433part0 : blocks rTable aTable 3433 3433 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 3433 3433 2 32 34 (-441) (558) (117)
    (by decide) (by decide) (by decide) (ARow3433part1) (by decide)
theorem ARow3433 : checkA 3433 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3433 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3433part0]
  decide
theorem RRow3418part3 : blocks chiPrefix (fun q => (q : Int)) 3418 3322 171 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3418 3322 171 19 3419 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3418 3303 3419 (by decide)) (by decide)
theorem RRow3418part2 : blocks chiPrefix (fun q => (q : Int)) 3418 3354 66 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3418 3354 66 32 171 (3) (7) (10)
    (by decide) (by decide) (by decide) (RRow3418part3) (by decide)
theorem RRow3418part1 : blocks chiPrefix (fun q => (q : Int)) 3418 3386 33 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3418 3386 33 32 66 (104) (10) (114)
    (by decide) (by decide) (by decide) (RRow3418part2) (by decide)
theorem RRow3418part0 : blocks chiPrefix (fun q => (q : Int)) 3418 3418 1 = (3805 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3418 3418 1 32 33 (3691) (114) (3805)
    (by decide) (by decide) (by decide) (RRow3418part1) (by decide)
theorem RRow3418 : checkR 3418 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3418part0]
  decide
theorem ARow3418part3 : blocks rTable aTable 3418 3322 180 = (1224 : Int) := by
  exact blocks_piece rTable aTable 3418 3322 180 18 3419 (1224) (0) (1224)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3418 3304 3419 (by decide)) (by decide)
theorem ARow3418part2 : blocks rTable aTable 3418 3354 68 = (597 : Int) := by
  exact blocks_piece rTable aTable 3418 3354 68 32 180 (-627) (1224) (597)
    (by decide) (by decide) (by decide) (ARow3418part3) (by decide)
theorem ARow3418part1 : blocks rTable aTable 3418 3386 34 = (554 : Int) := by
  exact blocks_piece rTable aTable 3418 3386 34 32 68 (-43) (597) (554)
    (by decide) (by decide) (by decide) (ARow3418part2) (by decide)
theorem ARow3418part0 : blocks rTable aTable 3418 3418 2 = (113 : Int) := by
  exact blocks_piece rTable aTable 3418 3418 2 32 34 (-441) (554) (113)
    (by decide) (by decide) (by decide) (ARow3418part1) (by decide)
theorem ARow3418 : checkA 3418 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3418 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3418part0]
  decide
theorem RRow3403part3 : blocks chiPrefix (fun q => (q : Int)) 3403 3307 171 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3403 3307 171 19 3404 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3403 3288 3404 (by decide)) (by decide)
theorem RRow3403part2 : blocks chiPrefix (fun q => (q : Int)) 3403 3339 66 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3403 3339 66 32 171 (1) (3) (4)
    (by decide) (by decide) (by decide) (RRow3403part3) (by decide)
theorem RRow3403part1 : blocks chiPrefix (fun q => (q : Int)) 3403 3371 33 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3403 3371 33 32 66 (106) (4) (110)
    (by decide) (by decide) (by decide) (RRow3403part2) (by decide)
theorem RRow3403part0 : blocks chiPrefix (fun q => (q : Int)) 3403 3403 1 = (3787 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3403 3403 1 32 33 (3677) (110) (3787)
    (by decide) (by decide) (by decide) (RRow3403part1) (by decide)
theorem RRow3403 : checkR 3403 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3403part0]
  decide
theorem ARow3403part3 : blocks rTable aTable 3403 3307 180 = (1228 : Int) := by
  exact blocks_piece rTable aTable 3403 3307 180 18 3404 (1228) (0) (1228)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3403 3289 3404 (by decide)) (by decide)
theorem ARow3403part2 : blocks rTable aTable 3403 3339 67 = (589 : Int) := by
  exact blocks_piece rTable aTable 3403 3339 67 32 180 (-639) (1228) (589)
    (by decide) (by decide) (by decide) (ARow3403part3) (by decide)
theorem ARow3403part1 : blocks rTable aTable 3403 3371 34 = (558 : Int) := by
  exact blocks_piece rTable aTable 3403 3371 34 32 67 (-31) (589) (558)
    (by decide) (by decide) (by decide) (ARow3403part2) (by decide)
theorem ARow3403part0 : blocks rTable aTable 3403 3403 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 3403 3403 2 32 34 (-463) (558) (95)
    (by decide) (by decide) (by decide) (ARow3403part1) (by decide)
theorem ARow3403 : checkA 3403 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3403 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3403part0]
  decide
theorem RRow3388part3 : blocks chiPrefix (fun q => (q : Int)) 3388 3292 170 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3388 3292 170 19 3389 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3388 3273 3389 (by decide)) (by decide)
theorem RRow3388part2 : blocks chiPrefix (fun q => (q : Int)) 3388 3324 66 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3388 3324 66 32 170 (2) (3) (5)
    (by decide) (by decide) (by decide) (RRow3388part3) (by decide)
theorem RRow3388part1 : blocks chiPrefix (fun q => (q : Int)) 3388 3356 33 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3388 3356 33 32 66 (105) (5) (110)
    (by decide) (by decide) (by decide) (RRow3388part2) (by decide)
theorem RRow3388part0 : blocks chiPrefix (fun q => (q : Int)) 3388 3388 1 = (3769 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3388 3388 1 32 33 (3659) (110) (3769)
    (by decide) (by decide) (by decide) (RRow3388part1) (by decide)
theorem RRow3388 : checkR 3388 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3388part0]
  decide
theorem ARow3388part3 : blocks rTable aTable 3388 3292 179 = (1212 : Int) := by
  exact blocks_piece rTable aTable 3388 3292 179 18 3389 (1212) (0) (1212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3388 3274 3389 (by decide)) (by decide)
theorem ARow3388part2 : blocks rTable aTable 3388 3324 67 = (589 : Int) := by
  exact blocks_piece rTable aTable 3388 3324 67 32 179 (-623) (1212) (589)
    (by decide) (by decide) (by decide) (ARow3388part3) (by decide)
theorem ARow3388part1 : blocks rTable aTable 3388 3356 34 = (566 : Int) := by
  exact blocks_piece rTable aTable 3388 3356 34 32 67 (-23) (589) (566)
    (by decide) (by decide) (by decide) (ARow3388part2) (by decide)
theorem ARow3388part0 : blocks rTable aTable 3388 3388 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 3388 3388 2 32 34 (-457) (566) (109)
    (by decide) (by decide) (by decide) (ARow3388part1) (by decide)
theorem ARow3388 : checkA 3388 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3388 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3388part0]
  decide
theorem RRow3374part3 : blocks chiPrefix (fun q => (q : Int)) 3374 3278 169 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3374 3278 169 19 3375 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3374 3259 3375 (by decide)) (by decide)
theorem RRow3374part2 : blocks chiPrefix (fun q => (q : Int)) 3374 3310 65 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3374 3310 65 32 169 (34) (21) (55)
    (by decide) (by decide) (by decide) (RRow3374part3) (by decide)
theorem RRow3374part1 : blocks chiPrefix (fun q => (q : Int)) 3374 3342 33 = (109 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3374 3342 33 32 65 (54) (55) (109)
    (by decide) (by decide) (by decide) (RRow3374part2) (by decide)
theorem RRow3374part0 : blocks chiPrefix (fun q => (q : Int)) 3374 3374 1 = (3751 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3374 3374 1 32 33 (3642) (109) (3751)
    (by decide) (by decide) (by decide) (RRow3374part1) (by decide)
theorem RRow3374 : checkR 3374 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3374part0]
  decide
theorem ARow3374part3 : blocks rTable aTable 3374 3278 178 = (1200 : Int) := by
  exact blocks_piece rTable aTable 3374 3278 178 18 3375 (1200) (0) (1200)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3374 3260 3375 (by decide)) (by decide)
theorem ARow3374part2 : blocks rTable aTable 3374 3310 67 = (587 : Int) := by
  exact blocks_piece rTable aTable 3374 3310 67 32 178 (-613) (1200) (587)
    (by decide) (by decide) (by decide) (ARow3374part3) (by decide)
theorem ARow3374part1 : blocks rTable aTable 3374 3342 34 = (568 : Int) := by
  exact blocks_piece rTable aTable 3374 3342 34 32 67 (-19) (587) (568)
    (by decide) (by decide) (by decide) (ARow3374part2) (by decide)
theorem ARow3374part0 : blocks rTable aTable 3374 3374 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 3374 3374 2 32 34 (-461) (568) (107)
    (by decide) (by decide) (by decide) (ARow3374part1) (by decide)
theorem ARow3374 : checkA 3374 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3374 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3374part0]
  decide
theorem RRow3359part3 : blocks chiPrefix (fun q => (q : Int)) 3359 3263 177 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3359 3263 177 18 3360 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3359 3245 3360 (by decide)) (by decide)
theorem RRow3359part2 : blocks chiPrefix (fun q => (q : Int)) 3359 3295 66 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3359 3295 66 32 177 (-21) (8) (-13)
    (by decide) (by decide) (by decide) (RRow3359part3) (by decide)
theorem RRow3359part1 : blocks chiPrefix (fun q => (q : Int)) 3359 3327 33 = (87 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3359 3327 33 32 66 (100) (-13) (87)
    (by decide) (by decide) (by decide) (RRow3359part2) (by decide)
theorem RRow3359part0 : blocks chiPrefix (fun q => (q : Int)) 3359 3359 1 = (3715 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3359 3359 1 32 33 (3628) (87) (3715)
    (by decide) (by decide) (by decide) (RRow3359part1) (by decide)
theorem RRow3359 : checkR 3359 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3359part0]
  decide
theorem ARow3359part3 : blocks rTable aTable 3359 3263 187 = (1239 : Int) := by
  exact blocks_piece rTable aTable 3359 3263 187 17 3360 (1239) (0) (1239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3359 3246 3360 (by decide)) (by decide)
theorem ARow3359part2 : blocks rTable aTable 3359 3295 68 = (590 : Int) := by
  exact blocks_piece rTable aTable 3359 3295 68 32 187 (-649) (1239) (590)
    (by decide) (by decide) (by decide) (ARow3359part3) (by decide)
theorem ARow3359part1 : blocks rTable aTable 3359 3327 34 = (567 : Int) := by
  exact blocks_piece rTable aTable 3359 3327 34 32 68 (-23) (590) (567)
    (by decide) (by decide) (by decide) (ARow3359part2) (by decide)
theorem ARow3359part0 : blocks rTable aTable 3359 3359 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 3359 3359 2 32 34 (-480) (567) (87)
    (by decide) (by decide) (by decide) (ARow3359part1) (by decide)
theorem ARow3359 : checkA 3359 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3359 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3359part0]
  decide
theorem RRow3345part3 : blocks chiPrefix (fun q => (q : Int)) 3345 3249 177 = (19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3345 3249 177 18 3346 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3345 3231 3346 (by decide)) (by decide)
theorem RRow3345part2 : blocks chiPrefix (fun q => (q : Int)) 3345 3281 66 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3345 3281 66 32 177 (-23) (19) (-4)
    (by decide) (by decide) (by decide) (RRow3345part3) (by decide)
theorem RRow3345part1 : blocks chiPrefix (fun q => (q : Int)) 3345 3313 33 = (98 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3345 3313 33 32 66 (102) (-4) (98)
    (by decide) (by decide) (by decide) (RRow3345part2) (by decide)
theorem RRow3345part0 : blocks chiPrefix (fun q => (q : Int)) 3345 3345 1 = (3709 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3345 3345 1 32 33 (3611) (98) (3709)
    (by decide) (by decide) (by decide) (RRow3345part1) (by decide)
theorem RRow3345 : checkR 3345 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3345part0]
  decide
theorem ARow3345part3 : blocks rTable aTable 3345 3249 186 = (1237 : Int) := by
  exact blocks_piece rTable aTable 3345 3249 186 17 3346 (1237) (0) (1237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3345 3232 3346 (by decide)) (by decide)
theorem ARow3345part2 : blocks rTable aTable 3345 3281 67 = (576 : Int) := by
  exact blocks_piece rTable aTable 3345 3281 67 32 186 (-661) (1237) (576)
    (by decide) (by decide) (by decide) (ARow3345part3) (by decide)
theorem ARow3345part1 : blocks rTable aTable 3345 3313 34 = (567 : Int) := by
  exact blocks_piece rTable aTable 3345 3313 34 32 67 (-9) (576) (567)
    (by decide) (by decide) (by decide) (ARow3345part2) (by decide)
theorem ARow3345part0 : blocks rTable aTable 3345 3345 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 3345 3345 2 32 34 (-482) (567) (85)
    (by decide) (by decide) (by decide) (ARow3345part1) (by decide)
theorem ARow3345 : checkA 3345 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3345 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3345part0]
  decide
theorem RRow3330part3 : blocks chiPrefix (fun q => (q : Int)) 3330 3234 176 = (17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3330 3234 176 18 3331 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3330 3216 3331 (by decide)) (by decide)
theorem RRow3330part2 : blocks chiPrefix (fun q => (q : Int)) 3330 3266 66 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3330 3266 66 32 176 (-21) (17) (-4)
    (by decide) (by decide) (by decide) (RRow3330part3) (by decide)
theorem RRow3330part1 : blocks chiPrefix (fun q => (q : Int)) 3330 3298 33 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3330 3298 33 32 66 (103) (-4) (99)
    (by decide) (by decide) (by decide) (RRow3330part2) (by decide)
theorem RRow3330part0 : blocks chiPrefix (fun q => (q : Int)) 3330 3330 1 = (3695 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3330 3330 1 32 33 (3596) (99) (3695)
    (by decide) (by decide) (by decide) (RRow3330part1) (by decide)
theorem RRow3330 : checkR 3330 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3330part0]
  decide
theorem ARow3330part3 : blocks rTable aTable 3330 3234 186 = (1239 : Int) := by
  exact blocks_piece rTable aTable 3330 3234 186 17 3331 (1239) (0) (1239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3330 3217 3331 (by decide)) (by decide)
theorem ARow3330part2 : blocks rTable aTable 3330 3266 67 = (574 : Int) := by
  exact blocks_piece rTable aTable 3330 3266 67 32 186 (-665) (1239) (574)
    (by decide) (by decide) (by decide) (ARow3330part3) (by decide)
theorem ARow3330part1 : blocks rTable aTable 3330 3298 34 = (565 : Int) := by
  exact blocks_piece rTable aTable 3330 3298 34 32 67 (-9) (574) (565)
    (by decide) (by decide) (by decide) (ARow3330part2) (by decide)
theorem ARow3330part0 : blocks rTable aTable 3330 3330 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 3330 3330 2 32 34 (-478) (565) (87)
    (by decide) (by decide) (by decide) (ARow3330part1) (by decide)
theorem ARow3330 : checkA 3330 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3330 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3330part0]
  decide
theorem RRow3316part3 : blocks chiPrefix (fun q => (q : Int)) 3316 3220 175 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3316 3220 175 18 3317 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3316 3202 3317 (by decide)) (by decide)
theorem RRow3316part2 : blocks chiPrefix (fun q => (q : Int)) 3316 3252 66 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3316 3252 66 32 175 (-1) (-1) (-2)
    (by decide) (by decide) (by decide) (RRow3316part3) (by decide)
theorem RRow3316part1 : blocks chiPrefix (fun q => (q : Int)) 3316 3284 33 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3316 3284 33 32 66 (103) (-2) (101)
    (by decide) (by decide) (by decide) (RRow3316part2) (by decide)
theorem RRow3316part0 : blocks chiPrefix (fun q => (q : Int)) 3316 3316 1 = (3681 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3316 3316 1 32 33 (3580) (101) (3681)
    (by decide) (by decide) (by decide) (RRow3316part1) (by decide)
theorem RRow3316 : checkR 3316 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3316part0]
  decide
theorem ARow3316part3 : blocks rTable aTable 3316 3220 185 = (1223 : Int) := by
  exact blocks_piece rTable aTable 3316 3220 185 17 3317 (1223) (0) (1223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3316 3203 3317 (by decide)) (by decide)
theorem ARow3316part2 : blocks rTable aTable 3316 3252 67 = (584 : Int) := by
  exact blocks_piece rTable aTable 3316 3252 67 32 185 (-639) (1223) (584)
    (by decide) (by decide) (by decide) (ARow3316part3) (by decide)
theorem ARow3316part1 : blocks rTable aTable 3316 3284 34 = (565 : Int) := by
  exact blocks_piece rTable aTable 3316 3284 34 32 67 (-19) (584) (565)
    (by decide) (by decide) (by decide) (ARow3316part2) (by decide)
theorem ARow3316part0 : blocks rTable aTable 3316 3316 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 3316 3316 2 32 34 (-492) (565) (73)
    (by decide) (by decide) (by decide) (ARow3316part1) (by decide)
theorem ARow3316 : checkA 3316 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3316 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3316part0]
  decide
theorem RRow3302part3 : blocks chiPrefix (fun q => (q : Int)) 3302 3206 184 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3302 3206 184 17 3303 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3302 3189 3303 (by decide)) (by decide)
theorem RRow3302part2 : blocks chiPrefix (fun q => (q : Int)) 3302 3238 67 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3302 3238 67 32 184 (-15) (24) (9)
    (by decide) (by decide) (by decide) (RRow3302part3) (by decide)
theorem RRow3302part1 : blocks chiPrefix (fun q => (q : Int)) 3302 3270 33 = (108 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3302 3270 33 32 67 (99) (9) (108)
    (by decide) (by decide) (by decide) (RRow3302part2) (by decide)
theorem RRow3302part0 : blocks chiPrefix (fun q => (q : Int)) 3302 3302 1 = (3673 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3302 3302 1 32 33 (3565) (108) (3673)
    (by decide) (by decide) (by decide) (RRow3302part1) (by decide)
theorem RRow3302 : checkR 3302 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3302part0]
  decide
theorem ARow3302part3 : blocks rTable aTable 3302 3206 195 = (1237 : Int) := by
  exact blocks_piece rTable aTable 3302 3206 195 16 3303 (1237) (0) (1237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3302 3190 3303 (by decide)) (by decide)
theorem ARow3302part2 : blocks rTable aTable 3302 3238 68 = (592 : Int) := by
  exact blocks_piece rTable aTable 3302 3238 68 32 195 (-645) (1237) (592)
    (by decide) (by decide) (by decide) (ARow3302part3) (by decide)
theorem ARow3302part1 : blocks rTable aTable 3302 3270 34 = (559 : Int) := by
  exact blocks_piece rTable aTable 3302 3270 34 32 68 (-33) (592) (559)
    (by decide) (by decide) (by decide) (ARow3302part2) (by decide)
theorem ARow3302part0 : blocks rTable aTable 3302 3302 2 = (69 : Int) := by
  exact blocks_piece rTable aTable 3302 3302 2 32 34 (-490) (559) (69)
    (by decide) (by decide) (by decide) (ARow3302part1) (by decide)
theorem ARow3302 : checkA 3302 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3302 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3302part0]
  decide
theorem RRow3288part3 : blocks chiPrefix (fun q => (q : Int)) 3288 3192 183 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3288 3192 183 17 3289 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3288 3175 3289 (by decide)) (by decide)
theorem RRow3288part2 : blocks chiPrefix (fun q => (q : Int)) 3288 3224 66 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3288 3224 66 32 183 (5) (2) (7)
    (by decide) (by decide) (by decide) (RRow3288part3) (by decide)
theorem RRow3288part1 : blocks chiPrefix (fun q => (q : Int)) 3288 3256 33 = (108 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3288 3256 33 32 66 (101) (7) (108)
    (by decide) (by decide) (by decide) (RRow3288part2) (by decide)
theorem RRow3288part0 : blocks chiPrefix (fun q => (q : Int)) 3288 3288 1 = (3659 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3288 3288 1 32 33 (3551) (108) (3659)
    (by decide) (by decide) (by decide) (RRow3288part1) (by decide)
theorem RRow3288 : checkR 3288 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3288part0]
  decide
theorem ARow3288part3 : blocks rTable aTable 3288 3192 194 = (1239 : Int) := by
  exact blocks_piece rTable aTable 3288 3192 194 16 3289 (1239) (0) (1239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3288 3176 3289 (by decide)) (by decide)
theorem ARow3288part2 : blocks rTable aTable 3288 3224 68 = (594 : Int) := by
  exact blocks_piece rTable aTable 3288 3224 68 32 194 (-645) (1239) (594)
    (by decide) (by decide) (by decide) (ARow3288part3) (by decide)
theorem ARow3288part1 : blocks rTable aTable 3288 3256 34 = (561 : Int) := by
  exact blocks_piece rTable aTable 3288 3256 34 32 68 (-33) (594) (561)
    (by decide) (by decide) (by decide) (ARow3288part2) (by decide)
theorem ARow3288part0 : blocks rTable aTable 3288 3288 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 3288 3288 2 32 34 (-498) (561) (63)
    (by decide) (by decide) (by decide) (ARow3288part1) (by decide)
theorem ARow3288 : checkA 3288 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3288 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3288part0]
  decide
theorem RRow3274part3 : blocks chiPrefix (fun q => (q : Int)) 3274 3178 182 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3274 3178 182 17 3275 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3274 3161 3275 (by decide)) (by decide)
theorem RRow3274part2 : blocks chiPrefix (fun q => (q : Int)) 3274 3210 66 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3274 3210 66 32 182 (2) (2) (4)
    (by decide) (by decide) (by decide) (RRow3274part3) (by decide)
theorem RRow3274part1 : blocks chiPrefix (fun q => (q : Int)) 3274 3242 33 = (107 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3274 3242 33 32 66 (103) (4) (107)
    (by decide) (by decide) (by decide) (RRow3274part2) (by decide)
theorem RRow3274part0 : blocks chiPrefix (fun q => (q : Int)) 3274 3274 1 = (3643 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3274 3274 1 32 33 (3536) (107) (3643)
    (by decide) (by decide) (by decide) (RRow3274part1) (by decide)
theorem RRow3274 : checkR 3274 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3274part0]
  decide
theorem ARow3274part3 : blocks rTable aTable 3274 3178 193 = (1235 : Int) := by
  exact blocks_piece rTable aTable 3274 3178 193 16 3275 (1235) (0) (1235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3274 3162 3275 (by decide)) (by decide)
theorem ARow3274part2 : blocks rTable aTable 3274 3210 67 = (580 : Int) := by
  exact blocks_piece rTable aTable 3274 3210 67 32 193 (-655) (1235) (580)
    (by decide) (by decide) (by decide) (ARow3274part3) (by decide)
theorem ARow3274part1 : blocks rTable aTable 3274 3242 34 = (563 : Int) := by
  exact blocks_piece rTable aTable 3274 3242 34 32 67 (-17) (580) (563)
    (by decide) (by decide) (by decide) (ARow3274part2) (by decide)
theorem ARow3274part0 : blocks rTable aTable 3274 3274 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 3274 3274 2 32 34 (-500) (563) (63)
    (by decide) (by decide) (by decide) (ARow3274part1) (by decide)
theorem ARow3274 : checkA 3274 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3274 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3274part0]
  decide
theorem RRow3261part3 : blocks chiPrefix (fun q => (q : Int)) 3261 3165 182 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3261 3165 182 17 3262 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3261 3148 3262 (by decide)) (by decide)
theorem RRow3261part2 : blocks chiPrefix (fun q => (q : Int)) 3261 3197 66 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3261 3197 66 32 182 (2) (-6) (-4)
    (by decide) (by decide) (by decide) (RRow3261part3) (by decide)
theorem RRow3261part1 : blocks chiPrefix (fun q => (q : Int)) 3261 3229 33 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3261 3229 33 32 66 (100) (-4) (96)
    (by decide) (by decide) (by decide) (RRow3261part2) (by decide)
theorem RRow3261part0 : blocks chiPrefix (fun q => (q : Int)) 3261 3261 1 = (3617 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3261 3261 1 32 33 (3521) (96) (3617)
    (by decide) (by decide) (by decide) (RRow3261part1) (by decide)
theorem RRow3261 : checkR 3261 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3261part0]
  decide
theorem ARow3261part3 : blocks rTable aTable 3261 3165 192 = (1235 : Int) := by
  exact blocks_piece rTable aTable 3261 3165 192 16 3262 (1235) (0) (1235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3261 3149 3262 (by decide)) (by decide)
theorem ARow3261part2 : blocks rTable aTable 3261 3197 67 = (576 : Int) := by
  exact blocks_piece rTable aTable 3261 3197 67 32 192 (-659) (1235) (576)
    (by decide) (by decide) (by decide) (ARow3261part3) (by decide)
theorem ARow3261part1 : blocks rTable aTable 3261 3229 34 = (551 : Int) := by
  exact blocks_piece rTable aTable 3261 3229 34 32 67 (-25) (576) (551)
    (by decide) (by decide) (by decide) (ARow3261part2) (by decide)
theorem ARow3261part0 : blocks rTable aTable 3261 3261 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 3261 3261 2 32 34 (-486) (551) (65)
    (by decide) (by decide) (by decide) (ARow3261part1) (by decide)
theorem ARow3261 : checkA 3261 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3261 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3261part0]
  decide
theorem RRow3247part3 : blocks chiPrefix (fun q => (q : Int)) 3247 3151 192 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3247 3151 192 16 3248 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3247 3135 3248 (by decide)) (by decide)
theorem RRow3247part2 : blocks chiPrefix (fun q => (q : Int)) 3247 3183 67 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3247 3183 67 32 192 (-16) (11) (-5)
    (by decide) (by decide) (by decide) (RRow3247part3) (by decide)
theorem RRow3247part1 : blocks chiPrefix (fun q => (q : Int)) 3247 3215 33 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3247 3215 33 32 67 (98) (-5) (93)
    (by decide) (by decide) (by decide) (RRow3247part2) (by decide)
theorem RRow3247part0 : blocks chiPrefix (fun q => (q : Int)) 3247 3247 1 = (3600 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3247 3247 1 32 33 (3507) (93) (3600)
    (by decide) (by decide) (by decide) (RRow3247part1) (by decide)
theorem RRow3247 : checkR 3247 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3247part0]
  decide
theorem ARow3247part3 : blocks rTable aTable 3247 3151 203 = (1223 : Int) := by
  exact blocks_piece rTable aTable 3247 3151 203 15 3248 (1223) (0) (1223)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3247 3136 3248 (by decide)) (by decide)
theorem ARow3247part2 : blocks rTable aTable 3247 3183 68 = (588 : Int) := by
  exact blocks_piece rTable aTable 3247 3183 68 32 203 (-635) (1223) (588)
    (by decide) (by decide) (by decide) (ARow3247part3) (by decide)
theorem ARow3247part1 : blocks rTable aTable 3247 3215 34 = (535 : Int) := by
  exact blocks_piece rTable aTable 3247 3215 34 32 68 (-53) (588) (535)
    (by decide) (by decide) (by decide) (ARow3247part2) (by decide)
theorem ARow3247part0 : blocks rTable aTable 3247 3247 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 3247 3247 2 32 34 (-469) (535) (66)
    (by decide) (by decide) (by decide) (ARow3247part1) (by decide)
theorem ARow3247 : checkA 3247 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3247 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3247part0]
  decide
theorem RHigh14single0 : (List.range' 225 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3464 && true) = true
  simp only [RRow3464, Bool.true_and]
theorem RHigh14prefix0 : (List.range' 225 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh14single0
theorem RHigh14single1 : (List.range' 226 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3448 && true) = true
  simp only [RRow3448, Bool.true_and]
theorem RHigh14prefix1 : (List.range' 225 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 1 1 RHigh14prefix0 RHigh14single1
theorem RHigh14single2 : (List.range' 227 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3433 && true) = true
  simp only [RRow3433, Bool.true_and]
theorem RHigh14prefix2 : (List.range' 225 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 2 1 RHigh14prefix1 RHigh14single2
theorem RHigh14single3 : (List.range' 228 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3418 && true) = true
  simp only [RRow3418, Bool.true_and]
theorem RHigh14prefix3 : (List.range' 225 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 3 1 RHigh14prefix2 RHigh14single3
theorem RHigh14single4 : (List.range' 229 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3403 && true) = true
  simp only [RRow3403, Bool.true_and]
theorem RHigh14prefix4 : (List.range' 225 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 4 1 RHigh14prefix3 RHigh14single4
theorem RHigh14single5 : (List.range' 230 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3388 && true) = true
  simp only [RRow3388, Bool.true_and]
theorem RHigh14prefix5 : (List.range' 225 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 5 1 RHigh14prefix4 RHigh14single5
theorem RHigh14single6 : (List.range' 231 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3374 && true) = true
  simp only [RRow3374, Bool.true_and]
theorem RHigh14prefix6 : (List.range' 225 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 6 1 RHigh14prefix5 RHigh14single6
theorem RHigh14single7 : (List.range' 232 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3359 && true) = true
  simp only [RRow3359, Bool.true_and]
theorem RHigh14prefix7 : (List.range' 225 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 7 1 RHigh14prefix6 RHigh14single7
theorem RHigh14single8 : (List.range' 233 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3345 && true) = true
  simp only [RRow3345, Bool.true_and]
theorem RHigh14prefix8 : (List.range' 225 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 8 1 RHigh14prefix7 RHigh14single8
theorem RHigh14single9 : (List.range' 234 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3330 && true) = true
  simp only [RRow3330, Bool.true_and]
theorem RHigh14prefix9 : (List.range' 225 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 9 1 RHigh14prefix8 RHigh14single9
theorem RHigh14single10 : (List.range' 235 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3316 && true) = true
  simp only [RRow3316, Bool.true_and]
theorem RHigh14prefix10 : (List.range' 225 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 10 1 RHigh14prefix9 RHigh14single10
theorem RHigh14single11 : (List.range' 236 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3302 && true) = true
  simp only [RRow3302, Bool.true_and]
theorem RHigh14prefix11 : (List.range' 225 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 11 1 RHigh14prefix10 RHigh14single11
theorem RHigh14single12 : (List.range' 237 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3288 && true) = true
  simp only [RRow3288, Bool.true_and]
theorem RHigh14prefix12 : (List.range' 225 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 12 1 RHigh14prefix11 RHigh14single12
theorem RHigh14single13 : (List.range' 238 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3274 && true) = true
  simp only [RRow3274, Bool.true_and]
theorem RHigh14prefix13 : (List.range' 225 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 13 1 RHigh14prefix12 RHigh14single13
theorem RHigh14single14 : (List.range' 239 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3261 && true) = true
  simp only [RRow3261, Bool.true_and]
theorem RHigh14prefix14 : (List.range' 225 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 14 1 RHigh14prefix13 RHigh14single14
theorem RHigh14single15 : (List.range' 240 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3247 && true) = true
  simp only [RRow3247, Bool.true_and]
theorem RHigh14prefix15 : (List.range' 225 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 225 15 1 RHigh14prefix14 RHigh14single15
theorem RHigh14 : (List.range' 225 16).all (fun k => checkR (limit/k)) = true := RHigh14prefix15
theorem AHigh14single0 : (List.range' 225 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3464 && true) = true
  simp only [ARow3464, Bool.true_and]
theorem AHigh14prefix0 : (List.range' 225 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh14single0
theorem AHigh14single1 : (List.range' 226 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3448 && true) = true
  simp only [ARow3448, Bool.true_and]
theorem AHigh14prefix1 : (List.range' 225 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 1 1 AHigh14prefix0 AHigh14single1
theorem AHigh14single2 : (List.range' 227 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3433 && true) = true
  simp only [ARow3433, Bool.true_and]
theorem AHigh14prefix2 : (List.range' 225 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 2 1 AHigh14prefix1 AHigh14single2
theorem AHigh14single3 : (List.range' 228 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3418 && true) = true
  simp only [ARow3418, Bool.true_and]
theorem AHigh14prefix3 : (List.range' 225 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 3 1 AHigh14prefix2 AHigh14single3
theorem AHigh14single4 : (List.range' 229 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3403 && true) = true
  simp only [ARow3403, Bool.true_and]
theorem AHigh14prefix4 : (List.range' 225 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 4 1 AHigh14prefix3 AHigh14single4
theorem AHigh14single5 : (List.range' 230 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3388 && true) = true
  simp only [ARow3388, Bool.true_and]
theorem AHigh14prefix5 : (List.range' 225 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 5 1 AHigh14prefix4 AHigh14single5
theorem AHigh14single6 : (List.range' 231 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3374 && true) = true
  simp only [ARow3374, Bool.true_and]
theorem AHigh14prefix6 : (List.range' 225 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 6 1 AHigh14prefix5 AHigh14single6
theorem AHigh14single7 : (List.range' 232 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3359 && true) = true
  simp only [ARow3359, Bool.true_and]
theorem AHigh14prefix7 : (List.range' 225 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 7 1 AHigh14prefix6 AHigh14single7
theorem AHigh14single8 : (List.range' 233 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3345 && true) = true
  simp only [ARow3345, Bool.true_and]
theorem AHigh14prefix8 : (List.range' 225 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 8 1 AHigh14prefix7 AHigh14single8
theorem AHigh14single9 : (List.range' 234 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3330 && true) = true
  simp only [ARow3330, Bool.true_and]
theorem AHigh14prefix9 : (List.range' 225 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 9 1 AHigh14prefix8 AHigh14single9
theorem AHigh14single10 : (List.range' 235 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3316 && true) = true
  simp only [ARow3316, Bool.true_and]
theorem AHigh14prefix10 : (List.range' 225 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 10 1 AHigh14prefix9 AHigh14single10
theorem AHigh14single11 : (List.range' 236 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3302 && true) = true
  simp only [ARow3302, Bool.true_and]
theorem AHigh14prefix11 : (List.range' 225 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 11 1 AHigh14prefix10 AHigh14single11
theorem AHigh14single12 : (List.range' 237 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3288 && true) = true
  simp only [ARow3288, Bool.true_and]
theorem AHigh14prefix12 : (List.range' 225 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 12 1 AHigh14prefix11 AHigh14single12
theorem AHigh14single13 : (List.range' 238 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3274 && true) = true
  simp only [ARow3274, Bool.true_and]
theorem AHigh14prefix13 : (List.range' 225 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 13 1 AHigh14prefix12 AHigh14single13
theorem AHigh14single14 : (List.range' 239 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3261 && true) = true
  simp only [ARow3261, Bool.true_and]
theorem AHigh14prefix14 : (List.range' 225 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 14 1 AHigh14prefix13 AHigh14single14
theorem AHigh14single15 : (List.range' 240 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3247 && true) = true
  simp only [ARow3247, Bool.true_and]
theorem AHigh14prefix15 : (List.range' 225 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 225 15 1 AHigh14prefix14 AHigh14single15
theorem AHigh14 : (List.range' 225 16).all (fun k => checkA (limit/k)) = true := AHigh14prefix15
end SunIdealNumeric

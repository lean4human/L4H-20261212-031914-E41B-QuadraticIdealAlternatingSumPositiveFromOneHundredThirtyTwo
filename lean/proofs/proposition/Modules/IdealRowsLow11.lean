import IdealNumericParts
namespace SunIdealNumeric
theorem RRow352part1 : blocks chiPrefix (fun q => (q : Int)) 352 320 71 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 352 320 71 4 353 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 352 316 353 (by decide)) (by decide)
theorem RRow352part0 : blocks chiPrefix (fun q => (q : Int)) 352 352 1 = (389 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 352 352 1 32 71 (392) (-3) (389)
    (by decide) (by decide) (by decide) (RRow352part1) (by decide)
theorem RRow352 : checkR 352 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow352part0]
  decide
theorem ARow352part1 : blocks rTable aTable 352 320 89 = (133 : Int) := by
  exact blocks_piece rTable aTable 352 320 89 3 353 (133) (0) (133)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 352 317 353 (by decide)) (by decide)
theorem ARow352part0 : blocks rTable aTable 352 352 2 = (2 : Int) := by
  exact blocks_piece rTable aTable 352 352 2 32 89 (-131) (133) (2)
    (by decide) (by decide) (by decide) (ARow352part1) (by decide)
theorem ARow352 : checkA 352 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (352 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow352part0]
  decide
theorem RRow353part1 : blocks chiPrefix (fun q => (q : Int)) 353 321 71 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 353 321 71 4 354 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 353 317 354 (by decide)) (by decide)
theorem RRow353part0 : blocks chiPrefix (fun q => (q : Int)) 353 353 1 = (391 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 353 353 1 32 71 (393) (-2) (391)
    (by decide) (by decide) (by decide) (RRow353part1) (by decide)
theorem RRow353 : checkR 353 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow353part0]
  decide
theorem ARow353part1 : blocks rTable aTable 353 321 89 = (135 : Int) := by
  exact blocks_piece rTable aTable 353 321 89 3 354 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 353 318 354 (by decide)) (by decide)
theorem ARow353part0 : blocks rTable aTable 353 353 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 353 353 2 32 89 (-131) (135) (4)
    (by decide) (by decide) (by decide) (ARow353part1) (by decide)
theorem ARow353 : checkA 353 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (353 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow353part0]
  decide
theorem RRow354part1 : blocks chiPrefix (fun q => (q : Int)) 354 322 71 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 354 322 71 4 355 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 354 318 355 (by decide)) (by decide)
theorem RRow354part0 : blocks chiPrefix (fun q => (q : Int)) 354 354 1 = (395 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 354 354 1 32 71 (396) (-1) (395)
    (by decide) (by decide) (by decide) (RRow354part1) (by decide)
theorem RRow354 : checkR 354 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow354part0]
  decide
theorem ARow354part1 : blocks rTable aTable 354 322 89 = (131 : Int) := by
  exact blocks_piece rTable aTable 354 322 89 3 355 (131) (0) (131)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 354 319 355 (by decide)) (by decide)
theorem ARow354part0 : blocks rTable aTable 354 354 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 354 354 2 32 89 (-123) (131) (8)
    (by decide) (by decide) (by decide) (ARow354part1) (by decide)
theorem ARow354 : checkA 354 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (354 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow354part0]
  decide
theorem RRow355part1 : blocks chiPrefix (fun q => (q : Int)) 355 323 72 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 355 323 72 4 356 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 355 319 356 (by decide)) (by decide)
theorem RRow355part0 : blocks chiPrefix (fun q => (q : Int)) 355 355 1 = (395 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 355 355 1 32 72 (391) (4) (395)
    (by decide) (by decide) (by decide) (RRow355part1) (by decide)
theorem RRow355 : checkR 355 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow355part0]
  decide
theorem ARow355part1 : blocks rTable aTable 355 323 89 = (131 : Int) := by
  exact blocks_piece rTable aTable 355 323 89 3 356 (131) (0) (131)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 355 320 356 (by decide)) (by decide)
theorem ARow355part0 : blocks rTable aTable 355 355 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 355 355 2 32 89 (-123) (131) (8)
    (by decide) (by decide) (by decide) (ARow355part1) (by decide)
theorem ARow355 : checkA 355 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (355 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow355part0]
  decide
theorem RRow356part1 : blocks chiPrefix (fun q => (q : Int)) 356 324 72 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 356 324 72 4 357 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 356 320 357 (by decide)) (by decide)
theorem RRow356part0 : blocks chiPrefix (fun q => (q : Int)) 356 356 1 = (397 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 356 356 1 32 72 (392) (5) (397)
    (by decide) (by decide) (by decide) (RRow356part1) (by decide)
theorem RRow356 : checkR 356 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow356part0]
  decide
theorem ARow356part1 : blocks rTable aTable 356 324 90 = (135 : Int) := by
  exact blocks_piece rTable aTable 356 324 90 3 357 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 356 321 357 (by decide)) (by decide)
theorem ARow356part0 : blocks rTable aTable 356 356 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 356 356 2 32 90 (-125) (135) (10)
    (by decide) (by decide) (by decide) (ARow356part1) (by decide)
theorem ARow356 : checkA 356 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (356 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow356part0]
  decide
theorem RRow357part1 : blocks chiPrefix (fun q => (q : Int)) 357 325 72 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 357 325 72 4 358 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 357 321 358 (by decide)) (by decide)
theorem RRow357part0 : blocks chiPrefix (fun q => (q : Int)) 357 357 1 = (397 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 357 357 1 32 72 (394) (3) (397)
    (by decide) (by decide) (by decide) (RRow357part1) (by decide)
theorem RRow357 : checkR 357 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow357part0]
  decide
theorem ARow357part1 : blocks rTable aTable 357 325 90 = (135 : Int) := by
  exact blocks_piece rTable aTable 357 325 90 3 358 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 357 322 358 (by decide)) (by decide)
theorem ARow357part0 : blocks rTable aTable 357 357 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 357 357 2 32 90 (-125) (135) (10)
    (by decide) (by decide) (by decide) (ARow357part1) (by decide)
theorem ARow357 : checkA 357 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (357 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow357part0]
  decide
theorem RRow358part1 : blocks chiPrefix (fun q => (q : Int)) 358 326 72 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 358 326 72 4 359 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 358 322 359 (by decide)) (by decide)
theorem RRow358part0 : blocks chiPrefix (fun q => (q : Int)) 358 358 1 = (399 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 358 358 1 32 72 (395) (4) (399)
    (by decide) (by decide) (by decide) (RRow358part1) (by decide)
theorem RRow358 : checkR 358 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow358part0]
  decide
theorem ARow358part1 : blocks rTable aTable 358 326 90 = (135 : Int) := by
  exact blocks_piece rTable aTable 358 326 90 3 359 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 358 323 359 (by decide)) (by decide)
theorem ARow358part0 : blocks rTable aTable 358 358 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 358 358 2 32 90 (-127) (135) (8)
    (by decide) (by decide) (by decide) (ARow358part1) (by decide)
theorem ARow358 : checkA 358 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (358 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow358part0]
  decide
theorem RRow359part1 : blocks chiPrefix (fun q => (q : Int)) 359 327 72 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 359 327 72 4 360 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 359 323 360 (by decide)) (by decide)
theorem RRow359part0 : blocks chiPrefix (fun q => (q : Int)) 359 359 1 = (399 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 359 359 1 32 72 (396) (3) (399)
    (by decide) (by decide) (by decide) (RRow359part1) (by decide)
theorem RRow359 : checkR 359 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow359part0]
  decide
theorem ARow359part1 : blocks rTable aTable 359 327 90 = (135 : Int) := by
  exact blocks_piece rTable aTable 359 327 90 3 360 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 359 324 360 (by decide)) (by decide)
theorem ARow359part0 : blocks rTable aTable 359 359 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 359 359 2 32 90 (-127) (135) (8)
    (by decide) (by decide) (by decide) (ARow359part1) (by decide)
theorem ARow359 : checkA 359 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (359 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow359part0]
  decide
theorem RRow360part1 : blocks chiPrefix (fun q => (q : Int)) 360 328 73 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 360 328 73 4 361 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 360 324 361 (by decide)) (by decide)
theorem RRow360part0 : blocks chiPrefix (fun q => (q : Int)) 360 360 1 = (399 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 360 360 1 32 73 (396) (3) (399)
    (by decide) (by decide) (by decide) (RRow360part1) (by decide)
theorem RRow360 : checkR 360 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow360part0]
  decide
theorem ARow360part1 : blocks rTable aTable 360 328 91 = (135 : Int) := by
  exact blocks_piece rTable aTable 360 328 91 3 361 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 360 325 361 (by decide)) (by decide)
theorem ARow360part0 : blocks rTable aTable 360 360 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 360 360 2 32 91 (-127) (135) (8)
    (by decide) (by decide) (by decide) (ARow360part1) (by decide)
theorem ARow360 : checkA 360 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (360 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow360part0]
  decide
theorem RRow361part1 : blocks chiPrefix (fun q => (q : Int)) 361 329 61 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 361 329 61 5 362 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 361 324 362 (by decide)) (by decide)
theorem RRow361part0 : blocks chiPrefix (fun q => (q : Int)) 361 361 1 = (402 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 361 361 1 32 61 (408) (-6) (402)
    (by decide) (by decide) (by decide) (RRow361part1) (by decide)
theorem RRow361 : checkR 361 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow361part0]
  decide
theorem ARow361part1 : blocks rTable aTable 361 329 73 = (117 : Int) := by
  exact blocks_piece rTable aTable 361 329 73 4 362 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 361 325 362 (by decide)) (by decide)
theorem ARow361part0 : blocks rTable aTable 361 361 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 361 361 2 32 73 (-110) (117) (7)
    (by decide) (by decide) (by decide) (ARow361part1) (by decide)
theorem ARow361 : checkA 361 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (361 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow361part0]
  decide
theorem RRow362part1 : blocks chiPrefix (fun q => (q : Int)) 362 330 61 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 362 330 61 5 363 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 362 325 363 (by decide)) (by decide)
theorem RRow362part0 : blocks chiPrefix (fun q => (q : Int)) 362 362 1 = (402 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 362 362 1 32 61 (409) (-7) (402)
    (by decide) (by decide) (by decide) (RRow362part1) (by decide)
theorem RRow362 : checkR 362 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow362part0]
  decide
theorem ARow362part1 : blocks rTable aTable 362 330 73 = (117 : Int) := by
  exact blocks_piece rTable aTable 362 330 73 4 363 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 362 326 363 (by decide)) (by decide)
theorem ARow362part0 : blocks rTable aTable 362 362 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 362 362 2 32 73 (-110) (117) (7)
    (by decide) (by decide) (by decide) (ARow362part1) (by decide)
theorem ARow362 : checkA 362 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (362 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow362part0]
  decide
theorem RRow363part1 : blocks chiPrefix (fun q => (q : Int)) 363 331 61 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 363 331 61 5 364 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 363 326 364 (by decide)) (by decide)
theorem RRow363part0 : blocks chiPrefix (fun q => (q : Int)) 363 363 1 = (408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 363 363 1 32 61 (413) (-5) (408)
    (by decide) (by decide) (by decide) (RRow363part1) (by decide)
theorem RRow363 : checkR 363 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow363part0]
  decide
theorem ARow363part1 : blocks rTable aTable 363 331 73 = (117 : Int) := by
  exact blocks_piece rTable aTable 363 331 73 4 364 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 363 327 364 (by decide)) (by decide)
theorem ARow363part0 : blocks rTable aTable 363 363 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 363 363 2 32 73 (-104) (117) (13)
    (by decide) (by decide) (by decide) (ARow363part1) (by decide)
theorem ARow363 : checkA 363 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (363 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow363part0]
  decide
theorem RRow364part1 : blocks chiPrefix (fun q => (q : Int)) 364 332 61 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 364 332 61 5 365 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 364 327 365 (by decide)) (by decide)
theorem RRow364part0 : blocks chiPrefix (fun q => (q : Int)) 364 364 1 = (408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 364 364 1 32 61 (412) (-4) (408)
    (by decide) (by decide) (by decide) (RRow364part1) (by decide)
theorem RRow364 : checkR 364 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow364part0]
  decide
theorem ARow364part1 : blocks rTable aTable 364 332 73 = (117 : Int) := by
  exact blocks_piece rTable aTable 364 332 73 4 365 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 364 328 365 (by decide)) (by decide)
theorem ARow364part0 : blocks rTable aTable 364 364 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 364 364 2 32 73 (-104) (117) (13)
    (by decide) (by decide) (by decide) (ARow364part1) (by decide)
theorem ARow364 : checkA 364 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (364 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow364part0]
  decide
theorem RRow365part1 : blocks chiPrefix (fun q => (q : Int)) 365 333 61 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 365 333 61 5 366 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 365 328 366 (by decide)) (by decide)
theorem RRow365part0 : blocks chiPrefix (fun q => (q : Int)) 365 365 1 = (408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 365 365 1 32 61 (412) (-4) (408)
    (by decide) (by decide) (by decide) (RRow365part1) (by decide)
theorem RRow365 : checkR 365 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow365part0]
  decide
theorem ARow365part1 : blocks rTable aTable 365 333 74 = (119 : Int) := by
  exact blocks_piece rTable aTable 365 333 74 4 366 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 365 329 366 (by decide)) (by decide)
theorem ARow365part0 : blocks rTable aTable 365 365 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 365 365 2 32 74 (-106) (119) (13)
    (by decide) (by decide) (by decide) (ARow365part1) (by decide)
theorem ARow365 : checkA 365 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (365 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow365part0]
  decide
theorem RRow366part1 : blocks chiPrefix (fun q => (q : Int)) 366 334 62 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 366 334 62 5 367 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 366 329 367 (by decide)) (by decide)
theorem RRow366part0 : blocks chiPrefix (fun q => (q : Int)) 366 366 1 = (408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 366 366 1 32 62 (408) (0) (408)
    (by decide) (by decide) (by decide) (RRow366part1) (by decide)
theorem RRow366 : checkR 366 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow366part0]
  decide
theorem ARow366part1 : blocks rTable aTable 366 334 74 = (119 : Int) := by
  exact blocks_piece rTable aTable 366 334 74 4 367 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 366 330 367 (by decide)) (by decide)
theorem ARow366part0 : blocks rTable aTable 366 366 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 366 366 2 32 74 (-106) (119) (13)
    (by decide) (by decide) (by decide) (ARow366part1) (by decide)
theorem ARow366 : checkA 366 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (366 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow366part0]
  decide
theorem RRow367part1 : blocks chiPrefix (fun q => (q : Int)) 367 335 62 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 367 335 62 5 368 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 367 330 368 (by decide)) (by decide)
theorem RRow367part0 : blocks chiPrefix (fun q => (q : Int)) 367 367 1 = (408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 367 367 1 32 62 (409) (-1) (408)
    (by decide) (by decide) (by decide) (RRow367part1) (by decide)
theorem RRow367 : checkR 367 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow367part0]
  decide
theorem ARow367part1 : blocks rTable aTable 367 335 74 = (119 : Int) := by
  exact blocks_piece rTable aTable 367 335 74 4 368 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 367 331 368 (by decide)) (by decide)
theorem ARow367part0 : blocks rTable aTable 367 367 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 367 367 2 32 74 (-106) (119) (13)
    (by decide) (by decide) (by decide) (ARow367part1) (by decide)
theorem ARow367 : checkA 367 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (367 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow367part0]
  decide
theorem RRow368part1 : blocks chiPrefix (fun q => (q : Int)) 368 336 62 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 368 336 62 5 369 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 368 331 369 (by decide)) (by decide)
theorem RRow368part0 : blocks chiPrefix (fun q => (q : Int)) 368 368 1 = (408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 368 368 1 32 62 (409) (-1) (408)
    (by decide) (by decide) (by decide) (RRow368part1) (by decide)
theorem RRow368 : checkR 368 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow368part0]
  decide
theorem ARow368part1 : blocks rTable aTable 368 336 74 = (119 : Int) := by
  exact blocks_piece rTable aTable 368 336 74 4 369 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 368 332 369 (by decide)) (by decide)
theorem ARow368part0 : blocks rTable aTable 368 368 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 368 368 2 32 74 (-106) (119) (13)
    (by decide) (by decide) (by decide) (ARow368part1) (by decide)
theorem ARow368 : checkA 368 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (368 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow368part0]
  decide
theorem RRow369part1 : blocks chiPrefix (fun q => (q : Int)) 369 337 62 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 369 337 62 5 370 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 369 332 370 (by decide)) (by decide)
theorem RRow369part0 : blocks chiPrefix (fun q => (q : Int)) 369 369 1 = (414 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 369 369 1 32 62 (413) (1) (414)
    (by decide) (by decide) (by decide) (RRow369part1) (by decide)
theorem RRow369 : checkR 369 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow369part0]
  decide
theorem ARow369part1 : blocks rTable aTable 369 337 74 = (117 : Int) := by
  exact blocks_piece rTable aTable 369 337 74 4 370 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 369 333 370 (by decide)) (by decide)
theorem ARow369part0 : blocks rTable aTable 369 369 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 369 369 2 32 74 (-98) (117) (19)
    (by decide) (by decide) (by decide) (ARow369part1) (by decide)
theorem ARow369 : checkA 369 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (369 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow369part0]
  decide
theorem RRow370part1 : blocks chiPrefix (fun q => (q : Int)) 370 338 62 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 370 338 62 5 371 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 370 333 371 (by decide)) (by decide)
theorem RRow370part0 : blocks chiPrefix (fun q => (q : Int)) 370 370 1 = (414 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 370 370 1 32 62 (412) (2) (414)
    (by decide) (by decide) (by decide) (RRow370part1) (by decide)
theorem RRow370 : checkR 370 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow370part0]
  decide
theorem ARow370part1 : blocks rTable aTable 370 338 75 = (117 : Int) := by
  exact blocks_piece rTable aTable 370 338 75 4 371 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 370 334 371 (by decide)) (by decide)
theorem ARow370part0 : blocks rTable aTable 370 370 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 370 370 2 32 75 (-98) (117) (19)
    (by decide) (by decide) (by decide) (ARow370part1) (by decide)
theorem ARow370 : checkA 370 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (370 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow370part0]
  decide
theorem RRow371part1 : blocks chiPrefix (fun q => (q : Int)) 371 339 62 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 371 339 62 5 372 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 371 334 372 (by decide)) (by decide)
theorem RRow371part0 : blocks chiPrefix (fun q => (q : Int)) 371 371 1 = (414 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 371 371 1 32 62 (411) (3) (414)
    (by decide) (by decide) (by decide) (RRow371part1) (by decide)
theorem RRow371 : checkR 371 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow371part0]
  decide
theorem ARow371part1 : blocks rTable aTable 371 339 75 = (117 : Int) := by
  exact blocks_piece rTable aTable 371 339 75 4 372 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 371 335 372 (by decide)) (by decide)
theorem ARow371part0 : blocks rTable aTable 371 371 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 371 371 2 32 75 (-98) (117) (19)
    (by decide) (by decide) (by decide) (ARow371part1) (by decide)
theorem ARow371 : checkA 371 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (371 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow371part0]
  decide
theorem RRow372part1 : blocks chiPrefix (fun q => (q : Int)) 372 340 63 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 372 340 63 5 373 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 372 335 373 (by decide)) (by decide)
theorem RRow372part0 : blocks chiPrefix (fun q => (q : Int)) 372 372 1 = (414 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 372 372 1 32 63 (412) (2) (414)
    (by decide) (by decide) (by decide) (RRow372part1) (by decide)
theorem RRow372 : checkR 372 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow372part0]
  decide
theorem ARow372part1 : blocks rTable aTable 372 340 75 = (117 : Int) := by
  exact blocks_piece rTable aTable 372 340 75 4 373 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 372 336 373 (by decide)) (by decide)
theorem ARow372part0 : blocks rTable aTable 372 372 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 372 372 2 32 75 (-98) (117) (19)
    (by decide) (by decide) (by decide) (ARow372part1) (by decide)
theorem ARow372 : checkA 372 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (372 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow372part0]
  decide
theorem RRow373part1 : blocks chiPrefix (fun q => (q : Int)) 373 341 63 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 373 341 63 5 374 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 373 336 374 (by decide)) (by decide)
theorem RRow373part0 : blocks chiPrefix (fun q => (q : Int)) 373 373 1 = (414 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 373 373 1 32 63 (413) (1) (414)
    (by decide) (by decide) (by decide) (RRow373part1) (by decide)
theorem RRow373 : checkR 373 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow373part0]
  decide
theorem ARow373part1 : blocks rTable aTable 373 341 75 = (117 : Int) := by
  exact blocks_piece rTable aTable 373 341 75 4 374 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 373 337 374 (by decide)) (by decide)
theorem ARow373part0 : blocks rTable aTable 373 373 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 373 373 2 32 75 (-98) (117) (19)
    (by decide) (by decide) (by decide) (ARow373part1) (by decide)
theorem ARow373 : checkA 373 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (373 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow373part0]
  decide
theorem RRow374part1 : blocks chiPrefix (fun q => (q : Int)) 374 342 63 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 374 342 63 5 375 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 374 337 375 (by decide)) (by decide)
theorem RRow374part0 : blocks chiPrefix (fun q => (q : Int)) 374 374 1 = (418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 374 374 1 32 63 (416) (2) (418)
    (by decide) (by decide) (by decide) (RRow374part1) (by decide)
theorem RRow374 : checkR 374 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow374part0]
  decide
theorem ARow374part1 : blocks rTable aTable 374 342 75 = (117 : Int) := by
  exact blocks_piece rTable aTable 374 342 75 4 375 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 374 338 375 (by decide)) (by decide)
theorem ARow374part0 : blocks rTable aTable 374 374 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 374 374 2 32 75 (-94) (117) (23)
    (by decide) (by decide) (by decide) (ARow374part1) (by decide)
theorem ARow374 : checkA 374 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (374 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow374part0]
  decide
theorem RRow375part1 : blocks chiPrefix (fun q => (q : Int)) 375 343 63 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 375 343 63 5 376 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 375 338 376 (by decide)) (by decide)
theorem RRow375part0 : blocks chiPrefix (fun q => (q : Int)) 375 375 1 = (418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 375 375 1 32 63 (417) (1) (418)
    (by decide) (by decide) (by decide) (RRow375part1) (by decide)
theorem RRow375 : checkR 375 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow375part0]
  decide
theorem ARow375part1 : blocks rTable aTable 375 343 76 = (119 : Int) := by
  exact blocks_piece rTable aTable 375 343 76 4 376 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 375 339 376 (by decide)) (by decide)
theorem ARow375part0 : blocks rTable aTable 375 375 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 375 375 2 32 76 (-96) (119) (23)
    (by decide) (by decide) (by decide) (ARow375part1) (by decide)
theorem ARow375 : checkA 375 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (375 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow375part0]
  decide
theorem RRow376part1 : blocks chiPrefix (fun q => (q : Int)) 376 344 63 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 376 344 63 5 377 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 376 339 377 (by decide)) (by decide)
theorem RRow376part0 : blocks chiPrefix (fun q => (q : Int)) 376 376 1 = (418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 376 376 1 32 63 (417) (1) (418)
    (by decide) (by decide) (by decide) (RRow376part1) (by decide)
theorem RRow376 : checkR 376 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow376part0]
  decide
theorem ARow376part1 : blocks rTable aTable 376 344 76 = (119 : Int) := by
  exact blocks_piece rTable aTable 376 344 76 4 377 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 376 340 377 (by decide)) (by decide)
theorem ARow376part0 : blocks rTable aTable 376 376 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 376 376 2 32 76 (-96) (119) (23)
    (by decide) (by decide) (by decide) (ARow376part1) (by decide)
theorem ARow376 : checkA 376 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (376 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow376part0]
  decide
theorem RRow377part1 : blocks chiPrefix (fun q => (q : Int)) 377 345 63 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 377 345 63 5 378 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 377 340 378 (by decide)) (by decide)
theorem RRow377part0 : blocks chiPrefix (fun q => (q : Int)) 377 377 1 = (418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 377 377 1 32 63 (416) (2) (418)
    (by decide) (by decide) (by decide) (RRow377part1) (by decide)
theorem RRow377 : checkR 377 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow377part0]
  decide
theorem ARow377part1 : blocks rTable aTable 377 345 76 = (119 : Int) := by
  exact blocks_piece rTable aTable 377 345 76 4 378 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 377 341 378 (by decide)) (by decide)
theorem ARow377part0 : blocks rTable aTable 377 377 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 377 377 2 32 76 (-96) (119) (23)
    (by decide) (by decide) (by decide) (ARow377part1) (by decide)
theorem ARow377 : checkA 377 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (377 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow377part0]
  decide
theorem RRow378part1 : blocks chiPrefix (fun q => (q : Int)) 378 346 64 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 378 346 64 5 379 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 378 341 379 (by decide)) (by decide)
theorem RRow378part0 : blocks chiPrefix (fun q => (q : Int)) 378 378 1 = (418 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 378 378 1 32 64 (412) (6) (418)
    (by decide) (by decide) (by decide) (RRow378part1) (by decide)
theorem RRow378 : checkR 378 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow378part0]
  decide
theorem ARow378part1 : blocks rTable aTable 378 346 76 = (119 : Int) := by
  exact blocks_piece rTable aTable 378 346 76 4 379 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 378 342 379 (by decide)) (by decide)
theorem ARow378part0 : blocks rTable aTable 378 378 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 378 378 2 32 76 (-96) (119) (23)
    (by decide) (by decide) (by decide) (ARow378part1) (by decide)
theorem ARow378 : checkA 378 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (378 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow378part0]
  decide
theorem RRow379part1 : blocks chiPrefix (fun q => (q : Int)) 379 347 64 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 379 347 64 5 380 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 379 342 380 (by decide)) (by decide)
theorem RRow379part0 : blocks chiPrefix (fun q => (q : Int)) 379 379 1 = (420 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 379 379 1 32 64 (413) (7) (420)
    (by decide) (by decide) (by decide) (RRow379part1) (by decide)
theorem RRow379 : checkR 379 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow379part0]
  decide
theorem ARow379part1 : blocks rTable aTable 379 347 76 = (121 : Int) := by
  exact blocks_piece rTable aTable 379 347 76 4 380 (121) (0) (121)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 379 343 380 (by decide)) (by decide)
theorem ARow379part0 : blocks rTable aTable 379 379 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 379 379 2 32 76 (-96) (121) (25)
    (by decide) (by decide) (by decide) (ARow379part1) (by decide)
theorem ARow379 : checkA 379 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (379 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow379part0]
  decide
theorem RRow380part1 : blocks chiPrefix (fun q => (q : Int)) 380 348 55 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 380 348 55 6 381 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 380 342 381 (by decide)) (by decide)
theorem RRow380part0 : blocks chiPrefix (fun q => (q : Int)) 380 380 1 = (420 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 380 380 1 32 55 (420) (0) (420)
    (by decide) (by decide) (by decide) (RRow380part1) (by decide)
theorem RRow380 : checkR 380 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow380part0]
  decide
theorem ARow380part1 : blocks rTable aTable 380 348 64 = (105 : Int) := by
  exact blocks_piece rTable aTable 380 348 64 5 381 (105) (0) (105)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 380 343 381 (by decide)) (by decide)
theorem ARow380part0 : blocks rTable aTable 380 380 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 380 380 2 32 64 (-80) (105) (25)
    (by decide) (by decide) (by decide) (ARow380part1) (by decide)
theorem ARow380 : checkA 380 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (380 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow380part0]
  decide
theorem RRow381part1 : blocks chiPrefix (fun q => (q : Int)) 381 349 55 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 381 349 55 6 382 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 381 343 382 (by decide)) (by decide)
theorem RRow381part0 : blocks chiPrefix (fun q => (q : Int)) 381 381 1 = (420 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 381 381 1 32 55 (422) (-2) (420)
    (by decide) (by decide) (by decide) (RRow381part1) (by decide)
theorem RRow381 : checkR 381 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow381part0]
  decide
theorem ARow381part1 : blocks rTable aTable 381 349 64 = (105 : Int) := by
  exact blocks_piece rTable aTable 381 349 64 5 382 (105) (0) (105)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 381 344 382 (by decide)) (by decide)
theorem ARow381part0 : blocks rTable aTable 381 381 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 381 381 2 32 64 (-80) (105) (25)
    (by decide) (by decide) (by decide) (ARow381part1) (by decide)
theorem ARow381 : checkA 381 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (381 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow381part0]
  decide
theorem RRow382part1 : blocks chiPrefix (fun q => (q : Int)) 382 350 55 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 382 350 55 6 383 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 382 344 383 (by decide)) (by decide)
theorem RRow382part0 : blocks chiPrefix (fun q => (q : Int)) 382 382 1 = (420 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 382 382 1 32 55 (423) (-3) (420)
    (by decide) (by decide) (by decide) (RRow382part1) (by decide)
theorem RRow382 : checkR 382 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow382part0]
  decide
theorem ARow382part1 : blocks rTable aTable 382 350 64 = (105 : Int) := by
  exact blocks_piece rTable aTable 382 350 64 5 383 (105) (0) (105)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 382 345 383 (by decide)) (by decide)
theorem ARow382part0 : blocks rTable aTable 382 382 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 382 382 2 32 64 (-80) (105) (25)
    (by decide) (by decide) (by decide) (ARow382part1) (by decide)
theorem ARow382 : checkA 382 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (382 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow382part0]
  decide
theorem RRow383part1 : blocks chiPrefix (fun q => (q : Int)) 383 351 55 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 383 351 55 6 384 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 383 345 384 (by decide)) (by decide)
theorem RRow383part0 : blocks chiPrefix (fun q => (q : Int)) 383 383 1 = (420 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 383 383 1 32 55 (424) (-4) (420)
    (by decide) (by decide) (by decide) (RRow383part1) (by decide)
theorem RRow383 : checkR 383 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow383part0]
  decide
theorem ARow383part1 : blocks rTable aTable 383 351 64 = (105 : Int) := by
  exact blocks_piece rTable aTable 383 351 64 5 384 (105) (0) (105)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 383 346 384 (by decide)) (by decide)
theorem ARow383part0 : blocks rTable aTable 383 383 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 383 383 2 32 64 (-80) (105) (25)
    (by decide) (by decide) (by decide) (ARow383part1) (by decide)
theorem ARow383 : checkA 383 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (383 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow383part0]
  decide
theorem RLow11 : (List.range' 352 32).all checkR = true := by
  change (checkR 352 && checkR 353 && checkR 354 && checkR 355 && checkR 356 && checkR 357 && checkR 358 && checkR 359 && checkR 360 && checkR 361 && checkR 362 && checkR 363 && checkR 364 && checkR 365 && checkR 366 && checkR 367 && checkR 368 && checkR 369 && checkR 370 && checkR 371 && checkR 372 && checkR 373 && checkR 374 && checkR 375 && checkR 376 && checkR 377 && checkR 378 && checkR 379 && checkR 380 && checkR 381 && checkR 382 && checkR 383 && true) = true
  simp only [RRow352, RRow353, RRow354, RRow355, RRow356, RRow357, RRow358, RRow359, RRow360, RRow361, RRow362, RRow363, RRow364, RRow365, RRow366, RRow367, RRow368, RRow369, RRow370, RRow371, RRow372, RRow373, RRow374, RRow375, RRow376, RRow377, RRow378, RRow379, RRow380, RRow381, RRow382, RRow383, Bool.true_and]
theorem ALow11 : (List.range' 352 32).all checkA = true := by
  change (checkA 352 && checkA 353 && checkA 354 && checkA 355 && checkA 356 && checkA 357 && checkA 358 && checkA 359 && checkA 360 && checkA 361 && checkA 362 && checkA 363 && checkA 364 && checkA 365 && checkA 366 && checkA 367 && checkA 368 && checkA 369 && checkA 370 && checkA 371 && checkA 372 && checkA 373 && checkA 374 && checkA 375 && checkA 376 && checkA 377 && checkA 378 && checkA 379 && checkA 380 && checkA 381 && checkA 382 && checkA 383 && true) = true
  simp only [ARow352, ARow353, ARow354, ARow355, ARow356, ARow357, ARow358, ARow359, ARow360, ARow361, ARow362, ARow363, ARow364, ARow365, ARow366, ARow367, ARow368, ARow369, ARow370, ARow371, ARow372, ARow373, ARow374, ARow375, ARow376, ARow377, ARow378, ARow379, ARow380, ARow381, ARow382, ARow383, Bool.true_and]
end SunIdealNumeric

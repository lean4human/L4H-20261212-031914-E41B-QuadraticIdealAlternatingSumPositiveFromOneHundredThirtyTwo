import IdealNumericParts
namespace SunIdealNumeric
theorem RRow384part1 : blocks chiPrefix (fun q => (q : Int)) 384 352 55 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 384 352 55 6 385 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 384 346 385 (by decide)) (by decide)
theorem RRow384part0 : blocks chiPrefix (fun q => (q : Int)) 384 384 1 = (422 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 384 384 1 32 55 (426) (-4) (422)
    (by decide) (by decide) (by decide) (RRow384part1) (by decide)
theorem RRow384 : checkR 384 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow384part0]
  decide
theorem ARow384part1 : blocks rTable aTable 384 352 65 = (106 : Int) := by
  exact blocks_piece rTable aTable 384 352 65 5 385 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 384 347 385 (by decide)) (by decide)
theorem ARow384part0 : blocks rTable aTable 384 384 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 384 384 2 32 65 (-83) (106) (23)
    (by decide) (by decide) (by decide) (ARow384part1) (by decide)
theorem ARow384 : checkA 384 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (384 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow384part0]
  decide
theorem RRow385part1 : blocks chiPrefix (fun q => (q : Int)) 385 353 56 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 385 353 56 6 386 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 385 347 386 (by decide)) (by decide)
theorem RRow385part0 : blocks chiPrefix (fun q => (q : Int)) 385 385 1 = (422 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 385 385 1 32 56 (420) (2) (422)
    (by decide) (by decide) (by decide) (RRow385part1) (by decide)
theorem RRow385 : checkR 385 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow385part0]
  decide
theorem ARow385part1 : blocks rTable aTable 385 353 65 = (106 : Int) := by
  exact blocks_piece rTable aTable 385 353 65 5 386 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 385 348 386 (by decide)) (by decide)
theorem ARow385part0 : blocks rTable aTable 385 385 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 385 385 2 32 65 (-83) (106) (23)
    (by decide) (by decide) (by decide) (ARow385part1) (by decide)
theorem ARow385 : checkA 385 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (385 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow385part0]
  decide
theorem RRow386part1 : blocks chiPrefix (fun q => (q : Int)) 386 354 56 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 386 354 56 6 387 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 386 348 387 (by decide)) (by decide)
theorem RRow386part0 : blocks chiPrefix (fun q => (q : Int)) 386 386 1 = (424 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 386 386 1 32 56 (421) (3) (424)
    (by decide) (by decide) (by decide) (RRow386part1) (by decide)
theorem RRow386 : checkR 386 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow386part0]
  decide
theorem ARow386part1 : blocks rTable aTable 386 354 65 = (106 : Int) := by
  exact blocks_piece rTable aTable 386 354 65 5 387 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 386 349 387 (by decide)) (by decide)
theorem ARow386part0 : blocks rTable aTable 386 386 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 386 386 2 32 65 (-85) (106) (21)
    (by decide) (by decide) (by decide) (ARow386part1) (by decide)
theorem ARow386 : checkA 386 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (386 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow386part0]
  decide
theorem RRow387part1 : blocks chiPrefix (fun q => (q : Int)) 387 355 56 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 387 355 56 6 388 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 387 349 388 (by decide)) (by decide)
theorem RRow387part0 : blocks chiPrefix (fun q => (q : Int)) 387 387 1 = (430 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 387 387 1 32 56 (425) (5) (430)
    (by decide) (by decide) (by decide) (RRow387part1) (by decide)
theorem RRow387 : checkR 387 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow387part0]
  decide
theorem ARow387part1 : blocks rTable aTable 387 355 65 = (104 : Int) := by
  exact blocks_piece rTable aTable 387 355 65 5 388 (104) (0) (104)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 387 350 388 (by decide)) (by decide)
theorem ARow387part0 : blocks rTable aTable 387 387 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 387 387 2 32 65 (-77) (104) (27)
    (by decide) (by decide) (by decide) (ARow387part1) (by decide)
theorem ARow387 : checkA 387 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (387 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow387part0]
  decide
theorem RRow388part1 : blocks chiPrefix (fun q => (q : Int)) 388 356 56 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 388 356 56 6 389 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 388 350 389 (by decide)) (by decide)
theorem RRow388part0 : blocks chiPrefix (fun q => (q : Int)) 388 388 1 = (432 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 388 388 1 32 56 (426) (6) (432)
    (by decide) (by decide) (by decide) (RRow388part1) (by decide)
theorem RRow388 : checkR 388 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow388part0]
  decide
theorem ARow388part1 : blocks rTable aTable 388 356 65 = (106 : Int) := by
  exact blocks_piece rTable aTable 388 356 65 5 389 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 388 351 389 (by decide)) (by decide)
theorem ARow388part0 : blocks rTable aTable 388 388 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 388 388 2 32 65 (-77) (106) (29)
    (by decide) (by decide) (by decide) (ARow388part1) (by decide)
theorem ARow388 : checkA 388 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (388 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow388part0]
  decide
theorem RRow389part1 : blocks chiPrefix (fun q => (q : Int)) 389 357 56 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 389 357 56 6 390 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 389 351 390 (by decide)) (by decide)
theorem RRow389part0 : blocks chiPrefix (fun q => (q : Int)) 389 389 1 = (432 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 389 389 1 32 56 (427) (5) (432)
    (by decide) (by decide) (by decide) (RRow389part1) (by decide)
theorem RRow389 : checkR 389 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow389part0]
  decide
theorem ARow389part1 : blocks rTable aTable 389 357 65 = (106 : Int) := by
  exact blocks_piece rTable aTable 389 357 65 5 390 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 389 352 390 (by decide)) (by decide)
theorem ARow389part0 : blocks rTable aTable 389 389 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 389 389 2 32 65 (-77) (106) (29)
    (by decide) (by decide) (by decide) (ARow389part1) (by decide)
theorem ARow389 : checkA 389 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (389 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow389part0]
  decide
theorem RRow390part1 : blocks chiPrefix (fun q => (q : Int)) 390 358 56 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 390 358 56 6 391 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 390 352 391 (by decide)) (by decide)
theorem RRow390part0 : blocks chiPrefix (fun q => (q : Int)) 390 390 1 = (432 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 390 390 1 32 56 (425) (7) (432)
    (by decide) (by decide) (by decide) (RRow390part1) (by decide)
theorem RRow390 : checkR 390 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow390part0]
  decide
theorem ARow390part1 : blocks rTable aTable 390 358 66 = (106 : Int) := by
  exact blocks_piece rTable aTable 390 358 66 5 391 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 390 353 391 (by decide)) (by decide)
theorem ARow390part0 : blocks rTable aTable 390 390 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 390 390 2 32 66 (-77) (106) (29)
    (by decide) (by decide) (by decide) (ARow390part1) (by decide)
theorem ARow390 : checkA 390 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (390 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow390part0]
  decide
theorem RRow391part1 : blocks chiPrefix (fun q => (q : Int)) 391 359 56 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 391 359 56 6 392 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 391 353 392 (by decide)) (by decide)
theorem RRow391part0 : blocks chiPrefix (fun q => (q : Int)) 391 391 1 = (432 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 391 391 1 32 56 (426) (6) (432)
    (by decide) (by decide) (by decide) (RRow391part1) (by decide)
theorem RRow391 : checkR 391 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow391part0]
  decide
theorem ARow391part1 : blocks rTable aTable 391 359 66 = (106 : Int) := by
  exact blocks_piece rTable aTable 391 359 66 5 392 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 391 354 392 (by decide)) (by decide)
theorem ARow391part0 : blocks rTable aTable 391 391 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 391 391 2 32 66 (-77) (106) (29)
    (by decide) (by decide) (by decide) (ARow391part1) (by decide)
theorem ARow391 : checkA 391 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (391 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow391part0]
  decide
theorem RRow392part1 : blocks chiPrefix (fun q => (q : Int)) 392 360 57 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 392 360 57 6 393 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 392 354 393 (by decide)) (by decide)
theorem RRow392part0 : blocks chiPrefix (fun q => (q : Int)) 392 392 1 = (433 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 392 392 1 32 57 (427) (6) (433)
    (by decide) (by decide) (by decide) (RRow392part1) (by decide)
theorem RRow392 : checkR 392 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow392part0]
  decide
theorem ARow392part1 : blocks rTable aTable 392 360 66 = (107 : Int) := by
  exact blocks_piece rTable aTable 392 360 66 5 393 (107) (0) (107)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 392 355 393 (by decide)) (by decide)
theorem ARow392part0 : blocks rTable aTable 392 392 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 392 392 2 32 66 (-79) (107) (28)
    (by decide) (by decide) (by decide) (ARow392part1) (by decide)
theorem ARow392 : checkA 392 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (392 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow392part0]
  decide
theorem RRow393part1 : blocks chiPrefix (fun q => (q : Int)) 393 361 57 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 393 361 57 6 394 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 393 355 394 (by decide)) (by decide)
theorem RRow393part0 : blocks chiPrefix (fun q => (q : Int)) 393 393 1 = (437 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 393 393 1 32 57 (429) (8) (437)
    (by decide) (by decide) (by decide) (RRow393part1) (by decide)
theorem RRow393 : checkR 393 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow393part0]
  decide
theorem ARow393part1 : blocks rTable aTable 393 361 66 = (107 : Int) := by
  exact blocks_piece rTable aTable 393 361 66 5 394 (107) (0) (107)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 393 356 394 (by decide)) (by decide)
theorem ARow393part0 : blocks rTable aTable 393 393 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 393 393 2 32 66 (-83) (107) (24)
    (by decide) (by decide) (by decide) (ARow393part1) (by decide)
theorem ARow393 : checkA 393 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (393 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow393part0]
  decide
theorem RRow394part1 : blocks chiPrefix (fun q => (q : Int)) 394 362 57 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 394 362 57 6 395 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 394 356 395 (by decide)) (by decide)
theorem RRow394part0 : blocks chiPrefix (fun q => (q : Int)) 394 394 1 = (437 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 394 394 1 32 57 (430) (7) (437)
    (by decide) (by decide) (by decide) (RRow394part1) (by decide)
theorem RRow394 : checkR 394 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow394part0]
  decide
theorem ARow394part1 : blocks rTable aTable 394 362 66 = (107 : Int) := by
  exact blocks_piece rTable aTable 394 362 66 5 395 (107) (0) (107)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 394 357 395 (by decide)) (by decide)
theorem ARow394part0 : blocks rTable aTable 394 394 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 394 394 2 32 66 (-83) (107) (24)
    (by decide) (by decide) (by decide) (ARow394part1) (by decide)
theorem ARow394 : checkA 394 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (394 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow394part0]
  decide
theorem RRow395part1 : blocks chiPrefix (fun q => (q : Int)) 395 363 57 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 395 363 57 6 396 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 395 357 396 (by decide)) (by decide)
theorem RRow395part0 : blocks chiPrefix (fun q => (q : Int)) 395 395 1 = (437 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 395 395 1 32 57 (430) (7) (437)
    (by decide) (by decide) (by decide) (RRow395part1) (by decide)
theorem RRow395 : checkR 395 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow395part0]
  decide
theorem ARow395part1 : blocks rTable aTable 395 363 66 = (107 : Int) := by
  exact blocks_piece rTable aTable 395 363 66 5 396 (107) (0) (107)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 395 358 396 (by decide)) (by decide)
theorem ARow395part0 : blocks rTable aTable 395 395 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 395 395 2 32 66 (-83) (107) (24)
    (by decide) (by decide) (by decide) (ARow395part1) (by decide)
theorem ARow395 : checkA 395 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (395 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow395part0]
  decide
theorem RRow396part1 : blocks chiPrefix (fun q => (q : Int)) 396 364 57 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 396 364 57 6 397 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 396 358 397 (by decide)) (by decide)
theorem RRow396part0 : blocks chiPrefix (fun q => (q : Int)) 396 396 1 = (443 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 396 396 1 32 57 (435) (8) (443)
    (by decide) (by decide) (by decide) (RRow396part1) (by decide)
theorem RRow396 : checkR 396 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow396part0]
  decide
theorem ARow396part1 : blocks rTable aTable 396 364 67 = (109 : Int) := by
  exact blocks_piece rTable aTable 396 364 67 5 397 (109) (0) (109)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 396 359 397 (by decide)) (by decide)
theorem ARow396part0 : blocks rTable aTable 396 396 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 396 396 2 32 67 (-79) (109) (30)
    (by decide) (by decide) (by decide) (ARow396part1) (by decide)
theorem ARow396 : checkA 396 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (396 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow396part0]
  decide
theorem RRow397part1 : blocks chiPrefix (fun q => (q : Int)) 397 365 57 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 397 365 57 6 398 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 397 359 398 (by decide)) (by decide)
theorem RRow397part0 : blocks chiPrefix (fun q => (q : Int)) 397 397 1 = (443 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 397 397 1 32 57 (436) (7) (443)
    (by decide) (by decide) (by decide) (RRow397part1) (by decide)
theorem RRow397 : checkR 397 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow397part0]
  decide
theorem ARow397part1 : blocks rTable aTable 397 365 67 = (109 : Int) := by
  exact blocks_piece rTable aTable 397 365 67 5 398 (109) (0) (109)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 397 360 398 (by decide)) (by decide)
theorem ARow397part0 : blocks rTable aTable 397 397 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 397 397 2 32 67 (-79) (109) (30)
    (by decide) (by decide) (by decide) (ARow397part1) (by decide)
theorem ARow397 : checkA 397 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (397 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow397part0]
  decide
theorem RRow398part1 : blocks chiPrefix (fun q => (q : Int)) 398 366 57 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 398 366 57 6 399 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 398 360 399 (by decide)) (by decide)
theorem RRow398part0 : blocks chiPrefix (fun q => (q : Int)) 398 398 1 = (443 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 398 398 1 32 57 (437) (6) (443)
    (by decide) (by decide) (by decide) (RRow398part1) (by decide)
theorem RRow398 : checkR 398 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow398part0]
  decide
theorem ARow398part1 : blocks rTable aTable 398 366 67 = (109 : Int) := by
  exact blocks_piece rTable aTable 398 366 67 5 399 (109) (0) (109)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 398 361 399 (by decide)) (by decide)
theorem ARow398part0 : blocks rTable aTable 398 398 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 398 398 2 32 67 (-79) (109) (30)
    (by decide) (by decide) (by decide) (ARow398part1) (by decide)
theorem ARow398 : checkA 398 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (398 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow398part0]
  decide
theorem RRow399part1 : blocks chiPrefix (fun q => (q : Int)) 399 367 58 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 399 367 58 6 400 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 399 361 400 (by decide)) (by decide)
theorem RRow399part0 : blocks chiPrefix (fun q => (q : Int)) 399 399 1 = (443 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 399 399 1 32 58 (445) (-2) (443)
    (by decide) (by decide) (by decide) (RRow399part1) (by decide)
theorem RRow399 : checkR 399 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow399part0]
  decide
theorem ARow399part1 : blocks rTable aTable 399 367 67 = (109 : Int) := by
  exact blocks_piece rTable aTable 399 367 67 5 400 (109) (0) (109)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 399 362 400 (by decide)) (by decide)
theorem ARow399part0 : blocks rTable aTable 399 399 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 399 399 2 32 67 (-79) (109) (30)
    (by decide) (by decide) (by decide) (ARow399part1) (by decide)
theorem ARow399 : checkA 399 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (399 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow399part0]
  decide
theorem RRow400part1 : blocks chiPrefix (fun q => (q : Int)) 400 368 51 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 400 368 51 7 401 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 400 361 401 (by decide)) (by decide)
theorem RRow400part0 : blocks chiPrefix (fun q => (q : Int)) 400 400 1 = (444 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 400 400 1 32 51 (446) (-2) (444)
    (by decide) (by decide) (by decide) (RRow400part1) (by decide)
theorem RRow400 : checkR 400 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow400part0]
  decide
theorem ARow400part1 : blocks rTable aTable 400 368 58 = (117 : Int) := by
  exact blocks_piece rTable aTable 400 368 58 6 401 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 400 362 401 (by decide)) (by decide)
theorem ARow400part0 : blocks rTable aTable 400 400 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 400 400 2 32 58 (-86) (117) (31)
    (by decide) (by decide) (by decide) (ARow400part1) (by decide)
theorem ARow400 : checkA 400 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (400 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow400part0]
  decide
theorem RRow401part1 : blocks chiPrefix (fun q => (q : Int)) 401 369 51 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 401 369 51 7 402 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 401 362 402 (by decide)) (by decide)
theorem RRow401part0 : blocks chiPrefix (fun q => (q : Int)) 401 401 1 = (446 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 401 401 1 32 51 (447) (-1) (446)
    (by decide) (by decide) (by decide) (RRow401part1) (by decide)
theorem RRow401 : checkR 401 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow401part0]
  decide
theorem ARow401part1 : blocks rTable aTable 401 369 58 = (119 : Int) := by
  exact blocks_piece rTable aTable 401 369 58 6 402 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 401 363 402 (by decide)) (by decide)
theorem ARow401part0 : blocks rTable aTable 401 401 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 401 401 2 32 58 (-86) (119) (33)
    (by decide) (by decide) (by decide) (ARow401part1) (by decide)
theorem ARow401 : checkA 401 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (401 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow401part0]
  decide
theorem RRow402part1 : blocks chiPrefix (fun q => (q : Int)) 402 370 51 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 402 370 51 7 403 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 402 363 403 (by decide)) (by decide)
theorem RRow402part0 : blocks chiPrefix (fun q => (q : Int)) 402 402 1 = (450 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 402 402 1 32 51 (449) (1) (450)
    (by decide) (by decide) (by decide) (RRow402part1) (by decide)
theorem RRow402 : checkR 402 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow402part0]
  decide
theorem ARow402part1 : blocks rTable aTable 402 370 58 = (119 : Int) := by
  exact blocks_piece rTable aTable 402 370 58 6 403 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 402 364 403 (by decide)) (by decide)
theorem ARow402part0 : blocks rTable aTable 402 402 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 402 402 2 32 58 (-82) (119) (37)
    (by decide) (by decide) (by decide) (ARow402part1) (by decide)
theorem ARow402 : checkA 402 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (402 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow402part0]
  decide
theorem RRow403part1 : blocks chiPrefix (fun q => (q : Int)) 403 371 51 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 403 371 51 7 404 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 403 364 404 (by decide)) (by decide)
theorem RRow403part0 : blocks chiPrefix (fun q => (q : Int)) 403 403 1 = (450 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 403 403 1 32 51 (448) (2) (450)
    (by decide) (by decide) (by decide) (RRow403part1) (by decide)
theorem RRow403 : checkR 403 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow403part0]
  decide
theorem ARow403part1 : blocks rTable aTable 403 371 58 = (119 : Int) := by
  exact blocks_piece rTable aTable 403 371 58 6 404 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 403 365 404 (by decide)) (by decide)
theorem ARow403part0 : blocks rTable aTable 403 403 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 403 403 2 32 58 (-82) (119) (37)
    (by decide) (by decide) (by decide) (ARow403part1) (by decide)
theorem ARow403 : checkA 403 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (403 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow403part0]
  decide
theorem RRow404part1 : blocks chiPrefix (fun q => (q : Int)) 404 372 51 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 404 372 51 7 405 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 404 365 405 (by decide)) (by decide)
theorem RRow404part0 : blocks chiPrefix (fun q => (q : Int)) 404 404 1 = (450 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 404 404 1 32 51 (449) (1) (450)
    (by decide) (by decide) (by decide) (RRow404part1) (by decide)
theorem RRow404 : checkR 404 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow404part0]
  decide
theorem ARow404part1 : blocks rTable aTable 404 372 58 = (119 : Int) := by
  exact blocks_piece rTable aTable 404 372 58 6 405 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 404 366 405 (by decide)) (by decide)
theorem ARow404part0 : blocks rTable aTable 404 404 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 404 404 2 32 58 (-82) (119) (37)
    (by decide) (by decide) (by decide) (ARow404part1) (by decide)
theorem ARow404 : checkA 404 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (404 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow404part0]
  decide
theorem RRow405part1 : blocks chiPrefix (fun q => (q : Int)) 405 373 51 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 405 373 51 7 406 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 405 366 406 (by decide)) (by decide)
theorem RRow405part0 : blocks chiPrefix (fun q => (q : Int)) 405 405 1 = (450 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 405 405 1 32 51 (450) (0) (450)
    (by decide) (by decide) (by decide) (RRow405part1) (by decide)
theorem RRow405 : checkR 405 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow405part0]
  decide
theorem ARow405part1 : blocks rTable aTable 405 373 58 = (119 : Int) := by
  exact blocks_piece rTable aTable 405 373 58 6 406 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 405 367 406 (by decide)) (by decide)
theorem ARow405part0 : blocks rTable aTable 405 405 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 405 405 2 32 58 (-82) (119) (37)
    (by decide) (by decide) (by decide) (ARow405part1) (by decide)
theorem ARow405 : checkA 405 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (405 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow405part0]
  decide
theorem RRow406part1 : blocks chiPrefix (fun q => (q : Int)) 406 374 51 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 406 374 51 7 407 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 406 367 407 (by decide)) (by decide)
theorem RRow406part0 : blocks chiPrefix (fun q => (q : Int)) 406 406 1 = (450 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 406 406 1 32 51 (449) (1) (450)
    (by decide) (by decide) (by decide) (RRow406part1) (by decide)
theorem RRow406 : checkR 406 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow406part0]
  decide
theorem ARow406part1 : blocks rTable aTable 406 374 59 = (119 : Int) := by
  exact blocks_piece rTable aTable 406 374 59 6 407 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 406 368 407 (by decide)) (by decide)
theorem ARow406part0 : blocks rTable aTable 406 406 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 406 406 2 32 59 (-82) (119) (37)
    (by decide) (by decide) (by decide) (ARow406part1) (by decide)
theorem ARow406 : checkA 406 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (406 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow406part0]
  decide
theorem RRow407part1 : blocks chiPrefix (fun q => (q : Int)) 407 375 51 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 407 375 51 7 408 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 407 368 408 (by decide)) (by decide)
theorem RRow407part0 : blocks chiPrefix (fun q => (q : Int)) 407 407 1 = (450 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 407 407 1 32 51 (450) (0) (450)
    (by decide) (by decide) (by decide) (RRow407part1) (by decide)
theorem RRow407 : checkR 407 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow407part0]
  decide
theorem ARow407part1 : blocks rTable aTable 407 375 59 = (119 : Int) := by
  exact blocks_piece rTable aTable 407 375 59 6 408 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 407 369 408 (by decide)) (by decide)
theorem ARow407part0 : blocks rTable aTable 407 407 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 407 407 2 32 59 (-82) (119) (37)
    (by decide) (by decide) (by decide) (ARow407part1) (by decide)
theorem ARow407 : checkA 407 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (407 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow407part0]
  decide
theorem RRow408part1 : blocks chiPrefix (fun q => (q : Int)) 408 376 52 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 408 376 52 7 409 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 408 369 409 (by decide)) (by decide)
theorem RRow408part0 : blocks chiPrefix (fun q => (q : Int)) 408 408 1 = (454 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 408 408 1 32 52 (461) (-7) (454)
    (by decide) (by decide) (by decide) (RRow408part1) (by decide)
theorem RRow408 : checkR 408 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow408part0]
  decide
theorem ARow408part1 : blocks rTable aTable 408 376 59 = (123 : Int) := by
  exact blocks_piece rTable aTable 408 376 59 6 409 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 408 370 409 (by decide)) (by decide)
theorem ARow408part0 : blocks rTable aTable 408 408 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 408 408 2 32 59 (-82) (123) (41)
    (by decide) (by decide) (by decide) (ARow408part1) (by decide)
theorem ARow408 : checkA 408 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (408 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow408part0]
  decide
theorem RRow409part1 : blocks chiPrefix (fun q => (q : Int)) 409 377 52 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 409 377 52 7 410 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 409 370 410 (by decide)) (by decide)
theorem RRow409part0 : blocks chiPrefix (fun q => (q : Int)) 409 409 1 = (456 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 409 409 1 32 52 (462) (-6) (456)
    (by decide) (by decide) (by decide) (RRow409part1) (by decide)
theorem RRow409 : checkR 409 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow409part0]
  decide
theorem ARow409part1 : blocks rTable aTable 409 377 59 = (125 : Int) := by
  exact blocks_piece rTable aTable 409 377 59 6 410 (125) (0) (125)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 409 371 410 (by decide)) (by decide)
theorem ARow409part0 : blocks rTable aTable 409 409 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 409 409 2 32 59 (-82) (125) (43)
    (by decide) (by decide) (by decide) (ARow409part1) (by decide)
theorem ARow409 : checkA 409 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (409 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow409part0]
  decide
theorem RRow410part1 : blocks chiPrefix (fun q => (q : Int)) 410 378 52 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 410 378 52 7 411 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 410 371 411 (by decide)) (by decide)
theorem RRow410part0 : blocks chiPrefix (fun q => (q : Int)) 410 410 1 = (456 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 410 410 1 32 52 (463) (-7) (456)
    (by decide) (by decide) (by decide) (RRow410part1) (by decide)
theorem RRow410 : checkR 410 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow410part0]
  decide
theorem ARow410part1 : blocks rTable aTable 410 378 59 = (125 : Int) := by
  exact blocks_piece rTable aTable 410 378 59 6 411 (125) (0) (125)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 410 372 411 (by decide)) (by decide)
theorem ARow410part0 : blocks rTable aTable 410 410 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 410 410 2 32 59 (-82) (125) (43)
    (by decide) (by decide) (by decide) (ARow410part1) (by decide)
theorem ARow410 : checkA 410 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (410 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow410part0]
  decide
theorem RRow411part1 : blocks chiPrefix (fun q => (q : Int)) 411 379 52 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 411 379 52 7 412 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 411 372 412 (by decide)) (by decide)
theorem RRow411part0 : blocks chiPrefix (fun q => (q : Int)) 411 411 1 = (460 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 411 411 1 32 52 (465) (-5) (460)
    (by decide) (by decide) (by decide) (RRow411part1) (by decide)
theorem RRow411 : checkR 411 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow411part0]
  decide
theorem ARow411part1 : blocks rTable aTable 411 379 59 = (125 : Int) := by
  exact blocks_piece rTable aTable 411 379 59 6 412 (125) (0) (125)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 411 373 412 (by decide)) (by decide)
theorem ARow411part0 : blocks rTable aTable 411 411 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 411 411 2 32 59 (-86) (125) (39)
    (by decide) (by decide) (by decide) (ARow411part1) (by decide)
theorem ARow411 : checkA 411 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (411 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow411part0]
  decide
theorem RRow412part1 : blocks chiPrefix (fun q => (q : Int)) 412 380 52 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 412 380 52 7 413 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 412 373 413 (by decide)) (by decide)
theorem RRow412part0 : blocks chiPrefix (fun q => (q : Int)) 412 412 1 = (460 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 412 412 1 32 52 (466) (-6) (460)
    (by decide) (by decide) (by decide) (RRow412part1) (by decide)
theorem RRow412 : checkR 412 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow412part0]
  decide
theorem ARow412part1 : blocks rTable aTable 412 380 59 = (125 : Int) := by
  exact blocks_piece rTable aTable 412 380 59 6 413 (125) (0) (125)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 412 374 413 (by decide)) (by decide)
theorem ARow412part0 : blocks rTable aTable 412 412 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 412 412 2 32 59 (-86) (125) (39)
    (by decide) (by decide) (by decide) (ARow412part1) (by decide)
theorem ARow412 : checkA 412 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (412 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow412part0]
  decide
theorem RRow413part1 : blocks chiPrefix (fun q => (q : Int)) 413 381 52 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 413 381 52 7 414 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 413 374 414 (by decide)) (by decide)
theorem RRow413part0 : blocks chiPrefix (fun q => (q : Int)) 413 413 1 = (460 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 413 413 1 32 52 (466) (-6) (460)
    (by decide) (by decide) (by decide) (RRow413part1) (by decide)
theorem RRow413 : checkR 413 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow413part0]
  decide
theorem ARow413part1 : blocks rTable aTable 413 381 60 = (123 : Int) := by
  exact blocks_piece rTable aTable 413 381 60 6 414 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 413 375 414 (by decide)) (by decide)
theorem ARow413part0 : blocks rTable aTable 413 413 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 413 413 2 32 60 (-84) (123) (39)
    (by decide) (by decide) (by decide) (ARow413part1) (by decide)
theorem ARow413 : checkA 413 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (413 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow413part0]
  decide
theorem RRow414part1 : blocks chiPrefix (fun q => (q : Int)) 414 382 52 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 414 382 52 7 415 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 414 375 415 (by decide)) (by decide)
theorem RRow414part0 : blocks chiPrefix (fun q => (q : Int)) 414 414 1 = (460 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 414 414 1 32 52 (468) (-8) (460)
    (by decide) (by decide) (by decide) (RRow414part1) (by decide)
theorem RRow414 : checkR 414 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow414part0]
  decide
theorem ARow414part1 : blocks rTable aTable 414 382 60 = (123 : Int) := by
  exact blocks_piece rTable aTable 414 382 60 6 415 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 414 376 415 (by decide)) (by decide)
theorem ARow414part0 : blocks rTable aTable 414 414 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 414 414 2 32 60 (-84) (123) (39)
    (by decide) (by decide) (by decide) (ARow414part1) (by decide)
theorem ARow414 : checkA 414 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (414 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow414part0]
  decide
theorem RRow415part1 : blocks chiPrefix (fun q => (q : Int)) 415 383 52 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 415 383 52 7 416 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 415 376 416 (by decide)) (by decide)
theorem RRow415part0 : blocks chiPrefix (fun q => (q : Int)) 415 415 1 = (460 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 415 415 1 32 52 (468) (-8) (460)
    (by decide) (by decide) (by decide) (RRow415part1) (by decide)
theorem RRow415 : checkR 415 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow415part0]
  decide
theorem ARow415part1 : blocks rTable aTable 415 383 60 = (123 : Int) := by
  exact blocks_piece rTable aTable 415 383 60 6 416 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 415 377 416 (by decide)) (by decide)
theorem ARow415part0 : blocks rTable aTable 415 415 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 415 415 2 32 60 (-84) (123) (39)
    (by decide) (by decide) (by decide) (ARow415part1) (by decide)
theorem ARow415 : checkA 415 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (415 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow415part0]
  decide
theorem RLow12 : (List.range' 384 32).all checkR = true := by
  change (checkR 384 && checkR 385 && checkR 386 && checkR 387 && checkR 388 && checkR 389 && checkR 390 && checkR 391 && checkR 392 && checkR 393 && checkR 394 && checkR 395 && checkR 396 && checkR 397 && checkR 398 && checkR 399 && checkR 400 && checkR 401 && checkR 402 && checkR 403 && checkR 404 && checkR 405 && checkR 406 && checkR 407 && checkR 408 && checkR 409 && checkR 410 && checkR 411 && checkR 412 && checkR 413 && checkR 414 && checkR 415 && true) = true
  simp only [RRow384, RRow385, RRow386, RRow387, RRow388, RRow389, RRow390, RRow391, RRow392, RRow393, RRow394, RRow395, RRow396, RRow397, RRow398, RRow399, RRow400, RRow401, RRow402, RRow403, RRow404, RRow405, RRow406, RRow407, RRow408, RRow409, RRow410, RRow411, RRow412, RRow413, RRow414, RRow415, Bool.true_and]
theorem ALow12 : (List.range' 384 32).all checkA = true := by
  change (checkA 384 && checkA 385 && checkA 386 && checkA 387 && checkA 388 && checkA 389 && checkA 390 && checkA 391 && checkA 392 && checkA 393 && checkA 394 && checkA 395 && checkA 396 && checkA 397 && checkA 398 && checkA 399 && checkA 400 && checkA 401 && checkA 402 && checkA 403 && checkA 404 && checkA 405 && checkA 406 && checkA 407 && checkA 408 && checkA 409 && checkA 410 && checkA 411 && checkA 412 && checkA 413 && checkA 414 && checkA 415 && true) = true
  simp only [ARow384, ARow385, ARow386, ARow387, ARow388, ARow389, ARow390, ARow391, ARow392, ARow393, ARow394, ARow395, ARow396, ARow397, ARow398, ARow399, ARow400, ARow401, ARow402, ARow403, ARow404, ARow405, ARow406, ARow407, ARow408, ARow409, ARow410, ARow411, ARow412, ARow413, ARow414, ARow415, Bool.true_and]
end SunIdealNumeric

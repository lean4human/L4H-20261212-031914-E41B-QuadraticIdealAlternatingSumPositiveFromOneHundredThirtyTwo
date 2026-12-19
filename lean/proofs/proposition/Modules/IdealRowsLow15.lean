import IdealNumericParts
namespace SunIdealNumeric
theorem RRow480part1 : blocks chiPrefix (fun q => (q : Int)) 480 448 44 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 480 448 44 10 481 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 480 438 481 (by decide)) (by decide)
theorem RRow480part0 : blocks chiPrefix (fun q => (q : Int)) 480 480 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 480 480 1 32 44 (545) (-15) (530)
    (by decide) (by decide) (by decide) (RRow480part1) (by decide)
theorem RRow480 : checkR 480 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow480part0]
  decide
theorem ARow480part1 : blocks rTable aTable 480 448 49 = (174 : Int) := by
  exact blocks_piece rTable aTable 480 448 49 9 481 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 480 439 481 (by decide)) (by decide)
theorem ARow480part0 : blocks rTable aTable 480 480 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 480 480 2 32 49 (-135) (174) (39)
    (by decide) (by decide) (by decide) (ARow480part1) (by decide)
theorem ARow480 : checkA 480 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (480 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow480part0]
  decide
theorem RRow481part1 : blocks chiPrefix (fun q => (q : Int)) 481 449 44 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 481 449 44 10 482 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 481 439 482 (by decide)) (by decide)
theorem RRow481part0 : blocks chiPrefix (fun q => (q : Int)) 481 481 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 481 481 1 32 44 (544) (-14) (530)
    (by decide) (by decide) (by decide) (RRow481part1) (by decide)
theorem RRow481 : checkR 481 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow481part0]
  decide
theorem ARow481part1 : blocks rTable aTable 481 449 49 = (174 : Int) := by
  exact blocks_piece rTable aTable 481 449 49 9 482 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 481 440 482 (by decide)) (by decide)
theorem ARow481part0 : blocks rTable aTable 481 481 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 481 481 2 32 49 (-135) (174) (39)
    (by decide) (by decide) (by decide) (ARow481part1) (by decide)
theorem ARow481 : checkA 481 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (481 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow481part0]
  decide
theorem RRow482part1 : blocks chiPrefix (fun q => (q : Int)) 482 450 44 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 482 450 44 10 483 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 482 440 483 (by decide)) (by decide)
theorem RRow482part0 : blocks chiPrefix (fun q => (q : Int)) 482 482 1 = (532 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 482 482 1 32 44 (545) (-13) (532)
    (by decide) (by decide) (by decide) (RRow482part1) (by decide)
theorem RRow482 : checkR 482 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow482part0]
  decide
theorem ARow482part1 : blocks rTable aTable 482 450 49 = (174 : Int) := by
  exact blocks_piece rTable aTable 482 450 49 9 483 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 482 441 483 (by decide)) (by decide)
theorem ARow482part0 : blocks rTable aTable 482 482 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 482 482 2 32 49 (-137) (174) (37)
    (by decide) (by decide) (by decide) (ARow482part1) (by decide)
theorem ARow482 : checkA 482 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (482 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow482part0]
  decide
theorem RRow483part1 : blocks chiPrefix (fun q => (q : Int)) 483 451 44 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 483 451 44 10 484 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 483 441 484 (by decide)) (by decide)
theorem RRow483part0 : blocks chiPrefix (fun q => (q : Int)) 483 483 1 = (532 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 483 483 1 32 44 (544) (-12) (532)
    (by decide) (by decide) (by decide) (RRow483part1) (by decide)
theorem RRow483 : checkR 483 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow483part0]
  decide
theorem ARow483part1 : blocks rTable aTable 483 451 49 = (174 : Int) := by
  exact blocks_piece rTable aTable 483 451 49 9 484 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 483 442 484 (by decide)) (by decide)
theorem ARow483part0 : blocks rTable aTable 483 483 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 483 483 2 32 49 (-137) (174) (37)
    (by decide) (by decide) (by decide) (ARow483part1) (by decide)
theorem ARow483 : checkA 483 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (483 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow483part0]
  decide
theorem RRow484part1 : blocks chiPrefix (fun q => (q : Int)) 484 452 41 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 484 452 41 11 485 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 484 441 485 (by decide)) (by decide)
theorem RRow484part0 : blocks chiPrefix (fun q => (q : Int)) 484 484 1 = (535 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 484 484 1 32 41 (524) (11) (535)
    (by decide) (by decide) (by decide) (RRow484part1) (by decide)
theorem RRow484 : checkR 484 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow484part0]
  decide
theorem ARow484part1 : blocks rTable aTable 484 452 45 = (183 : Int) := by
  exact blocks_piece rTable aTable 484 452 45 10 485 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 484 442 485 (by decide)) (by decide)
theorem ARow484part0 : blocks rTable aTable 484 484 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 484 484 2 32 45 (-147) (183) (36)
    (by decide) (by decide) (by decide) (ARow484part1) (by decide)
theorem ARow484 : checkA 484 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (484 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow484part0]
  decide
theorem RRow485part1 : blocks chiPrefix (fun q => (q : Int)) 485 453 41 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 485 453 41 11 486 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 485 442 486 (by decide)) (by decide)
theorem RRow485part0 : blocks chiPrefix (fun q => (q : Int)) 485 485 1 = (535 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 485 485 1 32 41 (524) (11) (535)
    (by decide) (by decide) (by decide) (RRow485part1) (by decide)
theorem RRow485 : checkR 485 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow485part0]
  decide
theorem ARow485part1 : blocks rTable aTable 485 453 45 = (183 : Int) := by
  exact blocks_piece rTable aTable 485 453 45 10 486 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 485 443 486 (by decide)) (by decide)
theorem ARow485part0 : blocks rTable aTable 485 485 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 485 485 2 32 45 (-147) (183) (36)
    (by decide) (by decide) (by decide) (ARow485part1) (by decide)
theorem ARow485 : checkA 485 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (485 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow485part0]
  decide
theorem RRow486part1 : blocks chiPrefix (fun q => (q : Int)) 486 454 41 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 486 454 41 11 487 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 486 443 487 (by decide)) (by decide)
theorem RRow486part0 : blocks chiPrefix (fun q => (q : Int)) 486 486 1 = (541 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 486 486 1 32 41 (528) (13) (541)
    (by decide) (by decide) (by decide) (RRow486part1) (by decide)
theorem RRow486 : checkR 486 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow486part0]
  decide
theorem ARow486part1 : blocks rTable aTable 486 454 45 = (195 : Int) := by
  exact blocks_piece rTable aTable 486 454 45 10 487 (195) (0) (195)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 486 444 487 (by decide)) (by decide)
theorem ARow486part0 : blocks rTable aTable 486 486 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 486 486 2 32 45 (-165) (195) (30)
    (by decide) (by decide) (by decide) (ARow486part1) (by decide)
theorem ARow486 : checkA 486 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (486 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow486part0]
  decide
theorem RRow487part1 : blocks chiPrefix (fun q => (q : Int)) 487 455 41 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 487 455 41 11 488 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 487 444 488 (by decide)) (by decide)
theorem RRow487part0 : blocks chiPrefix (fun q => (q : Int)) 487 487 1 = (541 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 487 487 1 32 41 (529) (12) (541)
    (by decide) (by decide) (by decide) (RRow487part1) (by decide)
theorem RRow487 : checkR 487 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow487part0]
  decide
theorem ARow487part1 : blocks rTable aTable 487 455 45 = (195 : Int) := by
  exact blocks_piece rTable aTable 487 455 45 10 488 (195) (0) (195)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 487 445 488 (by decide)) (by decide)
theorem ARow487part0 : blocks rTable aTable 487 487 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 487 487 2 32 45 (-165) (195) (30)
    (by decide) (by decide) (by decide) (ARow487part1) (by decide)
theorem ARow487 : checkA 487 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (487 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow487part0]
  decide
theorem RRow488part1 : blocks chiPrefix (fun q => (q : Int)) 488 456 41 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 488 456 41 11 489 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 488 445 489 (by decide)) (by decide)
theorem RRow488part0 : blocks chiPrefix (fun q => (q : Int)) 488 488 1 = (541 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 488 488 1 32 41 (530) (11) (541)
    (by decide) (by decide) (by decide) (RRow488part1) (by decide)
theorem RRow488 : checkR 488 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow488part0]
  decide
theorem ARow488part1 : blocks rTable aTable 488 456 45 = (195 : Int) := by
  exact blocks_piece rTable aTable 488 456 45 10 489 (195) (0) (195)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 488 446 489 (by decide)) (by decide)
theorem ARow488part0 : blocks rTable aTable 488 488 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 488 488 2 32 45 (-165) (195) (30)
    (by decide) (by decide) (by decide) (ARow488part1) (by decide)
theorem ARow488 : checkA 488 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (488 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow488part0]
  decide
theorem RRow489part1 : blocks chiPrefix (fun q => (q : Int)) 489 457 41 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 489 457 41 11 490 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 489 446 490 (by decide)) (by decide)
theorem RRow489part0 : blocks chiPrefix (fun q => (q : Int)) 489 489 1 = (545 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 489 489 1 32 41 (532) (13) (545)
    (by decide) (by decide) (by decide) (RRow489part1) (by decide)
theorem RRow489 : checkR 489 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow489part0]
  decide
theorem ARow489part1 : blocks rTable aTable 489 457 45 = (195 : Int) := by
  exact blocks_piece rTable aTable 489 457 45 10 490 (195) (0) (195)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 489 447 490 (by decide)) (by decide)
theorem ARow489part0 : blocks rTable aTable 489 489 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 489 489 2 32 45 (-169) (195) (26)
    (by decide) (by decide) (by decide) (ARow489part1) (by decide)
theorem ARow489 : checkA 489 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (489 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow489part0]
  decide
theorem RRow490part1 : blocks chiPrefix (fun q => (q : Int)) 490 458 41 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 490 458 41 11 491 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 490 447 491 (by decide)) (by decide)
theorem RRow490part0 : blocks chiPrefix (fun q => (q : Int)) 490 490 1 = (545 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 490 490 1 32 41 (532) (13) (545)
    (by decide) (by decide) (by decide) (RRow490part1) (by decide)
theorem RRow490 : checkR 490 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow490part0]
  decide
theorem ARow490part1 : blocks rTable aTable 490 458 45 = (195 : Int) := by
  exact blocks_piece rTable aTable 490 458 45 10 491 (195) (0) (195)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 490 448 491 (by decide)) (by decide)
theorem ARow490part0 : blocks rTable aTable 490 490 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 490 490 2 32 45 (-169) (195) (26)
    (by decide) (by decide) (by decide) (ARow490part1) (by decide)
theorem ARow490 : checkA 490 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (490 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow490part0]
  decide
theorem RRow491part1 : blocks chiPrefix (fun q => (q : Int)) 491 459 41 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 491 459 41 11 492 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 491 448 492 (by decide)) (by decide)
theorem RRow491part0 : blocks chiPrefix (fun q => (q : Int)) 491 491 1 = (547 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 491 491 1 32 41 (533) (14) (547)
    (by decide) (by decide) (by decide) (RRow491part1) (by decide)
theorem RRow491 : checkR 491 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow491part0]
  decide
theorem ARow491part1 : blocks rTable aTable 491 459 45 = (197 : Int) := by
  exact blocks_piece rTable aTable 491 459 45 10 492 (197) (0) (197)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 491 449 492 (by decide)) (by decide)
theorem ARow491part0 : blocks rTable aTable 491 491 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 491 491 2 32 45 (-169) (197) (28)
    (by decide) (by decide) (by decide) (ARow491part1) (by decide)
theorem ARow491 : checkA 491 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (491 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow491part0]
  decide
theorem RRow492part1 : blocks chiPrefix (fun q => (q : Int)) 492 460 42 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 492 460 42 11 493 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 492 449 493 (by decide)) (by decide)
theorem RRow492part0 : blocks chiPrefix (fun q => (q : Int)) 492 492 1 = (551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 492 492 1 32 42 (547) (4) (551)
    (by decide) (by decide) (by decide) (RRow492part1) (by decide)
theorem RRow492 : checkR 492 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow492part0]
  decide
theorem ARow492part1 : blocks rTable aTable 492 460 45 = (201 : Int) := by
  exact blocks_piece rTable aTable 492 460 45 10 493 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 492 450 493 (by decide)) (by decide)
theorem ARow492part0 : blocks rTable aTable 492 492 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 492 492 2 32 45 (-177) (201) (24)
    (by decide) (by decide) (by decide) (ARow492part1) (by decide)
theorem ARow492 : checkA 492 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (492 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow492part0]
  decide
theorem RRow493part1 : blocks chiPrefix (fun q => (q : Int)) 493 461 42 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 493 461 42 11 494 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 493 450 494 (by decide)) (by decide)
theorem RRow493part0 : blocks chiPrefix (fun q => (q : Int)) 493 493 1 = (551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 493 493 1 32 42 (548) (3) (551)
    (by decide) (by decide) (by decide) (RRow493part1) (by decide)
theorem RRow493 : checkR 493 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow493part0]
  decide
theorem ARow493part1 : blocks rTable aTable 493 461 45 = (201 : Int) := by
  exact blocks_piece rTable aTable 493 461 45 10 494 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 493 451 494 (by decide)) (by decide)
theorem ARow493part0 : blocks rTable aTable 493 493 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 493 493 2 32 45 (-177) (201) (24)
    (by decide) (by decide) (by decide) (ARow493part1) (by decide)
theorem ARow493 : checkA 493 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (493 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow493part0]
  decide
theorem RRow494part1 : blocks chiPrefix (fun q => (q : Int)) 494 462 42 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 494 462 42 11 495 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 494 451 495 (by decide)) (by decide)
theorem RRow494part0 : blocks chiPrefix (fun q => (q : Int)) 494 494 1 = (551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 494 494 1 32 42 (549) (2) (551)
    (by decide) (by decide) (by decide) (RRow494part1) (by decide)
theorem RRow494 : checkR 494 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow494part0]
  decide
theorem ARow494part1 : blocks rTable aTable 494 462 45 = (201 : Int) := by
  exact blocks_piece rTable aTable 494 462 45 10 495 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 494 452 495 (by decide)) (by decide)
theorem ARow494part0 : blocks rTable aTable 494 494 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 494 494 2 32 45 (-177) (201) (24)
    (by decide) (by decide) (by decide) (ARow494part1) (by decide)
theorem ARow494 : checkA 494 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (494 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow494part0]
  decide
theorem RRow495part1 : blocks chiPrefix (fun q => (q : Int)) 495 463 42 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 495 463 42 11 496 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 495 452 496 (by decide)) (by decide)
theorem RRow495part0 : blocks chiPrefix (fun q => (q : Int)) 495 495 1 = (551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 495 495 1 32 42 (552) (-1) (551)
    (by decide) (by decide) (by decide) (RRow495part1) (by decide)
theorem RRow495 : checkR 495 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow495part0]
  decide
theorem ARow495part1 : blocks rTable aTable 495 463 46 = (201 : Int) := by
  exact blocks_piece rTable aTable 495 463 46 10 496 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 495 453 496 (by decide)) (by decide)
theorem ARow495part0 : blocks rTable aTable 495 495 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 495 495 2 32 46 (-177) (201) (24)
    (by decide) (by decide) (by decide) (ARow495part1) (by decide)
theorem ARow495 : checkA 495 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (495 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow495part0]
  decide
theorem RRow496part1 : blocks chiPrefix (fun q => (q : Int)) 496 464 42 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 496 464 42 11 497 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 496 453 497 (by decide)) (by decide)
theorem RRow496part0 : blocks chiPrefix (fun q => (q : Int)) 496 496 1 = (551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 496 496 1 32 42 (552) (-1) (551)
    (by decide) (by decide) (by decide) (RRow496part1) (by decide)
theorem RRow496 : checkR 496 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow496part0]
  decide
theorem ARow496part1 : blocks rTable aTable 496 464 46 = (201 : Int) := by
  exact blocks_piece rTable aTable 496 464 46 10 497 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 496 454 497 (by decide)) (by decide)
theorem ARow496part0 : blocks rTable aTable 496 496 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 496 496 2 32 46 (-177) (201) (24)
    (by decide) (by decide) (by decide) (ARow496part1) (by decide)
theorem ARow496 : checkA 496 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (496 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow496part0]
  decide
theorem RRow497part1 : blocks chiPrefix (fun q => (q : Int)) 497 465 42 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 497 465 42 11 498 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 497 454 498 (by decide)) (by decide)
theorem RRow497part0 : blocks chiPrefix (fun q => (q : Int)) 497 497 1 = (551 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 497 497 1 32 42 (552) (-1) (551)
    (by decide) (by decide) (by decide) (RRow497part1) (by decide)
theorem RRow497 : checkR 497 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow497part0]
  decide
theorem ARow497part1 : blocks rTable aTable 497 465 46 = (201 : Int) := by
  exact blocks_piece rTable aTable 497 465 46 10 498 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 497 455 498 (by decide)) (by decide)
theorem ARow497part0 : blocks rTable aTable 497 497 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 497 497 2 32 46 (-177) (201) (24)
    (by decide) (by decide) (by decide) (ARow497part1) (by decide)
theorem ARow497 : checkA 497 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (497 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow497part0]
  decide
theorem RRow498part1 : blocks chiPrefix (fun q => (q : Int)) 498 466 42 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 498 466 42 11 499 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 498 455 499 (by decide)) (by decide)
theorem RRow498part0 : blocks chiPrefix (fun q => (q : Int)) 498 498 1 = (555 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 498 498 1 32 42 (554) (1) (555)
    (by decide) (by decide) (by decide) (RRow498part1) (by decide)
theorem RRow498 : checkR 498 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow498part0]
  decide
theorem ARow498part1 : blocks rTable aTable 498 466 46 = (201 : Int) := by
  exact blocks_piece rTable aTable 498 466 46 10 499 (201) (0) (201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 498 456 499 (by decide)) (by decide)
theorem ARow498part0 : blocks rTable aTable 498 498 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 498 498 2 32 46 (-173) (201) (28)
    (by decide) (by decide) (by decide) (ARow498part1) (by decide)
theorem ARow498 : checkA 498 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (498 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow498part0]
  decide
theorem RRow499part1 : blocks chiPrefix (fun q => (q : Int)) 499 467 42 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 499 467 42 11 500 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 499 456 500 (by decide)) (by decide)
theorem RRow499part0 : blocks chiPrefix (fun q => (q : Int)) 499 499 1 = (557 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 499 499 1 32 42 (555) (2) (557)
    (by decide) (by decide) (by decide) (RRow499part1) (by decide)
theorem RRow499 : checkR 499 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow499part0]
  decide
theorem ARow499part1 : blocks rTable aTable 499 467 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 499 467 46 10 500 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 499 457 500 (by decide)) (by decide)
theorem ARow499part0 : blocks rTable aTable 499 499 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 499 499 2 32 46 (-173) (203) (30)
    (by decide) (by decide) (by decide) (ARow499part1) (by decide)
theorem ARow499 : checkA 499 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (499 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow499part0]
  decide
theorem RRow500part1 : blocks chiPrefix (fun q => (q : Int)) 500 468 42 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 500 468 42 11 501 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 500 457 501 (by decide)) (by decide)
theorem RRow500part0 : blocks chiPrefix (fun q => (q : Int)) 500 500 1 = (557 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 500 500 1 32 42 (556) (1) (557)
    (by decide) (by decide) (by decide) (RRow500part1) (by decide)
theorem RRow500 : checkR 500 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow500part0]
  decide
theorem ARow500part1 : blocks rTable aTable 500 468 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 500 468 46 10 501 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 500 458 501 (by decide)) (by decide)
theorem ARow500part0 : blocks rTable aTable 500 500 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 500 500 2 32 46 (-173) (203) (30)
    (by decide) (by decide) (by decide) (ARow500part1) (by decide)
theorem ARow500 : checkA 500 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (500 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow500part0]
  decide
theorem RRow501part1 : blocks chiPrefix (fun q => (q : Int)) 501 469 42 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 501 469 42 11 502 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 501 458 502 (by decide)) (by decide)
theorem RRow501part0 : blocks chiPrefix (fun q => (q : Int)) 501 501 1 = (557 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 501 501 1 32 42 (558) (-1) (557)
    (by decide) (by decide) (by decide) (RRow501part1) (by decide)
theorem RRow501 : checkR 501 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow501part0]
  decide
theorem ARow501part1 : blocks rTable aTable 501 469 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 501 469 46 10 502 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 501 459 502 (by decide)) (by decide)
theorem ARow501part0 : blocks rTable aTable 501 501 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 501 501 2 32 46 (-173) (203) (30)
    (by decide) (by decide) (by decide) (ARow501part1) (by decide)
theorem ARow501 : checkA 501 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (501 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow501part0]
  decide
theorem RRow502part1 : blocks chiPrefix (fun q => (q : Int)) 502 470 42 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 502 470 42 11 503 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 502 459 503 (by decide)) (by decide)
theorem RRow502part0 : blocks chiPrefix (fun q => (q : Int)) 502 502 1 = (559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 502 502 1 32 42 (559) (0) (559)
    (by decide) (by decide) (by decide) (RRow502part1) (by decide)
theorem RRow502 : checkR 502 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow502part0]
  decide
theorem ARow502part1 : blocks rTable aTable 502 470 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 502 470 46 10 503 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 502 460 503 (by decide)) (by decide)
theorem ARow502part0 : blocks rTable aTable 502 502 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 502 502 2 32 46 (-175) (203) (28)
    (by decide) (by decide) (by decide) (ARow502part1) (by decide)
theorem ARow502 : checkA 502 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (502 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow502part0]
  decide
theorem RRow503part1 : blocks chiPrefix (fun q => (q : Int)) 503 471 42 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 503 471 42 11 504 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 503 460 504 (by decide)) (by decide)
theorem RRow503part0 : blocks chiPrefix (fun q => (q : Int)) 503 503 1 = (559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 503 503 1 32 42 (560) (-1) (559)
    (by decide) (by decide) (by decide) (RRow503part1) (by decide)
theorem RRow503 : checkR 503 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow503part0]
  decide
theorem ARow503part1 : blocks rTable aTable 503 471 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 503 471 46 10 504 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 503 461 504 (by decide)) (by decide)
theorem ARow503part0 : blocks rTable aTable 503 503 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 503 503 2 32 46 (-175) (203) (28)
    (by decide) (by decide) (by decide) (ARow503part1) (by decide)
theorem ARow503 : checkA 503 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (503 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow503part0]
  decide
theorem RRow504part1 : blocks chiPrefix (fun q => (q : Int)) 504 472 43 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 504 472 43 11 505 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 504 461 505 (by decide)) (by decide)
theorem RRow504part0 : blocks chiPrefix (fun q => (q : Int)) 504 504 1 = (559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 504 504 1 32 43 (561) (-2) (559)
    (by decide) (by decide) (by decide) (RRow504part1) (by decide)
theorem RRow504 : checkR 504 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow504part0]
  decide
theorem ARow504part1 : blocks rTable aTable 504 472 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 504 472 46 10 505 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 504 462 505 (by decide)) (by decide)
theorem ARow504part0 : blocks rTable aTable 504 504 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 504 504 2 32 46 (-175) (203) (28)
    (by decide) (by decide) (by decide) (ARow504part1) (by decide)
theorem ARow504 : checkA 504 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (504 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow504part0]
  decide
theorem RRow505part1 : blocks chiPrefix (fun q => (q : Int)) 505 473 43 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 505 473 43 11 506 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 505 462 506 (by decide)) (by decide)
theorem RRow505part0 : blocks chiPrefix (fun q => (q : Int)) 505 505 1 = (559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 505 505 1 32 43 (561) (-2) (559)
    (by decide) (by decide) (by decide) (RRow505part1) (by decide)
theorem RRow505 : checkR 505 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow505part0]
  decide
theorem ARow505part1 : blocks rTable aTable 505 473 46 = (203 : Int) := by
  exact blocks_piece rTable aTable 505 473 46 10 506 (203) (0) (203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 505 463 506 (by decide)) (by decide)
theorem ARow505part0 : blocks rTable aTable 505 505 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 505 505 2 32 46 (-175) (203) (28)
    (by decide) (by decide) (by decide) (ARow505part1) (by decide)
theorem ARow505 : checkA 505 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (505 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow505part0]
  decide
theorem RRow506part1 : blocks chiPrefix (fun q => (q : Int)) 506 474 39 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 506 474 39 12 507 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 506 462 507 (by decide)) (by decide)
theorem RRow506part0 : blocks chiPrefix (fun q => (q : Int)) 506 506 1 = (559 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 506 506 1 32 39 (562) (-3) (559)
    (by decide) (by decide) (by decide) (RRow506part1) (by decide)
theorem RRow506 : checkR 506 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow506part0]
  decide
theorem ARow506part1 : blocks rTable aTable 506 474 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 506 474 43 11 507 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 506 463 507 (by decide)) (by decide)
theorem ARow506part0 : blocks rTable aTable 506 506 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 506 506 2 32 43 (-179) (207) (28)
    (by decide) (by decide) (by decide) (ARow506part1) (by decide)
theorem ARow506 : checkA 506 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (506 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow506part0]
  decide
theorem RRow507part1 : blocks chiPrefix (fun q => (q : Int)) 507 475 40 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 507 475 40 12 508 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 507 463 508 (by decide)) (by decide)
theorem RRow507part0 : blocks chiPrefix (fun q => (q : Int)) 507 507 1 = (561 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 507 507 1 32 40 (550) (11) (561)
    (by decide) (by decide) (by decide) (RRow507part1) (by decide)
theorem RRow507 : checkR 507 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow507part0]
  decide
theorem ARow507part1 : blocks rTable aTable 507 475 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 507 475 43 11 508 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 507 464 508 (by decide)) (by decide)
theorem ARow507part0 : blocks rTable aTable 507 507 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 507 507 2 32 43 (-181) (207) (26)
    (by decide) (by decide) (by decide) (ARow507part1) (by decide)
theorem ARow507 : checkA 507 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (507 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow507part0]
  decide
theorem RRow508part1 : blocks chiPrefix (fun q => (q : Int)) 508 476 40 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 508 476 40 12 509 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 508 464 509 (by decide)) (by decide)
theorem RRow508part0 : blocks chiPrefix (fun q => (q : Int)) 508 508 1 = (561 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 508 508 1 32 40 (551) (10) (561)
    (by decide) (by decide) (by decide) (RRow508part1) (by decide)
theorem RRow508 : checkR 508 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow508part0]
  decide
theorem ARow508part1 : blocks rTable aTable 508 476 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 508 476 43 11 509 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 508 465 509 (by decide)) (by decide)
theorem ARow508part0 : blocks rTable aTable 508 508 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 508 508 2 32 43 (-181) (207) (26)
    (by decide) (by decide) (by decide) (ARow508part1) (by decide)
theorem ARow508 : checkA 508 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (508 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow508part0]
  decide
theorem RRow509part1 : blocks chiPrefix (fun q => (q : Int)) 509 477 40 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 509 477 40 12 510 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 509 465 510 (by decide)) (by decide)
theorem RRow509part0 : blocks chiPrefix (fun q => (q : Int)) 509 509 1 = (561 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 509 509 1 32 40 (552) (9) (561)
    (by decide) (by decide) (by decide) (RRow509part1) (by decide)
theorem RRow509 : checkR 509 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow509part0]
  decide
theorem ARow509part1 : blocks rTable aTable 509 477 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 509 477 43 11 510 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 509 466 510 (by decide)) (by decide)
theorem ARow509part0 : blocks rTable aTable 509 509 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 509 509 2 32 43 (-181) (207) (26)
    (by decide) (by decide) (by decide) (ARow509part1) (by decide)
theorem ARow509 : checkA 509 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (509 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow509part0]
  decide
theorem RRow510part1 : blocks chiPrefix (fun q => (q : Int)) 510 478 40 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 510 478 40 12 511 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 510 466 511 (by decide)) (by decide)
theorem RRow510part0 : blocks chiPrefix (fun q => (q : Int)) 510 510 1 = (561 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 510 510 1 32 40 (553) (8) (561)
    (by decide) (by decide) (by decide) (RRow510part1) (by decide)
theorem RRow510 : checkR 510 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow510part0]
  decide
theorem ARow510part1 : blocks rTable aTable 510 478 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 510 478 43 11 511 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 510 467 511 (by decide)) (by decide)
theorem ARow510part0 : blocks rTable aTable 510 510 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 510 510 2 32 43 (-181) (207) (26)
    (by decide) (by decide) (by decide) (ARow510part1) (by decide)
theorem ARow510 : checkA 510 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (510 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow510part0]
  decide
theorem RRow511part1 : blocks chiPrefix (fun q => (q : Int)) 511 479 40 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 511 479 40 12 512 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 511 467 512 (by decide)) (by decide)
theorem RRow511part0 : blocks chiPrefix (fun q => (q : Int)) 511 511 1 = (561 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 511 511 1 32 40 (553) (8) (561)
    (by decide) (by decide) (by decide) (RRow511part1) (by decide)
theorem RRow511 : checkR 511 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow511part0]
  decide
theorem ARow511part1 : blocks rTable aTable 511 479 43 = (207 : Int) := by
  exact blocks_piece rTable aTable 511 479 43 11 512 (207) (0) (207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 511 468 512 (by decide)) (by decide)
theorem ARow511part0 : blocks rTable aTable 511 511 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 511 511 2 32 43 (-181) (207) (26)
    (by decide) (by decide) (by decide) (ARow511part1) (by decide)
theorem ARow511 : checkA 511 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (511 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow511part0]
  decide
theorem RLow15 : (List.range' 480 32).all checkR = true := by
  change (checkR 480 && checkR 481 && checkR 482 && checkR 483 && checkR 484 && checkR 485 && checkR 486 && checkR 487 && checkR 488 && checkR 489 && checkR 490 && checkR 491 && checkR 492 && checkR 493 && checkR 494 && checkR 495 && checkR 496 && checkR 497 && checkR 498 && checkR 499 && checkR 500 && checkR 501 && checkR 502 && checkR 503 && checkR 504 && checkR 505 && checkR 506 && checkR 507 && checkR 508 && checkR 509 && checkR 510 && checkR 511 && true) = true
  simp only [RRow480, RRow481, RRow482, RRow483, RRow484, RRow485, RRow486, RRow487, RRow488, RRow489, RRow490, RRow491, RRow492, RRow493, RRow494, RRow495, RRow496, RRow497, RRow498, RRow499, RRow500, RRow501, RRow502, RRow503, RRow504, RRow505, RRow506, RRow507, RRow508, RRow509, RRow510, RRow511, Bool.true_and]
theorem ALow15 : (List.range' 480 32).all checkA = true := by
  change (checkA 480 && checkA 481 && checkA 482 && checkA 483 && checkA 484 && checkA 485 && checkA 486 && checkA 487 && checkA 488 && checkA 489 && checkA 490 && checkA 491 && checkA 492 && checkA 493 && checkA 494 && checkA 495 && checkA 496 && checkA 497 && checkA 498 && checkA 499 && checkA 500 && checkA 501 && checkA 502 && checkA 503 && checkA 504 && checkA 505 && checkA 506 && checkA 507 && checkA 508 && checkA 509 && checkA 510 && checkA 511 && true) = true
  simp only [ARow480, ARow481, ARow482, ARow483, ARow484, ARow485, ARow486, ARow487, ARow488, ARow489, ARow490, ARow491, ARow492, ARow493, ARow494, ARow495, ARow496, ARow497, ARow498, ARow499, ARow500, ARow501, ARow502, ARow503, ARow504, ARow505, ARow506, ARow507, ARow508, ARow509, ARow510, ARow511, Bool.true_and]
end SunIdealNumeric

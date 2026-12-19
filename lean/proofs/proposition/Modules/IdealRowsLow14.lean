import IdealNumericParts
namespace SunIdealNumeric
theorem RRow448part1 : blocks chiPrefix (fun q => (q : Int)) 448 416 45 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 448 416 45 9 449 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 448 407 449 (by decide)) (by decide)
theorem RRow448part0 : blocks chiPrefix (fun q => (q : Int)) 448 448 1 = (491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 448 448 1 32 45 (505) (-14) (491)
    (by decide) (by decide) (by decide) (RRow448part1) (by decide)
theorem RRow448 : checkR 448 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow448part0]
  decide
theorem ARow448part1 : blocks rTable aTable 448 416 50 = (142 : Int) := by
  exact blocks_piece rTable aTable 448 416 50 8 449 (142) (0) (142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 448 408 449 (by decide)) (by decide)
theorem ARow448part0 : blocks rTable aTable 448 448 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 448 448 2 32 50 (-88) (142) (54)
    (by decide) (by decide) (by decide) (ARow448part1) (by decide)
theorem ARow448 : checkA 448 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (448 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow448part0]
  decide
theorem RRow449part1 : blocks chiPrefix (fun q => (q : Int)) 449 417 45 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 449 417 45 9 450 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 449 408 450 (by decide)) (by decide)
theorem RRow449part0 : blocks chiPrefix (fun q => (q : Int)) 449 449 1 = (493 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 449 449 1 32 45 (506) (-13) (493)
    (by decide) (by decide) (by decide) (RRow449part1) (by decide)
theorem RRow449 : checkR 449 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow449part0]
  decide
theorem ARow449part1 : blocks rTable aTable 449 417 50 = (144 : Int) := by
  exact blocks_piece rTable aTable 449 417 50 8 450 (144) (0) (144)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 449 409 450 (by decide)) (by decide)
theorem ARow449part0 : blocks rTable aTable 449 449 2 = (56 : Int) := by
  exact blocks_piece rTable aTable 449 449 2 32 50 (-88) (144) (56)
    (by decide) (by decide) (by decide) (ARow449part1) (by decide)
theorem ARow449 : checkA 449 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (449 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow449part0]
  decide
theorem RRow450part1 : blocks chiPrefix (fun q => (q : Int)) 450 418 46 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 450 418 46 9 451 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 450 409 451 (by decide)) (by decide)
theorem RRow450part0 : blocks chiPrefix (fun q => (q : Int)) 450 450 1 = (496 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 450 450 1 32 46 (498) (-2) (496)
    (by decide) (by decide) (by decide) (RRow450part1) (by decide)
theorem RRow450 : checkR 450 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow450part0]
  decide
theorem ARow450part1 : blocks rTable aTable 450 418 51 = (144 : Int) := by
  exact blocks_piece rTable aTable 450 418 51 8 451 (144) (0) (144)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 450 410 451 (by decide)) (by decide)
theorem ARow450part0 : blocks rTable aTable 450 450 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 450 450 2 32 51 (-91) (144) (53)
    (by decide) (by decide) (by decide) (ARow450part1) (by decide)
theorem ARow450 : checkA 450 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (450 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow450part0]
  decide
theorem RRow451part1 : blocks chiPrefix (fun q => (q : Int)) 451 419 46 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 451 419 46 9 452 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 451 410 452 (by decide)) (by decide)
theorem RRow451part0 : blocks chiPrefix (fun q => (q : Int)) 451 451 1 = (500 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 451 451 1 32 46 (501) (-1) (500)
    (by decide) (by decide) (by decide) (RRow451part1) (by decide)
theorem RRow451 : checkR 451 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow451part0]
  decide
theorem ARow451part1 : blocks rTable aTable 451 419 51 = (148 : Int) := by
  exact blocks_piece rTable aTable 451 419 51 8 452 (148) (0) (148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 451 411 452 (by decide)) (by decide)
theorem ARow451part0 : blocks rTable aTable 451 451 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 451 451 2 32 51 (-99) (148) (49)
    (by decide) (by decide) (by decide) (ARow451part1) (by decide)
theorem ARow451 : checkA 451 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (451 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow451part0]
  decide
theorem RRow452part1 : blocks chiPrefix (fun q => (q : Int)) 452 420 46 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 452 420 46 9 453 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 452 411 453 (by decide)) (by decide)
theorem RRow452part0 : blocks chiPrefix (fun q => (q : Int)) 452 452 1 = (502 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 452 452 1 32 46 (502) (0) (502)
    (by decide) (by decide) (by decide) (RRow452part1) (by decide)
theorem RRow452 : checkR 452 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow452part0]
  decide
theorem ARow452part1 : blocks rTable aTable 452 420 51 = (150 : Int) := by
  exact blocks_piece rTable aTable 452 420 51 8 453 (150) (0) (150)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 452 412 453 (by decide)) (by decide)
theorem ARow452part0 : blocks rTable aTable 452 452 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 452 452 2 32 51 (-99) (150) (51)
    (by decide) (by decide) (by decide) (ARow452part1) (by decide)
theorem ARow452 : checkA 452 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (452 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow452part0]
  decide
theorem RRow453part1 : blocks chiPrefix (fun q => (q : Int)) 453 421 46 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 453 421 46 9 454 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 453 412 454 (by decide)) (by decide)
theorem RRow453part0 : blocks chiPrefix (fun q => (q : Int)) 453 453 1 = (502 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 453 453 1 32 46 (504) (-2) (502)
    (by decide) (by decide) (by decide) (RRow453part1) (by decide)
theorem RRow453 : checkR 453 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow453part0]
  decide
theorem ARow453part1 : blocks rTable aTable 453 421 51 = (150 : Int) := by
  exact blocks_piece rTable aTable 453 421 51 8 454 (150) (0) (150)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 453 413 454 (by decide)) (by decide)
theorem ARow453part0 : blocks rTable aTable 453 453 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 453 453 2 32 51 (-99) (150) (51)
    (by decide) (by decide) (by decide) (ARow453part1) (by decide)
theorem ARow453 : checkA 453 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (453 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow453part0]
  decide
theorem RRow454part1 : blocks chiPrefix (fun q => (q : Int)) 454 422 46 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 454 422 46 9 455 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 454 413 455 (by decide)) (by decide)
theorem RRow454part0 : blocks chiPrefix (fun q => (q : Int)) 454 454 1 = (504 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 454 454 1 32 46 (505) (-1) (504)
    (by decide) (by decide) (by decide) (RRow454part1) (by decide)
theorem RRow454 : checkR 454 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow454part0]
  decide
theorem ARow454part1 : blocks rTable aTable 454 422 51 = (150 : Int) := by
  exact blocks_piece rTable aTable 454 422 51 8 455 (150) (0) (150)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 454 414 455 (by decide)) (by decide)
theorem ARow454part0 : blocks rTable aTable 454 454 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 454 454 2 32 51 (-101) (150) (49)
    (by decide) (by decide) (by decide) (ARow454part1) (by decide)
theorem ARow454 : checkA 454 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (454 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow454part0]
  decide
theorem RRow455part1 : blocks chiPrefix (fun q => (q : Int)) 455 423 46 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 455 423 46 9 456 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 455 414 456 (by decide)) (by decide)
theorem RRow455part0 : blocks chiPrefix (fun q => (q : Int)) 455 455 1 = (504 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 455 455 1 32 46 (504) (0) (504)
    (by decide) (by decide) (by decide) (RRow455part1) (by decide)
theorem RRow455 : checkR 455 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow455part0]
  decide
theorem ARow455part1 : blocks rTable aTable 455 423 51 = (150 : Int) := by
  exact blocks_piece rTable aTable 455 423 51 8 456 (150) (0) (150)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 455 415 456 (by decide)) (by decide)
theorem ARow455part0 : blocks rTable aTable 455 455 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 455 455 2 32 51 (-101) (150) (49)
    (by decide) (by decide) (by decide) (ARow455part1) (by decide)
theorem ARow455 : checkA 455 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (455 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow455part0]
  decide
theorem RRow456part1 : blocks chiPrefix (fun q => (q : Int)) 456 424 46 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 456 424 46 9 457 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 456 415 457 (by decide)) (by decide)
theorem RRow456part0 : blocks chiPrefix (fun q => (q : Int)) 456 456 1 = (508 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 456 456 1 32 46 (507) (1) (508)
    (by decide) (by decide) (by decide) (RRow456part1) (by decide)
theorem RRow456 : checkR 456 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow456part0]
  decide
theorem ARow456part1 : blocks rTable aTable 456 424 51 = (150 : Int) := by
  exact blocks_piece rTable aTable 456 424 51 8 457 (150) (0) (150)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 456 416 457 (by decide)) (by decide)
theorem ARow456part0 : blocks rTable aTable 456 456 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 456 456 2 32 51 (-97) (150) (53)
    (by decide) (by decide) (by decide) (ARow456part1) (by decide)
theorem ARow456 : checkA 456 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (456 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow456part0]
  decide
theorem RRow457part1 : blocks chiPrefix (fun q => (q : Int)) 457 425 46 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 457 425 46 9 458 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 457 416 458 (by decide)) (by decide)
theorem RRow457part0 : blocks chiPrefix (fun q => (q : Int)) 457 457 1 = (510 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 457 457 1 32 46 (508) (2) (510)
    (by decide) (by decide) (by decide) (RRow457part1) (by decide)
theorem RRow457 : checkR 457 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow457part0]
  decide
theorem ARow457part1 : blocks rTable aTable 457 425 51 = (152 : Int) := by
  exact blocks_piece rTable aTable 457 425 51 8 458 (152) (0) (152)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 457 417 458 (by decide)) (by decide)
theorem ARow457part0 : blocks rTable aTable 457 457 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 457 457 2 32 51 (-97) (152) (55)
    (by decide) (by decide) (by decide) (ARow457part1) (by decide)
theorem ARow457 : checkA 457 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (457 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow457part0]
  decide
theorem RRow458part1 : blocks chiPrefix (fun q => (q : Int)) 458 426 46 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 458 426 46 9 459 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 458 417 459 (by decide)) (by decide)
theorem RRow458part0 : blocks chiPrefix (fun q => (q : Int)) 458 458 1 = (510 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 458 458 1 32 46 (509) (1) (510)
    (by decide) (by decide) (by decide) (RRow458part1) (by decide)
theorem RRow458 : checkR 458 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow458part0]
  decide
theorem ARow458part1 : blocks rTable aTable 458 426 51 = (152 : Int) := by
  exact blocks_piece rTable aTable 458 426 51 8 459 (152) (0) (152)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 458 418 459 (by decide)) (by decide)
theorem ARow458part0 : blocks rTable aTable 458 458 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 458 458 2 32 51 (-97) (152) (55)
    (by decide) (by decide) (by decide) (ARow458part1) (by decide)
theorem ARow458 : checkA 458 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (458 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow458part0]
  decide
theorem RRow459part1 : blocks chiPrefix (fun q => (q : Int)) 459 427 46 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 459 427 46 9 460 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 459 418 460 (by decide)) (by decide)
theorem RRow459part0 : blocks chiPrefix (fun q => (q : Int)) 459 459 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 459 459 1 32 46 (514) (4) (518)
    (by decide) (by decide) (by decide) (RRow459part1) (by decide)
theorem RRow459 : checkR 459 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow459part0]
  decide
theorem ARow459part1 : blocks rTable aTable 459 427 52 = (148 : Int) := by
  exact blocks_piece rTable aTable 459 427 52 8 460 (148) (0) (148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 459 419 460 (by decide)) (by decide)
theorem ARow459part0 : blocks rTable aTable 459 459 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 459 459 2 32 52 (-101) (148) (47)
    (by decide) (by decide) (by decide) (ARow459part1) (by decide)
theorem ARow459 : checkA 459 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (459 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow459part0]
  decide
theorem RRow460part1 : blocks chiPrefix (fun q => (q : Int)) 460 428 47 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 460 428 47 9 461 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 460 419 461 (by decide)) (by decide)
theorem RRow460part0 : blocks chiPrefix (fun q => (q : Int)) 460 460 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 460 460 1 32 47 (513) (5) (518)
    (by decide) (by decide) (by decide) (RRow460part1) (by decide)
theorem RRow460 : checkR 460 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow460part0]
  decide
theorem ARow460part1 : blocks rTable aTable 460 428 52 = (148 : Int) := by
  exact blocks_piece rTable aTable 460 428 52 8 461 (148) (0) (148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 460 420 461 (by decide)) (by decide)
theorem ARow460part0 : blocks rTable aTable 460 460 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 460 460 2 32 52 (-101) (148) (47)
    (by decide) (by decide) (by decide) (ARow460part1) (by decide)
theorem ARow460 : checkA 460 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (460 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow460part0]
  decide
theorem RRow461part1 : blocks chiPrefix (fun q => (q : Int)) 461 429 47 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 461 429 47 9 462 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 461 420 462 (by decide)) (by decide)
theorem RRow461part0 : blocks chiPrefix (fun q => (q : Int)) 461 461 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 461 461 1 32 47 (514) (4) (518)
    (by decide) (by decide) (by decide) (RRow461part1) (by decide)
theorem RRow461 : checkR 461 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow461part0]
  decide
theorem ARow461part1 : blocks rTable aTable 461 429 52 = (148 : Int) := by
  exact blocks_piece rTable aTable 461 429 52 8 462 (148) (0) (148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 461 421 462 (by decide)) (by decide)
theorem ARow461part0 : blocks rTable aTable 461 461 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 461 461 2 32 52 (-101) (148) (47)
    (by decide) (by decide) (by decide) (ARow461part1) (by decide)
theorem ARow461 : checkA 461 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (461 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow461part0]
  decide
theorem RRow462part1 : blocks chiPrefix (fun q => (q : Int)) 462 430 43 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 462 430 43 10 463 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 462 420 463 (by decide)) (by decide)
theorem RRow462part0 : blocks chiPrefix (fun q => (q : Int)) 462 462 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 462 462 1 32 43 (516) (2) (518)
    (by decide) (by decide) (by decide) (RRow462part1) (by decide)
theorem RRow462 : checkR 462 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow462part0]
  decide
theorem ARow462part1 : blocks rTable aTable 462 430 47 = (172 : Int) := by
  exact blocks_piece rTable aTable 462 430 47 9 463 (172) (0) (172)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 462 421 463 (by decide)) (by decide)
theorem ARow462part0 : blocks rTable aTable 462 462 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 462 462 2 32 47 (-125) (172) (47)
    (by decide) (by decide) (by decide) (ARow462part1) (by decide)
theorem ARow462 : checkA 462 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (462 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow462part0]
  decide
theorem RRow463part1 : blocks chiPrefix (fun q => (q : Int)) 463 431 43 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 463 431 43 10 464 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 463 421 464 (by decide)) (by decide)
theorem RRow463part0 : blocks chiPrefix (fun q => (q : Int)) 463 463 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 463 463 1 32 43 (517) (1) (518)
    (by decide) (by decide) (by decide) (RRow463part1) (by decide)
theorem RRow463 : checkR 463 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow463part0]
  decide
theorem ARow463part1 : blocks rTable aTable 463 431 47 = (172 : Int) := by
  exact blocks_piece rTable aTable 463 431 47 9 464 (172) (0) (172)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 463 422 464 (by decide)) (by decide)
theorem ARow463part0 : blocks rTable aTable 463 463 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 463 463 2 32 47 (-125) (172) (47)
    (by decide) (by decide) (by decide) (ARow463part1) (by decide)
theorem ARow463 : checkA 463 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (463 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow463part0]
  decide
theorem RRow464part1 : blocks chiPrefix (fun q => (q : Int)) 464 432 43 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 464 432 43 10 465 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 464 422 465 (by decide)) (by decide)
theorem RRow464part0 : blocks chiPrefix (fun q => (q : Int)) 464 464 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 464 464 1 32 43 (517) (1) (518)
    (by decide) (by decide) (by decide) (RRow464part1) (by decide)
theorem RRow464 : checkR 464 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow464part0]
  decide
theorem ARow464part1 : blocks rTable aTable 464 432 47 = (172 : Int) := by
  exact blocks_piece rTable aTable 464 432 47 9 465 (172) (0) (172)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 464 423 465 (by decide)) (by decide)
theorem ARow464part0 : blocks rTable aTable 464 464 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 464 464 2 32 47 (-125) (172) (47)
    (by decide) (by decide) (by decide) (ARow464part1) (by decide)
theorem ARow464 : checkA 464 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (464 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow464part0]
  decide
theorem RRow465part1 : blocks chiPrefix (fun q => (q : Int)) 465 433 43 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 465 433 43 10 466 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 465 423 466 (by decide)) (by decide)
theorem RRow465part0 : blocks chiPrefix (fun q => (q : Int)) 465 465 1 = (518 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 465 465 1 32 43 (516) (2) (518)
    (by decide) (by decide) (by decide) (RRow465part1) (by decide)
theorem RRow465 : checkR 465 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow465part0]
  decide
theorem ARow465part1 : blocks rTable aTable 465 433 47 = (172 : Int) := by
  exact blocks_piece rTable aTable 465 433 47 9 466 (172) (0) (172)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 465 424 466 (by decide)) (by decide)
theorem ARow465part0 : blocks rTable aTable 465 465 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 465 465 2 32 47 (-125) (172) (47)
    (by decide) (by decide) (by decide) (ARow465part1) (by decide)
theorem ARow465 : checkA 465 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (465 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow465part0]
  decide
theorem RRow466part1 : blocks chiPrefix (fun q => (q : Int)) 466 434 43 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 466 434 43 10 467 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 466 424 467 (by decide)) (by decide)
theorem RRow466part0 : blocks chiPrefix (fun q => (q : Int)) 466 466 1 = (520 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 466 466 1 32 43 (517) (3) (520)
    (by decide) (by decide) (by decide) (RRow466part1) (by decide)
theorem RRow466 : checkR 466 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow466part0]
  decide
theorem ARow466part1 : blocks rTable aTable 466 434 47 = (172 : Int) := by
  exact blocks_piece rTable aTable 466 434 47 9 467 (172) (0) (172)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 466 425 467 (by decide)) (by decide)
theorem ARow466part0 : blocks rTable aTable 466 466 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 466 466 2 32 47 (-127) (172) (45)
    (by decide) (by decide) (by decide) (ARow466part1) (by decide)
theorem ARow466 : checkA 466 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (466 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow466part0]
  decide
theorem RRow467part1 : blocks chiPrefix (fun q => (q : Int)) 467 435 43 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 467 435 43 10 468 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 467 425 468 (by decide)) (by decide)
theorem RRow467part0 : blocks chiPrefix (fun q => (q : Int)) 467 467 1 = (522 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 467 467 1 32 43 (518) (4) (522)
    (by decide) (by decide) (by decide) (RRow467part1) (by decide)
theorem RRow467 : checkR 467 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow467part0]
  decide
theorem ARow467part1 : blocks rTable aTable 467 435 47 = (174 : Int) := by
  exact blocks_piece rTable aTable 467 435 47 9 468 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 467 426 468 (by decide)) (by decide)
theorem ARow467part0 : blocks rTable aTable 467 467 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 467 467 2 32 47 (-127) (174) (47)
    (by decide) (by decide) (by decide) (ARow467part1) (by decide)
theorem ARow467 : checkA 467 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (467 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow467part0]
  decide
theorem RRow468part1 : blocks chiPrefix (fun q => (q : Int)) 468 436 43 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 468 436 43 10 469 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 468 426 469 (by decide)) (by decide)
theorem RRow468part0 : blocks chiPrefix (fun q => (q : Int)) 468 468 1 = (522 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 468 468 1 32 43 (519) (3) (522)
    (by decide) (by decide) (by decide) (RRow468part1) (by decide)
theorem RRow468 : checkR 468 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow468part0]
  decide
theorem ARow468part1 : blocks rTable aTable 468 436 47 = (174 : Int) := by
  exact blocks_piece rTable aTable 468 436 47 9 469 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 468 427 469 (by decide)) (by decide)
theorem ARow468part0 : blocks rTable aTable 468 468 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 468 468 2 32 47 (-127) (174) (47)
    (by decide) (by decide) (by decide) (ARow468part1) (by decide)
theorem ARow468 : checkA 468 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (468 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow468part0]
  decide
theorem RRow469part1 : blocks chiPrefix (fun q => (q : Int)) 469 437 43 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 469 437 43 10 470 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 469 427 470 (by decide)) (by decide)
theorem RRow469part0 : blocks chiPrefix (fun q => (q : Int)) 469 469 1 = (522 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 469 469 1 32 43 (519) (3) (522)
    (by decide) (by decide) (by decide) (RRow469part1) (by decide)
theorem RRow469 : checkR 469 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow469part0]
  decide
theorem ARow469part1 : blocks rTable aTable 469 437 47 = (174 : Int) := by
  exact blocks_piece rTable aTable 469 437 47 9 470 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 469 428 470 (by decide)) (by decide)
theorem ARow469part0 : blocks rTable aTable 469 469 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 469 469 2 32 47 (-127) (174) (47)
    (by decide) (by decide) (by decide) (ARow469part1) (by decide)
theorem ARow469 : checkA 469 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (469 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow469part0]
  decide
theorem RRow470part1 : blocks chiPrefix (fun q => (q : Int)) 470 438 43 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 470 438 43 10 471 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 470 428 471 (by decide)) (by decide)
theorem RRow470part0 : blocks chiPrefix (fun q => (q : Int)) 470 470 1 = (522 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 470 470 1 32 43 (519) (3) (522)
    (by decide) (by decide) (by decide) (RRow470part1) (by decide)
theorem RRow470 : checkR 470 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow470part0]
  decide
theorem ARow470part1 : blocks rTable aTable 470 438 48 = (174 : Int) := by
  exact blocks_piece rTable aTable 470 438 48 9 471 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 470 429 471 (by decide)) (by decide)
theorem ARow470part0 : blocks rTable aTable 470 470 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 470 470 2 32 48 (-127) (174) (47)
    (by decide) (by decide) (by decide) (ARow470part1) (by decide)
theorem ARow470 : checkA 470 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (470 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow470part0]
  decide
theorem RRow471part1 : blocks chiPrefix (fun q => (q : Int)) 471 439 43 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 471 439 43 10 472 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 471 429 472 (by decide)) (by decide)
theorem RRow471part0 : blocks chiPrefix (fun q => (q : Int)) 471 471 1 = (522 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 471 471 1 32 43 (521) (1) (522)
    (by decide) (by decide) (by decide) (RRow471part1) (by decide)
theorem RRow471 : checkR 471 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow471part0]
  decide
theorem ARow471part1 : blocks rTable aTable 471 439 48 = (174 : Int) := by
  exact blocks_piece rTable aTable 471 439 48 9 472 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 471 430 472 (by decide)) (by decide)
theorem ARow471part0 : blocks rTable aTable 471 471 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 471 471 2 32 48 (-127) (174) (47)
    (by decide) (by decide) (by decide) (ARow471part1) (by decide)
theorem ARow471 : checkA 471 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (471 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow471part0]
  decide
theorem RRow472part1 : blocks chiPrefix (fun q => (q : Int)) 472 440 43 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 472 440 43 10 473 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 472 430 473 (by decide)) (by decide)
theorem RRow472part0 : blocks chiPrefix (fun q => (q : Int)) 472 472 1 = (524 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 472 472 1 32 43 (522) (2) (524)
    (by decide) (by decide) (by decide) (RRow472part1) (by decide)
theorem RRow472 : checkR 472 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow472part0]
  decide
theorem ARow472part1 : blocks rTable aTable 472 440 48 = (174 : Int) := by
  exact blocks_piece rTable aTable 472 440 48 9 473 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 472 431 473 (by decide)) (by decide)
theorem ARow472part0 : blocks rTable aTable 472 472 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 472 472 2 32 48 (-129) (174) (45)
    (by decide) (by decide) (by decide) (ARow472part1) (by decide)
theorem ARow472 : checkA 472 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (472 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow472part0]
  decide
theorem RRow473part1 : blocks chiPrefix (fun q => (q : Int)) 473 441 44 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 473 441 44 10 474 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 473 431 474 (by decide)) (by decide)
theorem RRow473part0 : blocks chiPrefix (fun q => (q : Int)) 473 473 1 = (528 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 473 473 1 32 44 (535) (-7) (528)
    (by decide) (by decide) (by decide) (RRow473part1) (by decide)
theorem RRow473 : checkR 473 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow473part0]
  decide
theorem ARow473part1 : blocks rTable aTable 473 441 48 = (178 : Int) := by
  exact blocks_piece rTable aTable 473 441 48 9 474 (178) (0) (178)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 473 432 474 (by decide)) (by decide)
theorem ARow473part0 : blocks rTable aTable 473 473 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 473 473 2 32 48 (-137) (178) (41)
    (by decide) (by decide) (by decide) (ARow473part1) (by decide)
theorem ARow473 : checkA 473 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (473 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow473part0]
  decide
theorem RRow474part1 : blocks chiPrefix (fun q => (q : Int)) 474 442 44 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 474 442 44 10 475 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 474 432 475 (by decide)) (by decide)
theorem RRow474part0 : blocks chiPrefix (fun q => (q : Int)) 474 474 1 = (528 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 474 474 1 32 44 (537) (-9) (528)
    (by decide) (by decide) (by decide) (RRow474part1) (by decide)
theorem RRow474 : checkR 474 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow474part0]
  decide
theorem ARow474part1 : blocks rTable aTable 474 442 48 = (178 : Int) := by
  exact blocks_piece rTable aTable 474 442 48 9 475 (178) (0) (178)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 474 433 475 (by decide)) (by decide)
theorem ARow474part0 : blocks rTable aTable 474 474 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 474 474 2 32 48 (-137) (178) (41)
    (by decide) (by decide) (by decide) (ARow474part1) (by decide)
theorem ARow474 : checkA 474 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (474 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow474part0]
  decide
theorem RRow475part1 : blocks chiPrefix (fun q => (q : Int)) 475 443 44 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 475 443 44 10 476 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 475 433 476 (by decide)) (by decide)
theorem RRow475part0 : blocks chiPrefix (fun q => (q : Int)) 475 475 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 475 475 1 32 44 (539) (-9) (530)
    (by decide) (by decide) (by decide) (RRow475part1) (by decide)
theorem RRow475 : checkR 475 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow475part0]
  decide
theorem ARow475part1 : blocks rTable aTable 475 443 48 = (180 : Int) := by
  exact blocks_piece rTable aTable 475 443 48 9 476 (180) (0) (180)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 475 434 476 (by decide)) (by decide)
theorem ARow475part0 : blocks rTable aTable 475 475 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 475 475 2 32 48 (-141) (180) (39)
    (by decide) (by decide) (by decide) (ARow475part1) (by decide)
theorem ARow475 : checkA 475 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (475 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow475part0]
  decide
theorem RRow476part1 : blocks chiPrefix (fun q => (q : Int)) 476 444 44 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 476 444 44 10 477 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 476 434 477 (by decide)) (by decide)
theorem RRow476part0 : blocks chiPrefix (fun q => (q : Int)) 476 476 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 476 476 1 32 44 (540) (-10) (530)
    (by decide) (by decide) (by decide) (RRow476part1) (by decide)
theorem RRow476 : checkR 476 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow476part0]
  decide
theorem ARow476part1 : blocks rTable aTable 476 444 48 = (180 : Int) := by
  exact blocks_piece rTable aTable 476 444 48 9 477 (180) (0) (180)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 476 435 477 (by decide)) (by decide)
theorem ARow476part0 : blocks rTable aTable 476 476 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 476 476 2 32 48 (-141) (180) (39)
    (by decide) (by decide) (by decide) (ARow476part1) (by decide)
theorem ARow476 : checkA 476 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (476 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow476part0]
  decide
theorem RRow477part1 : blocks chiPrefix (fun q => (q : Int)) 477 445 44 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 477 445 44 10 478 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 477 435 478 (by decide)) (by decide)
theorem RRow477part0 : blocks chiPrefix (fun q => (q : Int)) 477 477 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 477 477 1 32 44 (543) (-13) (530)
    (by decide) (by decide) (by decide) (RRow477part1) (by decide)
theorem RRow477 : checkR 477 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow477part0]
  decide
theorem ARow477part1 : blocks rTable aTable 477 445 48 = (180 : Int) := by
  exact blocks_piece rTable aTable 477 445 48 9 478 (180) (0) (180)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 477 436 478 (by decide)) (by decide)
theorem ARow477part0 : blocks rTable aTable 477 477 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 477 477 2 32 48 (-141) (180) (39)
    (by decide) (by decide) (by decide) (ARow477part1) (by decide)
theorem ARow477 : checkA 477 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (477 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow477part0]
  decide
theorem RRow478part1 : blocks chiPrefix (fun q => (q : Int)) 478 446 44 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 478 446 44 10 479 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 478 436 479 (by decide)) (by decide)
theorem RRow478part0 : blocks chiPrefix (fun q => (q : Int)) 478 478 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 478 478 1 32 44 (544) (-14) (530)
    (by decide) (by decide) (by decide) (RRow478part1) (by decide)
theorem RRow478 : checkR 478 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow478part0]
  decide
theorem ARow478part1 : blocks rTable aTable 478 446 48 = (180 : Int) := by
  exact blocks_piece rTable aTable 478 446 48 9 479 (180) (0) (180)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 478 437 479 (by decide)) (by decide)
theorem ARow478part0 : blocks rTable aTable 478 478 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 478 478 2 32 48 (-141) (180) (39)
    (by decide) (by decide) (by decide) (ARow478part1) (by decide)
theorem ARow478 : checkA 478 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (478 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow478part0]
  decide
theorem RRow479part1 : blocks chiPrefix (fun q => (q : Int)) 479 447 44 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 479 447 44 10 480 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 479 437 480 (by decide)) (by decide)
theorem RRow479part0 : blocks chiPrefix (fun q => (q : Int)) 479 479 1 = (530 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 479 479 1 32 44 (545) (-15) (530)
    (by decide) (by decide) (by decide) (RRow479part1) (by decide)
theorem RRow479 : checkR 479 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow479part0]
  decide
theorem ARow479part1 : blocks rTable aTable 479 447 48 = (180 : Int) := by
  exact blocks_piece rTable aTable 479 447 48 9 480 (180) (0) (180)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 479 438 480 (by decide)) (by decide)
theorem ARow479part0 : blocks rTable aTable 479 479 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 479 479 2 32 48 (-141) (180) (39)
    (by decide) (by decide) (by decide) (ARow479part1) (by decide)
theorem ARow479 : checkA 479 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (479 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow479part0]
  decide
theorem RLow14 : (List.range' 448 32).all checkR = true := by
  change (checkR 448 && checkR 449 && checkR 450 && checkR 451 && checkR 452 && checkR 453 && checkR 454 && checkR 455 && checkR 456 && checkR 457 && checkR 458 && checkR 459 && checkR 460 && checkR 461 && checkR 462 && checkR 463 && checkR 464 && checkR 465 && checkR 466 && checkR 467 && checkR 468 && checkR 469 && checkR 470 && checkR 471 && checkR 472 && checkR 473 && checkR 474 && checkR 475 && checkR 476 && checkR 477 && checkR 478 && checkR 479 && true) = true
  simp only [RRow448, RRow449, RRow450, RRow451, RRow452, RRow453, RRow454, RRow455, RRow456, RRow457, RRow458, RRow459, RRow460, RRow461, RRow462, RRow463, RRow464, RRow465, RRow466, RRow467, RRow468, RRow469, RRow470, RRow471, RRow472, RRow473, RRow474, RRow475, RRow476, RRow477, RRow478, RRow479, Bool.true_and]
theorem ALow14 : (List.range' 448 32).all checkA = true := by
  change (checkA 448 && checkA 449 && checkA 450 && checkA 451 && checkA 452 && checkA 453 && checkA 454 && checkA 455 && checkA 456 && checkA 457 && checkA 458 && checkA 459 && checkA 460 && checkA 461 && checkA 462 && checkA 463 && checkA 464 && checkA 465 && checkA 466 && checkA 467 && checkA 468 && checkA 469 && checkA 470 && checkA 471 && checkA 472 && checkA 473 && checkA 474 && checkA 475 && checkA 476 && checkA 477 && checkA 478 && checkA 479 && true) = true
  simp only [ARow448, ARow449, ARow450, ARow451, ARow452, ARow453, ARow454, ARow455, ARow456, ARow457, ARow458, ARow459, ARow460, ARow461, ARow462, ARow463, ARow464, ARow465, ARow466, ARow467, ARow468, ARow469, ARow470, ARow471, ARow472, ARow473, ARow474, ARow475, ARow476, ARow477, ARow478, ARow479, Bool.true_and]
end SunIdealNumeric

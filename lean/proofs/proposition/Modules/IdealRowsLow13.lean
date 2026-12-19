import IdealNumericParts
namespace SunIdealNumeric
theorem RRow416part1 : blocks chiPrefix (fun q => (q : Int)) 416 384 53 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 416 384 53 7 417 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 416 377 417 (by decide)) (by decide)
theorem RRow416part0 : blocks chiPrefix (fun q => (q : Int)) 416 416 1 = (460 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 416 416 1 32 53 (468) (-8) (460)
    (by decide) (by decide) (by decide) (RRow416part1) (by decide)
theorem RRow416 : checkR 416 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow416part0]
  decide
theorem ARow416part1 : blocks rTable aTable 416 384 60 = (123 : Int) := by
  exact blocks_piece rTable aTable 416 384 60 6 417 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 416 378 417 (by decide)) (by decide)
theorem ARow416part0 : blocks rTable aTable 416 416 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 416 416 2 32 60 (-84) (123) (39)
    (by decide) (by decide) (by decide) (ARow416part1) (by decide)
theorem ARow416 : checkA 416 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (416 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow416part0]
  decide
theorem RRow417part1 : blocks chiPrefix (fun q => (q : Int)) 417 385 53 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 417 385 53 7 418 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 417 378 418 (by decide)) (by decide)
theorem RRow417part0 : blocks chiPrefix (fun q => (q : Int)) 417 417 1 = (464 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 417 417 1 32 53 (470) (-6) (464)
    (by decide) (by decide) (by decide) (RRow417part1) (by decide)
theorem RRow417 : checkR 417 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow417part0]
  decide
theorem ARow417part1 : blocks rTable aTable 417 385 60 = (123 : Int) := by
  exact blocks_piece rTable aTable 417 385 60 6 418 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 417 379 418 (by decide)) (by decide)
theorem ARow417part0 : blocks rTable aTable 417 417 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 417 417 2 32 60 (-88) (123) (35)
    (by decide) (by decide) (by decide) (ARow417part1) (by decide)
theorem ARow417 : checkA 417 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (417 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow417part0]
  decide
theorem RRow418part1 : blocks chiPrefix (fun q => (q : Int)) 418 386 53 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 418 386 53 7 419 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 418 379 419 (by decide)) (by decide)
theorem RRow418part0 : blocks chiPrefix (fun q => (q : Int)) 418 418 1 = (468 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 418 418 1 32 53 (473) (-5) (468)
    (by decide) (by decide) (by decide) (RRow418part1) (by decide)
theorem RRow418 : checkR 418 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow418part0]
  decide
theorem ARow418part1 : blocks rTable aTable 418 386 60 = (123 : Int) := by
  exact blocks_piece rTable aTable 418 386 60 6 419 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 418 380 419 (by decide)) (by decide)
theorem ARow418part0 : blocks rTable aTable 418 418 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 418 418 2 32 60 (-84) (123) (39)
    (by decide) (by decide) (by decide) (ARow418part1) (by decide)
theorem ARow418 : checkA 418 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (418 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow418part0]
  decide
theorem RRow419part1 : blocks chiPrefix (fun q => (q : Int)) 419 387 53 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 419 387 53 7 420 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 419 380 420 (by decide)) (by decide)
theorem RRow419part0 : blocks chiPrefix (fun q => (q : Int)) 419 419 1 = (470 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 419 419 1 32 53 (474) (-4) (470)
    (by decide) (by decide) (by decide) (RRow419part1) (by decide)
theorem RRow419 : checkR 419 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow419part0]
  decide
theorem ARow419part1 : blocks rTable aTable 419 387 60 = (125 : Int) := by
  exact blocks_piece rTable aTable 419 387 60 6 420 (125) (0) (125)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 419 381 420 (by decide)) (by decide)
theorem ARow419part0 : blocks rTable aTable 419 419 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 419 419 2 32 60 (-84) (125) (41)
    (by decide) (by decide) (by decide) (ARow419part1) (by decide)
theorem ARow419 : checkA 419 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (419 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow419part0]
  decide
theorem RRow420part1 : blocks chiPrefix (fun q => (q : Int)) 420 388 47 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 420 388 47 8 421 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 420 380 421 (by decide)) (by decide)
theorem RRow420part0 : blocks chiPrefix (fun q => (q : Int)) 420 420 1 = (470 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 420 420 1 32 47 (465) (5) (470)
    (by decide) (by decide) (by decide) (RRow420part1) (by decide)
theorem RRow420 : checkR 420 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow420part0]
  decide
theorem ARow420part1 : blocks rTable aTable 420 388 53 = (135 : Int) := by
  exact blocks_piece rTable aTable 420 388 53 7 421 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 420 381 421 (by decide)) (by decide)
theorem ARow420part0 : blocks rTable aTable 420 420 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 420 420 2 32 53 (-94) (135) (41)
    (by decide) (by decide) (by decide) (ARow420part1) (by decide)
theorem ARow420 : checkA 420 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (420 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow420part0]
  decide
theorem RRow421part1 : blocks chiPrefix (fun q => (q : Int)) 421 389 47 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 421 389 47 8 422 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 421 381 422 (by decide)) (by decide)
theorem RRow421part0 : blocks chiPrefix (fun q => (q : Int)) 421 421 1 = (470 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 421 421 1 32 47 (466) (4) (470)
    (by decide) (by decide) (by decide) (RRow421part1) (by decide)
theorem RRow421 : checkR 421 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow421part0]
  decide
theorem ARow421part1 : blocks rTable aTable 421 389 53 = (135 : Int) := by
  exact blocks_piece rTable aTable 421 389 53 7 422 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 421 382 422 (by decide)) (by decide)
theorem ARow421part0 : blocks rTable aTable 421 421 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 421 421 2 32 53 (-94) (135) (41)
    (by decide) (by decide) (by decide) (ARow421part1) (by decide)
theorem ARow421 : checkA 421 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (421 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow421part0]
  decide
theorem RRow422part1 : blocks chiPrefix (fun q => (q : Int)) 422 390 47 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 422 390 47 8 423 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 422 382 423 (by decide)) (by decide)
theorem RRow422part0 : blocks chiPrefix (fun q => (q : Int)) 422 422 1 = (472 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 422 422 1 32 47 (467) (5) (472)
    (by decide) (by decide) (by decide) (RRow422part1) (by decide)
theorem RRow422 : checkR 422 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow422part0]
  decide
theorem ARow422part1 : blocks rTable aTable 422 390 53 = (135 : Int) := by
  exact blocks_piece rTable aTable 422 390 53 7 423 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 422 383 423 (by decide)) (by decide)
theorem ARow422part0 : blocks rTable aTable 422 422 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 422 422 2 32 53 (-96) (135) (39)
    (by decide) (by decide) (by decide) (ARow422part1) (by decide)
theorem ARow422 : checkA 422 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (422 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow422part0]
  decide
theorem RRow423part1 : blocks chiPrefix (fun q => (q : Int)) 423 391 48 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 423 391 48 8 424 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 423 383 424 (by decide)) (by decide)
theorem RRow423part0 : blocks chiPrefix (fun q => (q : Int)) 423 423 1 = (472 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 423 423 1 32 48 (461) (11) (472)
    (by decide) (by decide) (by decide) (RRow423part1) (by decide)
theorem RRow423 : checkR 423 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow423part0]
  decide
theorem ARow423part1 : blocks rTable aTable 423 391 53 = (135 : Int) := by
  exact blocks_piece rTable aTable 423 391 53 7 424 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 423 384 424 (by decide)) (by decide)
theorem ARow423part0 : blocks rTable aTable 423 423 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 423 423 2 32 53 (-96) (135) (39)
    (by decide) (by decide) (by decide) (ARow423part1) (by decide)
theorem ARow423 : checkA 423 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (423 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow423part0]
  decide
theorem RRow424part1 : blocks chiPrefix (fun q => (q : Int)) 424 392 48 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 424 392 48 8 425 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 424 384 425 (by decide)) (by decide)
theorem RRow424part0 : blocks chiPrefix (fun q => (q : Int)) 424 424 1 = (472 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 424 424 1 32 48 (462) (10) (472)
    (by decide) (by decide) (by decide) (RRow424part1) (by decide)
theorem RRow424 : checkR 424 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow424part0]
  decide
theorem ARow424part1 : blocks rTable aTable 424 392 54 = (135 : Int) := by
  exact blocks_piece rTable aTable 424 392 54 7 425 (135) (0) (135)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 424 385 425 (by decide)) (by decide)
theorem ARow424part0 : blocks rTable aTable 424 424 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 424 424 2 32 54 (-96) (135) (39)
    (by decide) (by decide) (by decide) (ARow424part1) (by decide)
theorem ARow424 : checkA 424 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (424 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow424part0]
  decide
theorem RRow425part1 : blocks chiPrefix (fun q => (q : Int)) 425 393 48 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 425 393 48 8 426 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 425 385 426 (by decide)) (by decide)
theorem RRow425part0 : blocks chiPrefix (fun q => (q : Int)) 425 425 1 = (474 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 425 425 1 32 48 (464) (10) (474)
    (by decide) (by decide) (by decide) (RRow425part1) (by decide)
theorem RRow425 : checkR 425 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow425part0]
  decide
theorem ARow425part1 : blocks rTable aTable 425 393 54 = (137 : Int) := by
  exact blocks_piece rTable aTable 425 393 54 7 426 (137) (0) (137)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 425 386 426 (by decide)) (by decide)
theorem ARow425part0 : blocks rTable aTable 425 425 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 425 425 2 32 54 (-100) (137) (37)
    (by decide) (by decide) (by decide) (ARow425part1) (by decide)
theorem ARow425 : checkA 425 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (425 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow425part0]
  decide
theorem RRow426part1 : blocks chiPrefix (fun q => (q : Int)) 426 394 48 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 426 394 48 8 427 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 426 386 427 (by decide)) (by decide)
theorem RRow426part0 : blocks chiPrefix (fun q => (q : Int)) 426 426 1 = (474 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 426 426 1 32 48 (466) (8) (474)
    (by decide) (by decide) (by decide) (RRow426part1) (by decide)
theorem RRow426 : checkR 426 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow426part0]
  decide
theorem ARow426part1 : blocks rTable aTable 426 394 54 = (137 : Int) := by
  exact blocks_piece rTable aTable 426 394 54 7 427 (137) (0) (137)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 426 387 427 (by decide)) (by decide)
theorem ARow426part0 : blocks rTable aTable 426 426 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 426 426 2 32 54 (-100) (137) (37)
    (by decide) (by decide) (by decide) (ARow426part1) (by decide)
theorem ARow426 : checkA 426 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (426 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow426part0]
  decide
theorem RRow427part1 : blocks chiPrefix (fun q => (q : Int)) 427 395 48 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 427 395 48 8 428 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 427 387 428 (by decide)) (by decide)
theorem RRow427part0 : blocks chiPrefix (fun q => (q : Int)) 427 427 1 = (474 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 427 427 1 32 48 (466) (8) (474)
    (by decide) (by decide) (by decide) (RRow427part1) (by decide)
theorem RRow427 : checkR 427 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow427part0]
  decide
theorem ARow427part1 : blocks rTable aTable 427 395 54 = (137 : Int) := by
  exact blocks_piece rTable aTable 427 395 54 7 428 (137) (0) (137)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 427 388 428 (by decide)) (by decide)
theorem ARow427part0 : blocks rTable aTable 427 427 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 427 427 2 32 54 (-100) (137) (37)
    (by decide) (by decide) (by decide) (ARow427part1) (by decide)
theorem ARow427 : checkA 427 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (427 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow427part0]
  decide
theorem RRow428part1 : blocks chiPrefix (fun q => (q : Int)) 428 396 48 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 428 396 48 8 429 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 428 388 429 (by decide)) (by decide)
theorem RRow428part0 : blocks chiPrefix (fun q => (q : Int)) 428 428 1 = (476 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 428 428 1 32 48 (467) (9) (476)
    (by decide) (by decide) (by decide) (RRow428part1) (by decide)
theorem RRow428 : checkR 428 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow428part0]
  decide
theorem ARow428part1 : blocks rTable aTable 428 396 54 = (139 : Int) := by
  exact blocks_piece rTable aTable 428 396 54 7 429 (139) (0) (139)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 428 389 429 (by decide)) (by decide)
theorem ARow428part0 : blocks rTable aTable 428 428 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 428 428 2 32 54 (-100) (139) (39)
    (by decide) (by decide) (by decide) (ARow428part1) (by decide)
theorem ARow428 : checkA 428 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (428 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow428part0]
  decide
theorem RRow429part1 : blocks chiPrefix (fun q => (q : Int)) 429 397 48 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 429 397 48 8 430 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 429 389 430 (by decide)) (by decide)
theorem RRow429part0 : blocks chiPrefix (fun q => (q : Int)) 429 429 1 = (476 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 429 429 1 32 48 (469) (7) (476)
    (by decide) (by decide) (by decide) (RRow429part1) (by decide)
theorem RRow429 : checkR 429 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow429part0]
  decide
theorem ARow429part1 : blocks rTable aTable 429 397 54 = (139 : Int) := by
  exact blocks_piece rTable aTable 429 397 54 7 430 (139) (0) (139)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 429 390 430 (by decide)) (by decide)
theorem ARow429part0 : blocks rTable aTable 429 429 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 429 429 2 32 54 (-100) (139) (39)
    (by decide) (by decide) (by decide) (ARow429part1) (by decide)
theorem ARow429 : checkA 429 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (429 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow429part0]
  decide
theorem RRow430part1 : blocks chiPrefix (fun q => (q : Int)) 430 398 48 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 430 398 48 8 431 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 430 390 431 (by decide)) (by decide)
theorem RRow430part0 : blocks chiPrefix (fun q => (q : Int)) 430 430 1 = (476 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 430 430 1 32 48 (470) (6) (476)
    (by decide) (by decide) (by decide) (RRow430part1) (by decide)
theorem RRow430 : checkR 430 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow430part0]
  decide
theorem ARow430part1 : blocks rTable aTable 430 398 54 = (139 : Int) := by
  exact blocks_piece rTable aTable 430 398 54 7 431 (139) (0) (139)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 430 391 431 (by decide)) (by decide)
theorem ARow430part0 : blocks rTable aTable 430 430 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 430 430 2 32 54 (-100) (139) (39)
    (by decide) (by decide) (by decide) (ARow430part1) (by decide)
theorem ARow430 : checkA 430 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (430 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow430part0]
  decide
theorem RRow431part1 : blocks chiPrefix (fun q => (q : Int)) 431 399 48 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 431 399 48 8 432 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 431 391 432 (by decide)) (by decide)
theorem RRow431part0 : blocks chiPrefix (fun q => (q : Int)) 431 431 1 = (476 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 431 431 1 32 48 (471) (5) (476)
    (by decide) (by decide) (by decide) (RRow431part1) (by decide)
theorem RRow431 : checkR 431 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow431part0]
  decide
theorem ARow431part1 : blocks rTable aTable 431 399 54 = (139 : Int) := by
  exact blocks_piece rTable aTable 431 399 54 7 432 (139) (0) (139)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 431 392 432 (by decide)) (by decide)
theorem ARow431part0 : blocks rTable aTable 431 431 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 431 431 2 32 54 (-100) (139) (39)
    (by decide) (by decide) (by decide) (ARow431part1) (by decide)
theorem ARow431 : checkA 431 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (431 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow431part0]
  decide
theorem RRow432part1 : blocks chiPrefix (fun q => (q : Int)) 432 400 49 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 432 400 49 8 433 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 432 392 433 (by decide)) (by decide)
theorem RRow432part0 : blocks chiPrefix (fun q => (q : Int)) 432 432 1 = (480 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 432 432 1 32 49 (475) (5) (480)
    (by decide) (by decide) (by decide) (RRow432part1) (by decide)
theorem RRow432 : checkR 432 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow432part0]
  decide
theorem ARow432part1 : blocks rTable aTable 432 400 55 = (139 : Int) := by
  exact blocks_piece rTable aTable 432 400 55 7 433 (139) (0) (139)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 432 393 433 (by decide)) (by decide)
theorem ARow432part0 : blocks rTable aTable 432 432 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 432 432 2 32 55 (-96) (139) (43)
    (by decide) (by decide) (by decide) (ARow432part1) (by decide)
theorem ARow432 : checkA 432 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (432 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow432part0]
  decide
theorem RRow433part1 : blocks chiPrefix (fun q => (q : Int)) 433 401 49 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 433 401 49 8 434 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 433 393 434 (by decide)) (by decide)
theorem RRow433part0 : blocks chiPrefix (fun q => (q : Int)) 433 433 1 = (482 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 433 433 1 32 49 (476) (6) (482)
    (by decide) (by decide) (by decide) (RRow433part1) (by decide)
theorem RRow433 : checkR 433 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow433part0]
  decide
theorem ARow433part1 : blocks rTable aTable 433 401 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 433 401 55 7 434 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 433 394 434 (by decide)) (by decide)
theorem ARow433part0 : blocks rTable aTable 433 433 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 433 433 2 32 55 (-96) (141) (45)
    (by decide) (by decide) (by decide) (ARow433part1) (by decide)
theorem ARow433 : checkA 433 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (433 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow433part0]
  decide
theorem RRow434part1 : blocks chiPrefix (fun q => (q : Int)) 434 402 49 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 434 402 49 8 435 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 434 394 435 (by decide)) (by decide)
theorem RRow434part0 : blocks chiPrefix (fun q => (q : Int)) 434 434 1 = (482 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 434 434 1 32 49 (475) (7) (482)
    (by decide) (by decide) (by decide) (RRow434part1) (by decide)
theorem RRow434 : checkR 434 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow434part0]
  decide
theorem ARow434part1 : blocks rTable aTable 434 402 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 434 402 55 7 435 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 434 395 435 (by decide)) (by decide)
theorem ARow434part0 : blocks rTable aTable 434 434 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 434 434 2 32 55 (-96) (141) (45)
    (by decide) (by decide) (by decide) (ARow434part1) (by decide)
theorem ARow434 : checkA 434 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (434 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow434part0]
  decide
theorem RRow435part1 : blocks chiPrefix (fun q => (q : Int)) 435 403 49 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 435 403 49 8 436 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 435 395 436 (by decide)) (by decide)
theorem RRow435part0 : blocks chiPrefix (fun q => (q : Int)) 435 435 1 = (482 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 435 435 1 32 49 (474) (8) (482)
    (by decide) (by decide) (by decide) (RRow435part1) (by decide)
theorem RRow435 : checkR 435 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow435part0]
  decide
theorem ARow435part1 : blocks rTable aTable 435 403 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 435 403 55 7 436 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 435 396 436 (by decide)) (by decide)
theorem ARow435part0 : blocks rTable aTable 435 435 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 435 435 2 32 55 (-96) (141) (45)
    (by decide) (by decide) (by decide) (ARow435part1) (by decide)
theorem ARow435 : checkA 435 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (435 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow435part0]
  decide
theorem RRow436part1 : blocks chiPrefix (fun q => (q : Int)) 436 404 49 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 436 404 49 8 437 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 436 396 437 (by decide)) (by decide)
theorem RRow436part0 : blocks chiPrefix (fun q => (q : Int)) 436 436 1 = (482 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 436 436 1 32 49 (475) (7) (482)
    (by decide) (by decide) (by decide) (RRow436part1) (by decide)
theorem RRow436 : checkR 436 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow436part0]
  decide
theorem ARow436part1 : blocks rTable aTable 436 404 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 436 404 55 7 437 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 436 397 437 (by decide)) (by decide)
theorem ARow436part0 : blocks rTable aTable 436 436 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 436 436 2 32 55 (-96) (141) (45)
    (by decide) (by decide) (by decide) (ARow436part1) (by decide)
theorem ARow436 : checkA 436 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (436 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow436part0]
  decide
theorem RRow437part1 : blocks chiPrefix (fun q => (q : Int)) 437 405 49 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 437 405 49 8 438 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 437 397 438 (by decide)) (by decide)
theorem RRow437part0 : blocks chiPrefix (fun q => (q : Int)) 437 437 1 = (482 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 437 437 1 32 49 (476) (6) (482)
    (by decide) (by decide) (by decide) (RRow437part1) (by decide)
theorem RRow437 : checkR 437 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow437part0]
  decide
theorem ARow437part1 : blocks rTable aTable 437 405 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 437 405 55 7 438 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 437 398 438 (by decide)) (by decide)
theorem ARow437part0 : blocks rTable aTable 437 437 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 437 437 2 32 55 (-96) (141) (45)
    (by decide) (by decide) (by decide) (ARow437part1) (by decide)
theorem ARow437 : checkA 437 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (437 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow437part0]
  decide
theorem RRow438part1 : blocks chiPrefix (fun q => (q : Int)) 438 406 49 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 438 406 49 8 439 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 438 398 439 (by decide)) (by decide)
theorem RRow438part0 : blocks chiPrefix (fun q => (q : Int)) 438 438 1 = (486 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 438 438 1 32 49 (478) (8) (486)
    (by decide) (by decide) (by decide) (RRow438part1) (by decide)
theorem RRow438 : checkR 438 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow438part0]
  decide
theorem ARow438part1 : blocks rTable aTable 438 406 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 438 406 55 7 439 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 438 399 439 (by decide)) (by decide)
theorem ARow438part0 : blocks rTable aTable 438 438 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 438 438 2 32 55 (-92) (141) (49)
    (by decide) (by decide) (by decide) (ARow438part1) (by decide)
theorem ARow438 : checkA 438 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (438 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow438part0]
  decide
theorem RRow439part1 : blocks chiPrefix (fun q => (q : Int)) 439 407 49 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 439 407 49 8 440 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 439 399 440 (by decide)) (by decide)
theorem RRow439part0 : blocks chiPrefix (fun q => (q : Int)) 439 439 1 = (486 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 439 439 1 32 49 (479) (7) (486)
    (by decide) (by decide) (by decide) (RRow439part1) (by decide)
theorem RRow439 : checkR 439 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow439part0]
  decide
theorem ARow439part1 : blocks rTable aTable 439 407 55 = (141 : Int) := by
  exact blocks_piece rTable aTable 439 407 55 7 440 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 439 400 440 (by decide)) (by decide)
theorem ARow439part0 : blocks rTable aTable 439 439 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 439 439 2 32 55 (-92) (141) (49)
    (by decide) (by decide) (by decide) (ARow439part1) (by decide)
theorem ARow439 : checkA 439 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (439 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow439part0]
  decide
theorem RRow440part1 : blocks chiPrefix (fun q => (q : Int)) 440 408 49 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 440 408 49 8 441 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 440 400 441 (by decide)) (by decide)
theorem RRow440part0 : blocks chiPrefix (fun q => (q : Int)) 440 440 1 = (486 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 440 440 1 32 49 (480) (6) (486)
    (by decide) (by decide) (by decide) (RRow440part1) (by decide)
theorem RRow440 : checkR 440 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow440part0]
  decide
theorem ARow440part1 : blocks rTable aTable 440 408 56 = (141 : Int) := by
  exact blocks_piece rTable aTable 440 408 56 7 441 (141) (0) (141)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 440 401 441 (by decide)) (by decide)
theorem ARow440part0 : blocks rTable aTable 440 440 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 440 440 2 32 56 (-92) (141) (49)
    (by decide) (by decide) (by decide) (ARow440part1) (by decide)
theorem ARow440 : checkA 440 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (440 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow440part0]
  decide
theorem RRow441part1 : blocks chiPrefix (fun q => (q : Int)) 441 409 45 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 441 409 45 9 442 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 441 400 442 (by decide)) (by decide)
theorem RRow441part0 : blocks chiPrefix (fun q => (q : Int)) 441 441 1 = (489 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 441 441 1 32 45 (499) (-10) (489)
    (by decide) (by decide) (by decide) (RRow441part1) (by decide)
theorem RRow441 : checkR 441 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow441part0]
  decide
theorem ARow441part1 : blocks rTable aTable 441 409 50 = (140 : Int) := by
  exact blocks_piece rTable aTable 441 409 50 8 442 (140) (0) (140)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 441 401 442 (by decide)) (by decide)
theorem ARow441part0 : blocks rTable aTable 441 441 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 441 441 2 32 50 (-88) (140) (52)
    (by decide) (by decide) (by decide) (ARow441part1) (by decide)
theorem ARow441 : checkA 441 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (441 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow441part0]
  decide
theorem RRow442part1 : blocks chiPrefix (fun q => (q : Int)) 442 410 45 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 442 410 45 9 443 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 442 401 443 (by decide)) (by decide)
theorem RRow442part0 : blocks chiPrefix (fun q => (q : Int)) 442 442 1 = (489 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 442 442 1 32 45 (500) (-11) (489)
    (by decide) (by decide) (by decide) (RRow442part1) (by decide)
theorem RRow442 : checkR 442 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow442part0]
  decide
theorem ARow442part1 : blocks rTable aTable 442 410 50 = (140 : Int) := by
  exact blocks_piece rTable aTable 442 410 50 8 443 (140) (0) (140)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 442 402 443 (by decide)) (by decide)
theorem ARow442part0 : blocks rTable aTable 442 442 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 442 442 2 32 50 (-88) (140) (52)
    (by decide) (by decide) (by decide) (ARow442part1) (by decide)
theorem ARow442 : checkA 442 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (442 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow442part0]
  decide
theorem RRow443part1 : blocks chiPrefix (fun q => (q : Int)) 443 411 45 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 443 411 45 9 444 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 443 402 444 (by decide)) (by decide)
theorem RRow443part0 : blocks chiPrefix (fun q => (q : Int)) 443 443 1 = (491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 443 443 1 32 45 (501) (-10) (491)
    (by decide) (by decide) (by decide) (RRow443part1) (by decide)
theorem RRow443 : checkR 443 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow443part0]
  decide
theorem ARow443part1 : blocks rTable aTable 443 411 50 = (142 : Int) := by
  exact blocks_piece rTable aTable 443 411 50 8 444 (142) (0) (142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 443 403 444 (by decide)) (by decide)
theorem ARow443part0 : blocks rTable aTable 443 443 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 443 443 2 32 50 (-88) (142) (54)
    (by decide) (by decide) (by decide) (ARow443part1) (by decide)
theorem ARow443 : checkA 443 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (443 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow443part0]
  decide
theorem RRow444part1 : blocks chiPrefix (fun q => (q : Int)) 444 412 45 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 444 412 45 9 445 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 444 403 445 (by decide)) (by decide)
theorem RRow444part0 : blocks chiPrefix (fun q => (q : Int)) 444 444 1 = (491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 444 444 1 32 45 (502) (-11) (491)
    (by decide) (by decide) (by decide) (RRow444part1) (by decide)
theorem RRow444 : checkR 444 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow444part0]
  decide
theorem ARow444part1 : blocks rTable aTable 444 412 50 = (142 : Int) := by
  exact blocks_piece rTable aTable 444 412 50 8 445 (142) (0) (142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 444 404 445 (by decide)) (by decide)
theorem ARow444part0 : blocks rTable aTable 444 444 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 444 444 2 32 50 (-88) (142) (54)
    (by decide) (by decide) (by decide) (ARow444part1) (by decide)
theorem ARow444 : checkA 444 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (444 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow444part0]
  decide
theorem RRow445part1 : blocks chiPrefix (fun q => (q : Int)) 445 413 45 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 445 413 45 9 446 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 445 404 446 (by decide)) (by decide)
theorem RRow445part0 : blocks chiPrefix (fun q => (q : Int)) 445 445 1 = (491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 445 445 1 32 45 (502) (-11) (491)
    (by decide) (by decide) (by decide) (RRow445part1) (by decide)
theorem RRow445 : checkR 445 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow445part0]
  decide
theorem ARow445part1 : blocks rTable aTable 445 413 50 = (142 : Int) := by
  exact blocks_piece rTable aTable 445 413 50 8 446 (142) (0) (142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 445 405 446 (by decide)) (by decide)
theorem ARow445part0 : blocks rTable aTable 445 445 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 445 445 2 32 50 (-88) (142) (54)
    (by decide) (by decide) (by decide) (ARow445part1) (by decide)
theorem ARow445 : checkA 445 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (445 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow445part0]
  decide
theorem RRow446part1 : blocks chiPrefix (fun q => (q : Int)) 446 414 45 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 446 414 45 9 447 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 446 405 447 (by decide)) (by decide)
theorem RRow446part0 : blocks chiPrefix (fun q => (q : Int)) 446 446 1 = (491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 446 446 1 32 45 (503) (-12) (491)
    (by decide) (by decide) (by decide) (RRow446part1) (by decide)
theorem RRow446 : checkR 446 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow446part0]
  decide
theorem ARow446part1 : blocks rTable aTable 446 414 50 = (142 : Int) := by
  exact blocks_piece rTable aTable 446 414 50 8 447 (142) (0) (142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 446 406 447 (by decide)) (by decide)
theorem ARow446part0 : blocks rTable aTable 446 446 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 446 446 2 32 50 (-88) (142) (54)
    (by decide) (by decide) (by decide) (ARow446part1) (by decide)
theorem ARow446 : checkA 446 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (446 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow446part0]
  decide
theorem RRow447part1 : blocks chiPrefix (fun q => (q : Int)) 447 415 45 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 447 415 45 9 448 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 447 406 448 (by decide)) (by decide)
theorem RRow447part0 : blocks chiPrefix (fun q => (q : Int)) 447 447 1 = (491 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 447 447 1 32 45 (505) (-14) (491)
    (by decide) (by decide) (by decide) (RRow447part1) (by decide)
theorem RRow447 : checkR 447 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow447part0]
  decide
theorem ARow447part1 : blocks rTable aTable 447 415 50 = (142 : Int) := by
  exact blocks_piece rTable aTable 447 415 50 8 448 (142) (0) (142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 447 407 448 (by decide)) (by decide)
theorem ARow447part0 : blocks rTable aTable 447 447 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 447 447 2 32 50 (-88) (142) (54)
    (by decide) (by decide) (by decide) (ARow447part1) (by decide)
theorem ARow447 : checkA 447 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (447 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow447part0]
  decide
theorem RLow13 : (List.range' 416 32).all checkR = true := by
  change (checkR 416 && checkR 417 && checkR 418 && checkR 419 && checkR 420 && checkR 421 && checkR 422 && checkR 423 && checkR 424 && checkR 425 && checkR 426 && checkR 427 && checkR 428 && checkR 429 && checkR 430 && checkR 431 && checkR 432 && checkR 433 && checkR 434 && checkR 435 && checkR 436 && checkR 437 && checkR 438 && checkR 439 && checkR 440 && checkR 441 && checkR 442 && checkR 443 && checkR 444 && checkR 445 && checkR 446 && checkR 447 && true) = true
  simp only [RRow416, RRow417, RRow418, RRow419, RRow420, RRow421, RRow422, RRow423, RRow424, RRow425, RRow426, RRow427, RRow428, RRow429, RRow430, RRow431, RRow432, RRow433, RRow434, RRow435, RRow436, RRow437, RRow438, RRow439, RRow440, RRow441, RRow442, RRow443, RRow444, RRow445, RRow446, RRow447, Bool.true_and]
theorem ALow13 : (List.range' 416 32).all checkA = true := by
  change (checkA 416 && checkA 417 && checkA 418 && checkA 419 && checkA 420 && checkA 421 && checkA 422 && checkA 423 && checkA 424 && checkA 425 && checkA 426 && checkA 427 && checkA 428 && checkA 429 && checkA 430 && checkA 431 && checkA 432 && checkA 433 && checkA 434 && checkA 435 && checkA 436 && checkA 437 && checkA 438 && checkA 439 && checkA 440 && checkA 441 && checkA 442 && checkA 443 && checkA 444 && checkA 445 && checkA 446 && checkA 447 && true) = true
  simp only [ARow416, ARow417, ARow418, ARow419, ARow420, ARow421, ARow422, ARow423, ARow424, ARow425, ARow426, ARow427, ARow428, ARow429, ARow430, ARow431, ARow432, ARow433, ARow434, ARow435, ARow436, ARow437, ARow438, ARow439, ARow440, ARow441, ARow442, ARow443, ARow444, ARow445, ARow446, ARow447, Bool.true_and]
end SunIdealNumeric

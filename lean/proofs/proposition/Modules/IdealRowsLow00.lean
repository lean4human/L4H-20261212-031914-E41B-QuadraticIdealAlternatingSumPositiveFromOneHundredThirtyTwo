import IdealNumericParts
namespace SunIdealNumeric
theorem RRow0 : checkR 0 = true := by decide
theorem ARow0 : checkA 0 = true := by decide
theorem RRow1part0 : blocks chiPrefix (fun q => (q : Int)) 1 1 1 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1 1 1 1 2 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1 0 2 (by decide)) (by decide)
theorem RRow1 : checkR 1 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1part0]
  decide
theorem ARow1part0 : blocks rTable aTable 1 1 2 = 0 := by
  exact blocks_stop rTable aTable 1 1 2 (by decide)
theorem ARow1 : checkA 1 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1part0]
  decide
theorem RRow2part0 : blocks chiPrefix (fun q => (q : Int)) 2 2 1 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2 2 1 2 3 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2 0 3 (by decide)) (by decide)
theorem RRow2 : checkR 2 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2part0]
  decide
theorem ARow2part0 : blocks rTable aTable 2 2 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 2 2 2 1 3 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2 1 3 (by decide)) (by decide)
theorem ARow2 : checkA 2 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2part0]
  decide
theorem RRow3part0 : blocks chiPrefix (fun q => (q : Int)) 3 3 1 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3 3 1 2 4 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3 1 4 (by decide)) (by decide)
theorem RRow3 : checkR 3 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3part0]
  decide
theorem ARow3part0 : blocks rTable aTable 3 3 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 3 3 2 1 4 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3 2 4 (by decide)) (by decide)
theorem ARow3 : checkA 3 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3part0]
  decide
theorem RRow4part0 : blocks chiPrefix (fun q => (q : Int)) 4 4 1 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4 4 1 3 5 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4 1 5 (by decide)) (by decide)
theorem RRow4 : checkR 4 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4part0]
  decide
theorem ARow4part0 : blocks rTable aTable 4 4 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 4 4 2 2 5 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4 2 5 (by decide)) (by decide)
theorem ARow4 : checkA 4 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4part0]
  decide
theorem RRow5part0 : blocks chiPrefix (fun q => (q : Int)) 5 5 1 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5 5 1 3 6 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5 2 6 (by decide)) (by decide)
theorem RRow5 : checkR 5 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5part0]
  decide
theorem ARow5part0 : blocks rTable aTable 5 5 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 5 5 2 2 6 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5 3 6 (by decide)) (by decide)
theorem ARow5 : checkA 5 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5part0]
  decide
theorem RRow6part0 : blocks chiPrefix (fun q => (q : Int)) 6 6 1 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6 6 1 4 7 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6 2 7 (by decide)) (by decide)
theorem RRow6 : checkR 6 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6part0]
  decide
theorem ARow6part0 : blocks rTable aTable 6 6 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 6 6 2 3 7 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6 3 7 (by decide)) (by decide)
theorem ARow6 : checkA 6 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6part0]
  decide
theorem RRow7part0 : blocks chiPrefix (fun q => (q : Int)) 7 7 1 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7 7 1 4 8 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7 3 8 (by decide)) (by decide)
theorem RRow7 : checkR 7 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7part0]
  decide
theorem ARow7part0 : blocks rTable aTable 7 7 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 7 7 2 3 8 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7 4 8 (by decide)) (by decide)
theorem ARow7 : checkA 7 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7part0]
  decide
theorem RRow8part0 : blocks chiPrefix (fun q => (q : Int)) 8 8 1 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8 8 1 4 9 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8 4 9 (by decide)) (by decide)
theorem RRow8 : checkR 8 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8part0]
  decide
theorem ARow8part0 : blocks rTable aTable 8 8 2 = (2 : Int) := by
  exact blocks_piece rTable aTable 8 8 2 3 9 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8 5 9 (by decide)) (by decide)
theorem ARow8 : checkA 8 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8part0]
  decide
theorem RRow9part0 : blocks chiPrefix (fun q => (q : Int)) 9 9 1 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9 9 1 5 10 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9 4 10 (by decide)) (by decide)
theorem RRow9 : checkR 9 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9part0]
  decide
theorem ARow9part0 : blocks rTable aTable 9 9 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 9 9 2 4 10 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9 5 10 (by decide)) (by decide)
theorem ARow9 : checkA 9 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9part0]
  decide
theorem RRow10part0 : blocks chiPrefix (fun q => (q : Int)) 10 10 1 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10 10 1 5 11 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10 5 11 (by decide)) (by decide)
theorem RRow10 : checkR 10 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10part0]
  decide
theorem ARow10part0 : blocks rTable aTable 10 10 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 10 10 2 4 11 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10 6 11 (by decide)) (by decide)
theorem ARow10 : checkA 10 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10part0]
  decide
theorem RRow11part0 : blocks chiPrefix (fun q => (q : Int)) 11 11 1 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11 11 1 5 12 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11 6 12 (by decide)) (by decide)
theorem RRow11 : checkR 11 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11part0]
  decide
theorem ARow11part0 : blocks rTable aTable 11 11 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 11 11 2 4 12 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11 7 12 (by decide)) (by decide)
theorem ARow11 : checkA 11 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11part0]
  decide
theorem RRow12part0 : blocks chiPrefix (fun q => (q : Int)) 12 12 1 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12 12 1 6 13 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 12 6 13 (by decide)) (by decide)
theorem RRow12 : checkR 12 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow12part0]
  decide
theorem ARow12part0 : blocks rTable aTable 12 12 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 12 12 2 5 13 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 12 7 13 (by decide)) (by decide)
theorem ARow12 : checkA 12 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (12 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow12part0]
  decide
theorem RRow13part0 : blocks chiPrefix (fun q => (q : Int)) 13 13 1 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13 13 1 6 14 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 13 7 14 (by decide)) (by decide)
theorem RRow13 : checkR 13 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow13part0]
  decide
theorem ARow13part0 : blocks rTable aTable 13 13 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 13 13 2 5 14 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 13 8 14 (by decide)) (by decide)
theorem ARow13 : checkA 13 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (13 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow13part0]
  decide
theorem RRow14part0 : blocks chiPrefix (fun q => (q : Int)) 14 14 1 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14 14 1 6 15 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 14 8 15 (by decide)) (by decide)
theorem RRow14 : checkR 14 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow14part0]
  decide
theorem ARow14part0 : blocks rTable aTable 14 14 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 14 14 2 5 15 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 14 9 15 (by decide)) (by decide)
theorem ARow14 : checkA 14 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (14 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow14part0]
  decide
theorem RRow15part0 : blocks chiPrefix (fun q => (q : Int)) 15 15 1 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15 15 1 6 16 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 15 9 16 (by decide)) (by decide)
theorem RRow15 : checkR 15 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow15part0]
  decide
theorem ARow15part0 : blocks rTable aTable 15 15 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 15 15 2 5 16 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 15 10 16 (by decide)) (by decide)
theorem ARow15 : checkA 15 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (15 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow15part0]
  decide
theorem RRow16part0 : blocks chiPrefix (fun q => (q : Int)) 16 16 1 = (16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16 16 1 7 17 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 16 9 17 (by decide)) (by decide)
theorem RRow16 : checkR 16 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow16part0]
  decide
theorem ARow16part0 : blocks rTable aTable 16 16 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 16 16 2 6 17 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 16 10 17 (by decide)) (by decide)
theorem ARow16 : checkA 16 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (16 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow16part0]
  decide
theorem RRow17part0 : blocks chiPrefix (fun q => (q : Int)) 17 17 1 = (18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17 17 1 7 18 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 17 10 18 (by decide)) (by decide)
theorem RRow17 : checkR 17 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow17part0]
  decide
theorem ARow17part0 : blocks rTable aTable 17 17 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 17 17 2 6 18 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 17 11 18 (by decide)) (by decide)
theorem ARow17 : checkA 17 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (17 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow17part0]
  decide
theorem RRow18part0 : blocks chiPrefix (fun q => (q : Int)) 18 18 1 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18 18 1 7 19 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 18 11 19 (by decide)) (by decide)
theorem RRow18 : checkR 18 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow18part0]
  decide
theorem ARow18part0 : blocks rTable aTable 18 18 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 18 18 2 6 19 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 18 12 19 (by decide)) (by decide)
theorem ARow18 : checkA 18 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (18 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow18part0]
  decide
theorem RRow19part0 : blocks chiPrefix (fun q => (q : Int)) 19 19 1 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19 19 1 7 20 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 19 12 20 (by decide)) (by decide)
theorem RRow19 : checkR 19 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow19part0]
  decide
theorem ARow19part0 : blocks rTable aTable 19 19 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 19 19 2 6 20 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 19 13 20 (by decide)) (by decide)
theorem ARow19 : checkA 19 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (19 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow19part0]
  decide
theorem RRow20part0 : blocks chiPrefix (fun q => (q : Int)) 20 20 1 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20 20 1 8 21 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 20 12 21 (by decide)) (by decide)
theorem RRow20 : checkR 20 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow20part0]
  decide
theorem ARow20part0 : blocks rTable aTable 20 20 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 20 20 2 7 21 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 20 13 21 (by decide)) (by decide)
theorem ARow20 : checkA 20 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (20 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow20part0]
  decide
theorem RRow21part0 : blocks chiPrefix (fun q => (q : Int)) 21 21 1 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21 21 1 8 22 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 21 13 22 (by decide)) (by decide)
theorem RRow21 : checkR 21 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow21part0]
  decide
theorem ARow21part0 : blocks rTable aTable 21 21 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 21 21 2 7 22 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 21 14 22 (by decide)) (by decide)
theorem ARow21 : checkA 21 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (21 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow21part0]
  decide
theorem RRow22part0 : blocks chiPrefix (fun q => (q : Int)) 22 22 1 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22 22 1 8 23 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 22 14 23 (by decide)) (by decide)
theorem RRow22 : checkR 22 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow22part0]
  decide
theorem ARow22part0 : blocks rTable aTable 22 22 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 22 22 2 7 23 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 22 15 23 (by decide)) (by decide)
theorem ARow22 : checkA 22 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (22 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow22part0]
  decide
theorem RRow23part0 : blocks chiPrefix (fun q => (q : Int)) 23 23 1 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23 23 1 8 24 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 23 15 24 (by decide)) (by decide)
theorem RRow23 : checkR 23 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow23part0]
  decide
theorem ARow23part0 : blocks rTable aTable 23 23 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 23 23 2 7 24 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 23 16 24 (by decide)) (by decide)
theorem ARow23 : checkA 23 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (23 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow23part0]
  decide
theorem RRow24part0 : blocks chiPrefix (fun q => (q : Int)) 24 24 1 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24 24 1 8 25 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 24 16 25 (by decide)) (by decide)
theorem RRow24 : checkR 24 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow24part0]
  decide
theorem ARow24part0 : blocks rTable aTable 24 24 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 24 24 2 7 25 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 24 17 25 (by decide)) (by decide)
theorem ARow24 : checkA 24 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (24 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow24part0]
  decide
theorem RRow25part0 : blocks chiPrefix (fun q => (q : Int)) 25 25 1 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25 25 1 9 26 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 25 16 26 (by decide)) (by decide)
theorem RRow25 : checkR 25 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow25part0]
  decide
theorem ARow25part0 : blocks rTable aTable 25 25 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 25 25 2 8 26 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 25 17 26 (by decide)) (by decide)
theorem ARow25 : checkA 25 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (25 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow25part0]
  decide
theorem RRow26part0 : blocks chiPrefix (fun q => (q : Int)) 26 26 1 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26 26 1 9 27 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 26 17 27 (by decide)) (by decide)
theorem RRow26 : checkR 26 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow26part0]
  decide
theorem ARow26part0 : blocks rTable aTable 26 26 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 26 26 2 8 27 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 26 18 27 (by decide)) (by decide)
theorem ARow26 : checkA 26 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (26 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow26part0]
  decide
theorem RRow27part0 : blocks chiPrefix (fun q => (q : Int)) 27 27 1 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27 27 1 9 28 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 27 18 28 (by decide)) (by decide)
theorem RRow27 : checkR 27 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow27part0]
  decide
theorem ARow27part0 : blocks rTable aTable 27 27 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 27 27 2 8 28 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 27 19 28 (by decide)) (by decide)
theorem ARow27 : checkA 27 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (27 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow27part0]
  decide
theorem RRow28part0 : blocks chiPrefix (fun q => (q : Int)) 28 28 1 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28 28 1 9 29 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 28 19 29 (by decide)) (by decide)
theorem RRow28 : checkR 28 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow28part0]
  decide
theorem ARow28part0 : blocks rTable aTable 28 28 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 28 28 2 8 29 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 28 20 29 (by decide)) (by decide)
theorem ARow28 : checkA 28 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (28 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow28part0]
  decide
theorem RRow29part0 : blocks chiPrefix (fun q => (q : Int)) 29 29 1 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29 29 1 9 30 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 29 20 30 (by decide)) (by decide)
theorem RRow29 : checkR 29 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow29part0]
  decide
theorem ARow29part0 : blocks rTable aTable 29 29 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 29 29 2 8 30 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 29 21 30 (by decide)) (by decide)
theorem ARow29 : checkA 29 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (29 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow29part0]
  decide
theorem RRow30part0 : blocks chiPrefix (fun q => (q : Int)) 30 30 1 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 30 30 1 10 31 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 30 20 31 (by decide)) (by decide)
theorem RRow30 : checkR 30 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow30part0]
  decide
theorem ARow30part0 : blocks rTable aTable 30 30 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 30 30 2 9 31 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 30 21 31 (by decide)) (by decide)
theorem ARow30 : checkA 30 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (30 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow30part0]
  decide
theorem RRow31part0 : blocks chiPrefix (fun q => (q : Int)) 31 31 1 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31 31 1 10 32 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 31 21 32 (by decide)) (by decide)
theorem RRow31 : checkR 31 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow31part0]
  decide
theorem ARow31part0 : blocks rTable aTable 31 31 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 31 31 2 9 32 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 31 22 32 (by decide)) (by decide)
theorem ARow31 : checkA 31 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (31 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow31part0]
  decide
theorem RLow00 : (List.range' 0 32).all checkR = true := by
  change (checkR 0 && checkR 1 && checkR 2 && checkR 3 && checkR 4 && checkR 5 && checkR 6 && checkR 7 && checkR 8 && checkR 9 && checkR 10 && checkR 11 && checkR 12 && checkR 13 && checkR 14 && checkR 15 && checkR 16 && checkR 17 && checkR 18 && checkR 19 && checkR 20 && checkR 21 && checkR 22 && checkR 23 && checkR 24 && checkR 25 && checkR 26 && checkR 27 && checkR 28 && checkR 29 && checkR 30 && checkR 31 && true) = true
  simp only [RRow0, RRow1, RRow2, RRow3, RRow4, RRow5, RRow6, RRow7, RRow8, RRow9, RRow10, RRow11, RRow12, RRow13, RRow14, RRow15, RRow16, RRow17, RRow18, RRow19, RRow20, RRow21, RRow22, RRow23, RRow24, RRow25, RRow26, RRow27, RRow28, RRow29, RRow30, RRow31, Bool.true_and]
theorem ALow00 : (List.range' 0 32).all checkA = true := by
  change (checkA 0 && checkA 1 && checkA 2 && checkA 3 && checkA 4 && checkA 5 && checkA 6 && checkA 7 && checkA 8 && checkA 9 && checkA 10 && checkA 11 && checkA 12 && checkA 13 && checkA 14 && checkA 15 && checkA 16 && checkA 17 && checkA 18 && checkA 19 && checkA 20 && checkA 21 && checkA 22 && checkA 23 && checkA 24 && checkA 25 && checkA 26 && checkA 27 && checkA 28 && checkA 29 && checkA 30 && checkA 31 && true) = true
  simp only [ARow0, ARow1, ARow2, ARow3, ARow4, ARow5, ARow6, ARow7, ARow8, ARow9, ARow10, ARow11, ARow12, ARow13, ARow14, ARow15, ARow16, ARow17, ARow18, ARow19, ARow20, ARow21, ARow22, ARow23, ARow24, ARow25, ARow26, ARow27, ARow28, ARow29, ARow30, ARow31, Bool.true_and]
end SunIdealNumeric

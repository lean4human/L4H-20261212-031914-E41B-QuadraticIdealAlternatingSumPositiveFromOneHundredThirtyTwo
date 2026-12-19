import IdealNumericParts
namespace SunIdealNumeric
theorem RRow32part0 : blocks chiPrefix (fun q => (q : Int)) 32 32 1 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32 32 1 10 33 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 32 22 33 (by decide)) (by decide)
theorem RRow32 : checkR 32 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow32part0]
  decide
theorem ARow32part0 : blocks rTable aTable 32 32 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 32 32 2 9 33 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 32 23 33 (by decide)) (by decide)
theorem ARow32 : checkA 32 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (32 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow32part0]
  decide
theorem RRow33part0 : blocks chiPrefix (fun q => (q : Int)) 33 33 1 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33 33 1 10 34 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 33 23 34 (by decide)) (by decide)
theorem RRow33 : checkR 33 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow33part0]
  decide
theorem ARow33part0 : blocks rTable aTable 33 33 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 33 33 2 9 34 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 33 24 34 (by decide)) (by decide)
theorem ARow33 : checkA 33 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (33 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow33part0]
  decide
theorem RRow34part0 : blocks chiPrefix (fun q => (q : Int)) 34 34 1 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 34 34 1 10 35 (39) (0) (39)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 34 24 35 (by decide)) (by decide)
theorem RRow34 : checkR 34 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow34part0]
  decide
theorem ARow34part0 : blocks rTable aTable 34 34 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 34 34 2 9 35 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 34 25 35 (by decide)) (by decide)
theorem ARow34 : checkA 34 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (34 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow34part0]
  decide
theorem RRow35part0 : blocks chiPrefix (fun q => (q : Int)) 35 35 1 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35 35 1 10 36 (39) (0) (39)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 35 25 36 (by decide)) (by decide)
theorem RRow35 : checkR 35 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow35part0]
  decide
theorem ARow35part0 : blocks rTable aTable 35 35 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 35 35 2 9 36 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 35 26 36 (by decide)) (by decide)
theorem ARow35 : checkA 35 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (35 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow35part0]
  decide
theorem RRow36part0 : blocks chiPrefix (fun q => (q : Int)) 36 36 1 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 36 36 1 11 37 (42) (0) (42)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 36 25 37 (by decide)) (by decide)
theorem RRow36 : checkR 36 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow36part0]
  decide
theorem ARow36part0 : blocks rTable aTable 36 36 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 36 36 2 10 37 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 36 26 37 (by decide)) (by decide)
theorem ARow36 : checkA 36 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (36 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow36part0]
  decide
theorem RRow37part0 : blocks chiPrefix (fun q => (q : Int)) 37 37 1 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37 37 1 11 38 (42) (0) (42)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 37 26 38 (by decide)) (by decide)
theorem RRow37 : checkR 37 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow37part0]
  decide
theorem ARow37part0 : blocks rTable aTable 37 37 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 37 37 2 10 38 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 37 27 38 (by decide)) (by decide)
theorem ARow37 : checkA 37 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (37 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow37part0]
  decide
theorem RRow38part0 : blocks chiPrefix (fun q => (q : Int)) 38 38 1 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38 38 1 11 39 (44) (0) (44)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 38 27 39 (by decide)) (by decide)
theorem RRow38 : checkR 38 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow38part0]
  decide
theorem ARow38part0 : blocks rTable aTable 38 38 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 38 38 2 10 39 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 38 28 39 (by decide)) (by decide)
theorem ARow38 : checkA 38 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (38 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow38part0]
  decide
theorem RRow39part0 : blocks chiPrefix (fun q => (q : Int)) 39 39 1 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 39 39 1 11 40 (44) (0) (44)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 39 28 40 (by decide)) (by decide)
theorem RRow39 : checkR 39 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow39part0]
  decide
theorem ARow39part0 : blocks rTable aTable 39 39 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 39 39 2 10 40 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 39 29 40 (by decide)) (by decide)
theorem ARow39 : checkA 39 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (39 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow39part0]
  decide
theorem RRow40part0 : blocks chiPrefix (fun q => (q : Int)) 40 40 1 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 40 40 1 11 41 (44) (0) (44)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 40 29 41 (by decide)) (by decide)
theorem RRow40 : checkR 40 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow40part0]
  decide
theorem ARow40part0 : blocks rTable aTable 40 40 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 40 40 2 10 41 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 40 30 41 (by decide)) (by decide)
theorem ARow40 : checkA 40 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (40 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow40part0]
  decide
theorem RRow41part0 : blocks chiPrefix (fun q => (q : Int)) 41 41 1 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41 41 1 11 42 (46) (0) (46)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 41 30 42 (by decide)) (by decide)
theorem RRow41 : checkR 41 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow41part0]
  decide
theorem ARow41part0 : blocks rTable aTable 41 41 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 41 41 2 10 42 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 41 31 42 (by decide)) (by decide)
theorem ARow41 : checkA 41 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (41 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow41part0]
  decide
theorem RRow42part0 : blocks chiPrefix (fun q => (q : Int)) 42 42 1 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 42 42 1 12 43 (46) (0) (46)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 42 30 43 (by decide)) (by decide)
theorem RRow42 : checkR 42 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow42part0]
  decide
theorem ARow42part0 : blocks rTable aTable 42 42 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 42 42 2 11 43 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 42 31 43 (by decide)) (by decide)
theorem ARow42 : checkA 42 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (42 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow42part0]
  decide
theorem RRow43part0 : blocks chiPrefix (fun q => (q : Int)) 43 43 1 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43 43 1 12 44 (48) (0) (48)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 43 31 44 (by decide)) (by decide)
theorem RRow43 : checkR 43 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow43part0]
  decide
theorem ARow43part0 : blocks rTable aTable 43 43 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 43 43 2 11 44 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 43 32 44 (by decide)) (by decide)
theorem ARow43 : checkA 43 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (43 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow43part0]
  decide
theorem RRow44part0 : blocks chiPrefix (fun q => (q : Int)) 44 44 1 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 44 44 1 12 45 (50) (0) (50)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 44 32 45 (by decide)) (by decide)
theorem RRow44 : checkR 44 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow44part0]
  decide
theorem ARow44part0 : blocks rTable aTable 44 44 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 44 44 2 11 45 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 44 33 45 (by decide)) (by decide)
theorem ARow44 : checkA 44 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (44 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow44part0]
  decide
theorem RRow45part0 : blocks chiPrefix (fun q => (q : Int)) 45 45 1 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45 45 1 12 46 (50) (0) (50)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 45 33 46 (by decide)) (by decide)
theorem RRow45 : checkR 45 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow45part0]
  decide
theorem ARow45part0 : blocks rTable aTable 45 45 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 45 45 2 11 46 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 45 34 46 (by decide)) (by decide)
theorem ARow45 : checkA 45 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (45 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow45part0]
  decide
theorem RRow46part0 : blocks chiPrefix (fun q => (q : Int)) 46 46 1 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 46 46 1 12 47 (50) (0) (50)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 46 34 47 (by decide)) (by decide)
theorem RRow46 : checkR 46 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow46part0]
  decide
theorem ARow46part0 : blocks rTable aTable 46 46 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 46 46 2 11 47 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 46 35 47 (by decide)) (by decide)
theorem ARow46 : checkA 46 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (46 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow46part0]
  decide
theorem RRow47part0 : blocks chiPrefix (fun q => (q : Int)) 47 47 1 = (50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 47 47 1 12 48 (50) (0) (50)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 47 35 48 (by decide)) (by decide)
theorem RRow47 : checkR 47 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow47part0]
  decide
theorem ARow47part0 : blocks rTable aTable 47 47 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 47 47 2 11 48 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 47 36 48 (by decide)) (by decide)
theorem ARow47 : checkA 47 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (47 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow47part0]
  decide
theorem RRow48part0 : blocks chiPrefix (fun q => (q : Int)) 48 48 1 = (52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 48 48 1 12 49 (52) (0) (52)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 48 36 49 (by decide)) (by decide)
theorem RRow48 : checkR 48 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow48part0]
  decide
theorem ARow48part0 : blocks rTable aTable 48 48 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 48 48 2 11 49 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 48 37 49 (by decide)) (by decide)
theorem ARow48 : checkA 48 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (48 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow48part0]
  decide
theorem RRow49part0 : blocks chiPrefix (fun q => (q : Int)) 49 49 1 = (53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 49 49 1 13 50 (53) (0) (53)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 49 36 50 (by decide)) (by decide)
theorem RRow49 : checkR 49 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow49part0]
  decide
theorem ARow49part0 : blocks rTable aTable 49 49 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 49 49 2 12 50 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 49 37 50 (by decide)) (by decide)
theorem ARow49 : checkA 49 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (49 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow49part0]
  decide
theorem RRow50part0 : blocks chiPrefix (fun q => (q : Int)) 50 50 1 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 50 50 1 13 51 (54) (0) (54)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 50 37 51 (by decide)) (by decide)
theorem RRow50 : checkR 50 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow50part0]
  decide
theorem ARow50part0 : blocks rTable aTable 50 50 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 50 50 2 12 51 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 50 38 51 (by decide)) (by decide)
theorem ARow50 : checkA 50 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (50 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow50part0]
  decide
theorem RRow51part0 : blocks chiPrefix (fun q => (q : Int)) 51 51 1 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 51 51 1 13 52 (58) (0) (58)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 51 38 52 (by decide)) (by decide)
theorem RRow51 : checkR 51 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow51part0]
  decide
theorem ARow51part0 : blocks rTable aTable 51 51 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 51 51 2 12 52 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 51 39 52 (by decide)) (by decide)
theorem ARow51 : checkA 51 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (51 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow51part0]
  decide
theorem RRow52part0 : blocks chiPrefix (fun q => (q : Int)) 52 52 1 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 52 52 1 13 53 (58) (0) (58)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 52 39 53 (by decide)) (by decide)
theorem RRow52 : checkR 52 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow52part0]
  decide
theorem ARow52part0 : blocks rTable aTable 52 52 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 52 52 2 12 53 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 52 40 53 (by decide)) (by decide)
theorem ARow52 : checkA 52 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (52 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow52part0]
  decide
theorem RRow53part0 : blocks chiPrefix (fun q => (q : Int)) 53 53 1 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 53 53 1 13 54 (58) (0) (58)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 53 40 54 (by decide)) (by decide)
theorem RRow53 : checkR 53 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow53part0]
  decide
theorem ARow53part0 : blocks rTable aTable 53 53 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 53 53 2 12 54 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 53 41 54 (by decide)) (by decide)
theorem ARow53 : checkA 53 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (53 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow53part0]
  decide
theorem RRow54part0 : blocks chiPrefix (fun q => (q : Int)) 54 54 1 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 54 54 1 13 55 (62) (0) (62)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 54 41 55 (by decide)) (by decide)
theorem RRow54 : checkR 54 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow54part0]
  decide
theorem ARow54part0 : blocks rTable aTable 54 54 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 54 54 2 12 55 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 54 42 55 (by decide)) (by decide)
theorem ARow54 : checkA 54 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (54 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow54part0]
  decide
theorem RRow55part0 : blocks chiPrefix (fun q => (q : Int)) 55 55 1 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 55 55 1 13 56 (62) (0) (62)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 55 42 56 (by decide)) (by decide)
theorem RRow55 : checkR 55 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow55part0]
  decide
theorem ARow55part0 : blocks rTable aTable 55 55 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 55 55 2 12 56 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 55 43 56 (by decide)) (by decide)
theorem ARow55 : checkA 55 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (55 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow55part0]
  decide
theorem RRow56part0 : blocks chiPrefix (fun q => (q : Int)) 56 56 1 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 56 56 1 14 57 (62) (0) (62)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 56 42 57 (by decide)) (by decide)
theorem RRow56 : checkR 56 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow56part0]
  decide
theorem ARow56part0 : blocks rTable aTable 56 56 2 = (5 : Int) := by
  exact blocks_piece rTable aTable 56 56 2 13 57 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 56 43 57 (by decide)) (by decide)
theorem ARow56 : checkA 56 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (56 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow56part0]
  decide
theorem RRow57part0 : blocks chiPrefix (fun q => (q : Int)) 57 57 1 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 57 57 1 14 58 (66) (0) (66)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 57 43 58 (by decide)) (by decide)
theorem RRow57 : checkR 57 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow57part0]
  decide
theorem ARow57part0 : blocks rTable aTable 57 57 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 57 57 2 13 58 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 57 44 58 (by decide)) (by decide)
theorem ARow57 : checkA 57 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (57 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow57part0]
  decide
theorem RRow58part0 : blocks chiPrefix (fun q => (q : Int)) 58 58 1 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 58 58 1 14 59 (66) (0) (66)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 58 44 59 (by decide)) (by decide)
theorem RRow58 : checkR 58 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow58part0]
  decide
theorem ARow58part0 : blocks rTable aTable 58 58 2 = (1 : Int) := by
  exact blocks_piece rTable aTable 58 58 2 13 59 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 58 45 59 (by decide)) (by decide)
theorem ARow58 : checkA 58 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (58 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow58part0]
  decide
theorem RRow59part0 : blocks chiPrefix (fun q => (q : Int)) 59 59 1 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 59 59 1 14 60 (68) (0) (68)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 59 45 60 (by decide)) (by decide)
theorem RRow59 : checkR 59 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow59part0]
  decide
theorem ARow59part0 : blocks rTable aTable 59 59 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 59 59 2 13 60 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 59 46 60 (by decide)) (by decide)
theorem ARow59 : checkA 59 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (59 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow59part0]
  decide
theorem RRow60part0 : blocks chiPrefix (fun q => (q : Int)) 60 60 1 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 60 60 1 14 61 (68) (0) (68)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 60 46 61 (by decide)) (by decide)
theorem RRow60 : checkR 60 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow60part0]
  decide
theorem ARow60part0 : blocks rTable aTable 60 60 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 60 60 2 13 61 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 60 47 61 (by decide)) (by decide)
theorem ARow60 : checkA 60 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (60 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow60part0]
  decide
theorem RRow61part0 : blocks chiPrefix (fun q => (q : Int)) 61 61 1 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 61 61 1 14 62 (68) (0) (68)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 61 47 62 (by decide)) (by decide)
theorem RRow61 : checkR 61 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow61part0]
  decide
theorem ARow61part0 : blocks rTable aTable 61 61 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 61 61 2 13 62 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 61 48 62 (by decide)) (by decide)
theorem ARow61 : checkA 61 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (61 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow61part0]
  decide
theorem RRow62part0 : blocks chiPrefix (fun q => (q : Int)) 62 62 1 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 62 62 1 14 63 (68) (0) (68)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 62 48 63 (by decide)) (by decide)
theorem RRow62 : checkR 62 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow62part0]
  decide
theorem ARow62part0 : blocks rTable aTable 62 62 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 62 62 2 13 63 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 62 49 63 (by decide)) (by decide)
theorem ARow62 : checkA 62 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (62 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow62part0]
  decide
theorem RRow63part0 : blocks chiPrefix (fun q => (q : Int)) 63 63 1 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 63 63 1 14 64 (68) (0) (68)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 63 49 64 (by decide)) (by decide)
theorem RRow63 : checkR 63 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow63part0]
  decide
theorem ARow63part0 : blocks rTable aTable 63 63 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 63 63 2 13 64 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 63 50 64 (by decide)) (by decide)
theorem ARow63 : checkA 63 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (63 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow63part0]
  decide
theorem RLow01 : (List.range' 32 32).all checkR = true := by
  change (checkR 32 && checkR 33 && checkR 34 && checkR 35 && checkR 36 && checkR 37 && checkR 38 && checkR 39 && checkR 40 && checkR 41 && checkR 42 && checkR 43 && checkR 44 && checkR 45 && checkR 46 && checkR 47 && checkR 48 && checkR 49 && checkR 50 && checkR 51 && checkR 52 && checkR 53 && checkR 54 && checkR 55 && checkR 56 && checkR 57 && checkR 58 && checkR 59 && checkR 60 && checkR 61 && checkR 62 && checkR 63 && true) = true
  simp only [RRow32, RRow33, RRow34, RRow35, RRow36, RRow37, RRow38, RRow39, RRow40, RRow41, RRow42, RRow43, RRow44, RRow45, RRow46, RRow47, RRow48, RRow49, RRow50, RRow51, RRow52, RRow53, RRow54, RRow55, RRow56, RRow57, RRow58, RRow59, RRow60, RRow61, RRow62, RRow63, Bool.true_and]
theorem ALow01 : (List.range' 32 32).all checkA = true := by
  change (checkA 32 && checkA 33 && checkA 34 && checkA 35 && checkA 36 && checkA 37 && checkA 38 && checkA 39 && checkA 40 && checkA 41 && checkA 42 && checkA 43 && checkA 44 && checkA 45 && checkA 46 && checkA 47 && checkA 48 && checkA 49 && checkA 50 && checkA 51 && checkA 52 && checkA 53 && checkA 54 && checkA 55 && checkA 56 && checkA 57 && checkA 58 && checkA 59 && checkA 60 && checkA 61 && checkA 62 && checkA 63 && true) = true
  simp only [ARow32, ARow33, ARow34, ARow35, ARow36, ARow37, ARow38, ARow39, ARow40, ARow41, ARow42, ARow43, ARow44, ARow45, ARow46, ARow47, ARow48, ARow49, ARow50, ARow51, ARow52, ARow53, ARow54, ARow55, ARow56, ARow57, ARow58, ARow59, ARow60, ARow61, ARow62, ARow63, Bool.true_and]
end SunIdealNumeric

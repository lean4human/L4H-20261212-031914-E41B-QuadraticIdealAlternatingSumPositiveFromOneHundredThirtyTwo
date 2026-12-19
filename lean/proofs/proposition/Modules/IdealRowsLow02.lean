import IdealNumericParts
namespace SunIdealNumeric
theorem RRow64part0 : blocks chiPrefix (fun q => (q : Int)) 64 64 1 = (69 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 64 64 1 15 65 (69) (0) (69)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 64 49 65 (by decide)) (by decide)
theorem RRow64 : checkR 64 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow64part0]
  decide
theorem ARow64part0 : blocks rTable aTable 64 64 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 64 64 2 14 65 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 64 50 65 (by decide)) (by decide)
theorem ARow64 : checkA 64 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (64 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow64part0]
  decide
theorem RRow65part0 : blocks chiPrefix (fun q => (q : Int)) 65 65 1 = (69 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 65 65 1 15 66 (69) (0) (69)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 65 50 66 (by decide)) (by decide)
theorem RRow65 : checkR 65 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow65part0]
  decide
theorem ARow65part0 : blocks rTable aTable 65 65 2 = (3 : Int) := by
  exact blocks_piece rTable aTable 65 65 2 14 66 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 65 51 66 (by decide)) (by decide)
theorem ARow65 : checkA 65 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (65 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow65part0]
  decide
theorem RRow66part0 : blocks chiPrefix (fun q => (q : Int)) 66 66 1 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 66 66 1 15 67 (73) (0) (73)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 66 51 67 (by decide)) (by decide)
theorem RRow66 : checkR 66 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow66part0]
  decide
theorem ARow66part0 : blocks rTable aTable 66 66 2 = (7 : Int) := by
  exact blocks_piece rTable aTable 66 66 2 14 67 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 66 52 67 (by decide)) (by decide)
theorem ARow66 : checkA 66 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (66 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow66part0]
  decide
theorem RRow67part0 : blocks chiPrefix (fun q => (q : Int)) 67 67 1 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 67 67 1 15 68 (75) (0) (75)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 67 52 68 (by decide)) (by decide)
theorem RRow67 : checkR 67 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow67part0]
  decide
theorem ARow67part0 : blocks rTable aTable 67 67 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 67 67 2 14 68 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 67 53 68 (by decide)) (by decide)
theorem ARow67 : checkA 67 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (67 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow67part0]
  decide
theorem RRow68part0 : blocks chiPrefix (fun q => (q : Int)) 68 68 1 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 68 68 1 15 69 (77) (0) (77)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 68 53 69 (by decide)) (by decide)
theorem RRow68 : checkR 68 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow68part0]
  decide
theorem ARow68part0 : blocks rTable aTable 68 68 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 68 68 2 14 69 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 68 54 69 (by decide)) (by decide)
theorem ARow68 : checkA 68 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (68 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow68part0]
  decide
theorem RRow69part0 : blocks chiPrefix (fun q => (q : Int)) 69 69 1 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 69 69 1 15 70 (77) (0) (77)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 69 54 70 (by decide)) (by decide)
theorem RRow69 : checkR 69 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow69part0]
  decide
theorem ARow69part0 : blocks rTable aTable 69 69 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 69 69 2 14 70 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 69 55 70 (by decide)) (by decide)
theorem ARow69 : checkA 69 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (69 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow69part0]
  decide
theorem RRow70part0 : blocks chiPrefix (fun q => (q : Int)) 70 70 1 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 70 70 1 15 71 (77) (0) (77)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 70 55 71 (by decide)) (by decide)
theorem RRow70 : checkR 70 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow70part0]
  decide
theorem ARow70part0 : blocks rTable aTable 70 70 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 70 70 2 14 71 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 70 56 71 (by decide)) (by decide)
theorem ARow70 : checkA 70 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (70 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow70part0]
  decide
theorem RRow71part0 : blocks chiPrefix (fun q => (q : Int)) 71 71 1 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 71 71 1 15 72 (77) (0) (77)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 71 56 72 (by decide)) (by decide)
theorem RRow71 : checkR 71 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow71part0]
  decide
theorem ARow71part0 : blocks rTable aTable 71 71 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 71 71 2 14 72 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 71 57 72 (by decide)) (by decide)
theorem ARow71 : checkA 71 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (71 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow71part0]
  decide
theorem RRow72part0 : blocks chiPrefix (fun q => (q : Int)) 72 72 1 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 72 72 1 16 73 (80) (0) (80)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 72 56 73 (by decide)) (by decide)
theorem RRow72 : checkR 72 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow72part0]
  decide
theorem ARow72part0 : blocks rTable aTable 72 72 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 72 72 2 15 73 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 72 57 73 (by decide)) (by decide)
theorem ARow72 : checkA 72 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (72 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow72part0]
  decide
theorem RRow73part0 : blocks chiPrefix (fun q => (q : Int)) 73 73 1 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 73 73 1 16 74 (82) (0) (82)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 73 57 74 (by decide)) (by decide)
theorem RRow73 : checkR 73 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow73part0]
  decide
theorem ARow73part0 : blocks rTable aTable 73 73 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 73 73 2 15 74 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 73 58 74 (by decide)) (by decide)
theorem ARow73 : checkA 73 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (73 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow73part0]
  decide
theorem RRow74part0 : blocks chiPrefix (fun q => (q : Int)) 74 74 1 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 74 74 1 16 75 (82) (0) (82)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 74 58 75 (by decide)) (by decide)
theorem RRow74 : checkR 74 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow74part0]
  decide
theorem ARow74part0 : blocks rTable aTable 74 74 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 74 74 2 15 75 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 74 59 75 (by decide)) (by decide)
theorem ARow74 : checkA 74 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (74 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow74part0]
  decide
theorem RRow75part0 : blocks chiPrefix (fun q => (q : Int)) 75 75 1 = (84 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 75 75 1 16 76 (84) (0) (84)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 75 59 76 (by decide)) (by decide)
theorem RRow75 : checkR 75 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow75part0]
  decide
theorem ARow75part0 : blocks rTable aTable 75 75 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 75 75 2 15 76 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 75 60 76 (by decide)) (by decide)
theorem ARow75 : checkA 75 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (75 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow75part0]
  decide
theorem RRow76part0 : blocks chiPrefix (fun q => (q : Int)) 76 76 1 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 76 76 1 16 77 (86) (0) (86)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 76 60 77 (by decide)) (by decide)
theorem RRow76 : checkR 76 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow76part0]
  decide
theorem ARow76part0 : blocks rTable aTable 76 76 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 76 76 2 15 77 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 76 61 77 (by decide)) (by decide)
theorem ARow76 : checkA 76 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (76 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow76part0]
  decide
theorem RRow77part0 : blocks chiPrefix (fun q => (q : Int)) 77 77 1 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 77 77 1 16 78 (86) (0) (86)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 77 61 78 (by decide)) (by decide)
theorem RRow77 : checkR 77 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow77part0]
  decide
theorem ARow77part0 : blocks rTable aTable 77 77 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 77 77 2 15 78 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 77 62 78 (by decide)) (by decide)
theorem ARow77 : checkA 77 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (77 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow77part0]
  decide
theorem RRow78part0 : blocks chiPrefix (fun q => (q : Int)) 78 78 1 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 78 78 1 16 79 (86) (0) (86)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 78 62 79 (by decide)) (by decide)
theorem RRow78 : checkR 78 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow78part0]
  decide
theorem ARow78part0 : blocks rTable aTable 78 78 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 78 78 2 15 79 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 78 63 79 (by decide)) (by decide)
theorem ARow78 : checkA 78 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (78 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow78part0]
  decide
theorem RRow79part0 : blocks chiPrefix (fun q => (q : Int)) 79 79 1 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 79 79 1 16 80 (86) (0) (86)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 79 63 80 (by decide)) (by decide)
theorem RRow79 : checkR 79 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow79part0]
  decide
theorem ARow79part0 : blocks rTable aTable 79 79 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 79 79 2 15 80 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 79 64 80 (by decide)) (by decide)
theorem ARow79 : checkA 79 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (79 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow79part0]
  decide
theorem RRow80part0 : blocks chiPrefix (fun q => (q : Int)) 80 80 1 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 80 80 1 16 81 (86) (0) (86)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 80 64 81 (by decide)) (by decide)
theorem RRow80 : checkR 80 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow80part0]
  decide
theorem ARow80part0 : blocks rTable aTable 80 80 2 = (16 : Int) := by
  exact blocks_piece rTable aTable 80 80 2 15 81 (16) (0) (16)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 80 65 81 (by decide)) (by decide)
theorem ARow80 : checkA 80 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (80 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow80part0]
  decide
theorem RRow81part0 : blocks chiPrefix (fun q => (q : Int)) 81 81 1 = (91 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 81 81 1 17 82 (91) (0) (91)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 81 64 82 (by decide)) (by decide)
theorem RRow81 : checkR 81 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow81part0]
  decide
theorem ARow81part0 : blocks rTable aTable 81 81 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 81 81 2 16 82 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 81 65 82 (by decide)) (by decide)
theorem ARow81 : checkA 81 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (81 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow81part0]
  decide
theorem RRow82part0 : blocks chiPrefix (fun q => (q : Int)) 82 82 1 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 82 82 1 17 83 (93) (0) (93)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 82 65 83 (by decide)) (by decide)
theorem RRow82 : checkR 82 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow82part0]
  decide
theorem ARow82part0 : blocks rTable aTable 82 82 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 82 82 2 16 83 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 82 66 83 (by decide)) (by decide)
theorem ARow82 : checkA 82 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (82 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow82part0]
  decide
theorem RRow83part0 : blocks chiPrefix (fun q => (q : Int)) 83 83 1 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 83 83 1 17 84 (95) (0) (95)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 83 66 84 (by decide)) (by decide)
theorem RRow83 : checkR 83 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow83part0]
  decide
theorem ARow83part0 : blocks rTable aTable 83 83 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 83 83 2 16 84 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 83 67 84 (by decide)) (by decide)
theorem ARow83 : checkA 83 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (83 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow83part0]
  decide
theorem RRow84part0 : blocks chiPrefix (fun q => (q : Int)) 84 84 1 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 84 84 1 17 85 (95) (0) (95)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 84 67 85 (by decide)) (by decide)
theorem RRow84 : checkR 84 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow84part0]
  decide
theorem ARow84part0 : blocks rTable aTable 84 84 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 84 84 2 16 85 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 84 68 85 (by decide)) (by decide)
theorem ARow84 : checkA 84 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (84 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow84part0]
  decide
theorem RRow85part0 : blocks chiPrefix (fun q => (q : Int)) 85 85 1 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 85 85 1 17 86 (95) (0) (95)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 85 68 86 (by decide)) (by decide)
theorem RRow85 : checkR 85 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow85part0]
  decide
theorem ARow85part0 : blocks rTable aTable 85 85 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 85 85 2 16 86 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 85 69 86 (by decide)) (by decide)
theorem ARow85 : checkA 85 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (85 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow85part0]
  decide
theorem RRow86part0 : blocks chiPrefix (fun q => (q : Int)) 86 86 1 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 86 86 1 17 87 (97) (0) (97)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 86 69 87 (by decide)) (by decide)
theorem RRow86 : checkR 86 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow86part0]
  decide
theorem ARow86part0 : blocks rTable aTable 86 86 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 86 86 2 16 87 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 86 70 87 (by decide)) (by decide)
theorem ARow86 : checkA 86 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (86 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow86part0]
  decide
theorem RRow87part0 : blocks chiPrefix (fun q => (q : Int)) 87 87 1 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 87 87 1 17 88 (97) (0) (97)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 87 70 88 (by decide)) (by decide)
theorem RRow87 : checkR 87 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow87part0]
  decide
theorem ARow87part0 : blocks rTable aTable 87 87 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 87 87 2 16 88 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 87 71 88 (by decide)) (by decide)
theorem ARow87 : checkA 87 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (87 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow87part0]
  decide
theorem RRow88part0 : blocks chiPrefix (fun q => (q : Int)) 88 88 1 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 88 88 1 17 89 (99) (0) (99)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 88 71 89 (by decide)) (by decide)
theorem RRow88 : checkR 88 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow88part0]
  decide
theorem ARow88part0 : blocks rTable aTable 88 88 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 88 88 2 16 89 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 88 72 89 (by decide)) (by decide)
theorem ARow88 : checkA 88 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (88 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow88part0]
  decide
theorem RRow89part0 : blocks chiPrefix (fun q => (q : Int)) 89 89 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 89 89 1 17 90 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 89 72 90 (by decide)) (by decide)
theorem RRow89 : checkR 89 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow89part0]
  decide
theorem ARow89part0 : blocks rTable aTable 89 89 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 89 89 2 16 90 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 89 73 90 (by decide)) (by decide)
theorem ARow89 : checkA 89 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (89 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow89part0]
  decide
theorem RRow90part0 : blocks chiPrefix (fun q => (q : Int)) 90 90 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 90 90 1 18 91 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 90 72 91 (by decide)) (by decide)
theorem RRow90 : checkR 90 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow90part0]
  decide
theorem ARow90part0 : blocks rTable aTable 90 90 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 90 90 2 17 91 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 90 73 91 (by decide)) (by decide)
theorem ARow90 : checkA 90 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (90 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow90part0]
  decide
theorem RRow91part0 : blocks chiPrefix (fun q => (q : Int)) 91 91 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 91 91 1 18 92 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 91 73 92 (by decide)) (by decide)
theorem RRow91 : checkR 91 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow91part0]
  decide
theorem ARow91part0 : blocks rTable aTable 91 91 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 91 91 2 17 92 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 91 74 92 (by decide)) (by decide)
theorem ARow91 : checkA 91 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (91 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow91part0]
  decide
theorem RRow92part0 : blocks chiPrefix (fun q => (q : Int)) 92 92 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 92 92 1 18 93 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 92 74 93 (by decide)) (by decide)
theorem RRow92 : checkR 92 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow92part0]
  decide
theorem ARow92part0 : blocks rTable aTable 92 92 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 92 92 2 17 93 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 92 75 93 (by decide)) (by decide)
theorem ARow92 : checkA 92 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (92 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow92part0]
  decide
theorem RRow93part0 : blocks chiPrefix (fun q => (q : Int)) 93 93 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 93 93 1 18 94 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 93 75 94 (by decide)) (by decide)
theorem RRow93 : checkR 93 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow93part0]
  decide
theorem ARow93part0 : blocks rTable aTable 93 93 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 93 93 2 17 94 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 93 76 94 (by decide)) (by decide)
theorem ARow93 : checkA 93 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (93 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow93part0]
  decide
theorem RRow94part0 : blocks chiPrefix (fun q => (q : Int)) 94 94 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 94 94 1 18 95 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 94 76 95 (by decide)) (by decide)
theorem RRow94 : checkR 94 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow94part0]
  decide
theorem ARow94part0 : blocks rTable aTable 94 94 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 94 94 2 17 95 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 94 77 95 (by decide)) (by decide)
theorem ARow94 : checkA 94 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (94 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow94part0]
  decide
theorem RRow95part0 : blocks chiPrefix (fun q => (q : Int)) 95 95 1 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 95 95 1 18 96 (101) (0) (101)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 95 77 96 (by decide)) (by decide)
theorem RRow95 : checkR 95 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow95part0]
  decide
theorem ARow95part0 : blocks rTable aTable 95 95 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 95 95 2 17 96 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 95 78 96 (by decide)) (by decide)
theorem ARow95 : checkA 95 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (95 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow95part0]
  decide
theorem RLow02 : (List.range' 64 32).all checkR = true := by
  change (checkR 64 && checkR 65 && checkR 66 && checkR 67 && checkR 68 && checkR 69 && checkR 70 && checkR 71 && checkR 72 && checkR 73 && checkR 74 && checkR 75 && checkR 76 && checkR 77 && checkR 78 && checkR 79 && checkR 80 && checkR 81 && checkR 82 && checkR 83 && checkR 84 && checkR 85 && checkR 86 && checkR 87 && checkR 88 && checkR 89 && checkR 90 && checkR 91 && checkR 92 && checkR 93 && checkR 94 && checkR 95 && true) = true
  simp only [RRow64, RRow65, RRow66, RRow67, RRow68, RRow69, RRow70, RRow71, RRow72, RRow73, RRow74, RRow75, RRow76, RRow77, RRow78, RRow79, RRow80, RRow81, RRow82, RRow83, RRow84, RRow85, RRow86, RRow87, RRow88, RRow89, RRow90, RRow91, RRow92, RRow93, RRow94, RRow95, Bool.true_and]
theorem ALow02 : (List.range' 64 32).all checkA = true := by
  change (checkA 64 && checkA 65 && checkA 66 && checkA 67 && checkA 68 && checkA 69 && checkA 70 && checkA 71 && checkA 72 && checkA 73 && checkA 74 && checkA 75 && checkA 76 && checkA 77 && checkA 78 && checkA 79 && checkA 80 && checkA 81 && checkA 82 && checkA 83 && checkA 84 && checkA 85 && checkA 86 && checkA 87 && checkA 88 && checkA 89 && checkA 90 && checkA 91 && checkA 92 && checkA 93 && checkA 94 && checkA 95 && true) = true
  simp only [ARow64, ARow65, ARow66, ARow67, ARow68, ARow69, ARow70, ARow71, ARow72, ARow73, ARow74, ARow75, ARow76, ARow77, ARow78, ARow79, ARow80, ARow81, ARow82, ARow83, ARow84, ARow85, ARow86, ARow87, ARow88, ARow89, ARow90, ARow91, ARow92, ARow93, ARow94, ARow95, Bool.true_and]
end SunIdealNumeric

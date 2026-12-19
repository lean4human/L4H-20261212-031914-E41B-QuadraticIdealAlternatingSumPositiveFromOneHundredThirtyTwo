import IdealNumericParts
namespace SunIdealNumeric
theorem RRow96part0 : blocks chiPrefix (fun q => (q : Int)) 96 96 1 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 96 96 1 18 97 (103) (0) (103)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 96 78 97 (by decide)) (by decide)
theorem RRow96 : checkR 96 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow96part0]
  decide
theorem ARow96part0 : blocks rTable aTable 96 96 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 96 96 2 17 97 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 96 79 97 (by decide)) (by decide)
theorem ARow96 : checkA 96 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (96 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow96part0]
  decide
theorem RRow97part0 : blocks chiPrefix (fun q => (q : Int)) 97 97 1 = (105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 97 97 1 18 98 (105) (0) (105)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 97 79 98 (by decide)) (by decide)
theorem RRow97 : checkR 97 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow97part0]
  decide
theorem ARow97part0 : blocks rTable aTable 97 97 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 97 97 2 17 98 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 97 80 98 (by decide)) (by decide)
theorem ARow97 : checkA 97 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (97 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow97part0]
  decide
theorem RRow98part0 : blocks chiPrefix (fun q => (q : Int)) 98 98 1 = (106 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 98 98 1 18 99 (106) (0) (106)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 98 80 99 (by decide)) (by decide)
theorem RRow98 : checkR 98 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow98part0]
  decide
theorem ARow98part0 : blocks rTable aTable 98 98 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 98 98 2 17 99 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 98 81 99 (by decide)) (by decide)
theorem ARow98 : checkA 98 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (98 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow98part0]
  decide
theorem RRow99part0 : blocks chiPrefix (fun q => (q : Int)) 99 99 1 = (112 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 99 99 1 18 100 (112) (0) (112)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 99 81 100 (by decide)) (by decide)
theorem RRow99 : checkR 99 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow99part0]
  decide
theorem ARow99part0 : blocks rTable aTable 99 99 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 99 99 2 17 100 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 99 82 100 (by decide)) (by decide)
theorem ARow99 : checkA 99 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (99 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow99part0]
  decide
theorem RRow100part0 : blocks chiPrefix (fun q => (q : Int)) 100 100 1 = (113 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 100 100 1 19 101 (113) (0) (113)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 100 81 101 (by decide)) (by decide)
theorem RRow100 : checkR 100 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow100part0]
  decide
theorem ARow100part0 : blocks rTable aTable 100 100 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 100 100 2 18 101 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 100 82 101 (by decide)) (by decide)
theorem ARow100 : checkA 100 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (100 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow100part0]
  decide
theorem RRow101part0 : blocks chiPrefix (fun q => (q : Int)) 101 101 1 = (113 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 101 101 1 19 102 (113) (0) (113)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 101 82 102 (by decide)) (by decide)
theorem RRow101 : checkR 101 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow101part0]
  decide
theorem ARow101part0 : blocks rTable aTable 101 101 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 101 101 2 18 102 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 101 83 102 (by decide)) (by decide)
theorem ARow101 : checkA 101 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (101 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow101part0]
  decide
theorem RRow102part0 : blocks chiPrefix (fun q => (q : Int)) 102 102 1 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 102 102 1 19 103 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 102 83 103 (by decide)) (by decide)
theorem RRow102 : checkR 102 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow102part0]
  decide
theorem ARow102part0 : blocks rTable aTable 102 102 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 102 102 2 18 103 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 102 84 103 (by decide)) (by decide)
theorem ARow102 : checkA 102 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (102 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow102part0]
  decide
theorem RRow103part0 : blocks chiPrefix (fun q => (q : Int)) 103 103 1 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 103 103 1 19 104 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 103 84 104 (by decide)) (by decide)
theorem RRow103 : checkR 103 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow103part0]
  decide
theorem ARow103part0 : blocks rTable aTable 103 103 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 103 103 2 18 104 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 103 85 104 (by decide)) (by decide)
theorem ARow103 : checkA 103 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (103 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow103part0]
  decide
theorem RRow104part0 : blocks chiPrefix (fun q => (q : Int)) 104 104 1 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 104 104 1 19 105 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 104 85 105 (by decide)) (by decide)
theorem RRow104 : checkR 104 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow104part0]
  decide
theorem ARow104part0 : blocks rTable aTable 104 104 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 104 104 2 18 105 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 104 86 105 (by decide)) (by decide)
theorem ARow104 : checkA 104 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (104 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow104part0]
  decide
theorem RRow105part0 : blocks chiPrefix (fun q => (q : Int)) 105 105 1 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 105 105 1 19 106 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 105 86 106 (by decide)) (by decide)
theorem RRow105 : checkR 105 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow105part0]
  decide
theorem ARow105part0 : blocks rTable aTable 105 105 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 105 105 2 18 106 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 105 87 106 (by decide)) (by decide)
theorem ARow105 : checkA 105 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (105 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow105part0]
  decide
theorem RRow106part0 : blocks chiPrefix (fun q => (q : Int)) 106 106 1 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 106 106 1 19 107 (117) (0) (117)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 106 87 107 (by decide)) (by decide)
theorem RRow106 : checkR 106 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow106part0]
  decide
theorem ARow106part0 : blocks rTable aTable 106 106 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 106 106 2 18 107 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 106 88 107 (by decide)) (by decide)
theorem ARow106 : checkA 106 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (106 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow106part0]
  decide
theorem RRow107part0 : blocks chiPrefix (fun q => (q : Int)) 107 107 1 = (119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 107 107 1 19 108 (119) (0) (119)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 107 88 108 (by decide)) (by decide)
theorem RRow107 : checkR 107 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow107part0]
  decide
theorem ARow107part0 : blocks rTable aTable 107 107 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 107 107 2 18 108 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 107 89 108 (by decide)) (by decide)
theorem ARow107 : checkA 107 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (107 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow107part0]
  decide
theorem RRow108part0 : blocks chiPrefix (fun q => (q : Int)) 108 108 1 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 108 108 1 19 109 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 108 89 109 (by decide)) (by decide)
theorem RRow108 : checkR 108 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow108part0]
  decide
theorem ARow108part0 : blocks rTable aTable 108 108 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 108 108 2 18 109 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 108 90 109 (by decide)) (by decide)
theorem ARow108 : checkA 108 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (108 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow108part0]
  decide
theorem RRow109part0 : blocks chiPrefix (fun q => (q : Int)) 109 109 1 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 109 109 1 19 110 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 109 90 110 (by decide)) (by decide)
theorem RRow109 : checkR 109 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow109part0]
  decide
theorem ARow109part0 : blocks rTable aTable 109 109 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 109 109 2 18 110 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 109 91 110 (by decide)) (by decide)
theorem ARow109 : checkA 109 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (109 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow109part0]
  decide
theorem RRow110part0 : blocks chiPrefix (fun q => (q : Int)) 110 110 1 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 110 110 1 20 111 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 110 90 111 (by decide)) (by decide)
theorem RRow110 : checkR 110 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow110part0]
  decide
theorem ARow110part0 : blocks rTable aTable 110 110 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 110 110 2 19 111 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 110 91 111 (by decide)) (by decide)
theorem ARow110 : checkA 110 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (110 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow110part0]
  decide
theorem RRow111part0 : blocks chiPrefix (fun q => (q : Int)) 111 111 1 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 111 111 1 20 112 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 111 91 112 (by decide)) (by decide)
theorem RRow111 : checkR 111 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow111part0]
  decide
theorem ARow111part0 : blocks rTable aTable 111 111 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 111 111 2 19 112 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 111 92 112 (by decide)) (by decide)
theorem ARow111 : checkA 111 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (111 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow111part0]
  decide
theorem RRow112part0 : blocks chiPrefix (fun q => (q : Int)) 112 112 1 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 112 112 1 20 113 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 112 92 113 (by decide)) (by decide)
theorem RRow112 : checkR 112 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow112part0]
  decide
theorem ARow112part0 : blocks rTable aTable 112 112 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 112 112 2 19 113 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 112 93 113 (by decide)) (by decide)
theorem ARow112 : checkA 112 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (112 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow112part0]
  decide
theorem RRow113part0 : blocks chiPrefix (fun q => (q : Int)) 113 113 1 = (125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 113 113 1 20 114 (125) (0) (125)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 113 93 114 (by decide)) (by decide)
theorem RRow113 : checkR 113 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow113part0]
  decide
theorem ARow113part0 : blocks rTable aTable 113 113 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 113 113 2 19 114 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 113 94 114 (by decide)) (by decide)
theorem ARow113 : checkA 113 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (113 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow113part0]
  decide
theorem RRow114part0 : blocks chiPrefix (fun q => (q : Int)) 114 114 1 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 114 114 1 20 115 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 114 94 115 (by decide)) (by decide)
theorem RRow114 : checkR 114 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow114part0]
  decide
theorem ARow114part0 : blocks rTable aTable 114 114 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 114 114 2 19 115 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 114 95 115 (by decide)) (by decide)
theorem ARow114 : checkA 114 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (114 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow114part0]
  decide
theorem RRow115part0 : blocks chiPrefix (fun q => (q : Int)) 115 115 1 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 115 115 1 20 116 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 115 95 116 (by decide)) (by decide)
theorem RRow115 : checkR 115 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow115part0]
  decide
theorem ARow115part0 : blocks rTable aTable 115 115 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 115 115 2 19 116 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 115 96 116 (by decide)) (by decide)
theorem ARow115 : checkA 115 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (115 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow115part0]
  decide
theorem RRow116part0 : blocks chiPrefix (fun q => (q : Int)) 116 116 1 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 116 116 1 20 117 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 116 96 117 (by decide)) (by decide)
theorem RRow116 : checkR 116 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow116part0]
  decide
theorem ARow116part0 : blocks rTable aTable 116 116 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 116 116 2 19 117 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 116 97 117 (by decide)) (by decide)
theorem ARow116 : checkA 116 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (116 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow116part0]
  decide
theorem RRow117part0 : blocks chiPrefix (fun q => (q : Int)) 117 117 1 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 117 117 1 20 118 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 117 97 118 (by decide)) (by decide)
theorem RRow117 : checkR 117 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow117part0]
  decide
theorem ARow117part0 : blocks rTable aTable 117 117 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 117 117 2 19 118 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 117 98 118 (by decide)) (by decide)
theorem ARow117 : checkA 117 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (117 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow117part0]
  decide
theorem RRow118part0 : blocks chiPrefix (fun q => (q : Int)) 118 118 1 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 118 118 1 20 119 (131) (0) (131)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 118 98 119 (by decide)) (by decide)
theorem RRow118 : checkR 118 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow118part0]
  decide
theorem ARow118part0 : blocks rTable aTable 118 118 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 118 118 2 19 119 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 118 99 119 (by decide)) (by decide)
theorem ARow118 : checkA 118 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (118 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow118part0]
  decide
theorem RRow119part0 : blocks chiPrefix (fun q => (q : Int)) 119 119 1 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 119 119 1 20 120 (131) (0) (131)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 119 99 120 (by decide)) (by decide)
theorem RRow119 : checkR 119 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow119part0]
  decide
theorem ARow119part0 : blocks rTable aTable 119 119 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 119 119 2 19 120 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 119 100 120 (by decide)) (by decide)
theorem ARow119 : checkA 119 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (119 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow119part0]
  decide
theorem RRow120part0 : blocks chiPrefix (fun q => (q : Int)) 120 120 1 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 120 120 1 20 121 (131) (0) (131)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 120 100 121 (by decide)) (by decide)
theorem RRow120 : checkR 120 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow120part0]
  decide
theorem ARow120part0 : blocks rTable aTable 120 120 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 120 120 2 19 121 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 120 101 121 (by decide)) (by decide)
theorem ARow120 : checkA 120 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (120 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow120part0]
  decide
theorem RRow121part0 : blocks chiPrefix (fun q => (q : Int)) 121 121 1 = (134 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 121 121 1 21 122 (134) (0) (134)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 121 100 122 (by decide)) (by decide)
theorem RRow121 : checkR 121 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow121part0]
  decide
theorem ARow121part0 : blocks rTable aTable 121 121 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 121 121 2 20 122 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 121 101 122 (by decide)) (by decide)
theorem ARow121 : checkA 121 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (121 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow121part0]
  decide
theorem RRow122part0 : blocks chiPrefix (fun q => (q : Int)) 122 122 1 = (134 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 122 122 1 21 123 (134) (0) (134)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 122 101 123 (by decide)) (by decide)
theorem RRow122 : checkR 122 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow122part0]
  decide
theorem ARow122part0 : blocks rTable aTable 122 122 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 122 122 2 20 123 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 122 102 123 (by decide)) (by decide)
theorem ARow122 : checkA 122 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (122 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow122part0]
  decide
theorem RRow123part0 : blocks chiPrefix (fun q => (q : Int)) 123 123 1 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 123 123 1 21 124 (138) (0) (138)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 123 102 124 (by decide)) (by decide)
theorem RRow123 : checkR 123 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow123part0]
  decide
theorem ARow123part0 : blocks rTable aTable 123 123 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 123 123 2 20 124 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 123 103 124 (by decide)) (by decide)
theorem ARow123 : checkA 123 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (123 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow123part0]
  decide
theorem RRow124part0 : blocks chiPrefix (fun q => (q : Int)) 124 124 1 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 124 124 1 21 125 (138) (0) (138)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 124 103 125 (by decide)) (by decide)
theorem RRow124 : checkR 124 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow124part0]
  decide
theorem ARow124part0 : blocks rTable aTable 124 124 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 124 124 2 20 125 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 124 104 125 (by decide)) (by decide)
theorem ARow124 : checkA 124 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (124 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow124part0]
  decide
theorem RRow125part0 : blocks chiPrefix (fun q => (q : Int)) 125 125 1 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 125 125 1 21 126 (138) (0) (138)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 125 104 126 (by decide)) (by decide)
theorem RRow125 : checkR 125 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow125part0]
  decide
theorem ARow125part0 : blocks rTable aTable 125 125 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 125 125 2 20 126 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 125 105 126 (by decide)) (by decide)
theorem ARow125 : checkA 125 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (125 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow125part0]
  decide
theorem RRow126part0 : blocks chiPrefix (fun q => (q : Int)) 126 126 1 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 126 126 1 21 127 (138) (0) (138)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 126 105 127 (by decide)) (by decide)
theorem RRow126 : checkR 126 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow126part0]
  decide
theorem ARow126part0 : blocks rTable aTable 126 126 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 126 126 2 20 127 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 126 106 127 (by decide)) (by decide)
theorem ARow126 : checkA 126 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (126 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow126part0]
  decide
theorem RRow127part0 : blocks chiPrefix (fun q => (q : Int)) 127 127 1 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 127 127 1 21 128 (138) (0) (138)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 127 106 128 (by decide)) (by decide)
theorem RRow127 : checkR 127 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow127part0]
  decide
theorem ARow127part0 : blocks rTable aTable 127 127 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 127 127 2 20 128 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 127 107 128 (by decide)) (by decide)
theorem ARow127 : checkA 127 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (127 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow127part0]
  decide
theorem RLow03 : (List.range' 96 32).all checkR = true := by
  change (checkR 96 && checkR 97 && checkR 98 && checkR 99 && checkR 100 && checkR 101 && checkR 102 && checkR 103 && checkR 104 && checkR 105 && checkR 106 && checkR 107 && checkR 108 && checkR 109 && checkR 110 && checkR 111 && checkR 112 && checkR 113 && checkR 114 && checkR 115 && checkR 116 && checkR 117 && checkR 118 && checkR 119 && checkR 120 && checkR 121 && checkR 122 && checkR 123 && checkR 124 && checkR 125 && checkR 126 && checkR 127 && true) = true
  simp only [RRow96, RRow97, RRow98, RRow99, RRow100, RRow101, RRow102, RRow103, RRow104, RRow105, RRow106, RRow107, RRow108, RRow109, RRow110, RRow111, RRow112, RRow113, RRow114, RRow115, RRow116, RRow117, RRow118, RRow119, RRow120, RRow121, RRow122, RRow123, RRow124, RRow125, RRow126, RRow127, Bool.true_and]
theorem ALow03 : (List.range' 96 32).all checkA = true := by
  change (checkA 96 && checkA 97 && checkA 98 && checkA 99 && checkA 100 && checkA 101 && checkA 102 && checkA 103 && checkA 104 && checkA 105 && checkA 106 && checkA 107 && checkA 108 && checkA 109 && checkA 110 && checkA 111 && checkA 112 && checkA 113 && checkA 114 && checkA 115 && checkA 116 && checkA 117 && checkA 118 && checkA 119 && checkA 120 && checkA 121 && checkA 122 && checkA 123 && checkA 124 && checkA 125 && checkA 126 && checkA 127 && true) = true
  simp only [ARow96, ARow97, ARow98, ARow99, ARow100, ARow101, ARow102, ARow103, ARow104, ARow105, ARow106, ARow107, ARow108, ARow109, ARow110, ARow111, ARow112, ARow113, ARow114, ARow115, ARow116, ARow117, ARow118, ARow119, ARow120, ARow121, ARow122, ARow123, ARow124, ARow125, ARow126, ARow127, Bool.true_and]
end SunIdealNumeric

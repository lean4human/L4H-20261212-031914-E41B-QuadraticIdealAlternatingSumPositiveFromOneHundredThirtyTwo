import IdealNumericParts
namespace SunIdealNumeric
theorem RRow128part0 : blocks chiPrefix (fun q => (q : Int)) 128 128 1 = (139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 128 128 1 21 129 (139) (0) (139)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 128 107 129 (by decide)) (by decide)
theorem RRow128 : checkR 128 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow128part0]
  decide
theorem ARow128part0 : blocks rTable aTable 128 128 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 128 128 2 20 129 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 128 108 129 (by decide)) (by decide)
theorem ARow128 : checkA 128 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (128 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow128part0]
  decide
theorem RRow129part0 : blocks chiPrefix (fun q => (q : Int)) 129 129 1 = (143 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 129 129 1 21 130 (143) (0) (143)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 129 108 130 (by decide)) (by decide)
theorem RRow129 : checkR 129 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow129part0]
  decide
theorem ARow129part0 : blocks rTable aTable 129 129 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 129 129 2 20 130 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 129 109 130 (by decide)) (by decide)
theorem ARow129 : checkA 129 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (129 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow129part0]
  decide
theorem RRow130part0 : blocks chiPrefix (fun q => (q : Int)) 130 130 1 = (143 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 130 130 1 21 131 (143) (0) (143)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 130 109 131 (by decide)) (by decide)
theorem RRow130 : checkR 130 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow130part0]
  decide
theorem ARow130part0 : blocks rTable aTable 130 130 2 = (24 : Int) := by
  exact blocks_piece rTable aTable 130 130 2 20 131 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 130 110 131 (by decide)) (by decide)
theorem ARow130 : checkA 130 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (130 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow130part0]
  decide
theorem RRow131part0 : blocks chiPrefix (fun q => (q : Int)) 131 131 1 = (145 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 131 131 1 21 132 (145) (0) (145)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 131 110 132 (by decide)) (by decide)
theorem RRow131 : checkR 131 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow131part0]
  decide
theorem ARow131part0 : blocks rTable aTable 131 131 2 = (26 : Int) := by
  exact blocks_piece rTable aTable 131 131 2 20 132 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 131 111 132 (by decide)) (by decide)
theorem ARow131 : checkA 131 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (131 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow131part0]
  decide
theorem RRow132part0 : blocks chiPrefix (fun q => (q : Int)) 132 132 1 = (149 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 132 132 1 22 133 (149) (0) (149)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 132 110 133 (by decide)) (by decide)
theorem RRow132 : checkR 132 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow132part0]
  decide
theorem ARow132part0 : blocks rTable aTable 132 132 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 132 132 2 21 133 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 132 111 133 (by decide)) (by decide)
theorem ARow132 : checkA 132 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (132 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow132part0]
  decide
theorem RRow133part0 : blocks chiPrefix (fun q => (q : Int)) 133 133 1 = (149 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 133 133 1 22 134 (149) (0) (149)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 133 111 134 (by decide)) (by decide)
theorem RRow133 : checkR 133 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow133part0]
  decide
theorem ARow133part0 : blocks rTable aTable 133 133 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 133 133 2 21 134 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 133 112 134 (by decide)) (by decide)
theorem ARow133 : checkA 133 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (133 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow133part0]
  decide
theorem RRow134part0 : blocks chiPrefix (fun q => (q : Int)) 134 134 1 = (151 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 134 134 1 22 135 (151) (0) (151)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 134 112 135 (by decide)) (by decide)
theorem RRow134 : checkR 134 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow134part0]
  decide
theorem ARow134part0 : blocks rTable aTable 134 134 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 134 134 2 21 135 (20) (0) (20)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 134 113 135 (by decide)) (by decide)
theorem ARow134 : checkA 134 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (134 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow134part0]
  decide
theorem RRow135part0 : blocks chiPrefix (fun q => (q : Int)) 135 135 1 = (151 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 135 135 1 22 136 (151) (0) (151)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 135 113 136 (by decide)) (by decide)
theorem RRow135 : checkR 135 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow135part0]
  decide
theorem ARow135part0 : blocks rTable aTable 135 135 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 135 135 2 21 136 (20) (0) (20)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 135 114 136 (by decide)) (by decide)
theorem ARow135 : checkA 135 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (135 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow135part0]
  decide
theorem RRow136part0 : blocks chiPrefix (fun q => (q : Int)) 136 136 1 = (153 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 136 136 1 22 137 (153) (0) (153)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 136 114 137 (by decide)) (by decide)
theorem RRow136 : checkR 136 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow136part0]
  decide
theorem ARow136part0 : blocks rTable aTable 136 136 2 = (18 : Int) := by
  exact blocks_piece rTable aTable 136 136 2 21 137 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 136 115 137 (by decide)) (by decide)
theorem ARow136 : checkA 136 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (136 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow136part0]
  decide
theorem RRow137part0 : blocks chiPrefix (fun q => (q : Int)) 137 137 1 = (155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 137 137 1 22 138 (155) (0) (155)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 137 115 138 (by decide)) (by decide)
theorem RRow137 : checkR 137 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow137part0]
  decide
theorem ARow137part0 : blocks rTable aTable 137 137 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 137 137 2 21 138 (20) (0) (20)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 137 116 138 (by decide)) (by decide)
theorem ARow137 : checkA 137 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (137 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow137part0]
  decide
theorem RRow138part0 : blocks chiPrefix (fun q => (q : Int)) 138 138 1 = (155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 138 138 1 22 139 (155) (0) (155)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 138 116 139 (by decide)) (by decide)
theorem RRow138 : checkR 138 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow138part0]
  decide
theorem ARow138part0 : blocks rTable aTable 138 138 2 = (20 : Int) := by
  exact blocks_piece rTable aTable 138 138 2 21 139 (20) (0) (20)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 138 117 139 (by decide)) (by decide)
theorem ARow138 : checkA 138 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (138 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow138part0]
  decide
theorem RRow139part0 : blocks chiPrefix (fun q => (q : Int)) 139 139 1 = (157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 139 139 1 22 140 (157) (0) (157)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 139 117 140 (by decide)) (by decide)
theorem RRow139 : checkR 139 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow139part0]
  decide
theorem ARow139part0 : blocks rTable aTable 139 139 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 139 139 2 21 140 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 139 118 140 (by decide)) (by decide)
theorem ARow139 : checkA 139 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (139 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow139part0]
  decide
theorem RRow140part0 : blocks chiPrefix (fun q => (q : Int)) 140 140 1 = (157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 140 140 1 22 141 (157) (0) (157)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 140 118 141 (by decide)) (by decide)
theorem RRow140 : checkR 140 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow140part0]
  decide
theorem ARow140part0 : blocks rTable aTable 140 140 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 140 140 2 21 141 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 140 119 141 (by decide)) (by decide)
theorem ARow140 : checkA 140 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (140 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow140part0]
  decide
theorem RRow141part0 : blocks chiPrefix (fun q => (q : Int)) 141 141 1 = (157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 141 141 1 22 142 (157) (0) (157)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 141 119 142 (by decide)) (by decide)
theorem RRow141 : checkR 141 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow141part0]
  decide
theorem ARow141part0 : blocks rTable aTable 141 141 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 141 141 2 21 142 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 141 120 142 (by decide)) (by decide)
theorem ARow141 : checkA 141 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (141 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow141part0]
  decide
theorem RRow142part0 : blocks chiPrefix (fun q => (q : Int)) 142 142 1 = (157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 142 142 1 22 143 (157) (0) (157)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 142 120 143 (by decide)) (by decide)
theorem RRow142 : checkR 142 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow142part0]
  decide
theorem ARow142part0 : blocks rTable aTable 142 142 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 142 142 2 21 143 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 142 121 143 (by decide)) (by decide)
theorem ARow142 : checkA 142 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (142 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow142part0]
  decide
theorem RRow143part0 : blocks chiPrefix (fun q => (q : Int)) 143 143 1 = (157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 143 143 1 22 144 (157) (0) (157)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 143 121 144 (by decide)) (by decide)
theorem RRow143 : checkR 143 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow143part0]
  decide
theorem ARow143part0 : blocks rTable aTable 143 143 2 = (22 : Int) := by
  exact blocks_piece rTable aTable 143 143 2 21 144 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 143 122 144 (by decide)) (by decide)
theorem ARow143 : checkA 143 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (143 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow143part0]
  decide
theorem RRow144part0 : blocks chiPrefix (fun q => (q : Int)) 144 144 1 = (160 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 144 144 1 23 145 (160) (0) (160)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 144 121 145 (by decide)) (by decide)
theorem RRow144 : checkR 144 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow144part0]
  decide
theorem ARow144part0 : blocks rTable aTable 144 144 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 144 144 2 22 145 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 144 122 145 (by decide)) (by decide)
theorem ARow144 : checkA 144 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (144 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow144part0]
  decide
theorem RRow145part0 : blocks chiPrefix (fun q => (q : Int)) 145 145 1 = (160 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 145 145 1 23 146 (160) (0) (160)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 145 122 146 (by decide)) (by decide)
theorem RRow145 : checkR 145 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow145part0]
  decide
theorem ARow145part0 : blocks rTable aTable 145 145 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 145 145 2 22 146 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 145 123 146 (by decide)) (by decide)
theorem ARow145 : checkA 145 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (145 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow145part0]
  decide
theorem RRow146part0 : blocks chiPrefix (fun q => (q : Int)) 146 146 1 = (162 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 146 146 1 23 147 (162) (0) (162)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 146 123 147 (by decide)) (by decide)
theorem RRow146 : checkR 146 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow146part0]
  decide
theorem ARow146part0 : blocks rTable aTable 146 146 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 146 146 2 22 147 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 146 124 147 (by decide)) (by decide)
theorem ARow146 : checkA 146 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (146 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow146part0]
  decide
theorem RRow147part0 : blocks chiPrefix (fun q => (q : Int)) 147 147 1 = (164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 147 147 1 23 148 (164) (0) (164)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 147 124 148 (by decide)) (by decide)
theorem RRow147 : checkR 147 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow147part0]
  decide
theorem ARow147part0 : blocks rTable aTable 147 147 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 147 147 2 22 148 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 147 125 148 (by decide)) (by decide)
theorem ARow147 : checkA 147 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (147 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow147part0]
  decide
theorem RRow148part0 : blocks chiPrefix (fun q => (q : Int)) 148 148 1 = (164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 148 148 1 23 149 (164) (0) (164)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 148 125 149 (by decide)) (by decide)
theorem RRow148 : checkR 148 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow148part0]
  decide
theorem ARow148part0 : blocks rTable aTable 148 148 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 148 148 2 22 149 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 148 126 149 (by decide)) (by decide)
theorem ARow148 : checkA 148 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (148 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow148part0]
  decide
theorem RRow149part0 : blocks chiPrefix (fun q => (q : Int)) 149 149 1 = (164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 149 149 1 23 150 (164) (0) (164)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 149 126 150 (by decide)) (by decide)
theorem RRow149 : checkR 149 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow149part0]
  decide
theorem ARow149part0 : blocks rTable aTable 149 149 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 149 149 2 22 150 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 149 127 150 (by decide)) (by decide)
theorem ARow149 : checkA 149 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (149 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow149part0]
  decide
theorem RRow150part0 : blocks chiPrefix (fun q => (q : Int)) 150 150 1 = (166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 150 150 1 23 151 (166) (0) (166)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 150 127 151 (by decide)) (by decide)
theorem RRow150 : checkR 150 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow150part0]
  decide
theorem ARow150part0 : blocks rTable aTable 150 150 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 150 150 2 22 151 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 150 128 151 (by decide)) (by decide)
theorem ARow150 : checkA 150 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (150 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow150part0]
  decide
theorem RRow151part0 : blocks chiPrefix (fun q => (q : Int)) 151 151 1 = (166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 151 151 1 23 152 (166) (0) (166)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 151 128 152 (by decide)) (by decide)
theorem RRow151 : checkR 151 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow151part0]
  decide
theorem ARow151part0 : blocks rTable aTable 151 151 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 151 151 2 22 152 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 151 129 152 (by decide)) (by decide)
theorem ARow151 : checkA 151 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (151 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow151part0]
  decide
theorem RRow152part0 : blocks chiPrefix (fun q => (q : Int)) 152 152 1 = (168 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 152 152 1 23 153 (168) (0) (168)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 152 129 153 (by decide)) (by decide)
theorem RRow152 : checkR 152 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow152part0]
  decide
theorem ARow152part0 : blocks rTable aTable 152 152 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 152 152 2 22 153 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 152 130 153 (by decide)) (by decide)
theorem ARow152 : checkA 152 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (152 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow152part0]
  decide
theorem RRow153part0 : blocks chiPrefix (fun q => (q : Int)) 153 153 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 153 153 1 23 154 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 153 130 154 (by decide)) (by decide)
theorem RRow153 : checkR 153 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow153part0]
  decide
theorem ARow153part0 : blocks rTable aTable 153 153 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 153 153 2 22 154 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 153 131 154 (by decide)) (by decide)
theorem ARow153 : checkA 153 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (153 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow153part0]
  decide
theorem RRow154part0 : blocks chiPrefix (fun q => (q : Int)) 154 154 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 154 154 1 23 155 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 154 131 155 (by decide)) (by decide)
theorem RRow154 : checkR 154 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow154part0]
  decide
theorem ARow154part0 : blocks rTable aTable 154 154 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 154 154 2 22 155 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 154 132 155 (by decide)) (by decide)
theorem ARow154 : checkA 154 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (154 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow154part0]
  decide
theorem RRow155part0 : blocks chiPrefix (fun q => (q : Int)) 155 155 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 155 155 1 23 156 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 155 132 156 (by decide)) (by decide)
theorem RRow155 : checkR 155 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow155part0]
  decide
theorem ARow155part0 : blocks rTable aTable 155 155 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 155 155 2 22 156 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 155 133 156 (by decide)) (by decide)
theorem ARow155 : checkA 155 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (155 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow155part0]
  decide
theorem RRow156part0 : blocks chiPrefix (fun q => (q : Int)) 156 156 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 156 156 1 24 157 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 156 132 157 (by decide)) (by decide)
theorem RRow156 : checkR 156 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow156part0]
  decide
theorem ARow156part0 : blocks rTable aTable 156 156 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 156 156 2 23 157 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 156 133 157 (by decide)) (by decide)
theorem ARow156 : checkA 156 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (156 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow156part0]
  decide
theorem RRow157part0 : blocks chiPrefix (fun q => (q : Int)) 157 157 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 157 157 1 24 158 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 157 133 158 (by decide)) (by decide)
theorem RRow157 : checkR 157 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow157part0]
  decide
theorem ARow157part0 : blocks rTable aTable 157 157 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 157 157 2 23 158 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 157 134 158 (by decide)) (by decide)
theorem ARow157 : checkA 157 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (157 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow157part0]
  decide
theorem RRow158part0 : blocks chiPrefix (fun q => (q : Int)) 158 158 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 158 158 1 24 159 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 158 134 159 (by decide)) (by decide)
theorem RRow158 : checkR 158 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow158part0]
  decide
theorem ARow158part0 : blocks rTable aTable 158 158 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 158 158 2 23 159 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 158 135 159 (by decide)) (by decide)
theorem ARow158 : checkA 158 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (158 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow158part0]
  decide
theorem RRow159part0 : blocks chiPrefix (fun q => (q : Int)) 159 159 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 159 159 1 24 160 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 159 135 160 (by decide)) (by decide)
theorem RRow159 : checkR 159 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow159part0]
  decide
theorem ARow159part0 : blocks rTable aTable 159 159 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 159 159 2 23 160 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 159 136 160 (by decide)) (by decide)
theorem ARow159 : checkA 159 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (159 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow159part0]
  decide
theorem RLow04 : (List.range' 128 32).all checkR = true := by
  change (checkR 128 && checkR 129 && checkR 130 && checkR 131 && checkR 132 && checkR 133 && checkR 134 && checkR 135 && checkR 136 && checkR 137 && checkR 138 && checkR 139 && checkR 140 && checkR 141 && checkR 142 && checkR 143 && checkR 144 && checkR 145 && checkR 146 && checkR 147 && checkR 148 && checkR 149 && checkR 150 && checkR 151 && checkR 152 && checkR 153 && checkR 154 && checkR 155 && checkR 156 && checkR 157 && checkR 158 && checkR 159 && true) = true
  simp only [RRow128, RRow129, RRow130, RRow131, RRow132, RRow133, RRow134, RRow135, RRow136, RRow137, RRow138, RRow139, RRow140, RRow141, RRow142, RRow143, RRow144, RRow145, RRow146, RRow147, RRow148, RRow149, RRow150, RRow151, RRow152, RRow153, RRow154, RRow155, RRow156, RRow157, RRow158, RRow159, Bool.true_and]
theorem ALow04 : (List.range' 128 32).all checkA = true := by
  change (checkA 128 && checkA 129 && checkA 130 && checkA 131 && checkA 132 && checkA 133 && checkA 134 && checkA 135 && checkA 136 && checkA 137 && checkA 138 && checkA 139 && checkA 140 && checkA 141 && checkA 142 && checkA 143 && checkA 144 && checkA 145 && checkA 146 && checkA 147 && checkA 148 && checkA 149 && checkA 150 && checkA 151 && checkA 152 && checkA 153 && checkA 154 && checkA 155 && checkA 156 && checkA 157 && checkA 158 && checkA 159 && true) = true
  simp only [ARow128, ARow129, ARow130, ARow131, ARow132, ARow133, ARow134, ARow135, ARow136, ARow137, ARow138, ARow139, ARow140, ARow141, ARow142, ARow143, ARow144, ARow145, ARow146, ARow147, ARow148, ARow149, ARow150, ARow151, ARow152, ARow153, ARow154, ARow155, ARow156, ARow157, ARow158, ARow159, Bool.true_and]
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow160part0 : blocks chiPrefix (fun q => (q : Int)) 160 160 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 160 160 1 24 161 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 160 136 161 (by decide)) (by decide)
theorem RRow160 : checkR 160 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow160part0]
  decide
theorem ARow160part0 : blocks rTable aTable 160 160 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 160 160 2 23 161 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 160 137 161 (by decide)) (by decide)
theorem ARow160 : checkA 160 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (160 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow160part0]
  decide
theorem RRow161part0 : blocks chiPrefix (fun q => (q : Int)) 161 161 1 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 161 161 1 24 162 (174) (0) (174)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 161 137 162 (by decide)) (by decide)
theorem RRow161 : checkR 161 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow161part0]
  decide
theorem ARow161part0 : blocks rTable aTable 161 161 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 161 161 2 23 162 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 161 138 162 (by decide)) (by decide)
theorem ARow161 : checkA 161 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (161 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow161part0]
  decide
theorem RRow162part0 : blocks chiPrefix (fun q => (q : Int)) 162 162 1 = (179 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 162 162 1 24 163 (179) (0) (179)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 162 138 163 (by decide)) (by decide)
theorem RRow162 : checkR 162 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow162part0]
  decide
theorem ARow162part0 : blocks rTable aTable 162 162 2 = (28 : Int) := by
  exact blocks_piece rTable aTable 162 162 2 23 163 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 162 139 163 (by decide)) (by decide)
theorem ARow162 : checkA 162 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (162 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow162part0]
  decide
theorem RRow163part0 : blocks chiPrefix (fun q => (q : Int)) 163 163 1 = (181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 163 163 1 24 164 (181) (0) (181)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 163 139 164 (by decide)) (by decide)
theorem RRow163 : checkR 163 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow163part0]
  decide
theorem ARow163part0 : blocks rTable aTable 163 163 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 163 163 2 23 164 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 163 140 164 (by decide)) (by decide)
theorem ARow163 : checkA 163 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (163 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow163part0]
  decide
theorem RRow164part0 : blocks chiPrefix (fun q => (q : Int)) 164 164 1 = (183 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 164 164 1 24 165 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 164 140 165 (by decide)) (by decide)
theorem RRow164 : checkR 164 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow164part0]
  decide
theorem ARow164part0 : blocks rTable aTable 164 164 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 164 164 2 23 165 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 164 141 165 (by decide)) (by decide)
theorem ARow164 : checkA 164 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (164 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow164part0]
  decide
theorem RRow165part0 : blocks chiPrefix (fun q => (q : Int)) 165 165 1 = (183 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 165 165 1 24 166 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 165 141 166 (by decide)) (by decide)
theorem RRow165 : checkR 165 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow165part0]
  decide
theorem ARow165part0 : blocks rTable aTable 165 165 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 165 165 2 23 166 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 165 142 166 (by decide)) (by decide)
theorem ARow165 : checkA 165 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (165 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow165part0]
  decide
theorem RRow166part0 : blocks chiPrefix (fun q => (q : Int)) 166 166 1 = (185 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 166 166 1 24 167 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 166 142 167 (by decide)) (by decide)
theorem RRow166 : checkR 166 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow166part0]
  decide
theorem ARow166part0 : blocks rTable aTable 166 166 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 166 166 2 23 167 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 166 143 167 (by decide)) (by decide)
theorem ARow166 : checkA 166 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (166 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow166part0]
  decide
theorem RRow167part0 : blocks chiPrefix (fun q => (q : Int)) 167 167 1 = (185 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 167 167 1 24 168 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 167 143 168 (by decide)) (by decide)
theorem RRow167 : checkR 167 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow167part0]
  decide
theorem ARow167part0 : blocks rTable aTable 167 167 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 167 167 2 23 168 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 167 144 168 (by decide)) (by decide)
theorem ARow167 : checkA 167 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (167 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow167part0]
  decide
theorem RRow168part0 : blocks chiPrefix (fun q => (q : Int)) 168 168 1 = (185 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 168 168 1 24 169 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 168 144 169 (by decide)) (by decide)
theorem RRow168 : checkR 168 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow168part0]
  decide
theorem ARow168part0 : blocks rTable aTable 168 168 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 168 168 2 23 169 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 168 145 169 (by decide)) (by decide)
theorem ARow168 : checkA 168 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (168 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow168part0]
  decide
theorem RRow169part0 : blocks chiPrefix (fun q => (q : Int)) 169 169 1 = (186 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 169 169 1 25 170 (186) (0) (186)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 169 144 170 (by decide)) (by decide)
theorem RRow169 : checkR 169 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow169part0]
  decide
theorem ARow169part0 : blocks rTable aTable 169 169 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 169 169 2 24 170 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 169 145 170 (by decide)) (by decide)
theorem ARow169 : checkA 169 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (169 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow169part0]
  decide
theorem RRow170part0 : blocks chiPrefix (fun q => (q : Int)) 170 170 1 = (186 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 170 170 1 25 171 (186) (0) (186)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 170 145 171 (by decide)) (by decide)
theorem RRow170 : checkR 170 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow170part0]
  decide
theorem ARow170part0 : blocks rTable aTable 170 170 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 170 170 2 24 171 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 170 146 171 (by decide)) (by decide)
theorem ARow170 : checkA 170 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (170 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow170part0]
  decide
theorem RRow171part0 : blocks chiPrefix (fun q => (q : Int)) 171 171 1 = (192 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 171 171 1 25 172 (192) (0) (192)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 171 146 172 (by decide)) (by decide)
theorem RRow171 : checkR 171 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow171part0]
  decide
theorem ARow171part0 : blocks rTable aTable 171 171 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 171 171 2 24 172 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 171 147 172 (by decide)) (by decide)
theorem ARow171 : checkA 171 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (171 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow171part0]
  decide
theorem RRow172part0 : blocks chiPrefix (fun q => (q : Int)) 172 172 1 = (194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 172 172 1 25 173 (194) (0) (194)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 172 147 173 (by decide)) (by decide)
theorem RRow172 : checkR 172 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow172part0]
  decide
theorem ARow172part0 : blocks rTable aTable 172 172 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 172 172 2 24 173 (39) (0) (39)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 172 148 173 (by decide)) (by decide)
theorem ARow172 : checkA 172 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (172 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow172part0]
  decide
theorem RRow173part0 : blocks chiPrefix (fun q => (q : Int)) 173 173 1 = (194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 173 173 1 25 174 (194) (0) (194)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 173 148 174 (by decide)) (by decide)
theorem RRow173 : checkR 173 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow173part0]
  decide
theorem ARow173part0 : blocks rTable aTable 173 173 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 173 173 2 24 174 (39) (0) (39)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 173 149 174 (by decide)) (by decide)
theorem ARow173 : checkA 173 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (173 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow173part0]
  decide
theorem RRow174part0 : blocks chiPrefix (fun q => (q : Int)) 174 174 1 = (194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 174 174 1 25 175 (194) (0) (194)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 174 149 175 (by decide)) (by decide)
theorem RRow174 : checkR 174 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow174part0]
  decide
theorem ARow174part0 : blocks rTable aTable 174 174 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 174 174 2 24 175 (39) (0) (39)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 174 150 175 (by decide)) (by decide)
theorem ARow174 : checkA 174 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (174 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow174part0]
  decide
theorem RRow175part0 : blocks chiPrefix (fun q => (q : Int)) 175 175 1 = (194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 175 175 1 25 176 (194) (0) (194)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 175 150 176 (by decide)) (by decide)
theorem RRow175 : checkR 175 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow175part0]
  decide
theorem ARow175part0 : blocks rTable aTable 175 175 2 = (39 : Int) := by
  exact blocks_piece rTable aTable 175 175 2 24 176 (39) (0) (39)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 175 151 176 (by decide)) (by decide)
theorem ARow175 : checkA 175 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (175 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow175part0]
  decide
theorem RRow176part0 : blocks chiPrefix (fun q => (q : Int)) 176 176 1 = (196 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 176 176 1 25 177 (196) (0) (196)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 176 151 177 (by decide)) (by decide)
theorem RRow176 : checkR 176 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow176part0]
  decide
theorem ARow176part0 : blocks rTable aTable 176 176 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 176 176 2 24 177 (41) (0) (41)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 176 152 177 (by decide)) (by decide)
theorem ARow176 : checkA 176 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (176 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow176part0]
  decide
theorem RRow177part0 : blocks chiPrefix (fun q => (q : Int)) 177 177 1 = (200 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 177 177 1 25 178 (200) (0) (200)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 177 152 178 (by decide)) (by decide)
theorem RRow177 : checkR 177 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow177part0]
  decide
theorem ARow177part0 : blocks rTable aTable 177 177 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 177 177 2 24 178 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 177 153 178 (by decide)) (by decide)
theorem ARow177 : checkA 177 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (177 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow177part0]
  decide
theorem RRow178part0 : blocks chiPrefix (fun q => (q : Int)) 178 178 1 = (202 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 178 178 1 25 179 (202) (0) (202)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 178 153 179 (by decide)) (by decide)
theorem RRow178 : checkR 178 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow178part0]
  decide
theorem ARow178part0 : blocks rTable aTable 178 178 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 178 178 2 24 179 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 178 154 179 (by decide)) (by decide)
theorem ARow178 : checkA 178 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (178 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow178part0]
  decide
theorem RRow179part0 : blocks chiPrefix (fun q => (q : Int)) 179 179 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 179 179 1 25 180 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 179 154 180 (by decide)) (by decide)
theorem RRow179 : checkR 179 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow179part0]
  decide
theorem ARow179part0 : blocks rTable aTable 179 179 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 179 179 2 24 180 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 179 155 180 (by decide)) (by decide)
theorem ARow179 : checkA 179 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (179 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow179part0]
  decide
theorem RRow180part0 : blocks chiPrefix (fun q => (q : Int)) 180 180 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 180 180 1 25 181 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 180 155 181 (by decide)) (by decide)
theorem RRow180 : checkR 180 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow180part0]
  decide
theorem ARow180part0 : blocks rTable aTable 180 180 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 180 180 2 24 181 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 180 156 181 (by decide)) (by decide)
theorem ARow180 : checkA 180 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (180 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow180part0]
  decide
theorem RRow181part0 : blocks chiPrefix (fun q => (q : Int)) 181 181 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 181 181 1 25 182 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 181 156 182 (by decide)) (by decide)
theorem RRow181 : checkR 181 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow181part0]
  decide
theorem ARow181part0 : blocks rTable aTable 181 181 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 181 181 2 24 182 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 181 157 182 (by decide)) (by decide)
theorem ARow181 : checkA 181 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (181 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow181part0]
  decide
theorem RRow182part0 : blocks chiPrefix (fun q => (q : Int)) 182 182 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 182 182 1 26 183 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 182 156 183 (by decide)) (by decide)
theorem RRow182 : checkR 182 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow182part0]
  decide
theorem ARow182part0 : blocks rTable aTable 182 182 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 182 182 2 25 183 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 182 157 183 (by decide)) (by decide)
theorem ARow182 : checkA 182 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (182 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow182part0]
  decide
theorem RRow183part0 : blocks chiPrefix (fun q => (q : Int)) 183 183 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 183 183 1 26 184 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 183 157 184 (by decide)) (by decide)
theorem RRow183 : checkR 183 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow183part0]
  decide
theorem ARow183part0 : blocks rTable aTable 183 183 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 183 183 2 25 184 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 183 158 184 (by decide)) (by decide)
theorem ARow183 : checkA 183 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (183 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow183part0]
  decide
theorem RRow184part0 : blocks chiPrefix (fun q => (q : Int)) 184 184 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 184 184 1 26 185 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 184 158 185 (by decide)) (by decide)
theorem RRow184 : checkR 184 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow184part0]
  decide
theorem ARow184part0 : blocks rTable aTable 184 184 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 184 184 2 25 185 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 184 159 185 (by decide)) (by decide)
theorem ARow184 : checkA 184 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (184 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow184part0]
  decide
theorem RRow185part0 : blocks chiPrefix (fun q => (q : Int)) 185 185 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 185 185 1 26 186 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 185 159 186 (by decide)) (by decide)
theorem RRow185 : checkR 185 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow185part0]
  decide
theorem ARow185part0 : blocks rTable aTable 185 185 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 185 185 2 25 186 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 185 160 186 (by decide)) (by decide)
theorem ARow185 : checkA 185 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (185 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow185part0]
  decide
theorem RRow186part0 : blocks chiPrefix (fun q => (q : Int)) 186 186 1 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 186 186 1 26 187 (204) (0) (204)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 186 160 187 (by decide)) (by decide)
theorem RRow186 : checkR 186 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow186part0]
  decide
theorem ARow186part0 : blocks rTable aTable 186 186 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 186 186 2 25 187 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 186 161 187 (by decide)) (by decide)
theorem ARow186 : checkA 186 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (186 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow186part0]
  decide
theorem RRow187part0 : blocks chiPrefix (fun q => (q : Int)) 187 187 1 = (208 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 187 187 1 26 188 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 187 161 188 (by decide)) (by decide)
theorem RRow187 : checkR 187 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow187part0]
  decide
theorem ARow187part0 : blocks rTable aTable 187 187 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 187 187 2 25 188 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 187 162 188 (by decide)) (by decide)
theorem ARow187 : checkA 187 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (187 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow187part0]
  decide
theorem RRow188part0 : blocks chiPrefix (fun q => (q : Int)) 188 188 1 = (208 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 188 188 1 26 189 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 188 162 189 (by decide)) (by decide)
theorem RRow188 : checkR 188 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow188part0]
  decide
theorem ARow188part0 : blocks rTable aTable 188 188 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 188 188 2 25 189 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 188 163 189 (by decide)) (by decide)
theorem ARow188 : checkA 188 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (188 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow188part0]
  decide
theorem RRow189part0 : blocks chiPrefix (fun q => (q : Int)) 189 189 1 = (208 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 189 189 1 26 190 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 189 163 190 (by decide)) (by decide)
theorem RRow189 : checkR 189 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow189part0]
  decide
theorem ARow189part0 : blocks rTable aTable 189 189 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 189 189 2 25 190 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 189 164 190 (by decide)) (by decide)
theorem ARow189 : checkA 189 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (189 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow189part0]
  decide
theorem RRow190part0 : blocks chiPrefix (fun q => (q : Int)) 190 190 1 = (208 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 190 190 1 26 191 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 190 164 191 (by decide)) (by decide)
theorem RRow190 : checkR 190 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow190part0]
  decide
theorem ARow190part0 : blocks rTable aTable 190 190 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 190 190 2 25 191 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 190 165 191 (by decide)) (by decide)
theorem ARow190 : checkA 190 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (190 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow190part0]
  decide
theorem RRow191part0 : blocks chiPrefix (fun q => (q : Int)) 191 191 1 = (208 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 191 191 1 26 192 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 191 165 192 (by decide)) (by decide)
theorem RRow191 : checkR 191 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow191part0]
  decide
theorem ARow191part0 : blocks rTable aTable 191 191 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 191 191 2 25 192 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 191 166 192 (by decide)) (by decide)
theorem ARow191 : checkA 191 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (191 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow191part0]
  decide
theorem RLow05 : (List.range' 160 32).all checkR = true := by
  change (checkR 160 && checkR 161 && checkR 162 && checkR 163 && checkR 164 && checkR 165 && checkR 166 && checkR 167 && checkR 168 && checkR 169 && checkR 170 && checkR 171 && checkR 172 && checkR 173 && checkR 174 && checkR 175 && checkR 176 && checkR 177 && checkR 178 && checkR 179 && checkR 180 && checkR 181 && checkR 182 && checkR 183 && checkR 184 && checkR 185 && checkR 186 && checkR 187 && checkR 188 && checkR 189 && checkR 190 && checkR 191 && true) = true
  simp only [RRow160, RRow161, RRow162, RRow163, RRow164, RRow165, RRow166, RRow167, RRow168, RRow169, RRow170, RRow171, RRow172, RRow173, RRow174, RRow175, RRow176, RRow177, RRow178, RRow179, RRow180, RRow181, RRow182, RRow183, RRow184, RRow185, RRow186, RRow187, RRow188, RRow189, RRow190, RRow191, Bool.true_and]
theorem ALow05 : (List.range' 160 32).all checkA = true := by
  change (checkA 160 && checkA 161 && checkA 162 && checkA 163 && checkA 164 && checkA 165 && checkA 166 && checkA 167 && checkA 168 && checkA 169 && checkA 170 && checkA 171 && checkA 172 && checkA 173 && checkA 174 && checkA 175 && checkA 176 && checkA 177 && checkA 178 && checkA 179 && checkA 180 && checkA 181 && checkA 182 && checkA 183 && checkA 184 && checkA 185 && checkA 186 && checkA 187 && checkA 188 && checkA 189 && checkA 190 && checkA 191 && true) = true
  simp only [ARow160, ARow161, ARow162, ARow163, ARow164, ARow165, ARow166, ARow167, ARow168, ARow169, ARow170, ARow171, ARow172, ARow173, ARow174, ARow175, ARow176, ARow177, ARow178, ARow179, ARow180, ARow181, ARow182, ARow183, ARow184, ARow185, ARow186, ARow187, ARow188, ARow189, ARow190, ARow191, Bool.true_and]
end SunIdealNumeric

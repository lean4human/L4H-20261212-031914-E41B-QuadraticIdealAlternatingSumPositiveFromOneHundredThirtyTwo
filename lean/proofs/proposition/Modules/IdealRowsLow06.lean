import IdealNumericParts
namespace SunIdealNumeric
theorem RRow192part0 : blocks chiPrefix (fun q => (q : Int)) 192 192 1 = (210 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 192 192 1 26 193 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 192 166 193 (by decide)) (by decide)
theorem RRow192 : checkR 192 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow192part0]
  decide
theorem ARow192part0 : blocks rTable aTable 192 192 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 192 192 2 25 193 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 192 167 193 (by decide)) (by decide)
theorem ARow192 : checkA 192 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (192 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow192part0]
  decide
theorem RRow193part0 : blocks chiPrefix (fun q => (q : Int)) 193 193 1 = (212 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 193 193 1 26 194 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 193 167 194 (by decide)) (by decide)
theorem RRow193 : checkR 193 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow193part0]
  decide
theorem ARow193part0 : blocks rTable aTable 193 193 2 = (37 : Int) := by
  exact blocks_piece rTable aTable 193 193 2 25 194 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 193 168 194 (by decide)) (by decide)
theorem ARow193 : checkA 193 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (193 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow193part0]
  decide
theorem RRow194part0 : blocks chiPrefix (fun q => (q : Int)) 194 194 1 = (214 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 194 194 1 26 195 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 194 168 195 (by decide)) (by decide)
theorem RRow194 : checkR 194 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow194part0]
  decide
theorem ARow194part0 : blocks rTable aTable 194 194 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 194 194 2 25 195 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 194 169 195 (by decide)) (by decide)
theorem ARow194 : checkA 194 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (194 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow194part0]
  decide
theorem RRow195part0 : blocks chiPrefix (fun q => (q : Int)) 195 195 1 = (214 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 195 195 1 26 196 (214) (0) (214)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 195 169 196 (by decide)) (by decide)
theorem RRow195 : checkR 195 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow195part0]
  decide
theorem ARow195part0 : blocks rTable aTable 195 195 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 195 195 2 25 196 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 195 170 196 (by decide)) (by decide)
theorem ARow195 : checkA 195 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (195 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow195part0]
  decide
theorem RRow196part0 : blocks chiPrefix (fun q => (q : Int)) 196 196 1 = (215 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 196 196 1 27 197 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 196 169 197 (by decide)) (by decide)
theorem RRow196 : checkR 196 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow196part0]
  decide
theorem ARow196part0 : blocks rTable aTable 196 196 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 196 196 2 26 197 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 196 170 197 (by decide)) (by decide)
theorem ARow196 : checkA 196 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (196 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow196part0]
  decide
theorem RRow197part0 : blocks chiPrefix (fun q => (q : Int)) 197 197 1 = (215 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 197 197 1 27 198 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 197 170 198 (by decide)) (by decide)
theorem RRow197 : checkR 197 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow197part0]
  decide
theorem ARow197part0 : blocks rTable aTable 197 197 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 197 197 2 26 198 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 197 171 198 (by decide)) (by decide)
theorem ARow197 : checkA 197 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (197 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow197part0]
  decide
theorem RRow198part0 : blocks chiPrefix (fun q => (q : Int)) 198 198 1 = (221 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 198 198 1 27 199 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 198 171 199 (by decide)) (by decide)
theorem RRow198 : checkR 198 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow198part0]
  decide
theorem ARow198part0 : blocks rTable aTable 198 198 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 198 198 2 26 199 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 198 172 199 (by decide)) (by decide)
theorem ARow198 : checkA 198 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (198 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow198part0]
  decide
theorem RRow199part0 : blocks chiPrefix (fun q => (q : Int)) 199 199 1 = (221 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 199 199 1 27 200 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 199 172 200 (by decide)) (by decide)
theorem RRow199 : checkR 199 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow199part0]
  decide
theorem ARow199part0 : blocks rTable aTable 199 199 2 = (30 : Int) := by
  exact blocks_piece rTable aTable 199 199 2 26 200 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 199 173 200 (by decide)) (by decide)
theorem ARow199 : checkA 199 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (199 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow199part0]
  decide
theorem RRow200part0 : blocks chiPrefix (fun q => (q : Int)) 200 200 1 = (222 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 200 200 1 27 201 (222) (0) (222)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 200 173 201 (by decide)) (by decide)
theorem RRow200 : checkR 200 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow200part0]
  decide
theorem ARow200part0 : blocks rTable aTable 200 200 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 200 200 2 26 201 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 200 174 201 (by decide)) (by decide)
theorem ARow200 : checkA 200 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (200 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow200part0]
  decide
theorem RRow201part0 : blocks chiPrefix (fun q => (q : Int)) 201 201 1 = (226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 201 201 1 27 202 (226) (0) (226)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 201 174 202 (by decide)) (by decide)
theorem RRow201 : checkR 201 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow201part0]
  decide
theorem ARow201part0 : blocks rTable aTable 201 201 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 201 201 2 26 202 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 201 175 202 (by decide)) (by decide)
theorem ARow201 : checkA 201 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (201 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow201part0]
  decide
theorem RRow202part0 : blocks chiPrefix (fun q => (q : Int)) 202 202 1 = (226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 202 202 1 27 203 (226) (0) (226)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 202 175 203 (by decide)) (by decide)
theorem RRow202 : checkR 202 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow202part0]
  decide
theorem ARow202part0 : blocks rTable aTable 202 202 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 202 202 2 26 203 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 202 176 203 (by decide)) (by decide)
theorem ARow202 : checkA 202 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (202 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow202part0]
  decide
theorem RRow203part0 : blocks chiPrefix (fun q => (q : Int)) 203 203 1 = (226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 203 203 1 27 204 (226) (0) (226)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 203 176 204 (by decide)) (by decide)
theorem RRow203 : checkR 203 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow203part0]
  decide
theorem ARow203part0 : blocks rTable aTable 203 203 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 203 203 2 26 204 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 203 177 204 (by decide)) (by decide)
theorem ARow203 : checkA 203 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (203 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow203part0]
  decide
theorem RRow204part0 : blocks chiPrefix (fun q => (q : Int)) 204 204 1 = (230 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 204 204 1 27 205 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 204 177 205 (by decide)) (by decide)
theorem RRow204 : checkR 204 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow204part0]
  decide
theorem ARow204part0 : blocks rTable aTable 204 204 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 204 204 2 26 205 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 204 178 205 (by decide)) (by decide)
theorem ARow204 : checkA 204 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (204 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow204part0]
  decide
theorem RRow205part0 : blocks chiPrefix (fun q => (q : Int)) 205 205 1 = (230 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 205 205 1 27 206 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 205 178 206 (by decide)) (by decide)
theorem RRow205 : checkR 205 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow205part0]
  decide
theorem ARow205part0 : blocks rTable aTable 205 205 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 205 205 2 26 206 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 205 179 206 (by decide)) (by decide)
theorem ARow205 : checkA 205 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (205 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow205part0]
  decide
theorem RRow206part0 : blocks chiPrefix (fun q => (q : Int)) 206 206 1 = (230 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 206 206 1 27 207 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 206 179 207 (by decide)) (by decide)
theorem RRow206 : checkR 206 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow206part0]
  decide
theorem ARow206part0 : blocks rTable aTable 206 206 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 206 206 2 26 207 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 206 180 207 (by decide)) (by decide)
theorem ARow206 : checkA 206 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (206 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow206part0]
  decide
theorem RRow207part0 : blocks chiPrefix (fun q => (q : Int)) 207 207 1 = (230 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 207 207 1 27 208 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 207 180 208 (by decide)) (by decide)
theorem RRow207 : checkR 207 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow207part0]
  decide
theorem ARow207part0 : blocks rTable aTable 207 207 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 207 207 2 26 208 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 207 181 208 (by decide)) (by decide)
theorem ARow207 : checkA 207 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (207 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow207part0]
  decide
theorem RRow208part0 : blocks chiPrefix (fun q => (q : Int)) 208 208 1 = (230 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 208 208 1 27 209 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 208 181 209 (by decide)) (by decide)
theorem RRow208 : checkR 208 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow208part0]
  decide
theorem ARow208part0 : blocks rTable aTable 208 208 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 208 208 2 26 209 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 208 182 209 (by decide)) (by decide)
theorem ARow208 : checkA 208 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (208 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow208part0]
  decide
theorem RRow209part0 : blocks chiPrefix (fun q => (q : Int)) 209 209 1 = (234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 209 209 1 27 210 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 209 182 210 (by decide)) (by decide)
theorem RRow209 : checkR 209 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow209part0]
  decide
theorem ARow209part0 : blocks rTable aTable 209 209 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 209 209 2 26 210 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 209 183 210 (by decide)) (by decide)
theorem ARow209 : checkA 209 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (209 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow209part0]
  decide
theorem RRow210part0 : blocks chiPrefix (fun q => (q : Int)) 210 210 1 = (234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 210 210 1 28 211 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 210 182 211 (by decide)) (by decide)
theorem RRow210 : checkR 210 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow210part0]
  decide
theorem ARow210part0 : blocks rTable aTable 210 210 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 210 210 2 27 211 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 210 183 211 (by decide)) (by decide)
theorem ARow210 : checkA 210 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (210 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow210part0]
  decide
theorem RRow211part0 : blocks chiPrefix (fun q => (q : Int)) 211 211 1 = (236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 211 211 1 28 212 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 211 183 212 (by decide)) (by decide)
theorem RRow211 : checkR 211 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow211part0]
  decide
theorem ARow211part0 : blocks rTable aTable 211 211 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 211 211 2 27 212 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 211 184 212 (by decide)) (by decide)
theorem ARow211 : checkA 211 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (211 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow211part0]
  decide
theorem RRow212part0 : blocks chiPrefix (fun q => (q : Int)) 212 212 1 = (236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 212 212 1 28 213 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 212 184 213 (by decide)) (by decide)
theorem RRow212 : checkR 212 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow212part0]
  decide
theorem ARow212part0 : blocks rTable aTable 212 212 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 212 212 2 27 213 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 212 185 213 (by decide)) (by decide)
theorem ARow212 : checkA 212 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (212 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow212part0]
  decide
theorem RRow213part0 : blocks chiPrefix (fun q => (q : Int)) 213 213 1 = (236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 213 213 1 28 214 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 213 185 214 (by decide)) (by decide)
theorem RRow213 : checkR 213 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow213part0]
  decide
theorem ARow213part0 : blocks rTable aTable 213 213 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 213 213 2 27 214 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 213 186 214 (by decide)) (by decide)
theorem ARow213 : checkA 213 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (213 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow213part0]
  decide
theorem RRow214part0 : blocks chiPrefix (fun q => (q : Int)) 214 214 1 = (238 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 214 214 1 28 215 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 214 186 215 (by decide)) (by decide)
theorem RRow214 : checkR 214 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow214part0]
  decide
theorem ARow214part0 : blocks rTable aTable 214 214 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 214 214 2 27 215 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 214 187 215 (by decide)) (by decide)
theorem ARow214 : checkA 214 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (214 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow214part0]
  decide
theorem RRow215part0 : blocks chiPrefix (fun q => (q : Int)) 215 215 1 = (238 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 215 215 1 28 216 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 215 187 216 (by decide)) (by decide)
theorem RRow215 : checkR 215 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow215part0]
  decide
theorem ARow215part0 : blocks rTable aTable 215 215 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 215 215 2 27 216 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 215 188 216 (by decide)) (by decide)
theorem ARow215 : checkA 215 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (215 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow215part0]
  decide
theorem RRow216part0 : blocks chiPrefix (fun q => (q : Int)) 216 216 1 = (242 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 216 216 1 28 217 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 216 188 217 (by decide)) (by decide)
theorem RRow216 : checkR 216 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow216part0]
  decide
theorem ARow216part0 : blocks rTable aTable 216 216 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 216 216 2 27 217 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 216 189 217 (by decide)) (by decide)
theorem ARow216 : checkA 216 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (216 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow216part0]
  decide
theorem RRow217part0 : blocks chiPrefix (fun q => (q : Int)) 217 217 1 = (242 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 217 217 1 28 218 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 217 189 218 (by decide)) (by decide)
theorem RRow217 : checkR 217 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow217part0]
  decide
theorem ARow217part0 : blocks rTable aTable 217 217 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 217 217 2 27 218 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 217 190 218 (by decide)) (by decide)
theorem ARow217 : checkA 217 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (217 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow217part0]
  decide
theorem RRow218part0 : blocks chiPrefix (fun q => (q : Int)) 218 218 1 = (242 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 218 218 1 28 219 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 218 190 219 (by decide)) (by decide)
theorem RRow218 : checkR 218 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow218part0]
  decide
theorem ARow218part0 : blocks rTable aTable 218 218 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 218 218 2 27 219 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 218 191 219 (by decide)) (by decide)
theorem ARow218 : checkA 218 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (218 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow218part0]
  decide
theorem RRow219part0 : blocks chiPrefix (fun q => (q : Int)) 219 219 1 = (246 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 219 219 1 28 220 (246) (0) (246)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 219 191 220 (by decide)) (by decide)
theorem RRow219 : checkR 219 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow219part0]
  decide
theorem ARow219part0 : blocks rTable aTable 219 219 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 219 219 2 27 220 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 219 192 220 (by decide)) (by decide)
theorem ARow219 : checkA 219 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (219 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow219part0]
  decide
theorem RRow220part0 : blocks chiPrefix (fun q => (q : Int)) 220 220 1 = (246 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 220 220 1 28 221 (246) (0) (246)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 220 192 221 (by decide)) (by decide)
theorem RRow220 : checkR 220 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow220part0]
  decide
theorem ARow220part0 : blocks rTable aTable 220 220 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 220 220 2 27 221 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 220 193 221 (by decide)) (by decide)
theorem ARow220 : checkA 220 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (220 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow220part0]
  decide
theorem RRow221part0 : blocks chiPrefix (fun q => (q : Int)) 221 221 1 = (246 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 221 221 1 28 222 (246) (0) (246)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 221 193 222 (by decide)) (by decide)
theorem RRow221 : checkR 221 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow221part0]
  decide
theorem ARow221part0 : blocks rTable aTable 221 221 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 221 221 2 27 222 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 221 194 222 (by decide)) (by decide)
theorem ARow221 : checkA 221 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (221 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow221part0]
  decide
theorem RRow222part0 : blocks chiPrefix (fun q => (q : Int)) 222 222 1 = (246 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 222 222 1 28 223 (246) (0) (246)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 222 194 223 (by decide)) (by decide)
theorem RRow222 : checkR 222 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow222part0]
  decide
theorem ARow222part0 : blocks rTable aTable 222 222 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 222 222 2 27 223 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 222 195 223 (by decide)) (by decide)
theorem ARow222 : checkA 222 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (222 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow222part0]
  decide
theorem RRow223part0 : blocks chiPrefix (fun q => (q : Int)) 223 223 1 = (246 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 223 223 1 28 224 (246) (0) (246)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 223 195 224 (by decide)) (by decide)
theorem RRow223 : checkR 223 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow223part0]
  decide
theorem ARow223part0 : blocks rTable aTable 223 223 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 223 223 2 27 224 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 223 196 224 (by decide)) (by decide)
theorem ARow223 : checkA 223 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (223 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow223part0]
  decide
theorem RLow06 : (List.range' 192 32).all checkR = true := by
  change (checkR 192 && checkR 193 && checkR 194 && checkR 195 && checkR 196 && checkR 197 && checkR 198 && checkR 199 && checkR 200 && checkR 201 && checkR 202 && checkR 203 && checkR 204 && checkR 205 && checkR 206 && checkR 207 && checkR 208 && checkR 209 && checkR 210 && checkR 211 && checkR 212 && checkR 213 && checkR 214 && checkR 215 && checkR 216 && checkR 217 && checkR 218 && checkR 219 && checkR 220 && checkR 221 && checkR 222 && checkR 223 && true) = true
  simp only [RRow192, RRow193, RRow194, RRow195, RRow196, RRow197, RRow198, RRow199, RRow200, RRow201, RRow202, RRow203, RRow204, RRow205, RRow206, RRow207, RRow208, RRow209, RRow210, RRow211, RRow212, RRow213, RRow214, RRow215, RRow216, RRow217, RRow218, RRow219, RRow220, RRow221, RRow222, RRow223, Bool.true_and]
theorem ALow06 : (List.range' 192 32).all checkA = true := by
  change (checkA 192 && checkA 193 && checkA 194 && checkA 195 && checkA 196 && checkA 197 && checkA 198 && checkA 199 && checkA 200 && checkA 201 && checkA 202 && checkA 203 && checkA 204 && checkA 205 && checkA 206 && checkA 207 && checkA 208 && checkA 209 && checkA 210 && checkA 211 && checkA 212 && checkA 213 && checkA 214 && checkA 215 && checkA 216 && checkA 217 && checkA 218 && checkA 219 && checkA 220 && checkA 221 && checkA 222 && checkA 223 && true) = true
  simp only [ARow192, ARow193, ARow194, ARow195, ARow196, ARow197, ARow198, ARow199, ARow200, ARow201, ARow202, ARow203, ARow204, ARow205, ARow206, ARow207, ARow208, ARow209, ARow210, ARow211, ARow212, ARow213, ARow214, ARow215, ARow216, ARow217, ARow218, ARow219, ARow220, ARow221, ARow222, ARow223, Bool.true_and]
end SunIdealNumeric

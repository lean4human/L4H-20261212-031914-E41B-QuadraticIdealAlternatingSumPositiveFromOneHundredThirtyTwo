import IdealNumericParts
namespace SunIdealNumeric
theorem RRow224part0 : blocks chiPrefix (fun q => (q : Int)) 224 224 1 = (246 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 224 224 1 28 225 (246) (0) (246)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 224 196 225 (by decide)) (by decide)
theorem RRow224 : checkR 224 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow224part0]
  decide
theorem ARow224part0 : blocks rTable aTable 224 224 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 224 224 2 27 225 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 224 197 225 (by decide)) (by decide)
theorem ARow224 : checkA 224 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (224 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow224part0]
  decide
theorem RRow225part0 : blocks chiPrefix (fun q => (q : Int)) 225 225 1 = (249 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 225 225 1 29 226 (249) (0) (249)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 225 196 226 (by decide)) (by decide)
theorem RRow225 : checkR 225 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow225part0]
  decide
theorem ARow225part0 : blocks rTable aTable 225 225 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 225 225 2 28 226 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 225 197 226 (by decide)) (by decide)
theorem ARow225 : checkA 225 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (225 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow225part0]
  decide
theorem RRow226part0 : blocks chiPrefix (fun q => (q : Int)) 226 226 1 = (251 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 226 226 1 29 227 (251) (0) (251)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 226 197 227 (by decide)) (by decide)
theorem RRow226 : checkR 226 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow226part0]
  decide
theorem ARow226part0 : blocks rTable aTable 226 226 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 226 226 2 28 227 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 226 198 227 (by decide)) (by decide)
theorem ARow226 : checkA 226 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (226 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow226part0]
  decide
theorem RRow227part0 : blocks chiPrefix (fun q => (q : Int)) 227 227 1 = (253 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 227 227 1 29 228 (253) (0) (253)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 227 198 228 (by decide)) (by decide)
theorem RRow227 : checkR 227 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow227part0]
  decide
theorem ARow227part0 : blocks rTable aTable 227 227 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 227 227 2 28 228 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 227 199 228 (by decide)) (by decide)
theorem ARow227 : checkA 227 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (227 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow227part0]
  decide
theorem RRow228part0 : blocks chiPrefix (fun q => (q : Int)) 228 228 1 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 228 228 1 29 229 (257) (0) (257)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 228 199 229 (by decide)) (by decide)
theorem RRow228 : checkR 228 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow228part0]
  decide
theorem ARow228part0 : blocks rTable aTable 228 228 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 228 228 2 28 229 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 228 200 229 (by decide)) (by decide)
theorem ARow228 : checkA 228 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (228 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow228part0]
  decide
theorem RRow229part0 : blocks chiPrefix (fun q => (q : Int)) 229 229 1 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 229 229 1 29 230 (257) (0) (257)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 229 200 230 (by decide)) (by decide)
theorem RRow229 : checkR 229 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow229part0]
  decide
theorem ARow229part0 : blocks rTable aTable 229 229 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 229 229 2 28 230 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 229 201 230 (by decide)) (by decide)
theorem ARow229 : checkA 229 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (229 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow229part0]
  decide
theorem RRow230part0 : blocks chiPrefix (fun q => (q : Int)) 230 230 1 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 230 230 1 29 231 (257) (0) (257)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 230 201 231 (by decide)) (by decide)
theorem RRow230 : checkR 230 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow230part0]
  decide
theorem ARow230part0 : blocks rTable aTable 230 230 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 230 230 2 28 231 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 230 202 231 (by decide)) (by decide)
theorem ARow230 : checkA 230 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (230 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow230part0]
  decide
theorem RRow231part0 : blocks chiPrefix (fun q => (q : Int)) 231 231 1 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 231 231 1 29 232 (257) (0) (257)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 231 202 232 (by decide)) (by decide)
theorem RRow231 : checkR 231 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow231part0]
  decide
theorem ARow231part0 : blocks rTable aTable 231 231 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 231 231 2 28 232 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 231 203 232 (by decide)) (by decide)
theorem ARow231 : checkA 231 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (231 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow231part0]
  decide
theorem RRow232part0 : blocks chiPrefix (fun q => (q : Int)) 232 232 1 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 232 232 1 29 233 (257) (0) (257)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 232 203 233 (by decide)) (by decide)
theorem RRow232 : checkR 232 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow232part0]
  decide
theorem ARow232part0 : blocks rTable aTable 232 232 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 232 232 2 28 233 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 232 204 233 (by decide)) (by decide)
theorem ARow232 : checkA 232 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (232 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow232part0]
  decide
theorem RRow233part0 : blocks chiPrefix (fun q => (q : Int)) 233 233 1 = (259 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 233 233 1 29 234 (259) (0) (259)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 233 204 234 (by decide)) (by decide)
theorem RRow233 : checkR 233 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow233part0]
  decide
theorem ARow233part0 : blocks rTable aTable 233 233 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 233 233 2 28 234 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 233 205 234 (by decide)) (by decide)
theorem ARow233 : checkA 233 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (233 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow233part0]
  decide
theorem RRow234part0 : blocks chiPrefix (fun q => (q : Int)) 234 234 1 = (259 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 234 234 1 29 235 (259) (0) (259)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 234 205 235 (by decide)) (by decide)
theorem RRow234 : checkR 234 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow234part0]
  decide
theorem ARow234part0 : blocks rTable aTable 234 234 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 234 234 2 28 235 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 234 206 235 (by decide)) (by decide)
theorem ARow234 : checkA 234 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (234 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow234part0]
  decide
theorem RRow235part0 : blocks chiPrefix (fun q => (q : Int)) 235 235 1 = (259 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 235 235 1 29 236 (259) (0) (259)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 235 206 236 (by decide)) (by decide)
theorem RRow235 : checkR 235 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow235part0]
  decide
theorem ARow235part0 : blocks rTable aTable 235 235 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 235 235 2 28 236 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 235 207 236 (by decide)) (by decide)
theorem ARow235 : checkA 235 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (235 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow235part0]
  decide
theorem RRow236part0 : blocks chiPrefix (fun q => (q : Int)) 236 236 1 = (261 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 236 236 1 29 237 (261) (0) (261)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 236 207 237 (by decide)) (by decide)
theorem RRow236 : checkR 236 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow236part0]
  decide
theorem ARow236part0 : blocks rTable aTable 236 236 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 236 236 2 28 237 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 236 208 237 (by decide)) (by decide)
theorem ARow236 : checkA 236 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (236 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow236part0]
  decide
theorem RRow237part0 : blocks chiPrefix (fun q => (q : Int)) 237 237 1 = (261 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 237 237 1 29 238 (261) (0) (261)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 237 208 238 (by decide)) (by decide)
theorem RRow237 : checkR 237 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow237part0]
  decide
theorem ARow237part0 : blocks rTable aTable 237 237 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 237 237 2 28 238 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 237 209 238 (by decide)) (by decide)
theorem ARow237 : checkA 237 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (237 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow237part0]
  decide
theorem RRow238part0 : blocks chiPrefix (fun q => (q : Int)) 238 238 1 = (261 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 238 238 1 29 239 (261) (0) (261)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 238 209 239 (by decide)) (by decide)
theorem RRow238 : checkR 238 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow238part0]
  decide
theorem ARow238part0 : blocks rTable aTable 238 238 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 238 238 2 28 239 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 238 210 239 (by decide)) (by decide)
theorem ARow238 : checkA 238 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (238 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow238part0]
  decide
theorem RRow239part0 : blocks chiPrefix (fun q => (q : Int)) 239 239 1 = (261 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 239 239 1 29 240 (261) (0) (261)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 239 210 240 (by decide)) (by decide)
theorem RRow239 : checkR 239 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow239part0]
  decide
theorem ARow239part0 : blocks rTable aTable 239 239 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 239 239 2 28 240 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 239 211 240 (by decide)) (by decide)
theorem ARow239 : checkA 239 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (239 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow239part0]
  decide
theorem RRow240part0 : blocks chiPrefix (fun q => (q : Int)) 240 240 1 = (261 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 240 240 1 30 241 (261) (0) (261)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 240 210 241 (by decide)) (by decide)
theorem RRow240 : checkR 240 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow240part0]
  decide
theorem ARow240part0 : blocks rTable aTable 240 240 2 = (12 : Int) := by
  exact blocks_piece rTable aTable 240 240 2 29 241 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 240 211 241 (by decide)) (by decide)
theorem ARow240 : checkA 240 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (240 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow240part0]
  decide
theorem RRow241part0 : blocks chiPrefix (fun q => (q : Int)) 241 241 1 = (263 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 241 241 1 30 242 (263) (0) (263)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 241 211 242 (by decide)) (by decide)
theorem RRow241 : checkR 241 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow241part0]
  decide
theorem ARow241part0 : blocks rTable aTable 241 241 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 241 241 2 29 242 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 241 212 242 (by decide)) (by decide)
theorem ARow241 : checkA 241 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (241 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow241part0]
  decide
theorem RRow242part0 : blocks chiPrefix (fun q => (q : Int)) 242 242 1 = (266 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 242 242 1 30 243 (266) (0) (266)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 242 212 243 (by decide)) (by decide)
theorem RRow242 : checkR 242 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow242part0]
  decide
theorem ARow242part0 : blocks rTable aTable 242 242 2 = (17 : Int) := by
  exact blocks_piece rTable aTable 242 242 2 29 243 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 242 213 243 (by decide)) (by decide)
theorem ARow242 : checkA 242 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (242 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow242part0]
  decide
theorem RRow243part0 : blocks chiPrefix (fun q => (q : Int)) 243 243 1 = (272 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 243 243 1 30 244 (272) (0) (272)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 243 213 244 (by decide)) (by decide)
theorem RRow243 : checkR 243 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow243part0]
  decide
theorem ARow243part0 : blocks rTable aTable 243 243 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 243 243 2 29 244 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 243 214 244 (by decide)) (by decide)
theorem ARow243 : checkA 243 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (243 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow243part0]
  decide
theorem RRow244part0 : blocks chiPrefix (fun q => (q : Int)) 244 244 1 = (272 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 244 244 1 30 245 (272) (0) (272)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 244 214 245 (by decide)) (by decide)
theorem RRow244 : checkR 244 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow244part0]
  decide
theorem ARow244part0 : blocks rTable aTable 244 244 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 244 244 2 29 245 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 244 215 245 (by decide)) (by decide)
theorem ARow244 : checkA 244 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (244 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow244part0]
  decide
theorem RRow245part0 : blocks chiPrefix (fun q => (q : Int)) 245 245 1 = (272 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 245 245 1 30 246 (272) (0) (272)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 245 215 246 (by decide)) (by decide)
theorem RRow245 : checkR 245 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow245part0]
  decide
theorem ARow245part0 : blocks rTable aTable 245 245 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 245 245 2 29 246 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 245 216 246 (by decide)) (by decide)
theorem ARow245 : checkA 245 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (245 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow245part0]
  decide
theorem RRow246part0 : blocks chiPrefix (fun q => (q : Int)) 246 246 1 = (276 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 246 246 1 30 247 (276) (0) (276)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 246 216 247 (by decide)) (by decide)
theorem RRow246 : checkR 246 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow246part0]
  decide
theorem ARow246part0 : blocks rTable aTable 246 246 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 246 246 2 29 247 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 246 217 247 (by decide)) (by decide)
theorem ARow246 : checkA 246 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (246 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow246part0]
  decide
theorem RRow247part0 : blocks chiPrefix (fun q => (q : Int)) 247 247 1 = (276 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 247 247 1 30 248 (276) (0) (276)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 247 217 248 (by decide)) (by decide)
theorem RRow247 : checkR 247 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow247part0]
  decide
theorem ARow247part0 : blocks rTable aTable 247 247 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 247 247 2 29 248 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 247 218 248 (by decide)) (by decide)
theorem ARow247 : checkA 247 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (247 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow247part0]
  decide
theorem RRow248part0 : blocks chiPrefix (fun q => (q : Int)) 248 248 1 = (276 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 248 248 1 30 249 (276) (0) (276)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 248 218 249 (by decide)) (by decide)
theorem RRow248 : checkR 248 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow248part0]
  decide
theorem ARow248part0 : blocks rTable aTable 248 248 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 248 248 2 29 249 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 248 219 249 (by decide)) (by decide)
theorem ARow248 : checkA 248 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (248 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow248part0]
  decide
theorem RRow249part0 : blocks chiPrefix (fun q => (q : Int)) 249 249 1 = (280 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 249 249 1 30 250 (280) (0) (280)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 249 219 250 (by decide)) (by decide)
theorem RRow249 : checkR 249 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow249part0]
  decide
theorem ARow249part0 : blocks rTable aTable 249 249 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 249 249 2 29 250 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 249 220 250 (by decide)) (by decide)
theorem ARow249 : checkA 249 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (249 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow249part0]
  decide
theorem RRow250part0 : blocks chiPrefix (fun q => (q : Int)) 250 250 1 = (280 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 250 250 1 30 251 (280) (0) (280)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 250 220 251 (by decide)) (by decide)
theorem RRow250 : checkR 250 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow250part0]
  decide
theorem ARow250part0 : blocks rTable aTable 250 250 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 250 250 2 29 251 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 250 221 251 (by decide)) (by decide)
theorem ARow250 : checkA 250 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (250 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow250part0]
  decide
theorem RRow251part0 : blocks chiPrefix (fun q => (q : Int)) 251 251 1 = (282 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 251 251 1 30 252 (282) (0) (282)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 251 221 252 (by decide)) (by decide)
theorem RRow251 : checkR 251 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow251part0]
  decide
theorem ARow251part0 : blocks rTable aTable 251 251 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 251 251 2 29 252 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 251 222 252 (by decide)) (by decide)
theorem ARow251 : checkA 251 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (251 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow251part0]
  decide
theorem RRow252part0 : blocks chiPrefix (fun q => (q : Int)) 252 252 1 = (282 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 252 252 1 30 253 (282) (0) (282)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 252 222 253 (by decide)) (by decide)
theorem RRow252 : checkR 252 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow252part0]
  decide
theorem ARow252part0 : blocks rTable aTable 252 252 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 252 252 2 29 253 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 252 223 253 (by decide)) (by decide)
theorem ARow252 : checkA 252 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (252 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow252part0]
  decide
theorem RRow253part0 : blocks chiPrefix (fun q => (q : Int)) 253 253 1 = (282 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 253 253 1 30 254 (282) (0) (282)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 253 223 254 (by decide)) (by decide)
theorem RRow253 : checkR 253 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow253part0]
  decide
theorem ARow253part0 : blocks rTable aTable 253 253 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 253 253 2 29 254 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 253 224 254 (by decide)) (by decide)
theorem ARow253 : checkA 253 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (253 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow253part0]
  decide
theorem RRow254part0 : blocks chiPrefix (fun q => (q : Int)) 254 254 1 = (282 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 254 254 1 30 255 (282) (0) (282)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 254 224 255 (by decide)) (by decide)
theorem RRow254 : checkR 254 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow254part0]
  decide
theorem ARow254part0 : blocks rTable aTable 254 254 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 254 254 2 29 255 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 254 225 255 (by decide)) (by decide)
theorem ARow254 : checkA 254 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (254 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow254part0]
  decide
theorem RRow255part0 : blocks chiPrefix (fun q => (q : Int)) 255 255 1 = (282 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 255 255 1 30 256 (282) (0) (282)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 255 225 256 (by decide)) (by decide)
theorem RRow255 : checkR 255 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow255part0]
  decide
theorem ARow255part0 : blocks rTable aTable 255 255 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 255 255 2 29 256 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 255 226 256 (by decide)) (by decide)
theorem ARow255 : checkA 255 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (255 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow255part0]
  decide
theorem RLow07 : (List.range' 224 32).all checkR = true := by
  change (checkR 224 && checkR 225 && checkR 226 && checkR 227 && checkR 228 && checkR 229 && checkR 230 && checkR 231 && checkR 232 && checkR 233 && checkR 234 && checkR 235 && checkR 236 && checkR 237 && checkR 238 && checkR 239 && checkR 240 && checkR 241 && checkR 242 && checkR 243 && checkR 244 && checkR 245 && checkR 246 && checkR 247 && checkR 248 && checkR 249 && checkR 250 && checkR 251 && checkR 252 && checkR 253 && checkR 254 && checkR 255 && true) = true
  simp only [RRow224, RRow225, RRow226, RRow227, RRow228, RRow229, RRow230, RRow231, RRow232, RRow233, RRow234, RRow235, RRow236, RRow237, RRow238, RRow239, RRow240, RRow241, RRow242, RRow243, RRow244, RRow245, RRow246, RRow247, RRow248, RRow249, RRow250, RRow251, RRow252, RRow253, RRow254, RRow255, Bool.true_and]
theorem ALow07 : (List.range' 224 32).all checkA = true := by
  change (checkA 224 && checkA 225 && checkA 226 && checkA 227 && checkA 228 && checkA 229 && checkA 230 && checkA 231 && checkA 232 && checkA 233 && checkA 234 && checkA 235 && checkA 236 && checkA 237 && checkA 238 && checkA 239 && checkA 240 && checkA 241 && checkA 242 && checkA 243 && checkA 244 && checkA 245 && checkA 246 && checkA 247 && checkA 248 && checkA 249 && checkA 250 && checkA 251 && checkA 252 && checkA 253 && checkA 254 && checkA 255 && true) = true
  simp only [ARow224, ARow225, ARow226, ARow227, ARow228, ARow229, ARow230, ARow231, ARow232, ARow233, ARow234, ARow235, ARow236, ARow237, ARow238, ARow239, ARow240, ARow241, ARow242, ARow243, ARow244, ARow245, ARow246, ARow247, ARow248, ARow249, ARow250, ARow251, ARow252, ARow253, ARow254, ARow255, Bool.true_and]
end SunIdealNumeric

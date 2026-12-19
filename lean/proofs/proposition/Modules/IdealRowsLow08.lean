import IdealNumericParts
namespace SunIdealNumeric
theorem RRow256part0 : blocks chiPrefix (fun q => (q : Int)) 256 256 1 = (283 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 256 256 1 31 257 (283) (0) (283)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 256 225 257 (by decide)) (by decide)
theorem RRow256 : checkR 256 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow256part0]
  decide
theorem ARow256part0 : blocks rTable aTable 256 256 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 256 256 2 30 257 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 256 226 257 (by decide)) (by decide)
theorem ARow256 : checkA 256 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (256 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow256part0]
  decide
theorem RRow257part0 : blocks chiPrefix (fun q => (q : Int)) 257 257 1 = (285 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 257 257 1 31 258 (285) (0) (285)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 257 226 258 (by decide)) (by decide)
theorem RRow257 : checkR 257 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow257part0]
  decide
theorem ARow257part0 : blocks rTable aTable 257 257 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 257 257 2 30 258 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 257 227 258 (by decide)) (by decide)
theorem ARow257 : checkA 257 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (257 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow257part0]
  decide
theorem RRow258part0 : blocks chiPrefix (fun q => (q : Int)) 258 258 1 = (289 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 258 258 1 31 259 (289) (0) (289)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 258 227 259 (by decide)) (by decide)
theorem RRow258 : checkR 258 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow258part0]
  decide
theorem ARow258part0 : blocks rTable aTable 258 258 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 258 258 2 30 259 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 258 228 259 (by decide)) (by decide)
theorem ARow258 : checkA 258 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (258 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow258part0]
  decide
theorem RRow259part0 : blocks chiPrefix (fun q => (q : Int)) 259 259 1 = (289 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 259 259 1 31 260 (289) (0) (289)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 259 228 260 (by decide)) (by decide)
theorem RRow259 : checkR 259 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow259part0]
  decide
theorem ARow259part0 : blocks rTable aTable 259 259 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 259 259 2 30 260 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 259 229 260 (by decide)) (by decide)
theorem ARow259 : checkA 259 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (259 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow259part0]
  decide
theorem RRow260part0 : blocks chiPrefix (fun q => (q : Int)) 260 260 1 = (289 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 260 260 1 31 261 (289) (0) (289)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 260 229 261 (by decide)) (by decide)
theorem RRow260 : checkR 260 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow260part0]
  decide
theorem ARow260part0 : blocks rTable aTable 260 260 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 260 260 2 30 261 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 260 230 261 (by decide)) (by decide)
theorem ARow260 : checkA 260 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (260 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow260part0]
  decide
theorem RRow261part0 : blocks chiPrefix (fun q => (q : Int)) 261 261 1 = (289 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 261 261 1 31 262 (289) (0) (289)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 261 230 262 (by decide)) (by decide)
theorem RRow261 : checkR 261 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow261part0]
  decide
theorem ARow261part0 : blocks rTable aTable 261 261 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 261 261 2 30 262 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 261 231 262 (by decide)) (by decide)
theorem ARow261 : checkA 261 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (261 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow261part0]
  decide
theorem RRow262part0 : blocks chiPrefix (fun q => (q : Int)) 262 262 1 = (291 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 262 262 1 31 263 (291) (0) (291)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 262 231 263 (by decide)) (by decide)
theorem RRow262 : checkR 262 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow262part0]
  decide
theorem ARow262part0 : blocks rTable aTable 262 262 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 262 262 2 30 263 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 262 232 263 (by decide)) (by decide)
theorem ARow262 : checkA 262 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (262 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow262part0]
  decide
theorem RRow263part0 : blocks chiPrefix (fun q => (q : Int)) 263 263 1 = (291 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 263 263 1 31 264 (291) (0) (291)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 263 232 264 (by decide)) (by decide)
theorem RRow263 : checkR 263 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow263part0]
  decide
theorem ARow263part0 : blocks rTable aTable 263 263 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 263 263 2 30 264 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 263 233 264 (by decide)) (by decide)
theorem ARow263 : checkA 263 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (263 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow263part0]
  decide
theorem RRow264part0 : blocks chiPrefix (fun q => (q : Int)) 264 264 1 = (295 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 264 264 1 31 265 (295) (0) (295)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 264 233 265 (by decide)) (by decide)
theorem RRow264 : checkR 264 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow264part0]
  decide
theorem ARow264part0 : blocks rTable aTable 264 264 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 264 264 2 30 265 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 264 234 265 (by decide)) (by decide)
theorem ARow264 : checkA 264 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (264 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow264part0]
  decide
theorem RRow265part0 : blocks chiPrefix (fun q => (q : Int)) 265 265 1 = (295 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 265 265 1 31 266 (295) (0) (295)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 265 234 266 (by decide)) (by decide)
theorem RRow265 : checkR 265 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow265part0]
  decide
theorem ARow265part0 : blocks rTable aTable 265 265 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 265 265 2 30 266 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 265 235 266 (by decide)) (by decide)
theorem ARow265 : checkA 265 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (265 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow265part0]
  decide
theorem RRow266part0 : blocks chiPrefix (fun q => (q : Int)) 266 266 1 = (295 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 266 266 1 31 267 (295) (0) (295)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 266 235 267 (by decide)) (by decide)
theorem RRow266 : checkR 266 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow266part0]
  decide
theorem ARow266part0 : blocks rTable aTable 266 266 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 266 266 2 30 267 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 266 236 267 (by decide)) (by decide)
theorem ARow266 : checkA 266 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (266 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow266part0]
  decide
theorem RRow267part0 : blocks chiPrefix (fun q => (q : Int)) 267 267 1 = (299 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 267 267 1 31 268 (299) (0) (299)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 267 236 268 (by decide)) (by decide)
theorem RRow267 : checkR 267 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow267part0]
  decide
theorem ARow267part0 : blocks rTable aTable 267 267 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 267 267 2 30 268 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 267 237 268 (by decide)) (by decide)
theorem ARow267 : checkA 267 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (267 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow267part0]
  decide
theorem RRow268part0 : blocks chiPrefix (fun q => (q : Int)) 268 268 1 = (301 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 268 268 1 31 269 (301) (0) (301)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 268 237 269 (by decide)) (by decide)
theorem RRow268 : checkR 268 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow268part0]
  decide
theorem ARow268part0 : blocks rTable aTable 268 268 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 268 268 2 30 269 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 268 238 269 (by decide)) (by decide)
theorem ARow268 : checkA 268 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (268 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow268part0]
  decide
theorem RRow269part0 : blocks chiPrefix (fun q => (q : Int)) 269 269 1 = (301 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 269 269 1 31 270 (301) (0) (301)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 269 238 270 (by decide)) (by decide)
theorem RRow269 : checkR 269 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow269part0]
  decide
theorem ARow269part0 : blocks rTable aTable 269 269 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 269 269 2 30 270 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 269 239 270 (by decide)) (by decide)
theorem ARow269 : checkA 269 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (269 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow269part0]
  decide
theorem RRow270part0 : blocks chiPrefix (fun q => (q : Int)) 270 270 1 = (301 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 270 270 1 31 271 (301) (0) (301)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 270 239 271 (by decide)) (by decide)
theorem RRow270 : checkR 270 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow270part0]
  decide
theorem ARow270part0 : blocks rTable aTable 270 270 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 270 270 2 30 271 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 270 240 271 (by decide)) (by decide)
theorem ARow270 : checkA 270 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (270 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow270part0]
  decide
theorem RRow271part0 : blocks chiPrefix (fun q => (q : Int)) 271 271 1 = (301 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 271 271 1 31 272 (301) (0) (301)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 271 240 272 (by decide)) (by decide)
theorem RRow271 : checkR 271 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow271part0]
  decide
theorem ARow271part0 : blocks rTable aTable 271 271 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 271 271 2 30 272 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 271 241 272 (by decide)) (by decide)
theorem ARow271 : checkA 271 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (271 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow271part0]
  decide
theorem RRow272part0 : blocks chiPrefix (fun q => (q : Int)) 272 272 1 = (303 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 272 272 1 32 273 (303) (0) (303)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 272 240 273 (by decide)) (by decide)
theorem RRow272 : checkR 272 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow272part0]
  decide
theorem ARow272part0 : blocks rTable aTable 272 272 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 272 272 2 31 273 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 272 241 273 (by decide)) (by decide)
theorem ARow272 : checkA 272 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (272 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow272part0]
  decide
theorem RRow273part0 : blocks chiPrefix (fun q => (q : Int)) 273 273 1 = (303 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 273 273 1 32 274 (303) (0) (303)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 273 241 274 (by decide)) (by decide)
theorem RRow273 : checkR 273 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow273part0]
  decide
theorem ARow273part0 : blocks rTable aTable 273 273 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 273 273 2 31 274 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 273 242 274 (by decide)) (by decide)
theorem ARow273 : checkA 273 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (273 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow273part0]
  decide
theorem RRow274part0 : blocks chiPrefix (fun q => (q : Int)) 274 274 1 = (305 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 274 274 1 32 275 (305) (0) (305)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 274 242 275 (by decide)) (by decide)
theorem RRow274 : checkR 274 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow274part0]
  decide
theorem ARow274part0 : blocks rTable aTable 274 274 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 274 274 2 31 275 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 274 243 275 (by decide)) (by decide)
theorem ARow274 : checkA 274 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (274 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow274part0]
  decide
theorem RRow275part0 : blocks chiPrefix (fun q => (q : Int)) 275 275 1 = (307 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 275 275 1 32 276 (307) (0) (307)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 275 243 276 (by decide)) (by decide)
theorem RRow275 : checkR 275 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow275part0]
  decide
theorem ARow275part0 : blocks rTable aTable 275 275 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 275 275 2 31 276 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 275 244 276 (by decide)) (by decide)
theorem ARow275 : checkA 275 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (275 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow275part0]
  decide
theorem RRow276part0 : blocks chiPrefix (fun q => (q : Int)) 276 276 1 = (307 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 276 276 1 32 277 (307) (0) (307)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 276 244 277 (by decide)) (by decide)
theorem RRow276 : checkR 276 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow276part0]
  decide
theorem ARow276part0 : blocks rTable aTable 276 276 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 276 276 2 31 277 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 276 245 277 (by decide)) (by decide)
theorem ARow276 : checkA 276 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (276 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow276part0]
  decide
theorem RRow277part0 : blocks chiPrefix (fun q => (q : Int)) 277 277 1 = (307 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 277 277 1 32 278 (307) (0) (307)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 277 245 278 (by decide)) (by decide)
theorem RRow277 : checkR 277 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow277part0]
  decide
theorem ARow277part0 : blocks rTable aTable 277 277 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 277 277 2 31 278 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 277 246 278 (by decide)) (by decide)
theorem ARow277 : checkA 277 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (277 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow277part0]
  decide
theorem RRow278part0 : blocks chiPrefix (fun q => (q : Int)) 278 278 1 = (309 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 278 278 1 32 279 (309) (0) (309)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 278 246 279 (by decide)) (by decide)
theorem RRow278 : checkR 278 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow278part0]
  decide
theorem ARow278part0 : blocks rTable aTable 278 278 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 278 278 2 31 279 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 278 247 279 (by decide)) (by decide)
theorem ARow278 : checkA 278 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (278 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow278part0]
  decide
theorem RRow279part0 : blocks chiPrefix (fun q => (q : Int)) 279 279 1 = (309 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 279 279 1 32 280 (309) (0) (309)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 279 247 280 (by decide)) (by decide)
theorem RRow279 : checkR 279 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow279part0]
  decide
theorem ARow279part0 : blocks rTable aTable 279 279 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 279 279 2 31 280 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 279 248 280 (by decide)) (by decide)
theorem ARow279 : checkA 279 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (279 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow279part0]
  decide
theorem RRow280part0 : blocks chiPrefix (fun q => (q : Int)) 280 280 1 = (309 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 280 280 1 32 281 (309) (0) (309)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 280 248 281 (by decide)) (by decide)
theorem RRow280 : checkR 280 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow280part0]
  decide
theorem ARow280part0 : blocks rTable aTable 280 280 2 = (27 : Int) := by
  exact blocks_piece rTable aTable 280 280 2 31 281 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 280 249 281 (by decide)) (by decide)
theorem ARow280 : checkA 280 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (280 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow280part0]
  decide
theorem RRow281part0 : blocks chiPrefix (fun q => (q : Int)) 281 281 1 = (311 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 281 281 1 32 282 (311) (0) (311)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 281 249 282 (by decide)) (by decide)
theorem RRow281 : checkR 281 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow281part0]
  decide
theorem ARow281part0 : blocks rTable aTable 281 281 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 281 281 2 31 282 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 281 250 282 (by decide)) (by decide)
theorem ARow281 : checkA 281 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (281 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow281part0]
  decide
theorem RRow282part0 : blocks chiPrefix (fun q => (q : Int)) 282 282 1 = (311 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 282 282 1 32 283 (311) (0) (311)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 282 250 283 (by decide)) (by decide)
theorem RRow282 : checkR 282 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow282part0]
  decide
theorem ARow282part0 : blocks rTable aTable 282 282 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 282 282 2 31 283 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 282 251 283 (by decide)) (by decide)
theorem ARow282 : checkA 282 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (282 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow282part0]
  decide
theorem RRow283part0 : blocks chiPrefix (fun q => (q : Int)) 283 283 1 = (313 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 283 283 1 32 284 (313) (0) (313)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 283 251 284 (by decide)) (by decide)
theorem RRow283 : checkR 283 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow283part0]
  decide
theorem ARow283part0 : blocks rTable aTable 283 283 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 283 283 2 31 284 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 283 252 284 (by decide)) (by decide)
theorem ARow283 : checkA 283 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (283 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow283part0]
  decide
theorem RRow284part0 : blocks chiPrefix (fun q => (q : Int)) 284 284 1 = (313 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 284 284 1 32 285 (313) (0) (313)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 284 252 285 (by decide)) (by decide)
theorem RRow284 : checkR 284 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow284part0]
  decide
theorem ARow284part0 : blocks rTable aTable 284 284 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 284 284 2 31 285 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 284 253 285 (by decide)) (by decide)
theorem ARow284 : checkA 284 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (284 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow284part0]
  decide
theorem RRow285part0 : blocks chiPrefix (fun q => (q : Int)) 285 285 1 = (313 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 285 285 1 32 286 (313) (0) (313)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 285 253 286 (by decide)) (by decide)
theorem RRow285 : checkR 285 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow285part0]
  decide
theorem ARow285part0 : blocks rTable aTable 285 285 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 285 285 2 31 286 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 285 254 286 (by decide)) (by decide)
theorem ARow285 : checkA 285 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (285 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow285part0]
  decide
theorem RRow286part0 : blocks chiPrefix (fun q => (q : Int)) 286 286 1 = (313 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 286 286 1 32 287 (313) (0) (313)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 286 254 287 (by decide)) (by decide)
theorem RRow286 : checkR 286 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow286part0]
  decide
theorem ARow286part0 : blocks rTable aTable 286 286 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 286 286 2 31 287 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 286 255 287 (by decide)) (by decide)
theorem ARow286 : checkA 286 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (286 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow286part0]
  decide
theorem RRow287part0 : blocks chiPrefix (fun q => (q : Int)) 287 287 1 = (313 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 287 287 1 32 288 (313) (0) (313)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 287 255 288 (by decide)) (by decide)
theorem RRow287 : checkR 287 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow287part0]
  decide
theorem ARow287part0 : blocks rTable aTable 287 287 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 287 287 2 31 288 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 287 256 288 (by decide)) (by decide)
theorem ARow287 : checkA 287 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (287 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow287part0]
  decide
theorem RLow08 : (List.range' 256 32).all checkR = true := by
  change (checkR 256 && checkR 257 && checkR 258 && checkR 259 && checkR 260 && checkR 261 && checkR 262 && checkR 263 && checkR 264 && checkR 265 && checkR 266 && checkR 267 && checkR 268 && checkR 269 && checkR 270 && checkR 271 && checkR 272 && checkR 273 && checkR 274 && checkR 275 && checkR 276 && checkR 277 && checkR 278 && checkR 279 && checkR 280 && checkR 281 && checkR 282 && checkR 283 && checkR 284 && checkR 285 && checkR 286 && checkR 287 && true) = true
  simp only [RRow256, RRow257, RRow258, RRow259, RRow260, RRow261, RRow262, RRow263, RRow264, RRow265, RRow266, RRow267, RRow268, RRow269, RRow270, RRow271, RRow272, RRow273, RRow274, RRow275, RRow276, RRow277, RRow278, RRow279, RRow280, RRow281, RRow282, RRow283, RRow284, RRow285, RRow286, RRow287, Bool.true_and]
theorem ALow08 : (List.range' 256 32).all checkA = true := by
  change (checkA 256 && checkA 257 && checkA 258 && checkA 259 && checkA 260 && checkA 261 && checkA 262 && checkA 263 && checkA 264 && checkA 265 && checkA 266 && checkA 267 && checkA 268 && checkA 269 && checkA 270 && checkA 271 && checkA 272 && checkA 273 && checkA 274 && checkA 275 && checkA 276 && checkA 277 && checkA 278 && checkA 279 && checkA 280 && checkA 281 && checkA 282 && checkA 283 && checkA 284 && checkA 285 && checkA 286 && checkA 287 && true) = true
  simp only [ARow256, ARow257, ARow258, ARow259, ARow260, ARow261, ARow262, ARow263, ARow264, ARow265, ARow266, ARow267, ARow268, ARow269, ARow270, ARow271, ARow272, ARow273, ARow274, ARow275, ARow276, ARow277, ARow278, ARow279, ARow280, ARow281, ARow282, ARow283, ARow284, ARow285, ARow286, ARow287, Bool.true_and]
end SunIdealNumeric

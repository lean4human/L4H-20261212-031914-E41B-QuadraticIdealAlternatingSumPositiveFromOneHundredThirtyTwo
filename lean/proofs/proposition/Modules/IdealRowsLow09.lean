import IdealNumericParts
namespace SunIdealNumeric
theorem RRow288part0 : blocks chiPrefix (fun q => (q : Int)) 288 288 1 = (316 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 288 288 1 32 289 (316) (0) (316)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 288 256 289 (by decide)) (by decide)
theorem RRow288 : checkR 288 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow288part0]
  decide
theorem ARow288part0 : blocks rTable aTable 288 288 2 = (34 : Int) := by
  exact blocks_piece rTable aTable 288 288 2 31 289 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 288 257 289 (by decide)) (by decide)
theorem ARow288 : checkA 288 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (288 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow288part0]
  decide
theorem RRow289part1 : blocks chiPrefix (fun q => (q : Int)) 289 257 145 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 289 257 145 1 290 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 289 256 290 (by decide)) (by decide)
theorem RRow289part0 : blocks chiPrefix (fun q => (q : Int)) 289 289 1 = (319 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 289 289 1 32 145 (318) (1) (319)
    (by decide) (by decide) (by decide) (RRow289part1) (by decide)
theorem RRow289 : checkR 289 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow289part0]
  decide
theorem ARow289part0 : blocks rTable aTable 289 289 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 289 289 2 32 290 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 289 257 290 (by decide)) (by decide)
theorem ARow289 : checkA 289 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (289 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow289part0]
  decide
theorem RRow290part1 : blocks chiPrefix (fun q => (q : Int)) 290 258 146 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 290 258 146 1 291 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 290 257 291 (by decide)) (by decide)
theorem RRow290part0 : blocks chiPrefix (fun q => (q : Int)) 290 290 1 = (319 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 290 290 1 32 146 (319) (0) (319)
    (by decide) (by decide) (by decide) (RRow290part1) (by decide)
theorem RRow290 : checkR 290 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow290part0]
  decide
theorem ARow290part0 : blocks rTable aTable 290 290 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 290 290 2 32 291 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 290 258 291 (by decide)) (by decide)
theorem ARow290 : checkA 290 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (290 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow290part0]
  decide
theorem RRow291part1 : blocks chiPrefix (fun q => (q : Int)) 291 259 146 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 291 259 146 1 292 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 291 258 292 (by decide)) (by decide)
theorem RRow291part0 : blocks chiPrefix (fun q => (q : Int)) 291 291 1 = (323 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 291 291 1 32 146 (322) (1) (323)
    (by decide) (by decide) (by decide) (RRow291part1) (by decide)
theorem RRow291 : checkR 291 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow291part0]
  decide
theorem ARow291part0 : blocks rTable aTable 291 291 2 = (29 : Int) := by
  exact blocks_piece rTable aTable 291 291 2 32 292 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 291 259 292 (by decide)) (by decide)
theorem ARow291 : checkA 291 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (291 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow291part0]
  decide
theorem RRow292part1 : blocks chiPrefix (fun q => (q : Int)) 292 260 147 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 292 260 147 1 293 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 292 259 293 (by decide)) (by decide)
theorem RRow292part0 : blocks chiPrefix (fun q => (q : Int)) 292 292 1 = (325 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 292 292 1 32 147 (324) (1) (325)
    (by decide) (by decide) (by decide) (RRow292part1) (by decide)
theorem RRow292 : checkR 292 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow292part0]
  decide
theorem ARow292part0 : blocks rTable aTable 292 292 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 292 292 2 32 293 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 292 260 293 (by decide)) (by decide)
theorem ARow292 : checkA 292 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (292 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow292part0]
  decide
theorem RRow293part1 : blocks chiPrefix (fun q => (q : Int)) 293 261 147 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 293 261 147 1 294 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 293 260 294 (by decide)) (by decide)
theorem RRow293part0 : blocks chiPrefix (fun q => (q : Int)) 293 293 1 = (325 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 293 293 1 32 147 (325) (0) (325)
    (by decide) (by decide) (by decide) (RRow293part1) (by decide)
theorem RRow293 : checkR 293 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow293part0]
  decide
theorem ARow293part0 : blocks rTable aTable 293 293 2 = (31 : Int) := by
  exact blocks_piece rTable aTable 293 293 2 32 294 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 293 261 294 (by decide)) (by decide)
theorem ARow293 : checkA 293 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (293 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow293part0]
  decide
theorem RRow294part1 : blocks chiPrefix (fun q => (q : Int)) 294 262 148 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 294 262 148 1 295 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 294 261 295 (by decide)) (by decide)
theorem RRow294part0 : blocks chiPrefix (fun q => (q : Int)) 294 294 1 = (327 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 294 294 1 32 148 (328) (-1) (327)
    (by decide) (by decide) (by decide) (RRow294part1) (by decide)
theorem RRow294 : checkR 294 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow294part0]
  decide
theorem ARow294part0 : blocks rTable aTable 294 294 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 294 294 2 32 295 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 294 262 295 (by decide)) (by decide)
theorem ARow294 : checkA 294 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (294 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow294part0]
  decide
theorem RRow295part1 : blocks chiPrefix (fun q => (q : Int)) 295 263 148 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 295 263 148 1 296 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 295 262 296 (by decide)) (by decide)
theorem RRow295part0 : blocks chiPrefix (fun q => (q : Int)) 295 295 1 = (327 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 295 295 1 32 148 (329) (-2) (327)
    (by decide) (by decide) (by decide) (RRow295part1) (by decide)
theorem RRow295 : checkR 295 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow295part0]
  decide
theorem ARow295part0 : blocks rTable aTable 295 295 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 295 295 2 32 296 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 295 263 296 (by decide)) (by decide)
theorem ARow295 : checkA 295 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (295 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow295part0]
  decide
theorem RRow296part1 : blocks chiPrefix (fun q => (q : Int)) 296 264 149 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 296 264 149 1 297 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 296 263 297 (by decide)) (by decide)
theorem RRow296part0 : blocks chiPrefix (fun q => (q : Int)) 296 296 1 = (327 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 296 296 1 32 149 (329) (-2) (327)
    (by decide) (by decide) (by decide) (RRow296part1) (by decide)
theorem RRow296 : checkR 296 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow296part0]
  decide
theorem ARow296part0 : blocks rTable aTable 296 296 2 = (33 : Int) := by
  exact blocks_piece rTable aTable 296 296 2 32 297 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 296 264 297 (by decide)) (by decide)
theorem ARow296 : checkA 296 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (296 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow296part0]
  decide
theorem RRow297part1 : blocks chiPrefix (fun q => (q : Int)) 297 265 149 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 297 265 149 1 298 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 297 264 298 (by decide)) (by decide)
theorem RRow297part0 : blocks chiPrefix (fun q => (q : Int)) 297 297 1 = (335 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 297 297 1 32 149 (336) (-1) (335)
    (by decide) (by decide) (by decide) (RRow297part1) (by decide)
theorem RRow297 : checkR 297 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow297part0]
  decide
theorem ARow297part0 : blocks rTable aTable 297 297 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 297 297 2 32 298 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 297 265 298 (by decide)) (by decide)
theorem ARow297 : checkA 297 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (297 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow297part0]
  decide
theorem RRow298part1 : blocks chiPrefix (fun q => (q : Int)) 298 266 150 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 298 266 150 1 299 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 298 265 299 (by decide)) (by decide)
theorem RRow298part0 : blocks chiPrefix (fun q => (q : Int)) 298 298 1 = (335 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 298 298 1 32 150 (335) (0) (335)
    (by decide) (by decide) (by decide) (RRow298part1) (by decide)
theorem RRow298 : checkR 298 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow298part0]
  decide
theorem ARow298part0 : blocks rTable aTable 298 298 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 298 298 2 32 299 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 298 266 299 (by decide)) (by decide)
theorem ARow298 : checkA 298 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (298 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow298part0]
  decide
theorem RRow299part1 : blocks chiPrefix (fun q => (q : Int)) 299 267 150 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 299 267 150 1 300 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 299 266 300 (by decide)) (by decide)
theorem RRow299part0 : blocks chiPrefix (fun q => (q : Int)) 299 299 1 = (335 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 299 299 1 32 150 (334) (1) (335)
    (by decide) (by decide) (by decide) (RRow299part1) (by decide)
theorem RRow299 : checkR 299 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow299part0]
  decide
theorem ARow299part0 : blocks rTable aTable 299 299 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 299 299 2 32 300 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 299 267 300 (by decide)) (by decide)
theorem ARow299 : checkA 299 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (299 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow299part0]
  decide
theorem RRow300part1 : blocks chiPrefix (fun q => (q : Int)) 300 268 151 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 300 268 151 1 301 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 300 267 301 (by decide)) (by decide)
theorem RRow300part0 : blocks chiPrefix (fun q => (q : Int)) 300 300 1 = (337 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 300 300 1 32 151 (336) (1) (337)
    (by decide) (by decide) (by decide) (RRow300part1) (by decide)
theorem RRow300 : checkR 300 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow300part0]
  decide
theorem ARow300part0 : blocks rTable aTable 300 300 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 300 300 2 32 301 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 300 268 301 (by decide)) (by decide)
theorem ARow300 : checkA 300 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (300 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow300part0]
  decide
theorem RRow301part1 : blocks chiPrefix (fun q => (q : Int)) 301 269 151 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 301 269 151 1 302 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 301 268 302 (by decide)) (by decide)
theorem RRow301part0 : blocks chiPrefix (fun q => (q : Int)) 301 301 1 = (337 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 301 301 1 32 151 (337) (0) (337)
    (by decide) (by decide) (by decide) (RRow301part1) (by decide)
theorem RRow301 : checkR 301 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow301part0]
  decide
theorem ARow301part0 : blocks rTable aTable 301 301 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 301 301 2 32 302 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 301 269 302 (by decide)) (by decide)
theorem ARow301 : checkA 301 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (301 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow301part0]
  decide
theorem RRow302part1 : blocks chiPrefix (fun q => (q : Int)) 302 270 152 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 302 270 152 1 303 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 302 269 303 (by decide)) (by decide)
theorem RRow302part0 : blocks chiPrefix (fun q => (q : Int)) 302 302 1 = (337 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 302 302 1 32 152 (336) (1) (337)
    (by decide) (by decide) (by decide) (RRow302part1) (by decide)
theorem RRow302 : checkR 302 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow302part0]
  decide
theorem ARow302part0 : blocks rTable aTable 302 302 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 302 302 2 32 303 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 302 270 303 (by decide)) (by decide)
theorem ARow302 : checkA 302 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (302 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow302part0]
  decide
theorem RRow303part1 : blocks chiPrefix (fun q => (q : Int)) 303 271 152 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 303 271 152 1 304 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 303 270 304 (by decide)) (by decide)
theorem RRow303part0 : blocks chiPrefix (fun q => (q : Int)) 303 303 1 = (337 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 303 303 1 32 152 (337) (0) (337)
    (by decide) (by decide) (by decide) (RRow303part1) (by decide)
theorem RRow303 : checkR 303 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow303part0]
  decide
theorem ARow303part0 : blocks rTable aTable 303 303 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 303 303 2 32 304 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 303 271 304 (by decide)) (by decide)
theorem ARow303 : checkA 303 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (303 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow303part0]
  decide
theorem RRow304part1 : blocks chiPrefix (fun q => (q : Int)) 304 272 153 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 304 272 153 1 305 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 304 271 305 (by decide)) (by decide)
theorem RRow304part0 : blocks chiPrefix (fun q => (q : Int)) 304 304 1 = (339 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 304 304 1 32 153 (339) (0) (339)
    (by decide) (by decide) (by decide) (RRow304part1) (by decide)
theorem RRow304 : checkR 304 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow304part0]
  decide
theorem ARow304part0 : blocks rTable aTable 304 304 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 304 304 2 32 305 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 304 272 305 (by decide)) (by decide)
theorem ARow304 : checkA 304 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (304 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow304part0]
  decide
theorem RRow305part1 : blocks chiPrefix (fun q => (q : Int)) 305 273 153 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 305 273 153 1 306 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 305 272 306 (by decide)) (by decide)
theorem RRow305part0 : blocks chiPrefix (fun q => (q : Int)) 305 305 1 = (339 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 305 305 1 32 153 (338) (1) (339)
    (by decide) (by decide) (by decide) (RRow305part1) (by decide)
theorem RRow305 : checkR 305 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow305part0]
  decide
theorem ARow305part0 : blocks rTable aTable 305 305 2 = (25 : Int) := by
  exact blocks_piece rTable aTable 305 305 2 32 306 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 305 273 306 (by decide)) (by decide)
theorem ARow305 : checkA 305 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (305 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow305part0]
  decide
theorem RRow306part1 : blocks chiPrefix (fun q => (q : Int)) 306 274 103 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 306 274 103 2 307 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 306 272 307 (by decide)) (by decide)
theorem RRow306part0 : blocks chiPrefix (fun q => (q : Int)) 306 306 1 = (345 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 306 306 1 32 103 (345) (0) (345)
    (by decide) (by decide) (by decide) (RRow306part1) (by decide)
theorem RRow306 : checkR 306 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow306part0]
  decide
theorem ARow306part1 : blocks rTable aTable 306 274 154 = (171 : Int) := by
  exact blocks_piece rTable aTable 306 274 154 1 307 (171) (0) (171)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 306 273 307 (by decide)) (by decide)
theorem ARow306part0 : blocks rTable aTable 306 306 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 306 306 2 32 154 (-152) (171) (19)
    (by decide) (by decide) (by decide) (ARow306part1) (by decide)
theorem ARow306 : checkA 306 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (306 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow306part0]
  decide
theorem RRow307part1 : blocks chiPrefix (fun q => (q : Int)) 307 275 103 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 307 275 103 2 308 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 307 273 308 (by decide)) (by decide)
theorem RRow307part0 : blocks chiPrefix (fun q => (q : Int)) 307 307 1 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 307 307 1 32 103 (346) (1) (347)
    (by decide) (by decide) (by decide) (RRow307part1) (by decide)
theorem RRow307 : checkR 307 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow307part0]
  decide
theorem ARow307part1 : blocks rTable aTable 307 275 154 = (173 : Int) := by
  exact blocks_piece rTable aTable 307 275 154 1 308 (173) (0) (173)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 307 274 308 (by decide)) (by decide)
theorem ARow307part0 : blocks rTable aTable 307 307 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 307 307 2 32 154 (-152) (173) (21)
    (by decide) (by decide) (by decide) (ARow307part1) (by decide)
theorem ARow307 : checkA 307 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (307 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow307part0]
  decide
theorem RRow308part1 : blocks chiPrefix (fun q => (q : Int)) 308 276 103 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 308 276 103 2 309 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 308 274 309 (by decide)) (by decide)
theorem RRow308part0 : blocks chiPrefix (fun q => (q : Int)) 308 308 1 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 308 308 1 32 103 (346) (1) (347)
    (by decide) (by decide) (by decide) (RRow308part1) (by decide)
theorem RRow308 : checkR 308 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow308part0]
  decide
theorem ARow308part1 : blocks rTable aTable 308 276 155 = (173 : Int) := by
  exact blocks_piece rTable aTable 308 276 155 1 309 (173) (0) (173)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 308 275 309 (by decide)) (by decide)
theorem ARow308part0 : blocks rTable aTable 308 308 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 308 308 2 32 155 (-152) (173) (21)
    (by decide) (by decide) (by decide) (ARow308part1) (by decide)
theorem ARow308 : checkA 308 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (308 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow308part0]
  decide
theorem RRow309part1 : blocks chiPrefix (fun q => (q : Int)) 309 277 104 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 309 277 104 2 310 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 309 275 310 (by decide)) (by decide)
theorem RRow309part0 : blocks chiPrefix (fun q => (q : Int)) 309 309 1 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 309 309 1 32 104 (345) (2) (347)
    (by decide) (by decide) (by decide) (RRow309part1) (by decide)
theorem RRow309 : checkR 309 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow309part0]
  decide
theorem ARow309part1 : blocks rTable aTable 309 277 155 = (173 : Int) := by
  exact blocks_piece rTable aTable 309 277 155 1 310 (173) (0) (173)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 309 276 310 (by decide)) (by decide)
theorem ARow309part0 : blocks rTable aTable 309 309 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 309 309 2 32 155 (-152) (173) (21)
    (by decide) (by decide) (by decide) (ARow309part1) (by decide)
theorem ARow309 : checkA 309 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (309 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow309part0]
  decide
theorem RRow310part1 : blocks chiPrefix (fun q => (q : Int)) 310 278 104 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 310 278 104 2 311 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 310 276 311 (by decide)) (by decide)
theorem RRow310part0 : blocks chiPrefix (fun q => (q : Int)) 310 310 1 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 310 310 1 32 104 (344) (3) (347)
    (by decide) (by decide) (by decide) (RRow310part1) (by decide)
theorem RRow310 : checkR 310 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow310part0]
  decide
theorem ARow310part1 : blocks rTable aTable 310 278 156 = (173 : Int) := by
  exact blocks_piece rTable aTable 310 278 156 1 311 (173) (0) (173)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 310 277 311 (by decide)) (by decide)
theorem ARow310part0 : blocks rTable aTable 310 310 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 310 310 2 32 156 (-152) (173) (21)
    (by decide) (by decide) (by decide) (ARow310part1) (by decide)
theorem ARow310 : checkA 310 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (310 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow310part0]
  decide
theorem RRow311part1 : blocks chiPrefix (fun q => (q : Int)) 311 279 104 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 311 279 104 2 312 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 311 277 312 (by decide)) (by decide)
theorem RRow311part0 : blocks chiPrefix (fun q => (q : Int)) 311 311 1 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 311 311 1 32 104 (345) (2) (347)
    (by decide) (by decide) (by decide) (RRow311part1) (by decide)
theorem RRow311 : checkR 311 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow311part0]
  decide
theorem ARow311part1 : blocks rTable aTable 311 279 156 = (173 : Int) := by
  exact blocks_piece rTable aTable 311 279 156 1 312 (173) (0) (173)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 311 278 312 (by decide)) (by decide)
theorem ARow311part0 : blocks rTable aTable 311 311 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 311 311 2 32 156 (-152) (173) (21)
    (by decide) (by decide) (by decide) (ARow311part1) (by decide)
theorem ARow311 : checkA 311 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (311 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow311part0]
  decide
theorem RRow312part1 : blocks chiPrefix (fun q => (q : Int)) 312 280 105 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 312 280 105 2 313 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 312 278 313 (by decide)) (by decide)
theorem RRow312part0 : blocks chiPrefix (fun q => (q : Int)) 312 312 1 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 312 312 1 32 105 (345) (2) (347)
    (by decide) (by decide) (by decide) (RRow312part1) (by decide)
theorem RRow312 : checkR 312 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow312part0]
  decide
theorem ARow312part1 : blocks rTable aTable 312 280 157 = (173 : Int) := by
  exact blocks_piece rTable aTable 312 280 157 1 313 (173) (0) (173)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 312 279 313 (by decide)) (by decide)
theorem ARow312part0 : blocks rTable aTable 312 312 2 = (21 : Int) := by
  exact blocks_piece rTable aTable 312 312 2 32 157 (-152) (173) (21)
    (by decide) (by decide) (by decide) (ARow312part1) (by decide)
theorem ARow312 : checkA 312 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (312 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow312part0]
  decide
theorem RRow313part1 : blocks chiPrefix (fun q => (q : Int)) 313 281 105 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 313 281 105 2 314 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 313 279 314 (by decide)) (by decide)
theorem RRow313part0 : blocks chiPrefix (fun q => (q : Int)) 313 313 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 313 313 1 32 105 (346) (3) (349)
    (by decide) (by decide) (by decide) (RRow313part1) (by decide)
theorem RRow313 : checkR 313 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow313part0]
  decide
theorem ARow313part1 : blocks rTable aTable 313 281 157 = (175 : Int) := by
  exact blocks_piece rTable aTable 313 281 157 1 314 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 313 280 314 (by decide)) (by decide)
theorem ARow313part0 : blocks rTable aTable 313 313 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 313 313 2 32 157 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow313part1) (by decide)
theorem ARow313 : checkA 313 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (313 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow313part0]
  decide
theorem RRow314part1 : blocks chiPrefix (fun q => (q : Int)) 314 282 105 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 314 282 105 2 315 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 314 280 315 (by decide)) (by decide)
theorem RRow314part0 : blocks chiPrefix (fun q => (q : Int)) 314 314 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 314 314 1 32 105 (347) (2) (349)
    (by decide) (by decide) (by decide) (RRow314part1) (by decide)
theorem RRow314 : checkR 314 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow314part0]
  decide
theorem ARow314part1 : blocks rTable aTable 314 282 158 = (175 : Int) := by
  exact blocks_piece rTable aTable 314 282 158 1 315 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 314 281 315 (by decide)) (by decide)
theorem ARow314part0 : blocks rTable aTable 314 314 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 314 314 2 32 158 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow314part1) (by decide)
theorem ARow314 : checkA 314 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (314 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow314part0]
  decide
theorem RRow315part1 : blocks chiPrefix (fun q => (q : Int)) 315 283 106 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 315 283 106 2 316 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 315 281 316 (by decide)) (by decide)
theorem RRow315part0 : blocks chiPrefix (fun q => (q : Int)) 315 315 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 315 315 1 32 106 (348) (1) (349)
    (by decide) (by decide) (by decide) (RRow315part1) (by decide)
theorem RRow315 : checkR 315 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow315part0]
  decide
theorem ARow315part1 : blocks rTable aTable 315 283 158 = (175 : Int) := by
  exact blocks_piece rTable aTable 315 283 158 1 316 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 315 282 316 (by decide)) (by decide)
theorem ARow315part0 : blocks rTable aTable 315 315 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 315 315 2 32 158 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow315part1) (by decide)
theorem ARow315 : checkA 315 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (315 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow315part0]
  decide
theorem RRow316part1 : blocks chiPrefix (fun q => (q : Int)) 316 284 106 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 316 284 106 2 317 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 316 282 317 (by decide)) (by decide)
theorem RRow316part0 : blocks chiPrefix (fun q => (q : Int)) 316 316 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 316 316 1 32 106 (348) (1) (349)
    (by decide) (by decide) (by decide) (RRow316part1) (by decide)
theorem RRow316 : checkR 316 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow316part0]
  decide
theorem ARow316part1 : blocks rTable aTable 316 284 159 = (175 : Int) := by
  exact blocks_piece rTable aTable 316 284 159 1 317 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 316 283 317 (by decide)) (by decide)
theorem ARow316part0 : blocks rTable aTable 316 316 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 316 316 2 32 159 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow316part1) (by decide)
theorem ARow316 : checkA 316 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (316 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow316part0]
  decide
theorem RRow317part1 : blocks chiPrefix (fun q => (q : Int)) 317 285 106 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 317 285 106 2 318 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 317 283 318 (by decide)) (by decide)
theorem RRow317part0 : blocks chiPrefix (fun q => (q : Int)) 317 317 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 317 317 1 32 106 (349) (0) (349)
    (by decide) (by decide) (by decide) (RRow317part1) (by decide)
theorem RRow317 : checkR 317 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow317part0]
  decide
theorem ARow317part1 : blocks rTable aTable 317 285 159 = (175 : Int) := by
  exact blocks_piece rTable aTable 317 285 159 1 318 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 317 284 318 (by decide)) (by decide)
theorem ARow317part0 : blocks rTable aTable 317 317 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 317 317 2 32 159 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow317part1) (by decide)
theorem ARow317 : checkA 317 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (317 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow317part0]
  decide
theorem RRow318part1 : blocks chiPrefix (fun q => (q : Int)) 318 286 107 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 318 286 107 2 319 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 318 284 319 (by decide)) (by decide)
theorem RRow318part0 : blocks chiPrefix (fun q => (q : Int)) 318 318 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 318 318 1 32 107 (350) (-1) (349)
    (by decide) (by decide) (by decide) (RRow318part1) (by decide)
theorem RRow318 : checkR 318 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow318part0]
  decide
theorem ARow318part1 : blocks rTable aTable 318 286 160 = (175 : Int) := by
  exact blocks_piece rTable aTable 318 286 160 1 319 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 318 285 319 (by decide)) (by decide)
theorem ARow318part0 : blocks rTable aTable 318 318 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 318 318 2 32 160 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow318part1) (by decide)
theorem ARow318 : checkA 318 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (318 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow318part0]
  decide
theorem RRow319part1 : blocks chiPrefix (fun q => (q : Int)) 319 287 107 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 319 287 107 2 320 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 319 285 320 (by decide)) (by decide)
theorem RRow319part0 : blocks chiPrefix (fun q => (q : Int)) 319 319 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 319 319 1 32 107 (351) (-2) (349)
    (by decide) (by decide) (by decide) (RRow319part1) (by decide)
theorem RRow319 : checkR 319 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow319part0]
  decide
theorem ARow319part1 : blocks rTable aTable 319 287 160 = (175 : Int) := by
  exact blocks_piece rTable aTable 319 287 160 1 320 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 319 286 320 (by decide)) (by decide)
theorem ARow319part0 : blocks rTable aTable 319 319 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 319 319 2 32 160 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow319part1) (by decide)
theorem ARow319 : checkA 319 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (319 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow319part0]
  decide
theorem RLow09 : (List.range' 288 32).all checkR = true := by
  change (checkR 288 && checkR 289 && checkR 290 && checkR 291 && checkR 292 && checkR 293 && checkR 294 && checkR 295 && checkR 296 && checkR 297 && checkR 298 && checkR 299 && checkR 300 && checkR 301 && checkR 302 && checkR 303 && checkR 304 && checkR 305 && checkR 306 && checkR 307 && checkR 308 && checkR 309 && checkR 310 && checkR 311 && checkR 312 && checkR 313 && checkR 314 && checkR 315 && checkR 316 && checkR 317 && checkR 318 && checkR 319 && true) = true
  simp only [RRow288, RRow289, RRow290, RRow291, RRow292, RRow293, RRow294, RRow295, RRow296, RRow297, RRow298, RRow299, RRow300, RRow301, RRow302, RRow303, RRow304, RRow305, RRow306, RRow307, RRow308, RRow309, RRow310, RRow311, RRow312, RRow313, RRow314, RRow315, RRow316, RRow317, RRow318, RRow319, Bool.true_and]
theorem ALow09 : (List.range' 288 32).all checkA = true := by
  change (checkA 288 && checkA 289 && checkA 290 && checkA 291 && checkA 292 && checkA 293 && checkA 294 && checkA 295 && checkA 296 && checkA 297 && checkA 298 && checkA 299 && checkA 300 && checkA 301 && checkA 302 && checkA 303 && checkA 304 && checkA 305 && checkA 306 && checkA 307 && checkA 308 && checkA 309 && checkA 310 && checkA 311 && checkA 312 && checkA 313 && checkA 314 && checkA 315 && checkA 316 && checkA 317 && checkA 318 && checkA 319 && true) = true
  simp only [ARow288, ARow289, ARow290, ARow291, ARow292, ARow293, ARow294, ARow295, ARow296, ARow297, ARow298, ARow299, ARow300, ARow301, ARow302, ARow303, ARow304, ARow305, ARow306, ARow307, ARow308, ARow309, ARow310, ARow311, ARow312, ARow313, ARow314, ARow315, ARow316, ARow317, ARow318, ARow319, Bool.true_and]
end SunIdealNumeric

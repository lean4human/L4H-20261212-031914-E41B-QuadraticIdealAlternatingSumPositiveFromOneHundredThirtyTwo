import IdealNumericParts
namespace SunIdealNumeric
theorem RRow320part1 : blocks chiPrefix (fun q => (q : Int)) 320 288 107 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 320 288 107 2 321 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 320 286 321 (by decide)) (by decide)
theorem RRow320part0 : blocks chiPrefix (fun q => (q : Int)) 320 320 1 = (349 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 320 320 1 32 107 (351) (-2) (349)
    (by decide) (by decide) (by decide) (RRow320part1) (by decide)
theorem RRow320 : checkR 320 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow320part0]
  decide
theorem ARow320part1 : blocks rTable aTable 320 288 161 = (175 : Int) := by
  exact blocks_piece rTable aTable 320 288 161 1 321 (175) (0) (175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 320 287 321 (by decide)) (by decide)
theorem ARow320part0 : blocks rTable aTable 320 320 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 320 320 2 32 161 (-152) (175) (23)
    (by decide) (by decide) (by decide) (ARow320part1) (by decide)
theorem ARow320 : checkA 320 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (320 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow320part0]
  decide
theorem RRow321part1 : blocks chiPrefix (fun q => (q : Int)) 321 289 108 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 321 289 108 2 322 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 321 287 322 (by decide)) (by decide)
theorem RRow321part0 : blocks chiPrefix (fun q => (q : Int)) 321 321 1 = (353 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 321 321 1 32 108 (356) (-3) (353)
    (by decide) (by decide) (by decide) (RRow321part1) (by decide)
theorem RRow321 : checkR 321 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow321part0]
  decide
theorem ARow321part1 : blocks rTable aTable 321 289 161 = (179 : Int) := by
  exact blocks_piece rTable aTable 321 289 161 1 322 (179) (0) (179)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 321 288 322 (by decide)) (by decide)
theorem ARow321part0 : blocks rTable aTable 321 321 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 321 321 2 32 161 (-160) (179) (19)
    (by decide) (by decide) (by decide) (ARow321part1) (by decide)
theorem ARow321 : checkA 321 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (321 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow321part0]
  decide
theorem RRow322part1 : blocks chiPrefix (fun q => (q : Int)) 322 290 108 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 322 290 108 2 323 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 322 288 323 (by decide)) (by decide)
theorem RRow322part0 : blocks chiPrefix (fun q => (q : Int)) 322 322 1 = (353 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 322 322 1 32 108 (355) (-2) (353)
    (by decide) (by decide) (by decide) (RRow322part1) (by decide)
theorem RRow322 : checkR 322 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow322part0]
  decide
theorem ARow322part1 : blocks rTable aTable 322 290 162 = (179 : Int) := by
  exact blocks_piece rTable aTable 322 290 162 1 323 (179) (0) (179)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 322 289 323 (by decide)) (by decide)
theorem ARow322part0 : blocks rTable aTable 322 322 2 = (19 : Int) := by
  exact blocks_piece rTable aTable 322 322 2 32 162 (-160) (179) (19)
    (by decide) (by decide) (by decide) (ARow322part1) (by decide)
theorem ARow322 : checkA 322 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (322 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow322part0]
  decide
theorem RRow323part1 : blocks chiPrefix (fun q => (q : Int)) 323 291 108 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 323 291 108 2 324 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 323 289 324 (by decide)) (by decide)
theorem RRow323part0 : blocks chiPrefix (fun q => (q : Int)) 323 323 1 = (357 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 323 323 1 32 108 (358) (-1) (357)
    (by decide) (by decide) (by decide) (RRow323part1) (by decide)
theorem RRow323 : checkR 323 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow323part0]
  decide
theorem ARow323part1 : blocks rTable aTable 323 291 162 = (183 : Int) := by
  exact blocks_piece rTable aTable 323 291 162 1 324 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 323 290 324 (by decide)) (by decide)
theorem ARow323part0 : blocks rTable aTable 323 323 2 = (15 : Int) := by
  exact blocks_piece rTable aTable 323 323 2 32 162 (-168) (183) (15)
    (by decide) (by decide) (by decide) (ARow323part1) (by decide)
theorem ARow323 : checkA 323 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (323 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow323part0]
  decide
theorem RRow324part1 : blocks chiPrefix (fun q => (q : Int)) 324 292 82 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 324 292 82 3 325 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 324 289 325 (by decide)) (by decide)
theorem RRow324part0 : blocks chiPrefix (fun q => (q : Int)) 324 324 1 = (362 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 324 324 1 32 82 (360) (2) (362)
    (by decide) (by decide) (by decide) (RRow324part1) (by decide)
theorem RRow324 : checkR 324 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow324part0]
  decide
theorem ARow324part1 : blocks rTable aTable 324 292 109 = (183 : Int) := by
  exact blocks_piece rTable aTable 324 292 109 2 325 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 324 290 325 (by decide)) (by decide)
theorem ARow324part0 : blocks rTable aTable 324 324 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 324 324 2 32 109 (-170) (183) (13)
    (by decide) (by decide) (by decide) (ARow324part1) (by decide)
theorem ARow324 : checkA 324 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (324 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow324part0]
  decide
theorem RRow325part1 : blocks chiPrefix (fun q => (q : Int)) 325 293 82 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 325 293 82 3 326 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 325 290 326 (by decide)) (by decide)
theorem RRow325part0 : blocks chiPrefix (fun q => (q : Int)) 325 325 1 = (362 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 325 325 1 32 82 (361) (1) (362)
    (by decide) (by decide) (by decide) (RRow325part1) (by decide)
theorem RRow325 : checkR 325 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow325part0]
  decide
theorem ARow325part1 : blocks rTable aTable 325 293 109 = (183 : Int) := by
  exact blocks_piece rTable aTable 325 293 109 2 326 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 325 291 326 (by decide)) (by decide)
theorem ARow325part0 : blocks rTable aTable 325 325 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 325 325 2 32 109 (-170) (183) (13)
    (by decide) (by decide) (by decide) (ARow325part1) (by decide)
theorem ARow325 : checkA 325 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (325 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow325part0]
  decide
theorem RRow326part1 : blocks chiPrefix (fun q => (q : Int)) 326 294 82 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 326 294 82 3 327 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 326 291 327 (by decide)) (by decide)
theorem RRow326part0 : blocks chiPrefix (fun q => (q : Int)) 326 326 1 = (364 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 326 326 1 32 82 (362) (2) (364)
    (by decide) (by decide) (by decide) (RRow326part1) (by decide)
theorem RRow326 : checkR 326 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow326part0]
  decide
theorem ARow326part1 : blocks rTable aTable 326 294 109 = (183 : Int) := by
  exact blocks_piece rTable aTable 326 294 109 2 327 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 326 292 327 (by decide)) (by decide)
theorem ARow326part0 : blocks rTable aTable 326 326 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 326 326 2 32 109 (-172) (183) (11)
    (by decide) (by decide) (by decide) (ARow326part1) (by decide)
theorem ARow326 : checkA 326 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (326 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow326part0]
  decide
theorem RRow327part1 : blocks chiPrefix (fun q => (q : Int)) 327 295 82 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 327 295 82 3 328 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 327 292 328 (by decide)) (by decide)
theorem RRow327part0 : blocks chiPrefix (fun q => (q : Int)) 327 327 1 = (364 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 327 327 1 32 82 (364) (0) (364)
    (by decide) (by decide) (by decide) (RRow327part1) (by decide)
theorem RRow327 : checkR 327 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow327part0]
  decide
theorem ARow327part1 : blocks rTable aTable 327 295 110 = (183 : Int) := by
  exact blocks_piece rTable aTable 327 295 110 2 328 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 327 293 328 (by decide)) (by decide)
theorem ARow327part0 : blocks rTable aTable 327 327 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 327 327 2 32 110 (-172) (183) (11)
    (by decide) (by decide) (by decide) (ARow327part1) (by decide)
theorem ARow327 : checkA 327 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (327 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow327part0]
  decide
theorem RRow328part1 : blocks chiPrefix (fun q => (q : Int)) 328 296 83 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 328 296 83 3 329 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 328 293 329 (by decide)) (by decide)
theorem RRow328part0 : blocks chiPrefix (fun q => (q : Int)) 328 328 1 = (366 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 328 328 1 32 83 (366) (0) (366)
    (by decide) (by decide) (by decide) (RRow328part1) (by decide)
theorem RRow328 : checkR 328 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow328part0]
  decide
theorem ARow328part1 : blocks rTable aTable 328 296 110 = (183 : Int) := by
  exact blocks_piece rTable aTable 328 296 110 2 329 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 328 294 329 (by decide)) (by decide)
theorem ARow328part0 : blocks rTable aTable 328 328 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 328 328 2 32 110 (-174) (183) (9)
    (by decide) (by decide) (by decide) (ARow328part1) (by decide)
theorem ARow328 : checkA 328 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (328 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow328part0]
  decide
theorem RRow329part1 : blocks chiPrefix (fun q => (q : Int)) 329 297 83 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 329 297 83 3 330 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 329 294 330 (by decide)) (by decide)
theorem RRow329part0 : blocks chiPrefix (fun q => (q : Int)) 329 329 1 = (366 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 329 329 1 32 83 (365) (1) (366)
    (by decide) (by decide) (by decide) (RRow329part1) (by decide)
theorem RRow329 : checkR 329 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow329part0]
  decide
theorem ARow329part1 : blocks rTable aTable 329 297 110 = (183 : Int) := by
  exact blocks_piece rTable aTable 329 297 110 2 330 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 329 295 330 (by decide)) (by decide)
theorem ARow329part0 : blocks rTable aTable 329 329 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 329 329 2 32 110 (-174) (183) (9)
    (by decide) (by decide) (by decide) (ARow329part1) (by decide)
theorem ARow329 : checkA 329 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (329 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow329part0]
  decide
theorem RRow330part1 : blocks chiPrefix (fun q => (q : Int)) 330 298 83 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 330 298 83 3 331 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 330 295 331 (by decide)) (by decide)
theorem RRow330part0 : blocks chiPrefix (fun q => (q : Int)) 330 330 1 = (366 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 330 330 1 32 83 (366) (0) (366)
    (by decide) (by decide) (by decide) (RRow330part1) (by decide)
theorem RRow330 : checkR 330 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow330part0]
  decide
theorem ARow330part1 : blocks rTable aTable 330 298 111 = (183 : Int) := by
  exact blocks_piece rTable aTable 330 298 111 2 331 (183) (0) (183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 330 296 331 (by decide)) (by decide)
theorem ARow330part0 : blocks rTable aTable 330 330 2 = (9 : Int) := by
  exact blocks_piece rTable aTable 330 330 2 32 111 (-174) (183) (9)
    (by decide) (by decide) (by decide) (ARow330part1) (by decide)
theorem ARow330 : checkA 330 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (330 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow330part0]
  decide
theorem RRow331part1 : blocks chiPrefix (fun q => (q : Int)) 331 299 83 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 331 299 83 3 332 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 331 296 332 (by decide)) (by decide)
theorem RRow331part0 : blocks chiPrefix (fun q => (q : Int)) 331 331 1 = (368 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 331 331 1 32 83 (367) (1) (368)
    (by decide) (by decide) (by decide) (RRow331part1) (by decide)
theorem RRow331 : checkR 331 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow331part0]
  decide
theorem ARow331part1 : blocks rTable aTable 331 299 111 = (185 : Int) := by
  exact blocks_piece rTable aTable 331 299 111 2 332 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 331 297 332 (by decide)) (by decide)
theorem ARow331part0 : blocks rTable aTable 331 331 2 = (11 : Int) := by
  exact blocks_piece rTable aTable 331 331 2 32 111 (-174) (185) (11)
    (by decide) (by decide) (by decide) (ARow331part1) (by decide)
theorem ARow331 : checkA 331 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (331 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow331part0]
  decide
theorem RRow332part1 : blocks chiPrefix (fun q => (q : Int)) 332 300 84 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 332 300 84 3 333 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 332 297 333 (by decide)) (by decide)
theorem RRow332part0 : blocks chiPrefix (fun q => (q : Int)) 332 332 1 = (370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 332 332 1 32 84 (372) (-2) (370)
    (by decide) (by decide) (by decide) (RRow332part1) (by decide)
theorem RRow332 : checkR 332 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow332part0]
  decide
theorem ARow332part1 : blocks rTable aTable 332 300 111 = (185 : Int) := by
  exact blocks_piece rTable aTable 332 300 111 2 333 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 332 298 333 (by decide)) (by decide)
theorem ARow332part0 : blocks rTable aTable 332 332 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 332 332 2 32 111 (-172) (185) (13)
    (by decide) (by decide) (by decide) (ARow332part1) (by decide)
theorem ARow332 : checkA 332 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (332 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow332part0]
  decide
theorem RRow333part1 : blocks chiPrefix (fun q => (q : Int)) 333 301 84 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 333 301 84 3 334 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 333 298 334 (by decide)) (by decide)
theorem RRow333part0 : blocks chiPrefix (fun q => (q : Int)) 333 333 1 = (370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 333 333 1 32 84 (374) (-4) (370)
    (by decide) (by decide) (by decide) (RRow333part1) (by decide)
theorem RRow333 : checkR 333 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow333part0]
  decide
theorem ARow333part1 : blocks rTable aTable 333 301 112 = (185 : Int) := by
  exact blocks_piece rTable aTable 333 301 112 2 334 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 333 299 334 (by decide)) (by decide)
theorem ARow333part0 : blocks rTable aTable 333 333 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 333 333 2 32 112 (-172) (185) (13)
    (by decide) (by decide) (by decide) (ARow333part1) (by decide)
theorem ARow333 : checkA 333 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (333 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow333part0]
  decide
theorem RRow334part1 : blocks chiPrefix (fun q => (q : Int)) 334 302 84 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 334 302 84 3 335 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 334 299 335 (by decide)) (by decide)
theorem RRow334part0 : blocks chiPrefix (fun q => (q : Int)) 334 334 1 = (370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 334 334 1 32 84 (375) (-5) (370)
    (by decide) (by decide) (by decide) (RRow334part1) (by decide)
theorem RRow334 : checkR 334 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow334part0]
  decide
theorem ARow334part1 : blocks rTable aTable 334 302 112 = (185 : Int) := by
  exact blocks_piece rTable aTable 334 302 112 2 335 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 334 300 335 (by decide)) (by decide)
theorem ARow334part0 : blocks rTable aTable 334 334 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 334 334 2 32 112 (-172) (185) (13)
    (by decide) (by decide) (by decide) (ARow334part1) (by decide)
theorem ARow334 : checkA 334 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (334 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow334part0]
  decide
theorem RRow335part1 : blocks chiPrefix (fun q => (q : Int)) 335 303 84 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 335 303 84 3 336 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 335 300 336 (by decide)) (by decide)
theorem RRow335part0 : blocks chiPrefix (fun q => (q : Int)) 335 335 1 = (370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 335 335 1 32 84 (376) (-6) (370)
    (by decide) (by decide) (by decide) (RRow335part1) (by decide)
theorem RRow335 : checkR 335 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow335part0]
  decide
theorem ARow335part1 : blocks rTable aTable 335 303 112 = (185 : Int) := by
  exact blocks_piece rTable aTable 335 303 112 2 336 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 335 301 336 (by decide)) (by decide)
theorem ARow335part0 : blocks rTable aTable 335 335 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 335 335 2 32 112 (-172) (185) (13)
    (by decide) (by decide) (by decide) (ARow335part1) (by decide)
theorem ARow335 : checkA 335 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (335 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow335part0]
  decide
theorem RRow336part1 : blocks chiPrefix (fun q => (q : Int)) 336 304 85 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 336 304 85 3 337 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 336 301 337 (by decide)) (by decide)
theorem RRow336part0 : blocks chiPrefix (fun q => (q : Int)) 336 336 1 = (370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 336 336 1 32 85 (376) (-6) (370)
    (by decide) (by decide) (by decide) (RRow336part1) (by decide)
theorem RRow336 : checkR 336 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow336part0]
  decide
theorem ARow336part1 : blocks rTable aTable 336 304 113 = (185 : Int) := by
  exact blocks_piece rTable aTable 336 304 113 2 337 (185) (0) (185)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 336 302 337 (by decide)) (by decide)
theorem ARow336part0 : blocks rTable aTable 336 336 2 = (13 : Int) := by
  exact blocks_piece rTable aTable 336 336 2 32 113 (-172) (185) (13)
    (by decide) (by decide) (by decide) (ARow336part1) (by decide)
theorem ARow336 : checkA 336 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (336 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow336part0]
  decide
theorem RRow337part1 : blocks chiPrefix (fun q => (q : Int)) 337 305 85 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 337 305 85 3 338 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 337 302 338 (by decide)) (by decide)
theorem RRow337part0 : blocks chiPrefix (fun q => (q : Int)) 337 337 1 = (372 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 337 337 1 32 85 (377) (-5) (372)
    (by decide) (by decide) (by decide) (RRow337part1) (by decide)
theorem RRow337 : checkR 337 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow337part0]
  decide
theorem ARow337part1 : blocks rTable aTable 337 305 113 = (187 : Int) := by
  exact blocks_piece rTable aTable 337 305 113 2 338 (187) (0) (187)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 337 303 338 (by decide)) (by decide)
theorem ARow337part0 : blocks rTable aTable 337 337 2 = (15 : Int) := by
  exact blocks_piece rTable aTable 337 337 2 32 113 (-172) (187) (15)
    (by decide) (by decide) (by decide) (ARow337part1) (by decide)
theorem ARow337 : checkA 337 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (337 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow337part0]
  decide
theorem RRow338part1 : blocks chiPrefix (fun q => (q : Int)) 338 306 85 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 338 306 85 3 339 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 338 303 339 (by decide)) (by decide)
theorem RRow338part0 : blocks chiPrefix (fun q => (q : Int)) 338 338 1 = (373 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 338 338 1 32 85 (377) (-4) (373)
    (by decide) (by decide) (by decide) (RRow338part1) (by decide)
theorem RRow338 : checkR 338 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow338part0]
  decide
theorem ARow338part1 : blocks rTable aTable 338 306 113 = (187 : Int) := by
  exact blocks_piece rTable aTable 338 306 113 2 339 (187) (0) (187)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 338 304 339 (by decide)) (by decide)
theorem ARow338part0 : blocks rTable aTable 338 338 2 = (14 : Int) := by
  exact blocks_piece rTable aTable 338 338 2 32 113 (-173) (187) (14)
    (by decide) (by decide) (by decide) (ARow338part1) (by decide)
theorem ARow338 : checkA 338 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (338 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow338part0]
  decide
theorem RRow339part1 : blocks chiPrefix (fun q => (q : Int)) 339 307 85 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 339 307 85 3 340 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 339 304 340 (by decide)) (by decide)
theorem RRow339part0 : blocks chiPrefix (fun q => (q : Int)) 339 339 1 = (377 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 339 339 1 32 85 (379) (-2) (377)
    (by decide) (by decide) (by decide) (RRow339part1) (by decide)
theorem RRow339 : checkR 339 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow339part0]
  decide
theorem ARow339part1 : blocks rTable aTable 339 307 114 = (191 : Int) := by
  exact blocks_piece rTable aTable 339 307 114 2 340 (191) (0) (191)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 339 305 340 (by decide)) (by decide)
theorem ARow339part0 : blocks rTable aTable 339 339 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 339 339 2 32 114 (-181) (191) (10)
    (by decide) (by decide) (by decide) (ARow339part1) (by decide)
theorem ARow339 : checkA 339 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (339 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow339part0]
  decide
theorem RRow340part1 : blocks chiPrefix (fun q => (q : Int)) 340 308 86 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 340 308 86 3 341 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 340 305 341 (by decide)) (by decide)
theorem RRow340part0 : blocks chiPrefix (fun q => (q : Int)) 340 340 1 = (377 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 340 340 1 32 86 (376) (1) (377)
    (by decide) (by decide) (by decide) (RRow340part1) (by decide)
theorem RRow340 : checkR 340 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow340part0]
  decide
theorem ARow340part1 : blocks rTable aTable 340 308 114 = (191 : Int) := by
  exact blocks_piece rTable aTable 340 308 114 2 341 (191) (0) (191)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 340 306 341 (by decide)) (by decide)
theorem ARow340part0 : blocks rTable aTable 340 340 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 340 340 2 32 114 (-181) (191) (10)
    (by decide) (by decide) (by decide) (ARow340part1) (by decide)
theorem ARow340 : checkA 340 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (340 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow340part0]
  decide
theorem RRow341part1 : blocks chiPrefix (fun q => (q : Int)) 341 309 86 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 341 309 86 3 342 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 341 306 342 (by decide)) (by decide)
theorem RRow341part0 : blocks chiPrefix (fun q => (q : Int)) 341 341 1 = (377 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 341 341 1 32 86 (377) (0) (377)
    (by decide) (by decide) (by decide) (RRow341part1) (by decide)
theorem RRow341 : checkR 341 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow341part0]
  decide
theorem ARow341part1 : blocks rTable aTable 341 309 114 = (191 : Int) := by
  exact blocks_piece rTable aTable 341 309 114 2 342 (191) (0) (191)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 341 307 342 (by decide)) (by decide)
theorem ARow341part0 : blocks rTable aTable 341 341 2 = (10 : Int) := by
  exact blocks_piece rTable aTable 341 341 2 32 114 (-181) (191) (10)
    (by decide) (by decide) (by decide) (ARow341part1) (by decide)
theorem ARow341 : checkA 341 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (341 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow341part0]
  decide
theorem RRow342part1 : blocks chiPrefix (fun q => (q : Int)) 342 310 69 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 342 310 69 4 343 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 342 306 343 (by decide)) (by decide)
theorem RRow342part0 : blocks chiPrefix (fun q => (q : Int)) 342 342 1 = (383 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 342 342 1 32 69 (386) (-3) (383)
    (by decide) (by decide) (by decide) (RRow342part1) (by decide)
theorem RRow342 : checkR 342 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow342part0]
  decide
theorem ARow342part1 : blocks rTable aTable 342 310 86 = (123 : Int) := by
  exact blocks_piece rTable aTable 342 310 86 3 343 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 342 307 343 (by decide)) (by decide)
theorem ARow342part0 : blocks rTable aTable 342 342 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 342 342 2 32 86 (-119) (123) (4)
    (by decide) (by decide) (by decide) (ARow342part1) (by decide)
theorem ARow342 : checkA 342 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (342 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow342part0]
  decide
theorem RRow343part1 : blocks chiPrefix (fun q => (q : Int)) 343 311 69 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 343 311 69 4 344 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 343 307 344 (by decide)) (by decide)
theorem RRow343part0 : blocks chiPrefix (fun q => (q : Int)) 343 343 1 = (383 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 343 343 1 32 69 (387) (-4) (383)
    (by decide) (by decide) (by decide) (RRow343part1) (by decide)
theorem RRow343 : checkR 343 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow343part0]
  decide
theorem ARow343part1 : blocks rTable aTable 343 311 86 = (123 : Int) := by
  exact blocks_piece rTable aTable 343 311 86 3 344 (123) (0) (123)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 343 308 344 (by decide)) (by decide)
theorem ARow343part0 : blocks rTable aTable 343 343 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 343 343 2 32 86 (-119) (123) (4)
    (by decide) (by decide) (by decide) (ARow343part1) (by decide)
theorem ARow343 : checkA 343 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (343 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow343part0]
  decide
theorem RRow344part1 : blocks chiPrefix (fun q => (q : Int)) 344 312 69 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 344 312 69 4 345 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 344 308 345 (by decide)) (by decide)
theorem RRow344part0 : blocks chiPrefix (fun q => (q : Int)) 344 344 1 = (385 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 344 344 1 32 69 (389) (-4) (385)
    (by decide) (by decide) (by decide) (RRow344part1) (by decide)
theorem RRow344 : checkR 344 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow344part0]
  decide
theorem ARow344part1 : blocks rTable aTable 344 312 87 = (127 : Int) := by
  exact blocks_piece rTable aTable 344 312 87 3 345 (127) (0) (127)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 344 309 345 (by decide)) (by decide)
theorem ARow344part0 : blocks rTable aTable 344 344 2 = (2 : Int) := by
  exact blocks_piece rTable aTable 344 344 2 32 87 (-125) (127) (2)
    (by decide) (by decide) (by decide) (ARow344part1) (by decide)
theorem ARow344 : checkA 344 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (344 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow344part0]
  decide
theorem RRow345part1 : blocks chiPrefix (fun q => (q : Int)) 345 313 70 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 345 313 70 4 346 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 345 309 346 (by decide)) (by decide)
theorem RRow345part0 : blocks chiPrefix (fun q => (q : Int)) 345 345 1 = (385 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 345 345 1 32 70 (383) (2) (385)
    (by decide) (by decide) (by decide) (RRow345part1) (by decide)
theorem RRow345 : checkR 345 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow345part0]
  decide
theorem ARow345part1 : blocks rTable aTable 345 313 87 = (127 : Int) := by
  exact blocks_piece rTable aTable 345 313 87 3 346 (127) (0) (127)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 345 310 346 (by decide)) (by decide)
theorem ARow345part0 : blocks rTable aTable 345 345 2 = (2 : Int) := by
  exact blocks_piece rTable aTable 345 345 2 32 87 (-125) (127) (2)
    (by decide) (by decide) (by decide) (ARow345part1) (by decide)
theorem ARow345 : checkA 345 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (345 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow345part0]
  decide
theorem RRow346part1 : blocks chiPrefix (fun q => (q : Int)) 346 314 70 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 346 314 70 4 347 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 346 310 347 (by decide)) (by decide)
theorem RRow346part0 : blocks chiPrefix (fun q => (q : Int)) 346 346 1 = (385 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 346 346 1 32 70 (384) (1) (385)
    (by decide) (by decide) (by decide) (RRow346part1) (by decide)
theorem RRow346 : checkR 346 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow346part0]
  decide
theorem ARow346part1 : blocks rTable aTable 346 314 87 = (127 : Int) := by
  exact blocks_piece rTable aTable 346 314 87 3 347 (127) (0) (127)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 346 311 347 (by decide)) (by decide)
theorem ARow346part0 : blocks rTable aTable 346 346 2 = (2 : Int) := by
  exact blocks_piece rTable aTable 346 346 2 32 87 (-125) (127) (2)
    (by decide) (by decide) (by decide) (ARow346part1) (by decide)
theorem ARow346 : checkA 346 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (346 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow346part0]
  decide
theorem RRow347part1 : blocks chiPrefix (fun q => (q : Int)) 347 315 70 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 347 315 70 4 348 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 347 311 348 (by decide)) (by decide)
theorem RRow347part0 : blocks chiPrefix (fun q => (q : Int)) 347 347 1 = (387 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 347 347 1 32 70 (385) (2) (387)
    (by decide) (by decide) (by decide) (RRow347part1) (by decide)
theorem RRow347 : checkR 347 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow347part0]
  decide
theorem ARow347part1 : blocks rTable aTable 347 315 87 = (129 : Int) := by
  exact blocks_piece rTable aTable 347 315 87 3 348 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 347 312 348 (by decide)) (by decide)
theorem ARow347part0 : blocks rTable aTable 347 347 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 347 347 2 32 87 (-125) (129) (4)
    (by decide) (by decide) (by decide) (ARow347part1) (by decide)
theorem ARow347 : checkA 347 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (347 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow347part0]
  decide
theorem RRow348part1 : blocks chiPrefix (fun q => (q : Int)) 348 316 70 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 348 316 70 4 349 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 348 312 349 (by decide)) (by decide)
theorem RRow348part0 : blocks chiPrefix (fun q => (q : Int)) 348 348 1 = (387 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 348 348 1 32 70 (386) (1) (387)
    (by decide) (by decide) (by decide) (RRow348part1) (by decide)
theorem RRow348 : checkR 348 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow348part0]
  decide
theorem ARow348part1 : blocks rTable aTable 348 316 88 = (129 : Int) := by
  exact blocks_piece rTable aTable 348 316 88 3 349 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 348 313 349 (by decide)) (by decide)
theorem ARow348part0 : blocks rTable aTable 348 348 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 348 348 2 32 88 (-125) (129) (4)
    (by decide) (by decide) (by decide) (ARow348part1) (by decide)
theorem ARow348 : checkA 348 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (348 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow348part0]
  decide
theorem RRow349part1 : blocks chiPrefix (fun q => (q : Int)) 349 317 70 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 349 317 70 4 350 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 349 313 350 (by decide)) (by decide)
theorem RRow349part0 : blocks chiPrefix (fun q => (q : Int)) 349 349 1 = (387 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 349 349 1 32 70 (387) (0) (387)
    (by decide) (by decide) (by decide) (RRow349part1) (by decide)
theorem RRow349 : checkR 349 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow349part0]
  decide
theorem ARow349part1 : blocks rTable aTable 349 317 88 = (129 : Int) := by
  exact blocks_piece rTable aTable 349 317 88 3 350 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 349 314 350 (by decide)) (by decide)
theorem ARow349part0 : blocks rTable aTable 349 349 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 349 349 2 32 88 (-125) (129) (4)
    (by decide) (by decide) (by decide) (ARow349part1) (by decide)
theorem ARow349 : checkA 349 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (349 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow349part0]
  decide
theorem RRow350part1 : blocks chiPrefix (fun q => (q : Int)) 350 318 71 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 350 318 71 4 351 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 350 314 351 (by decide)) (by decide)
theorem RRow350part0 : blocks chiPrefix (fun q => (q : Int)) 350 350 1 = (387 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 350 350 1 32 71 (388) (-1) (387)
    (by decide) (by decide) (by decide) (RRow350part1) (by decide)
theorem RRow350 : checkR 350 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow350part0]
  decide
theorem ARow350part1 : blocks rTable aTable 350 318 88 = (129 : Int) := by
  exact blocks_piece rTable aTable 350 318 88 3 351 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 350 315 351 (by decide)) (by decide)
theorem ARow350part0 : blocks rTable aTable 350 350 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 350 350 2 32 88 (-125) (129) (4)
    (by decide) (by decide) (by decide) (ARow350part1) (by decide)
theorem ARow350 : checkA 350 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (350 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow350part0]
  decide
theorem RRow351part1 : blocks chiPrefix (fun q => (q : Int)) 351 319 71 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 351 319 71 4 352 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 351 315 352 (by decide)) (by decide)
theorem RRow351part0 : blocks chiPrefix (fun q => (q : Int)) 351 351 1 = (387 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 351 351 1 32 71 (390) (-3) (387)
    (by decide) (by decide) (by decide) (RRow351part1) (by decide)
theorem RRow351 : checkR 351 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow351part0]
  decide
theorem ARow351part1 : blocks rTable aTable 351 319 88 = (129 : Int) := by
  exact blocks_piece rTable aTable 351 319 88 3 352 (129) (0) (129)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 351 316 352 (by decide)) (by decide)
theorem ARow351part0 : blocks rTable aTable 351 351 2 = (4 : Int) := by
  exact blocks_piece rTable aTable 351 351 2 32 88 (-125) (129) (4)
    (by decide) (by decide) (by decide) (ARow351part1) (by decide)
theorem ARow351 : checkA 351 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (351 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow351part0]
  decide
theorem RLow10 : (List.range' 320 32).all checkR = true := by
  change (checkR 320 && checkR 321 && checkR 322 && checkR 323 && checkR 324 && checkR 325 && checkR 326 && checkR 327 && checkR 328 && checkR 329 && checkR 330 && checkR 331 && checkR 332 && checkR 333 && checkR 334 && checkR 335 && checkR 336 && checkR 337 && checkR 338 && checkR 339 && checkR 340 && checkR 341 && checkR 342 && checkR 343 && checkR 344 && checkR 345 && checkR 346 && checkR 347 && checkR 348 && checkR 349 && checkR 350 && checkR 351 && true) = true
  simp only [RRow320, RRow321, RRow322, RRow323, RRow324, RRow325, RRow326, RRow327, RRow328, RRow329, RRow330, RRow331, RRow332, RRow333, RRow334, RRow335, RRow336, RRow337, RRow338, RRow339, RRow340, RRow341, RRow342, RRow343, RRow344, RRow345, RRow346, RRow347, RRow348, RRow349, RRow350, RRow351, Bool.true_and]
theorem ALow10 : (List.range' 320 32).all checkA = true := by
  change (checkA 320 && checkA 321 && checkA 322 && checkA 323 && checkA 324 && checkA 325 && checkA 326 && checkA 327 && checkA 328 && checkA 329 && checkA 330 && checkA 331 && checkA 332 && checkA 333 && checkA 334 && checkA 335 && checkA 336 && checkA 337 && checkA 338 && checkA 339 && checkA 340 && checkA 341 && checkA 342 && checkA 343 && checkA 344 && checkA 345 && checkA 346 && checkA 347 && checkA 348 && checkA 349 && checkA 350 && checkA 351 && true) = true
  simp only [ARow320, ARow321, ARow322, ARow323, ARow324, ARow325, ARow326, ARow327, ARow328, ARow329, ARow330, ARow331, ARow332, ARow333, ARow334, ARow335, ARow336, ARow337, ARow338, ARow339, ARow340, ARow341, ARow342, ARow343, ARow344, ARow345, ARow346, ARow347, ARow348, ARow349, ARow350, ARow351, Bool.true_and]
end SunIdealNumeric

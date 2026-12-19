import IdealNumericParts
namespace SunIdealNumeric
theorem RRow9622part6 : blocks chiPrefix (fun q => (q : Int)) 9622 9430 2406 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9430 2406 3 9623 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9622 9427 9623 (by decide)) (by decide)
theorem RRow9622part5 : blocks chiPrefix (fun q => (q : Int)) 9622 9462 268 = (-32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9462 268 32 2406 (-32) (0) (-32)
    (by decide) (by decide) (by decide) (RRow9622part6) (by decide)
theorem RRow9622part4 : blocks chiPrefix (fun q => (q : Int)) 9622 9494 142 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9494 142 32 268 (36) (-32) (4)
    (by decide) (by decide) (by decide) (RRow9622part5) (by decide)
theorem RRow9622part3 : blocks chiPrefix (fun q => (q : Int)) 9622 9526 97 = (105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9526 97 32 142 (101) (4) (105)
    (by decide) (by decide) (by decide) (RRow9622part4) (by decide)
theorem RRow9622part2 : blocks chiPrefix (fun q => (q : Int)) 9622 9558 65 = (155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9558 65 32 97 (50) (105) (155)
    (by decide) (by decide) (by decide) (RRow9622part3) (by decide)
theorem RRow9622part1 : blocks chiPrefix (fun q => (q : Int)) 9622 9590 33 = (305 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9590 33 32 65 (150) (155) (305)
    (by decide) (by decide) (by decide) (RRow9622part2) (by decide)
theorem RRow9622part0 : blocks chiPrefix (fun q => (q : Int)) 9622 9622 1 = (10693 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9622 9622 1 32 33 (10388) (305) (10693)
    (by decide) (by decide) (by decide) (RRow9622part1) (by decide)
theorem RRow9622 : checkR 9622 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9622part0]
  decide
theorem ARow9622part6 : blocks rTable aTable 9622 9430 3208 = (5351 : Int) := by
  exact blocks_piece rTable aTable 9622 9430 3208 2 9623 (5351) (0) (5351)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9622 9428 9623 (by decide)) (by decide)
theorem ARow9622part5 : blocks rTable aTable 9622 9462 275 = (1807 : Int) := by
  exact blocks_piece rTable aTable 9622 9462 275 32 3208 (-3544) (5351) (1807)
    (by decide) (by decide) (by decide) (ARow9622part6) (by decide)
theorem ARow9622part4 : blocks rTable aTable 9622 9494 144 = (1797 : Int) := by
  exact blocks_piece rTable aTable 9622 9494 144 32 275 (-10) (1807) (1797)
    (by decide) (by decide) (by decide) (ARow9622part5) (by decide)
theorem ARow9622part3 : blocks rTable aTable 9622 9526 98 = (1600 : Int) := by
  exact blocks_piece rTable aTable 9622 9526 98 32 144 (-197) (1797) (1600)
    (by decide) (by decide) (by decide) (ARow9622part4) (by decide)
theorem ARow9622part2 : blocks rTable aTable 9622 9558 66 = (1104 : Int) := by
  exact blocks_piece rTable aTable 9622 9558 66 32 98 (-496) (1600) (1104)
    (by decide) (by decide) (by decide) (ARow9622part3) (by decide)
theorem ARow9622part1 : blocks rTable aTable 9622 9590 34 = (726 : Int) := by
  exact blocks_piece rTable aTable 9622 9590 34 32 66 (-378) (1104) (726)
    (by decide) (by decide) (by decide) (ARow9622part2) (by decide)
theorem ARow9622part0 : blocks rTable aTable 9622 9622 2 = (195 : Int) := by
  exact blocks_piece rTable aTable 9622 9622 2 32 34 (-531) (726) (195)
    (by decide) (by decide) (by decide) (ARow9622part1) (by decide)
theorem ARow9622 : checkA 9622 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9622 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9622part0]
  decide
theorem RRow9505part6 : blocks chiPrefix (fun q => (q : Int)) 9505 9313 4753 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9313 4753 1 9506 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9505 9312 9506 (by decide)) (by decide)
theorem RRow9505part5 : blocks chiPrefix (fun q => (q : Int)) 9505 9345 280 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9345 280 32 4753 (28) (1) (29)
    (by decide) (by decide) (by decide) (RRow9505part6) (by decide)
theorem RRow9505part4 : blocks chiPrefix (fun q => (q : Int)) 9505 9377 145 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9377 145 32 280 (32) (29) (61)
    (by decide) (by decide) (by decide) (RRow9505part5) (by decide)
theorem RRow9505part3 : blocks chiPrefix (fun q => (q : Int)) 9505 9409 97 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9409 97 32 145 (32) (61) (93)
    (by decide) (by decide) (by decide) (RRow9505part4) (by decide)
theorem RRow9505part2 : blocks chiPrefix (fun q => (q : Int)) 9505 9441 65 = (142 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9441 65 32 97 (49) (93) (142)
    (by decide) (by decide) (by decide) (RRow9505part3) (by decide)
theorem RRow9505part1 : blocks chiPrefix (fun q => (q : Int)) 9505 9473 33 = (291 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9473 33 32 65 (149) (142) (291)
    (by decide) (by decide) (by decide) (RRow9505part2) (by decide)
theorem RRow9505part0 : blocks chiPrefix (fun q => (q : Int)) 9505 9505 1 = (10555 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9505 9505 1 32 33 (10264) (291) (10555)
    (by decide) (by decide) (by decide) (RRow9505part1) (by decide)
theorem RRow9505 : checkR 9505 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9505part0]
  decide
theorem ARow9505part5 : blocks rTable aTable 9505 9345 289 = (1857 : Int) := by
  exact blocks_piece rTable aTable 9505 9345 289 32 9506 (1857) (0) (1857)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9505 9313 9506 (by decide)) (by decide)
theorem ARow9505part4 : blocks rTable aTable 9505 9377 147 = (1750 : Int) := by
  exact blocks_piece rTable aTable 9505 9377 147 32 289 (-107) (1857) (1750)
    (by decide) (by decide) (by decide) (ARow9505part5) (by decide)
theorem ARow9505part3 : blocks rTable aTable 9505 9409 98 = (1581 : Int) := by
  exact blocks_piece rTable aTable 9505 9409 98 32 147 (-169) (1750) (1581)
    (by decide) (by decide) (by decide) (ARow9505part4) (by decide)
theorem ARow9505part2 : blocks rTable aTable 9505 9441 66 = (1105 : Int) := by
  exact blocks_piece rTable aTable 9505 9441 66 32 98 (-476) (1581) (1105)
    (by decide) (by decide) (by decide) (ARow9505part3) (by decide)
theorem ARow9505part1 : blocks rTable aTable 9505 9473 34 = (706 : Int) := by
  exact blocks_piece rTable aTable 9505 9473 34 32 66 (-399) (1105) (706)
    (by decide) (by decide) (by decide) (ARow9505part2) (by decide)
theorem ARow9505part0 : blocks rTable aTable 9505 9505 2 = (248 : Int) := by
  exact blocks_piece rTable aTable 9505 9505 2 32 34 (-458) (706) (248)
    (by decide) (by decide) (by decide) (ARow9505part1) (by decide)
theorem ARow9505 : checkA 9505 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9505 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9505part0]
  decide
theorem RRow9390part5 : blocks chiPrefix (fun q => (q : Int)) 9390 9230 285 = (-34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9390 9230 285 32 9391 (-34) (0) (-34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9390 9198 9391 (by decide)) (by decide)
theorem RRow9390part4 : blocks chiPrefix (fun q => (q : Int)) 9390 9262 145 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9390 9262 145 32 285 (96) (-34) (62)
    (by decide) (by decide) (by decide) (RRow9390part5) (by decide)
theorem RRow9390part3 : blocks chiPrefix (fun q => (q : Int)) 9390 9294 97 = (94 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9390 9294 97 32 145 (32) (62) (94)
    (by decide) (by decide) (by decide) (RRow9390part4) (by decide)
theorem RRow9390part2 : blocks chiPrefix (fun q => (q : Int)) 9390 9326 65 = (145 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9390 9326 65 32 97 (51) (94) (145)
    (by decide) (by decide) (by decide) (RRow9390part3) (by decide)
theorem RRow9390part1 : blocks chiPrefix (fun q => (q : Int)) 9390 9358 33 = (293 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9390 9358 33 32 65 (148) (145) (293)
    (by decide) (by decide) (by decide) (RRow9390part2) (by decide)
theorem RRow9390part0 : blocks chiPrefix (fun q => (q : Int)) 9390 9390 1 = (10430 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9390 9390 1 32 33 (10137) (293) (10430)
    (by decide) (by decide) (by decide) (RRow9390part1) (by decide)
theorem RRow9390 : checkR 9390 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9390part0]
  decide
theorem ARow9390part5 : blocks rTable aTable 9390 9230 294 = (1921 : Int) := by
  exact blocks_piece rTable aTable 9390 9230 294 31 9391 (1921) (0) (1921)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9390 9199 9391 (by decide)) (by decide)
theorem ARow9390part4 : blocks rTable aTable 9390 9262 147 = (1711 : Int) := by
  exact blocks_piece rTable aTable 9390 9262 147 32 294 (-210) (1921) (1711)
    (by decide) (by decide) (by decide) (ARow9390part5) (by decide)
theorem ARow9390part3 : blocks rTable aTable 9390 9294 98 = (1566 : Int) := by
  exact blocks_piece rTable aTable 9390 9294 98 32 147 (-145) (1711) (1566)
    (by decide) (by decide) (by decide) (ARow9390part4) (by decide)
theorem ARow9390part2 : blocks rTable aTable 9390 9326 66 = (1102 : Int) := by
  exact blocks_piece rTable aTable 9390 9326 66 32 98 (-464) (1566) (1102)
    (by decide) (by decide) (by decide) (ARow9390part3) (by decide)
theorem ARow9390part1 : blocks rTable aTable 9390 9358 34 = (669 : Int) := by
  exact blocks_piece rTable aTable 9390 9358 34 32 66 (-433) (1102) (669)
    (by decide) (by decide) (by decide) (ARow9390part2) (by decide)
theorem ARow9390part0 : blocks rTable aTable 9390 9390 2 = (251 : Int) := by
  exact blocks_piece rTable aTable 9390 9390 2 32 34 (-418) (669) (251)
    (by decide) (by decide) (by decide) (ARow9390part1) (by decide)
theorem ARow9390 : checkA 9390 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9390 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9390part0]
  decide
theorem RRow9278part5 : blocks chiPrefix (fun q => (q : Int)) 9278 9118 290 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9278 9118 290 31 9279 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9278 9087 9279 (by decide)) (by decide)
theorem RRow9278part4 : blocks chiPrefix (fun q => (q : Int)) 9278 9150 145 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9278 9150 145 32 290 (60) (0) (60)
    (by decide) (by decide) (by decide) (RRow9278part5) (by decide)
theorem RRow9278part3 : blocks chiPrefix (fun q => (q : Int)) 9278 9182 97 = (91 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9278 9182 97 32 145 (31) (60) (91)
    (by decide) (by decide) (by decide) (RRow9278part4) (by decide)
theorem RRow9278part2 : blocks chiPrefix (fun q => (q : Int)) 9278 9214 65 = (139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9278 9214 65 32 97 (48) (91) (139)
    (by decide) (by decide) (by decide) (RRow9278part3) (by decide)
theorem RRow9278part1 : blocks chiPrefix (fun q => (q : Int)) 9278 9246 33 = (283 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9278 9246 33 32 65 (144) (139) (283)
    (by decide) (by decide) (by decide) (RRow9278part2) (by decide)
theorem RRow9278part0 : blocks chiPrefix (fun q => (q : Int)) 9278 9278 1 = (10300 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9278 9278 1 32 33 (10017) (283) (10300)
    (by decide) (by decide) (by decide) (RRow9278part1) (by decide)
theorem RRow9278 : checkR 9278 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9278part0]
  decide
theorem ARow9278part5 : blocks rTable aTable 9278 9118 300 = (1999 : Int) := by
  exact blocks_piece rTable aTable 9278 9118 300 30 9279 (1999) (0) (1999)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9278 9088 9279 (by decide)) (by decide)
theorem ARow9278part4 : blocks rTable aTable 9278 9150 148 = (1671 : Int) := by
  exact blocks_piece rTable aTable 9278 9150 148 32 300 (-328) (1999) (1671)
    (by decide) (by decide) (by decide) (ARow9278part5) (by decide)
theorem ARow9278part3 : blocks rTable aTable 9278 9182 98 = (1550 : Int) := by
  exact blocks_piece rTable aTable 9278 9182 98 32 148 (-121) (1671) (1550)
    (by decide) (by decide) (by decide) (ARow9278part4) (by decide)
theorem ARow9278part2 : blocks rTable aTable 9278 9214 66 = (1096 : Int) := by
  exact blocks_piece rTable aTable 9278 9214 66 32 98 (-454) (1550) (1096)
    (by decide) (by decide) (by decide) (ARow9278part3) (by decide)
theorem ARow9278part1 : blocks rTable aTable 9278 9246 34 = (681 : Int) := by
  exact blocks_piece rTable aTable 9278 9246 34 32 66 (-415) (1096) (681)
    (by decide) (by decide) (by decide) (ARow9278part2) (by decide)
theorem ARow9278part0 : blocks rTable aTable 9278 9278 2 = (257 : Int) := by
  exact blocks_piece rTable aTable 9278 9278 2 32 34 (-424) (681) (257)
    (by decide) (by decide) (by decide) (ARow9278part1) (by decide)
theorem ARow9278 : checkA 9278 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9278 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9278part0]
  decide
theorem RRow9169part5 : blocks chiPrefix (fun q => (q : Int)) 9169 9009 296 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9169 9009 296 30 9170 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9169 8979 9170 (by decide)) (by decide)
theorem RRow9169part4 : blocks chiPrefix (fun q => (q : Int)) 9169 9041 146 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9169 9041 146 32 296 (-32) (32) (0)
    (by decide) (by decide) (by decide) (RRow9169part5) (by decide)
theorem RRow9169part3 : blocks chiPrefix (fun q => (q : Int)) 9169 9073 97 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9169 9073 97 32 146 (92) (0) (92)
    (by decide) (by decide) (by decide) (RRow9169part4) (by decide)
theorem RRow9169part2 : blocks chiPrefix (fun q => (q : Int)) 9169 9105 65 = (140 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9169 9105 65 32 97 (48) (92) (140)
    (by decide) (by decide) (by decide) (RRow9169part3) (by decide)
theorem RRow9169part1 : blocks chiPrefix (fun q => (q : Int)) 9169 9137 33 = (281 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9169 9137 33 32 65 (141) (140) (281)
    (by decide) (by decide) (by decide) (RRow9169part2) (by decide)
theorem RRow9169part0 : blocks chiPrefix (fun q => (q : Int)) 9169 9169 1 = (10180 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9169 9169 1 32 33 (9899) (281) (10180)
    (by decide) (by decide) (by decide) (RRow9169part1) (by decide)
theorem RRow9169 : checkR 9169 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9169part0]
  decide
theorem ARow9169part5 : blocks rTable aTable 9169 9009 306 = (2049 : Int) := by
  exact blocks_piece rTable aTable 9169 9009 306 29 9170 (2049) (0) (2049)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9169 8980 9170 (by decide)) (by decide)
theorem ARow9169part4 : blocks rTable aTable 9169 9041 148 = (1634 : Int) := by
  exact blocks_piece rTable aTable 9169 9041 148 32 306 (-415) (2049) (1634)
    (by decide) (by decide) (by decide) (ARow9169part5) (by decide)
theorem ARow9169part3 : blocks rTable aTable 9169 9073 98 = (1499 : Int) := by
  exact blocks_piece rTable aTable 9169 9073 98 32 148 (-135) (1634) (1499)
    (by decide) (by decide) (by decide) (ARow9169part4) (by decide)
theorem ARow9169part2 : blocks rTable aTable 9169 9105 66 = (1066 : Int) := by
  exact blocks_piece rTable aTable 9169 9105 66 32 98 (-433) (1499) (1066)
    (by decide) (by decide) (by decide) (ARow9169part3) (by decide)
theorem ARow9169part1 : blocks rTable aTable 9169 9137 34 = (715 : Int) := by
  exact blocks_piece rTable aTable 9169 9137 34 32 66 (-351) (1066) (715)
    (by decide) (by decide) (by decide) (ARow9169part2) (by decide)
theorem ARow9169part0 : blocks rTable aTable 9169 9169 2 = (229 : Int) := by
  exact blocks_piece rTable aTable 9169 9169 2 32 34 (-486) (715) (229)
    (by decide) (by decide) (by decide) (ARow9169part1) (by decide)
theorem ARow9169 : checkA 9169 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9169 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9169part0]
  decide
theorem RRow9062part5 : blocks chiPrefix (fun q => (q : Int)) 9062 8902 303 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9062 8902 303 29 9063 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9062 8873 9063 (by decide)) (by decide)
theorem RRow9062part4 : blocks chiPrefix (fun q => (q : Int)) 9062 8934 147 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9062 8934 147 32 303 (2) (4) (6)
    (by decide) (by decide) (by decide) (RRow9062part5) (by decide)
theorem RRow9062part3 : blocks chiPrefix (fun q => (q : Int)) 9062 8966 97 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9062 8966 97 32 147 (93) (6) (99)
    (by decide) (by decide) (by decide) (RRow9062part4) (by decide)
theorem RRow9062part2 : blocks chiPrefix (fun q => (q : Int)) 9062 8998 65 = (146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9062 8998 65 32 97 (47) (99) (146)
    (by decide) (by decide) (by decide) (RRow9062part3) (by decide)
theorem RRow9062part1 : blocks chiPrefix (fun q => (q : Int)) 9062 9030 33 = (287 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9062 9030 33 32 65 (141) (146) (287)
    (by decide) (by decide) (by decide) (RRow9062part2) (by decide)
theorem RRow9062part0 : blocks chiPrefix (fun q => (q : Int)) 9062 9062 1 = (10068 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9062 9062 1 32 33 (9781) (287) (10068)
    (by decide) (by decide) (by decide) (RRow9062part1) (by decide)
theorem RRow9062 : checkR 9062 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9062part0]
  decide
theorem ARow9062part5 : blocks rTable aTable 9062 8902 313 = (2137 : Int) := by
  exact blocks_piece rTable aTable 9062 8902 313 28 9063 (2137) (0) (2137)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9062 8874 9063 (by decide)) (by decide)
theorem ARow9062part4 : blocks rTable aTable 9062 8934 149 = (1622 : Int) := by
  exact blocks_piece rTable aTable 9062 8934 149 32 313 (-515) (2137) (1622)
    (by decide) (by decide) (by decide) (ARow9062part5) (by decide)
theorem ARow9062part3 : blocks rTable aTable 9062 8966 98 = (1487 : Int) := by
  exact blocks_piece rTable aTable 9062 8966 98 32 149 (-135) (1622) (1487)
    (by decide) (by decide) (by decide) (ARow9062part4) (by decide)
theorem ARow9062part2 : blocks rTable aTable 9062 8998 66 = (1058 : Int) := by
  exact blocks_piece rTable aTable 9062 8998 66 32 98 (-429) (1487) (1058)
    (by decide) (by decide) (by decide) (ARow9062part3) (by decide)
theorem ARow9062part1 : blocks rTable aTable 9062 9030 34 = (711 : Int) := by
  exact blocks_piece rTable aTable 9062 9030 34 32 66 (-347) (1058) (711)
    (by decide) (by decide) (by decide) (ARow9062part2) (by decide)
theorem ARow9062part0 : blocks rTable aTable 9062 9062 2 = (209 : Int) := by
  exact blocks_piece rTable aTable 9062 9062 2 32 34 (-502) (711) (209)
    (by decide) (by decide) (by decide) (ARow9062part1) (by decide)
theorem ARow9062 : checkA 9062 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9062 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9062part0]
  decide
theorem RRow8958part5 : blocks chiPrefix (fun q => (q : Int)) 8958 8798 309 = (-39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8958 8798 309 28 8959 (-39) (0) (-39)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8958 8770 8959 (by decide)) (by decide)
theorem RRow8958part4 : blocks chiPrefix (fun q => (q : Int)) 8958 8830 147 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8958 8830 147 32 309 (21) (-39) (-18)
    (by decide) (by decide) (by decide) (RRow8958part5) (by decide)
theorem RRow8958part3 : blocks chiPrefix (fun q => (q : Int)) 8958 8862 97 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8958 8862 97 32 147 (93) (-18) (75)
    (by decide) (by decide) (by decide) (RRow8958part4) (by decide)
theorem RRow8958part2 : blocks chiPrefix (fun q => (q : Int)) 8958 8894 65 = (120 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8958 8894 65 32 97 (45) (75) (120)
    (by decide) (by decide) (by decide) (RRow8958part3) (by decide)
theorem RRow8958part1 : blocks chiPrefix (fun q => (q : Int)) 8958 8926 33 = (258 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8958 8926 33 32 65 (138) (120) (258)
    (by decide) (by decide) (by decide) (RRow8958part2) (by decide)
theorem RRow8958part0 : blocks chiPrefix (fun q => (q : Int)) 8958 8958 1 = (9930 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8958 8958 1 32 33 (9672) (258) (9930)
    (by decide) (by decide) (by decide) (RRow8958part1) (by decide)
theorem RRow8958 : checkR 8958 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8958part0]
  decide
theorem ARow8958part5 : blocks rTable aTable 8958 8798 320 = (2159 : Int) := by
  exact blocks_piece rTable aTable 8958 8798 320 27 8959 (2159) (0) (2159)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8958 8771 8959 (by decide)) (by decide)
theorem ARow8958part4 : blocks rTable aTable 8958 8830 150 = (1602 : Int) := by
  exact blocks_piece rTable aTable 8958 8830 150 32 320 (-557) (2159) (1602)
    (by decide) (by decide) (by decide) (ARow8958part5) (by decide)
theorem ARow8958part3 : blocks rTable aTable 8958 8862 98 = (1507 : Int) := by
  exact blocks_piece rTable aTable 8958 8862 98 32 150 (-95) (1602) (1507)
    (by decide) (by decide) (by decide) (ARow8958part4) (by decide)
theorem ARow8958part2 : blocks rTable aTable 8958 8894 66 = (1070 : Int) := by
  exact blocks_piece rTable aTable 8958 8894 66 32 98 (-437) (1507) (1070)
    (by decide) (by decide) (by decide) (ARow8958part3) (by decide)
theorem ARow8958part1 : blocks rTable aTable 8958 8926 34 = (689 : Int) := by
  exact blocks_piece rTable aTable 8958 8926 34 32 66 (-381) (1070) (689)
    (by decide) (by decide) (by decide) (ARow8958part2) (by decide)
theorem ARow8958part0 : blocks rTable aTable 8958 8958 2 = (203 : Int) := by
  exact blocks_piece rTable aTable 8958 8958 2 32 34 (-486) (689) (203)
    (by decide) (by decide) (by decide) (ARow8958part1) (by decide)
theorem ARow8958 : checkA 8958 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8958 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8958part0]
  decide
theorem RRow8856part5 : blocks chiPrefix (fun q => (q : Int)) 8856 8696 317 = (-27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8856 8696 317 27 8857 (-27) (0) (-27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8856 8669 8857 (by decide)) (by decide)
theorem RRow8856part4 : blocks chiPrefix (fun q => (q : Int)) 8856 8728 148 = (-56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8856 8728 148 32 317 (-29) (-27) (-56)
    (by decide) (by decide) (by decide) (RRow8856part5) (by decide)
theorem RRow8856part3 : blocks chiPrefix (fun q => (q : Int)) 8856 8760 97 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8856 8760 97 32 148 (155) (-56) (99)
    (by decide) (by decide) (by decide) (RRow8856part4) (by decide)
theorem RRow8856part2 : blocks chiPrefix (fun q => (q : Int)) 8856 8792 65 = (145 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8856 8792 65 32 97 (46) (99) (145)
    (by decide) (by decide) (by decide) (RRow8856part3) (by decide)
theorem RRow8856part1 : blocks chiPrefix (fun q => (q : Int)) 8856 8824 33 = (282 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8856 8824 33 32 65 (137) (145) (282)
    (by decide) (by decide) (by decide) (RRow8856part2) (by decide)
theorem RRow8856part0 : blocks chiPrefix (fun q => (q : Int)) 8856 8856 1 = (9844 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8856 8856 1 32 33 (9562) (282) (9844)
    (by decide) (by decide) (by decide) (RRow8856part1) (by decide)
theorem RRow8856 : checkR 8856 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8856part0]
  decide
theorem ARow8856part5 : blocks rTable aTable 8856 8696 329 = (2285 : Int) := by
  exact blocks_piece rTable aTable 8856 8696 329 26 8857 (2285) (0) (2285)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8856 8670 8857 (by decide)) (by decide)
theorem ARow8856part4 : blocks rTable aTable 8856 8728 151 = (1578 : Int) := by
  exact blocks_piece rTable aTable 8856 8728 151 32 329 (-707) (2285) (1578)
    (by decide) (by decide) (by decide) (ARow8856part5) (by decide)
theorem ARow8856part3 : blocks rTable aTable 8856 8760 98 = (1499 : Int) := by
  exact blocks_piece rTable aTable 8856 8760 98 32 151 (-79) (1578) (1499)
    (by decide) (by decide) (by decide) (ARow8856part4) (by decide)
theorem ARow8856part2 : blocks rTable aTable 8856 8792 66 = (1072 : Int) := by
  exact blocks_piece rTable aTable 8856 8792 66 32 98 (-427) (1499) (1072)
    (by decide) (by decide) (by decide) (ARow8856part3) (by decide)
theorem ARow8856part1 : blocks rTable aTable 8856 8824 34 = (689 : Int) := by
  exact blocks_piece rTable aTable 8856 8824 34 32 66 (-383) (1072) (689)
    (by decide) (by decide) (by decide) (ARow8856part2) (by decide)
theorem ARow8856part0 : blocks rTable aTable 8856 8856 2 = (245 : Int) := by
  exact blocks_piece rTable aTable 8856 8856 2 32 34 (-444) (689) (245)
    (by decide) (by decide) (by decide) (ARow8856part1) (by decide)
theorem ARow8856 : checkA 8856 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8856 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8856part0]
  decide
theorem RRow8757part5 : blocks chiPrefix (fun q => (q : Int)) 8757 8597 325 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8757 8597 325 26 8758 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8757 8571 8758 (by decide)) (by decide)
theorem RRow8757part4 : blocks chiPrefix (fun q => (q : Int)) 8757 8629 149 = (-53 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8757 8629 149 32 325 (-32) (-21) (-53)
    (by decide) (by decide) (by decide) (RRow8757part5) (by decide)
theorem RRow8757part3 : blocks chiPrefix (fun q => (q : Int)) 8757 8661 97 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8757 8661 97 32 149 (150) (-53) (97)
    (by decide) (by decide) (by decide) (RRow8757part4) (by decide)
theorem RRow8757part2 : blocks chiPrefix (fun q => (q : Int)) 8757 8693 65 = (142 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8757 8693 65 32 97 (45) (97) (142)
    (by decide) (by decide) (by decide) (RRow8757part3) (by decide)
theorem RRow8757part1 : blocks chiPrefix (fun q => (q : Int)) 8757 8725 33 = (277 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8757 8725 33 32 65 (135) (142) (277)
    (by decide) (by decide) (by decide) (RRow8757part2) (by decide)
theorem RRow8757part0 : blocks chiPrefix (fun q => (q : Int)) 8757 8757 1 = (9733 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8757 8757 1 32 33 (9456) (277) (9733)
    (by decide) (by decide) (by decide) (RRow8757part1) (by decide)
theorem RRow8757 : checkR 8757 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8757part0]
  decide
theorem ARow8757part5 : blocks rTable aTable 8757 8597 337 = (2298 : Int) := by
  exact blocks_piece rTable aTable 8757 8597 337 25 8758 (2298) (0) (2298)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8757 8572 8758 (by decide)) (by decide)
theorem ARow8757part4 : blocks rTable aTable 8757 8629 151 = (1549 : Int) := by
  exact blocks_piece rTable aTable 8757 8629 151 32 337 (-749) (2298) (1549)
    (by decide) (by decide) (by decide) (ARow8757part5) (by decide)
theorem ARow8757part3 : blocks rTable aTable 8757 8661 98 = (1504 : Int) := by
  exact blocks_piece rTable aTable 8757 8661 98 32 151 (-45) (1549) (1504)
    (by decide) (by decide) (by decide) (ARow8757part4) (by decide)
theorem ARow8757part2 : blocks rTable aTable 8757 8693 66 = (1069 : Int) := by
  exact blocks_piece rTable aTable 8757 8693 66 32 98 (-435) (1504) (1069)
    (by decide) (by decide) (by decide) (ARow8757part3) (by decide)
theorem ARow8757part1 : blocks rTable aTable 8757 8725 34 = (710 : Int) := by
  exact blocks_piece rTable aTable 8757 8725 34 32 66 (-359) (1069) (710)
    (by decide) (by decide) (by decide) (ARow8757part2) (by decide)
theorem ARow8757part0 : blocks rTable aTable 8757 8757 2 = (210 : Int) := by
  exact blocks_piece rTable aTable 8757 8757 2 32 34 (-500) (710) (210)
    (by decide) (by decide) (by decide) (ARow8757part1) (by decide)
theorem ARow8757 : checkA 8757 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8757 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8757part0]
  decide
theorem RRow8660part5 : blocks chiPrefix (fun q => (q : Int)) 8660 8500 334 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8660 8500 334 25 8661 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8660 8475 8661 (by decide)) (by decide)
theorem RRow8660part4 : blocks chiPrefix (fun q => (q : Int)) 8660 8532 150 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8660 8532 150 32 334 (-5) (2) (-3)
    (by decide) (by decide) (by decide) (RRow8660part5) (by decide)
theorem RRow8660part3 : blocks chiPrefix (fun q => (q : Int)) 8660 8564 97 = (85 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8660 8564 97 32 150 (88) (-3) (85)
    (by decide) (by decide) (by decide) (RRow8660part4) (by decide)
theorem RRow8660part2 : blocks chiPrefix (fun q => (q : Int)) 8660 8596 65 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8660 8596 65 32 97 (46) (85) (131)
    (by decide) (by decide) (by decide) (RRow8660part3) (by decide)
theorem RRow8660part1 : blocks chiPrefix (fun q => (q : Int)) 8660 8628 33 = (264 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8660 8628 33 32 65 (133) (131) (264)
    (by decide) (by decide) (by decide) (RRow8660part2) (by decide)
theorem RRow8660part0 : blocks chiPrefix (fun q => (q : Int)) 8660 8660 1 = (9612 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8660 8660 1 32 33 (9348) (264) (9612)
    (by decide) (by decide) (by decide) (RRow8660part1) (by decide)
theorem RRow8660 : checkR 8660 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8660part0]
  decide
theorem ARow8660part5 : blocks rTable aTable 8660 8500 347 = (2356 : Int) := by
  exact blocks_piece rTable aTable 8660 8500 347 24 8661 (2356) (0) (2356)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8660 8476 8661 (by decide)) (by decide)
theorem ARow8660part4 : blocks rTable aTable 8660 8532 152 = (1480 : Int) := by
  exact blocks_piece rTable aTable 8660 8532 152 32 347 (-876) (2356) (1480)
    (by decide) (by decide) (by decide) (ARow8660part5) (by decide)
theorem ARow8660part3 : blocks rTable aTable 8660 8564 98 = (1432 : Int) := by
  exact blocks_piece rTable aTable 8660 8564 98 32 152 (-48) (1480) (1432)
    (by decide) (by decide) (by decide) (ARow8660part4) (by decide)
theorem ARow8660part2 : blocks rTable aTable 8660 8596 66 = (1022 : Int) := by
  exact blocks_piece rTable aTable 8660 8596 66 32 98 (-410) (1432) (1022)
    (by decide) (by decide) (by decide) (ARow8660part3) (by decide)
theorem ARow8660part1 : blocks rTable aTable 8660 8628 34 = (726 : Int) := by
  exact blocks_piece rTable aTable 8660 8628 34 32 66 (-296) (1022) (726)
    (by decide) (by decide) (by decide) (ARow8660part2) (by decide)
theorem ARow8660part0 : blocks rTable aTable 8660 8660 2 = (141 : Int) := by
  exact blocks_piece rTable aTable 8660 8660 2 32 34 (-585) (726) (141)
    (by decide) (by decide) (by decide) (ARow8660part1) (by decide)
theorem ARow8660 : checkA 8660 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8660 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8660part0]
  decide
theorem RRow8564part5 : blocks chiPrefix (fun q => (q : Int)) 8564 8404 343 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8564 8404 343 24 8565 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8564 8380 8565 (by decide)) (by decide)
theorem RRow8564part4 : blocks chiPrefix (fun q => (q : Int)) 8564 8436 151 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8564 8436 151 32 343 (4) (0) (4)
    (by decide) (by decide) (by decide) (RRow8564part5) (by decide)
theorem RRow8564part3 : blocks chiPrefix (fun q => (q : Int)) 8564 8468 97 = (94 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8564 8468 97 32 151 (90) (4) (94)
    (by decide) (by decide) (by decide) (RRow8564part4) (by decide)
theorem RRow8564part2 : blocks chiPrefix (fun q => (q : Int)) 8564 8500 65 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8564 8500 65 32 97 (44) (94) (138)
    (by decide) (by decide) (by decide) (RRow8564part3) (by decide)
theorem RRow8564part1 : blocks chiPrefix (fun q => (q : Int)) 8564 8532 33 = (271 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8564 8532 33 32 65 (133) (138) (271)
    (by decide) (by decide) (by decide) (RRow8564part2) (by decide)
theorem RRow8564part0 : blocks chiPrefix (fun q => (q : Int)) 8564 8564 1 = (9517 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8564 8564 1 32 33 (9246) (271) (9517)
    (by decide) (by decide) (by decide) (RRow8564part1) (by decide)
theorem RRow8564 : checkR 8564 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8564part0]
  decide
theorem ARow8564part5 : blocks rTable aTable 8564 8404 357 = (2376 : Int) := by
  exact blocks_piece rTable aTable 8564 8404 357 23 8565 (2376) (0) (2376)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8564 8381 8565 (by decide)) (by decide)
theorem ARow8564part4 : blocks rTable aTable 8564 8436 153 = (1472 : Int) := by
  exact blocks_piece rTable aTable 8564 8436 153 32 357 (-904) (2376) (1472)
    (by decide) (by decide) (by decide) (ARow8564part5) (by decide)
theorem ARow8564part3 : blocks rTable aTable 8564 8468 98 = (1452 : Int) := by
  exact blocks_piece rTable aTable 8564 8468 98 32 153 (-20) (1472) (1452)
    (by decide) (by decide) (by decide) (ARow8564part4) (by decide)
theorem ARow8564part2 : blocks rTable aTable 8564 8500 66 = (1052 : Int) := by
  exact blocks_piece rTable aTable 8564 8500 66 32 98 (-400) (1452) (1052)
    (by decide) (by decide) (by decide) (ARow8564part3) (by decide)
theorem ARow8564part1 : blocks rTable aTable 8564 8532 34 = (750 : Int) := by
  exact blocks_piece rTable aTable 8564 8532 34 32 66 (-302) (1052) (750)
    (by decide) (by decide) (by decide) (ARow8564part2) (by decide)
theorem ARow8564part0 : blocks rTable aTable 8564 8564 2 = (130 : Int) := by
  exact blocks_piece rTable aTable 8564 8564 2 32 34 (-620) (750) (130)
    (by decide) (by decide) (by decide) (ARow8564part1) (by decide)
theorem ARow8564 : checkA 8564 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8564 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8564part0]
  decide
theorem RRow8471part5 : blocks chiPrefix (fun q => (q : Int)) 8471 8311 353 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8471 8311 353 23 8472 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8471 8288 8472 (by decide)) (by decide)
theorem RRow8471part4 : blocks chiPrefix (fun q => (q : Int)) 8471 8343 152 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8471 8343 152 32 353 (33) (23) (56)
    (by decide) (by decide) (by decide) (RRow8471part5) (by decide)
theorem RRow8471part3 : blocks chiPrefix (fun q => (q : Int)) 8471 8375 97 = (87 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8471 8375 97 32 152 (31) (56) (87)
    (by decide) (by decide) (by decide) (RRow8471part4) (by decide)
theorem RRow8471part2 : blocks chiPrefix (fun q => (q : Int)) 8471 8407 65 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8471 8407 65 32 97 (44) (87) (131)
    (by decide) (by decide) (by decide) (RRow8471part3) (by decide)
theorem RRow8471part1 : blocks chiPrefix (fun q => (q : Int)) 8471 8439 33 = (263 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8471 8439 33 32 65 (132) (131) (263)
    (by decide) (by decide) (by decide) (RRow8471part2) (by decide)
theorem RRow8471part0 : blocks chiPrefix (fun q => (q : Int)) 8471 8471 1 = (9407 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8471 8471 1 32 33 (9144) (263) (9407)
    (by decide) (by decide) (by decide) (RRow8471part1) (by decide)
theorem RRow8471 : checkR 8471 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8471part0]
  decide
theorem ARow8471part5 : blocks rTable aTable 8471 8311 369 = (2431 : Int) := by
  exact blocks_piece rTable aTable 8471 8311 369 22 8472 (2431) (0) (2431)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8471 8289 8472 (by decide)) (by decide)
theorem ARow8471part4 : blocks rTable aTable 8471 8343 155 = (1444 : Int) := by
  exact blocks_piece rTable aTable 8471 8343 155 32 369 (-987) (2431) (1444)
    (by decide) (by decide) (by decide) (ARow8471part5) (by decide)
theorem ARow8471part3 : blocks rTable aTable 8471 8375 98 = (1432 : Int) := by
  exact blocks_piece rTable aTable 8471 8375 98 32 155 (-12) (1444) (1432)
    (by decide) (by decide) (by decide) (ARow8471part4) (by decide)
theorem ARow8471part2 : blocks rTable aTable 8471 8407 66 = (1034 : Int) := by
  exact blocks_piece rTable aTable 8471 8407 66 32 98 (-398) (1432) (1034)
    (by decide) (by decide) (by decide) (ARow8471part3) (by decide)
theorem ARow8471part1 : blocks rTable aTable 8471 8439 34 = (732 : Int) := by
  exact blocks_piece rTable aTable 8471 8439 34 32 66 (-302) (1034) (732)
    (by decide) (by decide) (by decide) (ARow8471part2) (by decide)
theorem ARow8471part0 : blocks rTable aTable 8471 8471 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 8471 8471 2 32 34 (-648) (732) (84)
    (by decide) (by decide) (by decide) (ARow8471part1) (by decide)
theorem ARow8471 : checkA 8471 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8471 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8471part0]
  decide
theorem RRow8380part5 : blocks chiPrefix (fun q => (q : Int)) 8380 8220 365 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8380 8220 365 22 8381 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8380 8198 8381 (by decide)) (by decide)
theorem RRow8380part4 : blocks chiPrefix (fun q => (q : Int)) 8380 8252 153 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8380 8252 153 32 365 (76) (-16) (60)
    (by decide) (by decide) (by decide) (RRow8380part5) (by decide)
theorem RRow8380part3 : blocks chiPrefix (fun q => (q : Int)) 8380 8284 97 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8380 8284 97 32 153 (32) (60) (92)
    (by decide) (by decide) (by decide) (RRow8380part4) (by decide)
theorem RRow8380part2 : blocks chiPrefix (fun q => (q : Int)) 8380 8316 65 = (134 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8380 8316 65 32 97 (42) (92) (134)
    (by decide) (by decide) (by decide) (RRow8380part3) (by decide)
theorem RRow8380part1 : blocks chiPrefix (fun q => (q : Int)) 8380 8348 33 = (264 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8380 8348 33 32 65 (130) (134) (264)
    (by decide) (by decide) (by decide) (RRow8380part2) (by decide)
theorem RRow8380part0 : blocks chiPrefix (fun q => (q : Int)) 8380 8380 1 = (9311 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8380 8380 1 32 33 (9047) (264) (9311)
    (by decide) (by decide) (by decide) (RRow8380part1) (by decide)
theorem RRow8380 : checkR 8380 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8380part0]
  decide
theorem ARow8380part5 : blocks rTable aTable 8380 8220 381 = (2470 : Int) := by
  exact blocks_piece rTable aTable 8380 8220 381 21 8381 (2470) (0) (2470)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8380 8199 8381 (by decide)) (by decide)
theorem ARow8380part4 : blocks rTable aTable 8380 8252 156 = (1421 : Int) := by
  exact blocks_piece rTable aTable 8380 8252 156 32 381 (-1049) (2470) (1421)
    (by decide) (by decide) (by decide) (ARow8380part5) (by decide)
theorem ARow8380part3 : blocks rTable aTable 8380 8284 98 = (1413 : Int) := by
  exact blocks_piece rTable aTable 8380 8284 98 32 156 (-8) (1421) (1413)
    (by decide) (by decide) (by decide) (ARow8380part4) (by decide)
theorem ARow8380part2 : blocks rTable aTable 8380 8316 66 = (1017 : Int) := by
  exact blocks_piece rTable aTable 8380 8316 66 32 98 (-396) (1413) (1017)
    (by decide) (by decide) (by decide) (ARow8380part3) (by decide)
theorem ARow8380part1 : blocks rTable aTable 8380 8348 34 = (716 : Int) := by
  exact blocks_piece rTable aTable 8380 8348 34 32 66 (-301) (1017) (716)
    (by decide) (by decide) (by decide) (ARow8380part2) (by decide)
theorem ARow8380part0 : blocks rTable aTable 8380 8380 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 8380 8380 2 32 34 (-600) (716) (116)
    (by decide) (by decide) (by decide) (ARow8380part1) (by decide)
theorem ARow8380 : checkA 8380 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8380 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8380part0]
  decide
theorem RRow8291part5 : blocks chiPrefix (fun q => (q : Int)) 8291 8131 377 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8291 8131 377 21 8292 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8291 8110 8292 (by decide)) (by decide)
theorem RRow8291part4 : blocks chiPrefix (fun q => (q : Int)) 8291 8163 154 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8291 8163 154 32 377 (-17) (21) (4)
    (by decide) (by decide) (by decide) (RRow8291part5) (by decide)
theorem RRow8291part3 : blocks chiPrefix (fun q => (q : Int)) 8291 8195 97 = (91 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8291 8195 97 32 154 (87) (4) (91)
    (by decide) (by decide) (by decide) (RRow8291part4) (by decide)
theorem RRow8291part2 : blocks chiPrefix (fun q => (q : Int)) 8291 8227 65 = (134 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8291 8227 65 32 97 (43) (91) (134)
    (by decide) (by decide) (by decide) (RRow8291part3) (by decide)
theorem RRow8291part1 : blocks chiPrefix (fun q => (q : Int)) 8291 8259 33 = (263 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8291 8259 33 32 65 (129) (134) (263)
    (by decide) (by decide) (by decide) (RRow8291part2) (by decide)
theorem RRow8291part0 : blocks chiPrefix (fun q => (q : Int)) 8291 8291 1 = (9215 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8291 8291 1 32 33 (8952) (263) (9215)
    (by decide) (by decide) (by decide) (RRow8291part1) (by decide)
theorem RRow8291 : checkR 8291 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8291part0]
  decide
theorem ARow8291part5 : blocks rTable aTable 8291 8131 395 = (2591 : Int) := by
  exact blocks_piece rTable aTable 8291 8131 395 20 8292 (2591) (0) (2591)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8291 8111 8292 (by decide)) (by decide)
theorem ARow8291part4 : blocks rTable aTable 8291 8163 157 = (1405 : Int) := by
  exact blocks_piece rTable aTable 8291 8163 157 32 395 (-1186) (2591) (1405)
    (by decide) (by decide) (by decide) (ARow8291part5) (by decide)
theorem ARow8291part3 : blocks rTable aTable 8291 8195 98 = (1391 : Int) := by
  exact blocks_piece rTable aTable 8291 8195 98 32 157 (-14) (1405) (1391)
    (by decide) (by decide) (by decide) (ARow8291part4) (by decide)
theorem ARow8291part2 : blocks rTable aTable 8291 8227 66 = (1005 : Int) := by
  exact blocks_piece rTable aTable 8291 8227 66 32 98 (-386) (1391) (1005)
    (by decide) (by decide) (by decide) (ARow8291part3) (by decide)
theorem ARow8291part1 : blocks rTable aTable 8291 8259 34 = (700 : Int) := by
  exact blocks_piece rTable aTable 8291 8259 34 32 66 (-305) (1005) (700)
    (by decide) (by decide) (by decide) (ARow8291part2) (by decide)
theorem ARow8291part0 : blocks rTable aTable 8291 8291 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 8291 8291 2 32 34 (-600) (700) (100)
    (by decide) (by decide) (by decide) (ARow8291part1) (by decide)
theorem ARow8291 : checkA 8291 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8291 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8291part0]
  decide
theorem RRow8204part5 : blocks chiPrefix (fun q => (q : Int)) 8204 8044 391 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8204 8044 391 20 8205 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8204 8024 8205 (by decide)) (by decide)
theorem RRow8204part4 : blocks chiPrefix (fun q => (q : Int)) 8204 8076 155 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8204 8076 155 32 391 (-3) (-2) (-5)
    (by decide) (by decide) (by decide) (RRow8204part5) (by decide)
theorem RRow8204part3 : blocks chiPrefix (fun q => (q : Int)) 8204 8108 97 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8204 8108 97 32 155 (83) (-5) (78)
    (by decide) (by decide) (by decide) (RRow8204part4) (by decide)
theorem RRow8204part2 : blocks chiPrefix (fun q => (q : Int)) 8204 8140 65 = (122 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8204 8140 65 32 97 (44) (78) (122)
    (by decide) (by decide) (by decide) (RRow8204part3) (by decide)
theorem RRow8204part1 : blocks chiPrefix (fun q => (q : Int)) 8204 8172 33 = (249 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8204 8172 33 32 65 (127) (122) (249)
    (by decide) (by decide) (by decide) (RRow8204part2) (by decide)
theorem RRow8204part0 : blocks chiPrefix (fun q => (q : Int)) 8204 8204 1 = (9106 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8204 8204 1 32 33 (8857) (249) (9106)
    (by decide) (by decide) (by decide) (RRow8204part1) (by decide)
theorem RRow8204 : checkR 8204 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8204part0]
  decide
theorem ARow8204part5 : blocks rTable aTable 8204 8044 411 = (2739 : Int) := by
  exact blocks_piece rTable aTable 8204 8044 411 19 8205 (2739) (0) (2739)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8204 8025 8205 (by decide)) (by decide)
theorem ARow8204part4 : blocks rTable aTable 8204 8076 158 = (1399 : Int) := by
  exact blocks_piece rTable aTable 8204 8076 158 32 411 (-1340) (2739) (1399)
    (by decide) (by decide) (by decide) (ARow8204part5) (by decide)
theorem ARow8204part3 : blocks rTable aTable 8204 8108 98 = (1367 : Int) := by
  exact blocks_piece rTable aTable 8204 8108 98 32 158 (-32) (1399) (1367)
    (by decide) (by decide) (by decide) (ARow8204part4) (by decide)
theorem ARow8204part2 : blocks rTable aTable 8204 8140 66 = (1015 : Int) := by
  exact blocks_piece rTable aTable 8204 8140 66 32 98 (-352) (1367) (1015)
    (by decide) (by decide) (by decide) (ARow8204part3) (by decide)
theorem ARow8204part1 : blocks rTable aTable 8204 8172 34 = (733 : Int) := by
  exact blocks_piece rTable aTable 8204 8172 34 32 66 (-282) (1015) (733)
    (by decide) (by decide) (by decide) (ARow8204part2) (by decide)
theorem ARow8204part0 : blocks rTable aTable 8204 8204 2 = (113 : Int) := by
  exact blocks_piece rTable aTable 8204 8204 2 32 34 (-620) (733) (113)
    (by decide) (by decide) (by decide) (ARow8204part1) (by decide)
theorem ARow8204 : checkA 8204 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8204 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8204part0]
  decide
theorem RRow8118part5 : blocks chiPrefix (fun q => (q : Int)) 8118 7958 406 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8118 7958 406 19 8119 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8118 7939 8119 (by decide)) (by decide)
theorem RRow8118part4 : blocks chiPrefix (fun q => (q : Int)) 8118 7990 157 = (-49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8118 7990 157 32 406 (-53) (4) (-49)
    (by decide) (by decide) (by decide) (RRow8118part5) (by decide)
theorem RRow8118part3 : blocks chiPrefix (fun q => (q : Int)) 8118 8022 97 = (87 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8118 8022 97 32 157 (136) (-49) (87)
    (by decide) (by decide) (by decide) (RRow8118part4) (by decide)
theorem RRow8118part2 : blocks chiPrefix (fun q => (q : Int)) 8118 8054 65 = (130 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8118 8054 65 32 97 (43) (87) (130)
    (by decide) (by decide) (by decide) (RRow8118part3) (by decide)
theorem RRow8118part1 : blocks chiPrefix (fun q => (q : Int)) 8118 8086 33 = (256 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8118 8086 33 32 65 (126) (130) (256)
    (by decide) (by decide) (by decide) (RRow8118part2) (by decide)
theorem RRow8118part0 : blocks chiPrefix (fun q => (q : Int)) 8118 8118 1 = (9023 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8118 8118 1 32 33 (8767) (256) (9023)
    (by decide) (by decide) (by decide) (RRow8118part1) (by decide)
theorem RRow8118 : checkR 8118 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8118part0]
  decide
theorem ARow8118part5 : blocks rTable aTable 8118 7958 428 = (2860 : Int) := by
  exact blocks_piece rTable aTable 8118 7958 428 18 8119 (2860) (0) (2860)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8118 7940 8119 (by decide)) (by decide)
theorem ARow8118part4 : blocks rTable aTable 8118 7990 160 = (1371 : Int) := by
  exact blocks_piece rTable aTable 8118 7990 160 32 428 (-1489) (2860) (1371)
    (by decide) (by decide) (by decide) (ARow8118part5) (by decide)
theorem ARow8118part3 : blocks rTable aTable 8118 8022 98 = (1352 : Int) := by
  exact blocks_piece rTable aTable 8118 8022 98 32 160 (-19) (1371) (1352)
    (by decide) (by decide) (by decide) (ARow8118part4) (by decide)
theorem ARow8118part2 : blocks rTable aTable 8118 8054 66 = (1010 : Int) := by
  exact blocks_piece rTable aTable 8118 8054 66 32 98 (-342) (1352) (1010)
    (by decide) (by decide) (by decide) (ARow8118part3) (by decide)
theorem ARow8118part1 : blocks rTable aTable 8118 8086 34 = (733 : Int) := by
  exact blocks_piece rTable aTable 8118 8086 34 32 66 (-277) (1010) (733)
    (by decide) (by decide) (by decide) (ARow8118part2) (by decide)
theorem ARow8118part0 : blocks rTable aTable 8118 8118 2 = (122 : Int) := by
  exact blocks_piece rTable aTable 8118 8118 2 32 34 (-611) (733) (122)
    (by decide) (by decide) (by decide) (ARow8118part1) (by decide)
theorem ARow8118 : checkA 8118 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8118 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8118part0]
  decide
theorem RHigh05single0 : (List.range' 81 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9622 && true) = true
  simp only [RRow9622, Bool.true_and]
theorem RHigh05prefix0 : (List.range' 81 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh05single0
theorem RHigh05single1 : (List.range' 82 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9505 && true) = true
  simp only [RRow9505, Bool.true_and]
theorem RHigh05prefix1 : (List.range' 81 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 1 1 RHigh05prefix0 RHigh05single1
theorem RHigh05single2 : (List.range' 83 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9390 && true) = true
  simp only [RRow9390, Bool.true_and]
theorem RHigh05prefix2 : (List.range' 81 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 2 1 RHigh05prefix1 RHigh05single2
theorem RHigh05single3 : (List.range' 84 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9278 && true) = true
  simp only [RRow9278, Bool.true_and]
theorem RHigh05prefix3 : (List.range' 81 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 3 1 RHigh05prefix2 RHigh05single3
theorem RHigh05single4 : (List.range' 85 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9169 && true) = true
  simp only [RRow9169, Bool.true_and]
theorem RHigh05prefix4 : (List.range' 81 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 4 1 RHigh05prefix3 RHigh05single4
theorem RHigh05single5 : (List.range' 86 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9062 && true) = true
  simp only [RRow9062, Bool.true_and]
theorem RHigh05prefix5 : (List.range' 81 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 5 1 RHigh05prefix4 RHigh05single5
theorem RHigh05single6 : (List.range' 87 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8958 && true) = true
  simp only [RRow8958, Bool.true_and]
theorem RHigh05prefix6 : (List.range' 81 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 6 1 RHigh05prefix5 RHigh05single6
theorem RHigh05single7 : (List.range' 88 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8856 && true) = true
  simp only [RRow8856, Bool.true_and]
theorem RHigh05prefix7 : (List.range' 81 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 7 1 RHigh05prefix6 RHigh05single7
theorem RHigh05single8 : (List.range' 89 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8757 && true) = true
  simp only [RRow8757, Bool.true_and]
theorem RHigh05prefix8 : (List.range' 81 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 8 1 RHigh05prefix7 RHigh05single8
theorem RHigh05single9 : (List.range' 90 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8660 && true) = true
  simp only [RRow8660, Bool.true_and]
theorem RHigh05prefix9 : (List.range' 81 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 9 1 RHigh05prefix8 RHigh05single9
theorem RHigh05single10 : (List.range' 91 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8564 && true) = true
  simp only [RRow8564, Bool.true_and]
theorem RHigh05prefix10 : (List.range' 81 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 10 1 RHigh05prefix9 RHigh05single10
theorem RHigh05single11 : (List.range' 92 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8471 && true) = true
  simp only [RRow8471, Bool.true_and]
theorem RHigh05prefix11 : (List.range' 81 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 11 1 RHigh05prefix10 RHigh05single11
theorem RHigh05single12 : (List.range' 93 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8380 && true) = true
  simp only [RRow8380, Bool.true_and]
theorem RHigh05prefix12 : (List.range' 81 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 12 1 RHigh05prefix11 RHigh05single12
theorem RHigh05single13 : (List.range' 94 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8291 && true) = true
  simp only [RRow8291, Bool.true_and]
theorem RHigh05prefix13 : (List.range' 81 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 13 1 RHigh05prefix12 RHigh05single13
theorem RHigh05single14 : (List.range' 95 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8204 && true) = true
  simp only [RRow8204, Bool.true_and]
theorem RHigh05prefix14 : (List.range' 81 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 14 1 RHigh05prefix13 RHigh05single14
theorem RHigh05single15 : (List.range' 96 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8118 && true) = true
  simp only [RRow8118, Bool.true_and]
theorem RHigh05prefix15 : (List.range' 81 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 81 15 1 RHigh05prefix14 RHigh05single15
theorem RHigh05 : (List.range' 81 16).all (fun k => checkR (limit/k)) = true := RHigh05prefix15
theorem AHigh05single0 : (List.range' 81 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9622 && true) = true
  simp only [ARow9622, Bool.true_and]
theorem AHigh05prefix0 : (List.range' 81 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh05single0
theorem AHigh05single1 : (List.range' 82 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9505 && true) = true
  simp only [ARow9505, Bool.true_and]
theorem AHigh05prefix1 : (List.range' 81 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 1 1 AHigh05prefix0 AHigh05single1
theorem AHigh05single2 : (List.range' 83 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9390 && true) = true
  simp only [ARow9390, Bool.true_and]
theorem AHigh05prefix2 : (List.range' 81 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 2 1 AHigh05prefix1 AHigh05single2
theorem AHigh05single3 : (List.range' 84 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9278 && true) = true
  simp only [ARow9278, Bool.true_and]
theorem AHigh05prefix3 : (List.range' 81 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 3 1 AHigh05prefix2 AHigh05single3
theorem AHigh05single4 : (List.range' 85 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9169 && true) = true
  simp only [ARow9169, Bool.true_and]
theorem AHigh05prefix4 : (List.range' 81 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 4 1 AHigh05prefix3 AHigh05single4
theorem AHigh05single5 : (List.range' 86 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9062 && true) = true
  simp only [ARow9062, Bool.true_and]
theorem AHigh05prefix5 : (List.range' 81 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 5 1 AHigh05prefix4 AHigh05single5
theorem AHigh05single6 : (List.range' 87 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8958 && true) = true
  simp only [ARow8958, Bool.true_and]
theorem AHigh05prefix6 : (List.range' 81 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 6 1 AHigh05prefix5 AHigh05single6
theorem AHigh05single7 : (List.range' 88 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8856 && true) = true
  simp only [ARow8856, Bool.true_and]
theorem AHigh05prefix7 : (List.range' 81 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 7 1 AHigh05prefix6 AHigh05single7
theorem AHigh05single8 : (List.range' 89 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8757 && true) = true
  simp only [ARow8757, Bool.true_and]
theorem AHigh05prefix8 : (List.range' 81 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 8 1 AHigh05prefix7 AHigh05single8
theorem AHigh05single9 : (List.range' 90 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8660 && true) = true
  simp only [ARow8660, Bool.true_and]
theorem AHigh05prefix9 : (List.range' 81 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 9 1 AHigh05prefix8 AHigh05single9
theorem AHigh05single10 : (List.range' 91 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8564 && true) = true
  simp only [ARow8564, Bool.true_and]
theorem AHigh05prefix10 : (List.range' 81 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 10 1 AHigh05prefix9 AHigh05single10
theorem AHigh05single11 : (List.range' 92 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8471 && true) = true
  simp only [ARow8471, Bool.true_and]
theorem AHigh05prefix11 : (List.range' 81 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 11 1 AHigh05prefix10 AHigh05single11
theorem AHigh05single12 : (List.range' 93 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8380 && true) = true
  simp only [ARow8380, Bool.true_and]
theorem AHigh05prefix12 : (List.range' 81 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 12 1 AHigh05prefix11 AHigh05single12
theorem AHigh05single13 : (List.range' 94 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8291 && true) = true
  simp only [ARow8291, Bool.true_and]
theorem AHigh05prefix13 : (List.range' 81 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 13 1 AHigh05prefix12 AHigh05single13
theorem AHigh05single14 : (List.range' 95 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8204 && true) = true
  simp only [ARow8204, Bool.true_and]
theorem AHigh05prefix14 : (List.range' 81 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 14 1 AHigh05prefix13 AHigh05single14
theorem AHigh05single15 : (List.range' 96 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8118 && true) = true
  simp only [ARow8118, Bool.true_and]
theorem AHigh05prefix15 : (List.range' 81 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 81 15 1 AHigh05prefix14 AHigh05single15
theorem AHigh05 : (List.range' 81 16).all (fun k => checkA (limit/k)) = true := AHigh05prefix15
end SunIdealNumeric

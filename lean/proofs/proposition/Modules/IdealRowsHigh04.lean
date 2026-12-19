import IdealNumericParts
namespace SunIdealNumeric
theorem RRow11990part6 : blocks chiPrefix (fun q => (q : Int)) 11990 11798 445 = (-30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11798 445 26 11991 (-30) (0) (-30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11990 11772 11991 (by decide)) (by decide)
theorem RRow11990part5 : blocks chiPrefix (fun q => (q : Int)) 11990 11830 204 = (-56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11830 204 32 445 (-26) (-30) (-56)
    (by decide) (by decide) (by decide) (RRow11990part6) (by decide)
theorem RRow11990part4 : blocks chiPrefix (fun q => (q : Int)) 11990 11862 132 = (-88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11862 132 32 204 (-32) (-56) (-88)
    (by decide) (by decide) (by decide) (RRow11990part5) (by decide)
theorem RRow11990part3 : blocks chiPrefix (fun q => (q : Int)) 11990 11894 97 = (128 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11894 97 32 132 (216) (-88) (128)
    (by decide) (by decide) (by decide) (RRow11990part4) (by decide)
theorem RRow11990part2 : blocks chiPrefix (fun q => (q : Int)) 11990 11926 65 = (191 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11926 65 32 97 (63) (128) (191)
    (by decide) (by decide) (by decide) (RRow11990part3) (by decide)
theorem RRow11990part1 : blocks chiPrefix (fun q => (q : Int)) 11990 11958 33 = (376 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11958 33 32 65 (185) (191) (376)
    (by decide) (by decide) (by decide) (RRow11990part2) (by decide)
theorem RRow11990part0 : blocks chiPrefix (fun q => (q : Int)) 11990 11990 1 = (13322 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11990 11990 1 32 33 (12946) (376) (13322)
    (by decide) (by decide) (by decide) (RRow11990part1) (by decide)
theorem RRow11990 : checkR 11990 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11990part0]
  decide
theorem ARow11990part6 : blocks rTable aTable 11990 11798 462 = (3188 : Int) := by
  exact blocks_piece rTable aTable 11990 11798 462 25 11991 (3188) (0) (3188)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11990 11773 11991 (by decide)) (by decide)
theorem ARow11990part5 : blocks rTable aTable 11990 11830 207 = (2083 : Int) := by
  exact blocks_piece rTable aTable 11990 11830 207 32 462 (-1105) (3188) (2083)
    (by decide) (by decide) (by decide) (ARow11990part6) (by decide)
theorem ARow11990part4 : blocks rTable aTable 11990 11862 134 = (1977 : Int) := by
  exact blocks_piece rTable aTable 11990 11862 134 32 207 (-106) (2083) (1977)
    (by decide) (by decide) (by decide) (ARow11990part5) (by decide)
theorem ARow11990part3 : blocks rTable aTable 11990 11894 98 = (1523 : Int) := by
  exact blocks_piece rTable aTable 11990 11894 98 32 134 (-454) (1977) (1523)
    (by decide) (by decide) (by decide) (ARow11990part4) (by decide)
theorem ARow11990part2 : blocks rTable aTable 11990 11926 66 = (1104 : Int) := by
  exact blocks_piece rTable aTable 11990 11926 66 32 98 (-419) (1523) (1104)
    (by decide) (by decide) (by decide) (ARow11990part3) (by decide)
theorem ARow11990part1 : blocks rTable aTable 11990 11958 34 = (1051 : Int) := by
  exact blocks_piece rTable aTable 11990 11958 34 32 66 (-53) (1104) (1051)
    (by decide) (by decide) (by decide) (ARow11990part2) (by decide)
theorem ARow11990part0 : blocks rTable aTable 11990 11990 2 = (35 : Int) := by
  exact blocks_piece rTable aTable 11990 11990 2 32 34 (-1016) (1051) (35)
    (by decide) (by decide) (by decide) (ARow11990part1) (by decide)
theorem ARow11990 : checkA 11990 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11990 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11990part0]
  decide
theorem RRow11809part6 : blocks chiPrefix (fun q => (q : Int)) 11809 11617 473 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11617 473 24 11810 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11809 11593 11810 (by decide)) (by decide)
theorem RRow11809part5 : blocks chiPrefix (fun q => (q : Int)) 11809 11649 208 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11649 208 32 473 (30) (21) (51)
    (by decide) (by decide) (by decide) (RRow11809part6) (by decide)
theorem RRow11809part4 : blocks chiPrefix (fun q => (q : Int)) 11809 11681 133 = (-94 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11681 133 32 208 (-145) (51) (-94)
    (by decide) (by decide) (by decide) (RRow11809part5) (by decide)
theorem RRow11809part3 : blocks chiPrefix (fun q => (q : Int)) 11809 11713 97 = (119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11713 97 32 133 (213) (-94) (119)
    (by decide) (by decide) (by decide) (RRow11809part4) (by decide)
theorem RRow11809part2 : blocks chiPrefix (fun q => (q : Int)) 11809 11745 65 = (180 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11745 65 32 97 (61) (119) (180)
    (by decide) (by decide) (by decide) (RRow11809part3) (by decide)
theorem RRow11809part1 : blocks chiPrefix (fun q => (q : Int)) 11809 11777 33 = (365 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11777 33 32 65 (185) (180) (365)
    (by decide) (by decide) (by decide) (RRow11809part2) (by decide)
theorem RRow11809part0 : blocks chiPrefix (fun q => (q : Int)) 11809 11809 1 = (13114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11809 11809 1 32 33 (12749) (365) (13114)
    (by decide) (by decide) (by decide) (RRow11809part1) (by decide)
theorem RRow11809 : checkR 11809 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11809part0]
  decide
theorem ARow11809part6 : blocks rTable aTable 11809 11617 493 = (3288 : Int) := by
  exact blocks_piece rTable aTable 11809 11617 493 23 11810 (3288) (0) (3288)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11809 11594 11810 (by decide)) (by decide)
theorem ARow11809part5 : blocks rTable aTable 11809 11649 211 = (2053 : Int) := by
  exact blocks_piece rTable aTable 11809 11649 211 32 493 (-1235) (3288) (2053)
    (by decide) (by decide) (by decide) (ARow11809part6) (by decide)
theorem ARow11809part4 : blocks rTable aTable 11809 11681 135 = (1983 : Int) := by
  exact blocks_piece rTable aTable 11809 11681 135 32 211 (-70) (2053) (1983)
    (by decide) (by decide) (by decide) (ARow11809part5) (by decide)
theorem ARow11809part3 : blocks rTable aTable 11809 11713 98 = (1533 : Int) := by
  exact blocks_piece rTable aTable 11809 11713 98 32 135 (-450) (1983) (1533)
    (by decide) (by decide) (by decide) (ARow11809part4) (by decide)
theorem ARow11809part2 : blocks rTable aTable 11809 11745 66 = (1084 : Int) := by
  exact blocks_piece rTable aTable 11809 11745 66 32 98 (-449) (1533) (1084)
    (by decide) (by decide) (by decide) (ARow11809part3) (by decide)
theorem ARow11809part1 : blocks rTable aTable 11809 11777 34 = (994 : Int) := by
  exact blocks_piece rTable aTable 11809 11777 34 32 66 (-90) (1084) (994)
    (by decide) (by decide) (by decide) (ARow11809part2) (by decide)
theorem ARow11809part0 : blocks rTable aTable 11809 11809 2 = (-7 : Int) := by
  exact blocks_piece rTable aTable 11809 11809 2 32 34 (-1001) (994) (-7)
    (by decide) (by decide) (by decide) (ARow11809part1) (by decide)
theorem ARow11809 : checkA 11809 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11809 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11809part0]
  decide
theorem RRow11633part6 : blocks chiPrefix (fun q => (q : Int)) 11633 11441 506 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11441 506 22 11634 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11633 11419 11634 (by decide)) (by decide)
theorem RRow11633part5 : blocks chiPrefix (fun q => (q : Int)) 11633 11473 212 = (-52 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11473 212 32 506 (-53) (1) (-52)
    (by decide) (by decide) (by decide) (RRow11633part6) (by decide)
theorem RRow11633part4 : blocks chiPrefix (fun q => (q : Int)) 11633 11505 134 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11505 134 32 212 (52) (-52) (0)
    (by decide) (by decide) (by decide) (RRow11633part5) (by decide)
theorem RRow11633part3 : blocks chiPrefix (fun q => (q : Int)) 11633 11537 97 = (121 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11537 97 32 134 (121) (0) (121)
    (by decide) (by decide) (by decide) (RRow11633part4) (by decide)
theorem RRow11633part2 : blocks chiPrefix (fun q => (q : Int)) 11633 11569 65 = (181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11569 65 32 97 (60) (121) (181)
    (by decide) (by decide) (by decide) (RRow11633part3) (by decide)
theorem RRow11633part1 : blocks chiPrefix (fun q => (q : Int)) 11633 11601 33 = (363 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11601 33 32 65 (182) (181) (363)
    (by decide) (by decide) (by decide) (RRow11633part2) (by decide)
theorem RRow11633part0 : blocks chiPrefix (fun q => (q : Int)) 11633 11633 1 = (12923 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11633 11633 1 32 33 (12560) (363) (12923)
    (by decide) (by decide) (by decide) (RRow11633part1) (by decide)
theorem RRow11633 : checkR 11633 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11633part0]
  decide
theorem ARow11633part6 : blocks rTable aTable 11633 11441 529 = (3454 : Int) := by
  exact blocks_piece rTable aTable 11633 11441 529 21 11634 (3454) (0) (3454)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11633 11420 11634 (by decide)) (by decide)
theorem ARow11633part5 : blocks rTable aTable 11633 11473 216 = (1997 : Int) := by
  exact blocks_piece rTable aTable 11633 11473 216 32 529 (-1457) (3454) (1997)
    (by decide) (by decide) (by decide) (ARow11633part6) (by decide)
theorem ARow11633part4 : blocks rTable aTable 11633 11505 136 = (1979 : Int) := by
  exact blocks_piece rTable aTable 11633 11505 136 32 216 (-18) (1997) (1979)
    (by decide) (by decide) (by decide) (ARow11633part5) (by decide)
theorem ARow11633part3 : blocks rTable aTable 11633 11537 98 = (1551 : Int) := by
  exact blocks_piece rTable aTable 11633 11537 98 32 136 (-428) (1979) (1551)
    (by decide) (by decide) (by decide) (ARow11633part4) (by decide)
theorem ARow11633part2 : blocks rTable aTable 11633 11569 66 = (1070 : Int) := by
  exact blocks_piece rTable aTable 11633 11569 66 32 98 (-481) (1551) (1070)
    (by decide) (by decide) (by decide) (ARow11633part3) (by decide)
theorem ARow11633part1 : blocks rTable aTable 11633 11601 34 = (955 : Int) := by
  exact blocks_piece rTable aTable 11633 11601 34 32 66 (-115) (1070) (955)
    (by decide) (by decide) (by decide) (ARow11633part2) (by decide)
theorem ARow11633part0 : blocks rTable aTable 11633 11633 2 = (8 : Int) := by
  exact blocks_piece rTable aTable 11633 11633 2 32 34 (-947) (955) (8)
    (by decide) (by decide) (by decide) (ARow11633part1) (by decide)
theorem ARow11633 : checkA 11633 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11633 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11633part0]
  decide
theorem RRow11461part6 : blocks chiPrefix (fun q => (q : Int)) 11461 11269 521 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11269 521 21 11462 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11461 11248 11462 (by decide)) (by decide)
theorem RRow11461part5 : blocks chiPrefix (fun q => (q : Int)) 11461 11301 213 = (-50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11301 213 32 521 (-77) (27) (-50)
    (by decide) (by decide) (by decide) (RRow11461part6) (by decide)
theorem RRow11461part4 : blocks chiPrefix (fun q => (q : Int)) 11461 11333 134 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11333 134 32 213 (52) (-50) (2)
    (by decide) (by decide) (by decide) (RRow11461part5) (by decide)
theorem RRow11461part3 : blocks chiPrefix (fun q => (q : Int)) 11461 11365 97 = (121 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11365 97 32 134 (119) (2) (121)
    (by decide) (by decide) (by decide) (RRow11461part4) (by decide)
theorem RRow11461part2 : blocks chiPrefix (fun q => (q : Int)) 11461 11397 65 = (181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11397 65 32 97 (60) (121) (181)
    (by decide) (by decide) (by decide) (RRow11461part3) (by decide)
theorem RRow11461part1 : blocks chiPrefix (fun q => (q : Int)) 11461 11429 33 = (361 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11429 33 32 65 (180) (181) (361)
    (by decide) (by decide) (by decide) (RRow11461part2) (by decide)
theorem RRow11461part0 : blocks chiPrefix (fun q => (q : Int)) 11461 11461 1 = (12734 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11461 11461 1 32 33 (12373) (361) (12734)
    (by decide) (by decide) (by decide) (RRow11461part1) (by decide)
theorem RRow11461 : checkR 11461 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11461part0]
  decide
theorem ARow11461part6 : blocks rTable aTable 11461 11269 546 = (3618 : Int) := by
  exact blocks_piece rTable aTable 11461 11269 546 20 11462 (3618) (0) (3618)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11461 11249 11462 (by decide)) (by decide)
theorem ARow11461part5 : blocks rTable aTable 11461 11301 217 = (1955 : Int) := by
  exact blocks_piece rTable aTable 11461 11301 217 32 546 (-1663) (3618) (1955)
    (by decide) (by decide) (by decide) (ARow11461part6) (by decide)
theorem ARow11461part4 : blocks rTable aTable 11461 11333 135 = (1941 : Int) := by
  exact blocks_piece rTable aTable 11461 11333 135 32 217 (-14) (1955) (1941)
    (by decide) (by decide) (by decide) (ARow11461part5) (by decide)
theorem ARow11461part3 : blocks rTable aTable 11461 11365 98 = (1559 : Int) := by
  exact blocks_piece rTable aTable 11461 11365 98 32 135 (-382) (1941) (1559)
    (by decide) (by decide) (by decide) (ARow11461part4) (by decide)
theorem ARow11461part2 : blocks rTable aTable 11461 11397 66 = (1106 : Int) := by
  exact blocks_piece rTable aTable 11461 11397 66 32 98 (-453) (1559) (1106)
    (by decide) (by decide) (by decide) (ARow11461part3) (by decide)
theorem ARow11461part1 : blocks rTable aTable 11461 11429 34 = (931 : Int) := by
  exact blocks_piece rTable aTable 11461 11429 34 32 66 (-175) (1106) (931)
    (by decide) (by decide) (by decide) (ARow11461part2) (by decide)
theorem ARow11461part0 : blocks rTable aTable 11461 11461 2 = (23 : Int) := by
  exact blocks_piece rTable aTable 11461 11461 2 32 34 (-908) (931) (23)
    (by decide) (by decide) (by decide) (ARow11461part1) (by decide)
theorem ARow11461 : checkA 11461 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11461 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11461part0]
  decide
theorem RRow11295part6 : blocks chiPrefix (fun q => (q : Int)) 11295 11103 565 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11103 565 19 11296 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11295 11084 11296 (by decide)) (by decide)
theorem RRow11295part5 : blocks chiPrefix (fun q => (q : Int)) 11295 11135 218 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11135 218 32 565 (25) (-20) (5)
    (by decide) (by decide) (by decide) (RRow11295part6) (by decide)
theorem RRow11295part4 : blocks chiPrefix (fun q => (q : Int)) 11295 11167 135 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11167 135 32 218 (0) (5) (5)
    (by decide) (by decide) (by decide) (RRow11295part5) (by decide)
theorem RRow11295part3 : blocks chiPrefix (fun q => (q : Int)) 11295 11199 97 = (125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11199 97 32 135 (120) (5) (125)
    (by decide) (by decide) (by decide) (RRow11295part4) (by decide)
theorem RRow11295part2 : blocks chiPrefix (fun q => (q : Int)) 11295 11231 65 = (185 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11231 65 32 97 (60) (125) (185)
    (by decide) (by decide) (by decide) (RRow11295part3) (by decide)
theorem RRow11295part1 : blocks chiPrefix (fun q => (q : Int)) 11295 11263 33 = (359 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11263 33 32 65 (174) (185) (359)
    (by decide) (by decide) (by decide) (RRow11295part2) (by decide)
theorem RRow11295part0 : blocks chiPrefix (fun q => (q : Int)) 11295 11295 1 = (12553 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11295 11295 1 32 33 (12194) (359) (12553)
    (by decide) (by decide) (by decide) (RRow11295part1) (by decide)
theorem RRow11295 : checkR 11295 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11295part0]
  decide
theorem ARow11295part6 : blocks rTable aTable 11295 11103 595 = (4003 : Int) := by
  exact blocks_piece rTable aTable 11295 11103 595 18 11296 (4003) (0) (4003)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11295 11085 11296 (by decide)) (by decide)
theorem ARow11295part5 : blocks rTable aTable 11295 11135 222 = (1948 : Int) := by
  exact blocks_piece rTable aTable 11295 11135 222 32 595 (-2055) (4003) (1948)
    (by decide) (by decide) (by decide) (ARow11295part6) (by decide)
theorem ARow11295part4 : blocks rTable aTable 11295 11167 137 = (1930 : Int) := by
  exact blocks_piece rTable aTable 11295 11167 137 32 222 (-18) (1948) (1930)
    (by decide) (by decide) (by decide) (ARow11295part5) (by decide)
theorem ARow11295part3 : blocks rTable aTable 11295 11199 98 = (1544 : Int) := by
  exact blocks_piece rTable aTable 11295 11199 98 32 137 (-386) (1930) (1544)
    (by decide) (by decide) (by decide) (ARow11295part4) (by decide)
theorem ARow11295part2 : blocks rTable aTable 11295 11231 66 = (1099 : Int) := by
  exact blocks_piece rTable aTable 11295 11231 66 32 98 (-445) (1544) (1099)
    (by decide) (by decide) (by decide) (ARow11295part3) (by decide)
theorem ARow11295part1 : blocks rTable aTable 11295 11263 34 = (930 : Int) := by
  exact blocks_piece rTable aTable 11295 11263 34 32 66 (-169) (1099) (930)
    (by decide) (by decide) (by decide) (ARow11295part2) (by decide)
theorem ARow11295part0 : blocks rTable aTable 11295 11295 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 11295 11295 2 32 34 (-868) (930) (62)
    (by decide) (by decide) (by decide) (ARow11295part1) (by decide)
theorem ARow11295 : checkA 11295 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11295 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11295part0]
  decide
theorem RRow11134part6 : blocks chiPrefix (fun q => (q : Int)) 11134 10942 587 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 10942 587 18 11135 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 11134 10924 11135 (by decide)) (by decide)
theorem RRow11134part5 : blocks chiPrefix (fun q => (q : Int)) 11134 10974 219 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 10974 219 32 587 (2) (-6) (-4)
    (by decide) (by decide) (by decide) (RRow11134part6) (by decide)
theorem RRow11134part4 : blocks chiPrefix (fun q => (q : Int)) 11134 11006 135 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 11006 135 32 219 (2) (-4) (-2)
    (by decide) (by decide) (by decide) (RRow11134part5) (by decide)
theorem RRow11134part3 : blocks chiPrefix (fun q => (q : Int)) 11134 11038 97 = (113 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 11038 97 32 135 (115) (-2) (113)
    (by decide) (by decide) (by decide) (RRow11134part4) (by decide)
theorem RRow11134part2 : blocks chiPrefix (fun q => (q : Int)) 11134 11070 65 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 11070 65 32 97 (61) (113) (174)
    (by decide) (by decide) (by decide) (RRow11134part3) (by decide)
theorem RRow11134part1 : blocks chiPrefix (fun q => (q : Int)) 11134 11102 33 = (348 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 11102 33 32 65 (174) (174) (348)
    (by decide) (by decide) (by decide) (RRow11134part2) (by decide)
theorem RRow11134part0 : blocks chiPrefix (fun q => (q : Int)) 11134 11134 1 = (12369 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 11134 11134 1 32 33 (12021) (348) (12369)
    (by decide) (by decide) (by decide) (RRow11134part1) (by decide)
theorem RRow11134 : checkR 11134 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow11134part0]
  decide
theorem ARow11134part6 : blocks rTable aTable 11134 10942 619 = (4108 : Int) := by
  exact blocks_piece rTable aTable 11134 10942 619 17 11135 (4108) (0) (4108)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 11134 10925 11135 (by decide)) (by decide)
theorem ARow11134part5 : blocks rTable aTable 11134 10974 223 = (1925 : Int) := by
  exact blocks_piece rTable aTable 11134 10974 223 32 619 (-2183) (4108) (1925)
    (by decide) (by decide) (by decide) (ARow11134part6) (by decide)
theorem ARow11134part4 : blocks rTable aTable 11134 11006 136 = (1873 : Int) := by
  exact blocks_piece rTable aTable 11134 11006 136 32 223 (-52) (1925) (1873)
    (by decide) (by decide) (by decide) (ARow11134part5) (by decide)
theorem ARow11134part3 : blocks rTable aTable 11134 11038 98 = (1559 : Int) := by
  exact blocks_piece rTable aTable 11134 11038 98 32 136 (-314) (1873) (1559)
    (by decide) (by decide) (by decide) (ARow11134part4) (by decide)
theorem ARow11134part2 : blocks rTable aTable 11134 11070 66 = (1166 : Int) := by
  exact blocks_piece rTable aTable 11134 11070 66 32 98 (-393) (1559) (1166)
    (by decide) (by decide) (by decide) (ARow11134part3) (by decide)
theorem ARow11134part1 : blocks rTable aTable 11134 11102 34 = (938 : Int) := by
  exact blocks_piece rTable aTable 11134 11102 34 32 66 (-228) (1166) (938)
    (by decide) (by decide) (by decide) (ARow11134part2) (by decide)
theorem ARow11134part0 : blocks rTable aTable 11134 11134 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 11134 11134 2 32 34 (-860) (938) (78)
    (by decide) (by decide) (by decide) (ARow11134part1) (by decide)
theorem ARow11134 : checkA 11134 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (11134 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow11134part0]
  decide
theorem RRow10977part6 : blocks chiPrefix (fun q => (q : Int)) 10977 10785 646 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10785 646 16 10978 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10977 10769 10978 (by decide)) (by decide)
theorem RRow10977part5 : blocks chiPrefix (fun q => (q : Int)) 10977 10817 225 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10817 225 32 646 (46) (2) (48)
    (by decide) (by decide) (by decide) (RRow10977part6) (by decide)
theorem RRow10977part4 : blocks chiPrefix (fun q => (q : Int)) 10977 10849 136 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10849 136 32 225 (33) (48) (81)
    (by decide) (by decide) (by decide) (RRow10977part5) (by decide)
theorem RRow10977part3 : blocks chiPrefix (fun q => (q : Int)) 10977 10881 97 = (116 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10881 97 32 136 (35) (81) (116)
    (by decide) (by decide) (by decide) (RRow10977part4) (by decide)
theorem RRow10977part2 : blocks chiPrefix (fun q => (q : Int)) 10977 10913 65 = (172 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10913 65 32 97 (56) (116) (172)
    (by decide) (by decide) (by decide) (RRow10977part3) (by decide)
theorem RRow10977part1 : blocks chiPrefix (fun q => (q : Int)) 10977 10945 33 = (344 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10945 33 32 65 (172) (172) (344)
    (by decide) (by decide) (by decide) (RRow10977part2) (by decide)
theorem RRow10977part0 : blocks chiPrefix (fun q => (q : Int)) 10977 10977 1 = (12194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10977 10977 1 32 33 (11850) (344) (12194)
    (by decide) (by decide) (by decide) (RRow10977part1) (by decide)
theorem RRow10977 : checkR 10977 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10977part0]
  decide
theorem ARow10977part6 : blocks rTable aTable 10977 10785 687 = (4120 : Int) := by
  exact blocks_piece rTable aTable 10977 10785 687 15 10978 (4120) (0) (4120)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10977 10770 10978 (by decide)) (by decide)
theorem ARow10977part5 : blocks rTable aTable 10977 10817 229 = (1991 : Int) := by
  exact blocks_piece rTable aTable 10977 10817 229 32 687 (-2129) (4120) (1991)
    (by decide) (by decide) (by decide) (ARow10977part6) (by decide)
theorem ARow10977part4 : blocks rTable aTable 10977 10849 138 = (1887 : Int) := by
  exact blocks_piece rTable aTable 10977 10849 138 32 229 (-104) (1991) (1887)
    (by decide) (by decide) (by decide) (ARow10977part5) (by decide)
theorem ARow10977part3 : blocks rTable aTable 10977 10881 98 = (1571 : Int) := by
  exact blocks_piece rTable aTable 10977 10881 98 32 138 (-316) (1887) (1571)
    (by decide) (by decide) (by decide) (ARow10977part4) (by decide)
theorem ARow10977part2 : blocks rTable aTable 10977 10913 66 = (1192 : Int) := by
  exact blocks_piece rTable aTable 10977 10913 66 32 98 (-379) (1571) (1192)
    (by decide) (by decide) (by decide) (ARow10977part3) (by decide)
theorem ARow10977part1 : blocks rTable aTable 10977 10945 34 = (903 : Int) := by
  exact blocks_piece rTable aTable 10977 10945 34 32 66 (-289) (1192) (903)
    (by decide) (by decide) (by decide) (ARow10977part2) (by decide)
theorem ARow10977part0 : blocks rTable aTable 10977 10977 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 10977 10977 2 32 34 (-814) (903) (89)
    (by decide) (by decide) (by decide) (ARow10977part1) (by decide)
theorem ARow10977 : checkA 10977 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10977 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10977part0]
  decide
theorem RRow10825part6 : blocks chiPrefix (fun q => (q : Int)) 10825 10633 677 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10633 677 15 10826 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10825 10618 10826 (by decide)) (by decide)
theorem RRow10825part5 : blocks chiPrefix (fun q => (q : Int)) 10825 10665 226 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10665 226 32 677 (19) (-16) (3)
    (by decide) (by decide) (by decide) (RRow10825part6) (by decide)
theorem RRow10825part4 : blocks chiPrefix (fun q => (q : Int)) 10825 10697 136 = (85 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10697 136 32 226 (82) (3) (85)
    (by decide) (by decide) (by decide) (RRow10825part5) (by decide)
theorem RRow10825part3 : blocks chiPrefix (fun q => (q : Int)) 10825 10729 97 = (118 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10729 97 32 136 (33) (85) (118)
    (by decide) (by decide) (by decide) (RRow10825part4) (by decide)
theorem RRow10825part2 : blocks chiPrefix (fun q => (q : Int)) 10825 10761 65 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10761 65 32 97 (56) (118) (174)
    (by decide) (by decide) (by decide) (RRow10825part3) (by decide)
theorem RRow10825part1 : blocks chiPrefix (fun q => (q : Int)) 10825 10793 33 = (343 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10793 33 32 65 (169) (174) (343)
    (by decide) (by decide) (by decide) (RRow10825part2) (by decide)
theorem RRow10825part0 : blocks chiPrefix (fun q => (q : Int)) 10825 10825 1 = (12029 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10825 10825 1 32 33 (11686) (343) (12029)
    (by decide) (by decide) (by decide) (RRow10825part1) (by decide)
theorem RRow10825 : checkR 10825 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10825part0]
  decide
theorem ARow10825part6 : blocks rTable aTable 10825 10633 722 = (4096 : Int) := by
  exact blocks_piece rTable aTable 10825 10633 722 14 10826 (4096) (0) (4096)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10825 10619 10826 (by decide)) (by decide)
theorem ARow10825part5 : blocks rTable aTable 10825 10665 231 = (1969 : Int) := by
  exact blocks_piece rTable aTable 10825 10665 231 32 722 (-2127) (4096) (1969)
    (by decide) (by decide) (by decide) (ARow10825part6) (by decide)
theorem ARow10825part4 : blocks rTable aTable 10825 10697 138 = (1873 : Int) := by
  exact blocks_piece rTable aTable 10825 10697 138 32 231 (-96) (1969) (1873)
    (by decide) (by decide) (by decide) (ARow10825part5) (by decide)
theorem ARow10825part3 : blocks rTable aTable 10825 10729 98 = (1575 : Int) := by
  exact blocks_piece rTable aTable 10825 10729 98 32 138 (-298) (1873) (1575)
    (by decide) (by decide) (by decide) (ARow10825part4) (by decide)
theorem ARow10825part2 : blocks rTable aTable 10825 10761 66 = (1184 : Int) := by
  exact blocks_piece rTable aTable 10825 10761 66 32 98 (-391) (1575) (1184)
    (by decide) (by decide) (by decide) (ARow10825part3) (by decide)
theorem ARow10825part1 : blocks rTable aTable 10825 10793 34 = (861 : Int) := by
  exact blocks_piece rTable aTable 10825 10793 34 32 66 (-323) (1184) (861)
    (by decide) (by decide) (by decide) (ARow10825part2) (by decide)
theorem ARow10825part0 : blocks rTable aTable 10825 10825 2 = (110 : Int) := by
  exact blocks_piece rTable aTable 10825 10825 2 32 34 (-751) (861) (110)
    (by decide) (by decide) (by decide) (ARow10825part1) (by decide)
theorem ARow10825 : checkA 10825 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10825 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10825part0]
  decide
theorem RRow10676part6 : blocks chiPrefix (fun q => (q : Int)) 10676 10484 763 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10484 763 13 10677 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10676 10471 10677 (by decide)) (by decide)
theorem RRow10676part5 : blocks chiPrefix (fun q => (q : Int)) 10676 10516 233 = (48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10516 233 32 763 (46) (2) (48)
    (by decide) (by decide) (by decide) (RRow10676part6) (by decide)
theorem RRow10676part4 : blocks chiPrefix (fun q => (q : Int)) 10676 10548 137 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10548 137 32 233 (33) (48) (81)
    (by decide) (by decide) (by decide) (RRow10676part5) (by decide)
theorem RRow10676part3 : blocks chiPrefix (fun q => (q : Int)) 10676 10580 97 = (112 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10580 97 32 137 (31) (81) (112)
    (by decide) (by decide) (by decide) (RRow10676part4) (by decide)
theorem RRow10676part2 : blocks chiPrefix (fun q => (q : Int)) 10676 10612 65 = (168 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10612 65 32 97 (56) (112) (168)
    (by decide) (by decide) (by decide) (RRow10676part3) (by decide)
theorem RRow10676part1 : blocks chiPrefix (fun q => (q : Int)) 10676 10644 33 = (333 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10644 33 32 65 (165) (168) (333)
    (by decide) (by decide) (by decide) (RRow10676part2) (by decide)
theorem RRow10676part0 : blocks chiPrefix (fun q => (q : Int)) 10676 10676 1 = (11858 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10676 10676 1 32 33 (11525) (333) (11858)
    (by decide) (by decide) (by decide) (RRow10676part1) (by decide)
theorem RRow10676 : checkR 10676 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10676part0]
  decide
theorem ARow10676part6 : blocks rTable aTable 10676 10484 822 = (4194 : Int) := by
  exact blocks_piece rTable aTable 10676 10484 822 12 10677 (4194) (0) (4194)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10676 10472 10677 (by decide)) (by decide)
theorem ARow10676part5 : blocks rTable aTable 10676 10516 238 = (1973 : Int) := by
  exact blocks_piece rTable aTable 10676 10516 238 32 822 (-2221) (4194) (1973)
    (by decide) (by decide) (by decide) (ARow10676part6) (by decide)
theorem ARow10676part4 : blocks rTable aTable 10676 10548 139 = (1868 : Int) := by
  exact blocks_piece rTable aTable 10676 10548 139 32 238 (-105) (1973) (1868)
    (by decide) (by decide) (by decide) (ARow10676part5) (by decide)
theorem ARow10676part3 : blocks rTable aTable 10676 10580 98 = (1604 : Int) := by
  exact blocks_piece rTable aTable 10676 10580 98 32 139 (-264) (1868) (1604)
    (by decide) (by decide) (by decide) (ARow10676part4) (by decide)
theorem ARow10676part2 : blocks rTable aTable 10676 10612 66 = (1199 : Int) := by
  exact blocks_piece rTable aTable 10676 10612 66 32 98 (-405) (1604) (1199)
    (by decide) (by decide) (by decide) (ARow10676part3) (by decide)
theorem ARow10676part1 : blocks rTable aTable 10676 10644 34 = (851 : Int) := by
  exact blocks_piece rTable aTable 10676 10644 34 32 66 (-348) (1199) (851)
    (by decide) (by decide) (by decide) (ARow10676part2) (by decide)
theorem ARow10676part0 : blocks rTable aTable 10676 10676 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 10676 10676 2 32 34 (-756) (851) (95)
    (by decide) (by decide) (by decide) (ARow10676part1) (by decide)
theorem ARow10676 : checkA 10676 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10676 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10676part0]
  decide
theorem RRow10532part6 : blocks chiPrefix (fun q => (q : Int)) 10532 10340 811 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10340 811 12 10533 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10532 10328 10533 (by decide)) (by decide)
theorem RRow10532part5 : blocks chiPrefix (fun q => (q : Int)) 10532 10372 235 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10372 235 32 811 (0) (2) (2)
    (by decide) (by decide) (by decide) (RRow10532part6) (by decide)
theorem RRow10532part4 : blocks chiPrefix (fun q => (q : Int)) 10532 10404 137 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10404 137 32 235 (76) (2) (78)
    (by decide) (by decide) (by decide) (RRow10532part5) (by decide)
theorem RRow10532part3 : blocks chiPrefix (fun q => (q : Int)) 10532 10436 97 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10436 97 32 137 (32) (78) (110)
    (by decide) (by decide) (by decide) (RRow10532part4) (by decide)
theorem RRow10532part2 : blocks chiPrefix (fun q => (q : Int)) 10532 10468 65 = (166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10468 65 32 97 (56) (110) (166)
    (by decide) (by decide) (by decide) (RRow10532part3) (by decide)
theorem RRow10532part1 : blocks chiPrefix (fun q => (q : Int)) 10532 10500 33 = (327 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10500 33 32 65 (161) (166) (327)
    (by decide) (by decide) (by decide) (RRow10532part2) (by decide)
theorem RRow10532part0 : blocks chiPrefix (fun q => (q : Int)) 10532 10532 1 = (11698 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10532 10532 1 32 33 (11371) (327) (11698)
    (by decide) (by decide) (by decide) (RRow10532part1) (by decide)
theorem RRow10532 : checkR 10532 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10532part0]
  decide
theorem ARow10532part6 : blocks rTable aTable 10532 10340 878 = (4230 : Int) := by
  exact blocks_piece rTable aTable 10532 10340 878 11 10533 (4230) (0) (4230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10532 10329 10533 (by decide)) (by decide)
theorem ARow10532part5 : blocks rTable aTable 10532 10372 240 = (1992 : Int) := by
  exact blocks_piece rTable aTable 10532 10372 240 32 878 (-2238) (4230) (1992)
    (by decide) (by decide) (by decide) (ARow10532part6) (by decide)
theorem ARow10532part4 : blocks rTable aTable 10532 10404 139 = (1869 : Int) := by
  exact blocks_piece rTable aTable 10532 10404 139 32 240 (-123) (1992) (1869)
    (by decide) (by decide) (by decide) (ARow10532part5) (by decide)
theorem ARow10532part3 : blocks rTable aTable 10532 10436 98 = (1599 : Int) := by
  exact blocks_piece rTable aTable 10532 10436 98 32 139 (-270) (1869) (1599)
    (by decide) (by decide) (by decide) (ARow10532part4) (by decide)
theorem ARow10532part2 : blocks rTable aTable 10532 10468 66 = (1178 : Int) := by
  exact blocks_piece rTable aTable 10532 10468 66 32 98 (-421) (1599) (1178)
    (by decide) (by decide) (by decide) (ARow10532part3) (by decide)
theorem ARow10532part1 : blocks rTable aTable 10532 10500 34 = (838 : Int) := by
  exact blocks_piece rTable aTable 10532 10500 34 32 66 (-340) (1178) (838)
    (by decide) (by decide) (by decide) (ARow10532part2) (by decide)
theorem ARow10532part0 : blocks rTable aTable 10532 10532 2 = (143 : Int) := by
  exact blocks_piece rTable aTable 10532 10532 2 32 34 (-695) (838) (143)
    (by decide) (by decide) (by decide) (ARow10532part1) (by decide)
theorem ARow10532 : checkA 10532 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10532 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10532part0]
  decide
theorem RRow10392part6 : blocks chiPrefix (fun q => (q : Int)) 10392 10200 945 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10200 945 10 10393 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10392 10190 10393 (by decide)) (by decide)
theorem RRow10392part5 : blocks chiPrefix (fun q => (q : Int)) 10392 10232 242 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10232 242 32 945 (-16) (11) (-5)
    (by decide) (by decide) (by decide) (RRow10392part6) (by decide)
theorem RRow10392part4 : blocks chiPrefix (fun q => (q : Int)) 10392 10264 139 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10264 139 32 242 (1) (-5) (-4)
    (by decide) (by decide) (by decide) (RRow10392part5) (by decide)
theorem RRow10392part3 : blocks chiPrefix (fun q => (q : Int)) 10392 10296 97 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10296 97 32 139 (107) (-4) (103)
    (by decide) (by decide) (by decide) (RRow10392part4) (by decide)
theorem RRow10392part2 : blocks chiPrefix (fun q => (q : Int)) 10392 10328 65 = (158 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10328 65 32 97 (55) (103) (158)
    (by decide) (by decide) (by decide) (RRow10392part3) (by decide)
theorem RRow10392part1 : blocks chiPrefix (fun q => (q : Int)) 10392 10360 33 = (320 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10360 33 32 65 (162) (158) (320)
    (by decide) (by decide) (by decide) (RRow10392part2) (by decide)
theorem RRow10392part0 : blocks chiPrefix (fun q => (q : Int)) 10392 10392 1 = (11539 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10392 10392 1 32 33 (11219) (320) (11539)
    (by decide) (by decide) (by decide) (RRow10392part1) (by decide)
theorem RRow10392 : checkR 10392 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10392part0]
  decide
theorem ARow10392part6 : blocks rTable aTable 10392 10200 1040 = (3739 : Int) := by
  exact blocks_piece rTable aTable 10392 10200 1040 9 10393 (3739) (0) (3739)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10392 10191 10393 (by decide)) (by decide)
theorem ARow10392part5 : blocks rTable aTable 10392 10232 248 = (1992 : Int) := by
  exact blocks_piece rTable aTable 10392 10232 248 32 1040 (-1747) (3739) (1992)
    (by decide) (by decide) (by decide) (ARow10392part6) (by decide)
theorem ARow10392part4 : blocks rTable aTable 10392 10264 141 = (1883 : Int) := by
  exact blocks_piece rTable aTable 10392 10264 141 32 248 (-109) (1992) (1883)
    (by decide) (by decide) (by decide) (ARow10392part5) (by decide)
theorem ARow10392part3 : blocks rTable aTable 10392 10296 98 = (1601 : Int) := by
  exact blocks_piece rTable aTable 10392 10296 98 32 141 (-282) (1883) (1601)
    (by decide) (by decide) (by decide) (ARow10392part4) (by decide)
theorem ARow10392part2 : blocks rTable aTable 10392 10328 66 = (1168 : Int) := by
  exact blocks_piece rTable aTable 10392 10328 66 32 98 (-433) (1601) (1168)
    (by decide) (by decide) (by decide) (ARow10392part3) (by decide)
theorem ARow10392part1 : blocks rTable aTable 10392 10360 34 = (775 : Int) := by
  exact blocks_piece rTable aTable 10392 10360 34 32 66 (-393) (1168) (775)
    (by decide) (by decide) (by decide) (ARow10392part2) (by decide)
theorem ARow10392part0 : blocks rTable aTable 10392 10392 2 = (150 : Int) := by
  exact blocks_piece rTable aTable 10392 10392 2 32 34 (-625) (775) (150)
    (by decide) (by decide) (by decide) (ARow10392part1) (by decide)
theorem ARow10392 : checkA 10392 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10392 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10392part0]
  decide
theorem RRow10255part6 : blocks chiPrefix (fun q => (q : Int)) 10255 10063 1026 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10063 1026 9 10256 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10255 10054 10256 (by decide)) (by decide)
theorem RRow10255part5 : blocks chiPrefix (fun q => (q : Int)) 10255 10095 245 = (-36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10095 245 32 1026 (-37) (1) (-36)
    (by decide) (by decide) (by decide) (RRow10255part6) (by decide)
theorem RRow10255part4 : blocks chiPrefix (fun q => (q : Int)) 10255 10127 139 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10127 139 32 245 (42) (-36) (6)
    (by decide) (by decide) (by decide) (RRow10255part5) (by decide)
theorem RRow10255part3 : blocks chiPrefix (fun q => (q : Int)) 10255 10159 97 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10159 97 32 139 (104) (6) (110)
    (by decide) (by decide) (by decide) (RRow10255part4) (by decide)
theorem RRow10255part2 : blocks chiPrefix (fun q => (q : Int)) 10255 10191 65 = (164 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10191 65 32 97 (54) (110) (164)
    (by decide) (by decide) (by decide) (RRow10255part3) (by decide)
theorem RRow10255part1 : blocks chiPrefix (fun q => (q : Int)) 10255 10223 33 = (324 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10223 33 32 65 (160) (164) (324)
    (by decide) (by decide) (by decide) (RRow10255part2) (by decide)
theorem RRow10255part0 : blocks chiPrefix (fun q => (q : Int)) 10255 10255 1 = (11396 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10255 10255 1 32 33 (11072) (324) (11396)
    (by decide) (by decide) (by decide) (RRow10255part1) (by decide)
theorem RRow10255 : checkR 10255 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10255part0]
  decide
theorem ARow10255part6 : blocks rTable aTable 10255 10063 1140 = (3318 : Int) := by
  exact blocks_piece rTable aTable 10255 10063 1140 8 10256 (3318) (0) (3318)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10255 10055 10256 (by decide)) (by decide)
theorem ARow10255part5 : blocks rTable aTable 10255 10095 251 = (1951 : Int) := by
  exact blocks_piece rTable aTable 10255 10095 251 32 1140 (-1367) (3318) (1951)
    (by decide) (by decide) (by decide) (ARow10255part6) (by decide)
theorem ARow10255part4 : blocks rTable aTable 10255 10127 141 = (1868 : Int) := by
  exact blocks_piece rTable aTable 10255 10127 141 32 251 (-83) (1951) (1868)
    (by decide) (by decide) (by decide) (ARow10255part5) (by decide)
theorem ARow10255part3 : blocks rTable aTable 10255 10159 98 = (1569 : Int) := by
  exact blocks_piece rTable aTable 10255 10159 98 32 141 (-299) (1868) (1569)
    (by decide) (by decide) (by decide) (ARow10255part4) (by decide)
theorem ARow10255part2 : blocks rTable aTable 10255 10191 66 = (1140 : Int) := by
  exact blocks_piece rTable aTable 10255 10191 66 32 98 (-429) (1569) (1140)
    (by decide) (by decide) (by decide) (ARow10255part3) (by decide)
theorem ARow10255part1 : blocks rTable aTable 10255 10223 34 = (783 : Int) := by
  exact blocks_piece rTable aTable 10255 10223 34 32 66 (-357) (1140) (783)
    (by decide) (by decide) (by decide) (ARow10255part2) (by decide)
theorem ARow10255part0 : blocks rTable aTable 10255 10255 2 = (147 : Int) := by
  exact blocks_piece rTable aTable 10255 10255 2 32 34 (-636) (783) (147)
    (by decide) (by decide) (by decide) (ARow10255part1) (by decide)
theorem ARow10255 : checkA 10255 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10255 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10255part0]
  decide
theorem RRow10122part6 : blocks chiPrefix (fun q => (q : Int)) 10122 9930 1125 = (-10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 9930 1125 8 10123 (-10) (0) (-10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 10122 9922 10123 (by decide)) (by decide)
theorem RRow10122part5 : blocks chiPrefix (fun q => (q : Int)) 10122 9962 247 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 9962 247 32 1125 (15) (-10) (5)
    (by decide) (by decide) (by decide) (RRow10122part6) (by decide)
theorem RRow10122part4 : blocks chiPrefix (fun q => (q : Int)) 10122 9994 139 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 9994 139 32 247 (2) (5) (7)
    (by decide) (by decide) (by decide) (RRow10122part5) (by decide)
theorem RRow10122part3 : blocks chiPrefix (fun q => (q : Int)) 10122 10026 97 = (112 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 10026 97 32 139 (105) (7) (112)
    (by decide) (by decide) (by decide) (RRow10122part4) (by decide)
theorem RRow10122part2 : blocks chiPrefix (fun q => (q : Int)) 10122 10058 65 = (163 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 10058 65 32 97 (51) (112) (163)
    (by decide) (by decide) (by decide) (RRow10122part3) (by decide)
theorem RRow10122part1 : blocks chiPrefix (fun q => (q : Int)) 10122 10090 33 = (321 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 10090 33 32 65 (158) (163) (321)
    (by decide) (by decide) (by decide) (RRow10122part2) (by decide)
theorem RRow10122part0 : blocks chiPrefix (fun q => (q : Int)) 10122 10122 1 = (11247 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 10122 10122 1 32 33 (10926) (321) (11247)
    (by decide) (by decide) (by decide) (RRow10122part1) (by decide)
theorem RRow10122 : checkR 10122 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow10122part0]
  decide
theorem ARow10122part6 : blocks rTable aTable 10122 9930 1266 = (3277 : Int) := by
  exact blocks_piece rTable aTable 10122 9930 1266 7 10123 (3277) (0) (3277)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 10122 9923 10123 (by decide)) (by decide)
theorem ARow10122part5 : blocks rTable aTable 10122 9962 254 = (1924 : Int) := by
  exact blocks_piece rTable aTable 10122 9962 254 32 1266 (-1353) (3277) (1924)
    (by decide) (by decide) (by decide) (ARow10122part6) (by decide)
theorem ARow10122part4 : blocks rTable aTable 10122 9994 141 = (1853 : Int) := by
  exact blocks_piece rTable aTable 10122 9994 141 32 254 (-71) (1924) (1853)
    (by decide) (by decide) (by decide) (ARow10122part5) (by decide)
theorem ARow10122part3 : blocks rTable aTable 10122 10026 98 = (1578 : Int) := by
  exact blocks_piece rTable aTable 10122 10026 98 32 141 (-275) (1853) (1578)
    (by decide) (by decide) (by decide) (ARow10122part4) (by decide)
theorem ARow10122part2 : blocks rTable aTable 10122 10058 66 = (1153 : Int) := by
  exact blocks_piece rTable aTable 10122 10058 66 32 98 (-425) (1578) (1153)
    (by decide) (by decide) (by decide) (ARow10122part3) (by decide)
theorem ARow10122part1 : blocks rTable aTable 10122 10090 34 = (774 : Int) := by
  exact blocks_piece rTable aTable 10122 10090 34 32 66 (-379) (1153) (774)
    (by decide) (by decide) (by decide) (ARow10122part2) (by decide)
theorem ARow10122part0 : blocks rTable aTable 10122 10122 2 = (154 : Int) := by
  exact blocks_piece rTable aTable 10122 10122 2 32 34 (-620) (774) (154)
    (by decide) (by decide) (by decide) (ARow10122part1) (by decide)
theorem ARow10122 : checkA 10122 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (10122 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow10122part0]
  decide
theorem RRow9992part6 : blocks chiPrefix (fun q => (q : Int)) 9992 9800 1428 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9800 1428 6 9993 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9992 9794 9993 (by decide)) (by decide)
theorem RRow9992part5 : blocks chiPrefix (fun q => (q : Int)) 9992 9832 257 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9832 257 32 1428 (42) (-6) (36)
    (by decide) (by decide) (by decide) (RRow9992part6) (by decide)
theorem RRow9992part4 : blocks chiPrefix (fun q => (q : Int)) 9992 9864 141 = (-71 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9864 141 32 257 (-107) (36) (-71)
    (by decide) (by decide) (by decide) (RRow9992part5) (by decide)
theorem RRow9992part3 : blocks chiPrefix (fun q => (q : Int)) 9992 9896 97 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9896 97 32 141 (174) (-71) (103)
    (by decide) (by decide) (by decide) (RRow9992part4) (by decide)
theorem RRow9992part2 : blocks chiPrefix (fun q => (q : Int)) 9992 9928 65 = (156 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9928 65 32 97 (53) (103) (156)
    (by decide) (by decide) (by decide) (RRow9992part3) (by decide)
theorem RRow9992part1 : blocks chiPrefix (fun q => (q : Int)) 9992 9960 33 = (310 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9960 33 32 65 (154) (156) (310)
    (by decide) (by decide) (by decide) (RRow9992part2) (by decide)
theorem RRow9992part0 : blocks chiPrefix (fun q => (q : Int)) 9992 9992 1 = (11097 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9992 9992 1 32 33 (10787) (310) (11097)
    (by decide) (by decide) (by decide) (RRow9992part1) (by decide)
theorem RRow9992 : checkR 9992 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9992part0]
  decide
theorem ARow9992part6 : blocks rTable aTable 9992 9800 1666 = (2778 : Int) := by
  exact blocks_piece rTable aTable 9992 9800 1666 5 9993 (2778) (0) (2778)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9992 9795 9993 (by decide)) (by decide)
theorem ARow9992part5 : blocks rTable aTable 9992 9832 263 = (1856 : Int) := by
  exact blocks_piece rTable aTable 9992 9832 263 32 1666 (-922) (2778) (1856)
    (by decide) (by decide) (by decide) (ARow9992part6) (by decide)
theorem ARow9992part4 : blocks rTable aTable 9992 9864 143 = (1814 : Int) := by
  exact blocks_piece rTable aTable 9992 9864 143 32 263 (-42) (1856) (1814)
    (by decide) (by decide) (by decide) (ARow9992part5) (by decide)
theorem ARow9992part3 : blocks rTable aTable 9992 9896 98 = (1596 : Int) := by
  exact blocks_piece rTable aTable 9992 9896 98 32 143 (-218) (1814) (1596)
    (by decide) (by decide) (by decide) (ARow9992part4) (by decide)
theorem ARow9992part2 : blocks rTable aTable 9992 9928 66 = (1183 : Int) := by
  exact blocks_piece rTable aTable 9992 9928 66 32 98 (-413) (1596) (1183)
    (by decide) (by decide) (by decide) (ARow9992part3) (by decide)
theorem ARow9992part1 : blocks rTable aTable 9992 9960 34 = (755 : Int) := by
  exact blocks_piece rTable aTable 9992 9960 34 32 66 (-428) (1183) (755)
    (by decide) (by decide) (by decide) (ARow9992part2) (by decide)
theorem ARow9992part0 : blocks rTable aTable 9992 9992 2 = (199 : Int) := by
  exact blocks_piece rTable aTable 9992 9992 2 32 34 (-556) (755) (199)
    (by decide) (by decide) (by decide) (ARow9992part1) (by decide)
theorem ARow9992 : checkA 9992 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9992 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9992part0]
  decide
theorem RRow9865part6 : blocks chiPrefix (fun q => (q : Int)) 9865 9673 1645 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9673 1645 5 9866 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9865 9668 9866 (by decide)) (by decide)
theorem RRow9865part5 : blocks chiPrefix (fun q => (q : Int)) 9865 9705 260 = (-37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9705 260 32 1645 (-32) (-5) (-37)
    (by decide) (by decide) (by decide) (RRow9865part6) (by decide)
theorem RRow9865part4 : blocks chiPrefix (fun q => (q : Int)) 9865 9737 141 = (-68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9737 141 32 260 (-31) (-37) (-68)
    (by decide) (by decide) (by decide) (RRow9865part5) (by decide)
theorem RRow9865part3 : blocks chiPrefix (fun q => (q : Int)) 9865 9769 97 = (105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9769 97 32 141 (173) (-68) (105)
    (by decide) (by decide) (by decide) (RRow9865part4) (by decide)
theorem RRow9865part2 : blocks chiPrefix (fun q => (q : Int)) 9865 9801 65 = (156 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9801 65 32 97 (51) (105) (156)
    (by decide) (by decide) (by decide) (RRow9865part3) (by decide)
theorem RRow9865part1 : blocks chiPrefix (fun q => (q : Int)) 9865 9833 33 = (310 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9833 33 32 65 (154) (156) (310)
    (by decide) (by decide) (by decide) (RRow9865part2) (by decide)
theorem RRow9865part0 : blocks chiPrefix (fun q => (q : Int)) 9865 9865 1 = (10961 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9865 9865 1 32 33 (10651) (310) (10961)
    (by decide) (by decide) (by decide) (RRow9865part1) (by decide)
theorem RRow9865 : checkR 9865 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9865part0]
  decide
theorem ARow9865part6 : blocks rTable aTable 9865 9673 1974 = (3103 : Int) := by
  exact blocks_piece rTable aTable 9865 9673 1974 4 9866 (3103) (0) (3103)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9865 9669 9866 (by decide)) (by decide)
theorem ARow9865part5 : blocks rTable aTable 9865 9705 267 = (1826 : Int) := by
  exact blocks_piece rTable aTable 9865 9705 267 32 1974 (-1277) (3103) (1826)
    (by decide) (by decide) (by decide) (ARow9865part6) (by decide)
theorem ARow9865part4 : blocks rTable aTable 9865 9737 143 = (1816 : Int) := by
  exact blocks_piece rTable aTable 9865 9737 143 32 267 (-10) (1826) (1816)
    (by decide) (by decide) (by decide) (ARow9865part5) (by decide)
theorem ARow9865part3 : blocks rTable aTable 9865 9769 98 = (1588 : Int) := by
  exact blocks_piece rTable aTable 9865 9769 98 32 143 (-228) (1816) (1588)
    (by decide) (by decide) (by decide) (ARow9865part4) (by decide)
theorem ARow9865part2 : blocks rTable aTable 9865 9801 66 = (1157 : Int) := by
  exact blocks_piece rTable aTable 9865 9801 66 32 98 (-431) (1588) (1157)
    (by decide) (by decide) (by decide) (ARow9865part3) (by decide)
theorem ARow9865part1 : blocks rTable aTable 9865 9833 34 = (731 : Int) := by
  exact blocks_piece rTable aTable 9865 9833 34 32 66 (-426) (1157) (731)
    (by decide) (by decide) (by decide) (ARow9865part2) (by decide)
theorem ARow9865part0 : blocks rTable aTable 9865 9865 2 = (255 : Int) := by
  exact blocks_piece rTable aTable 9865 9865 2 32 34 (-476) (731) (255)
    (by decide) (by decide) (by decide) (ARow9865part1) (by decide)
theorem ARow9865 : checkA 9865 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9865 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9865part0]
  decide
theorem RRow9742part6 : blocks chiPrefix (fun q => (q : Int)) 9742 9550 1949 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9550 1949 4 9743 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 9742 9546 9743 (by decide)) (by decide)
theorem RRow9742part5 : blocks chiPrefix (fun q => (q : Int)) 9742 9582 264 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9582 264 32 1949 (32) (-5) (27)
    (by decide) (by decide) (by decide) (RRow9742part6) (by decide)
theorem RRow9742part4 : blocks chiPrefix (fun q => (q : Int)) 9742 9614 142 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9614 142 32 264 (-42) (27) (-15)
    (by decide) (by decide) (by decide) (RRow9742part5) (by decide)
theorem RRow9742part3 : blocks chiPrefix (fun q => (q : Int)) 9742 9646 97 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9646 97 32 142 (103) (-15) (88)
    (by decide) (by decide) (by decide) (RRow9742part4) (by decide)
theorem RRow9742part2 : blocks chiPrefix (fun q => (q : Int)) 9742 9678 65 = (139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9678 65 32 97 (51) (88) (139)
    (by decide) (by decide) (by decide) (RRow9742part3) (by decide)
theorem RRow9742part1 : blocks chiPrefix (fun q => (q : Int)) 9742 9710 33 = (291 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9710 33 32 65 (152) (139) (291)
    (by decide) (by decide) (by decide) (RRow9742part2) (by decide)
theorem RRow9742part0 : blocks chiPrefix (fun q => (q : Int)) 9742 9742 1 = (10809 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 9742 9742 1 32 33 (10518) (291) (10809)
    (by decide) (by decide) (by decide) (RRow9742part1) (by decide)
theorem RRow9742 : checkR 9742 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow9742part0]
  decide
theorem ARow9742part6 : blocks rTable aTable 9742 9550 2436 = (3611 : Int) := by
  exact blocks_piece rTable aTable 9742 9550 2436 3 9743 (3611) (0) (3611)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 9742 9547 9743 (by decide)) (by decide)
theorem ARow9742part5 : blocks rTable aTable 9742 9582 271 = (1819 : Int) := by
  exact blocks_piece rTable aTable 9742 9582 271 32 2436 (-1792) (3611) (1819)
    (by decide) (by decide) (by decide) (ARow9742part6) (by decide)
theorem ARow9742part4 : blocks rTable aTable 9742 9614 144 = (1785 : Int) := by
  exact blocks_piece rTable aTable 9742 9614 144 32 271 (-34) (1819) (1785)
    (by decide) (by decide) (by decide) (ARow9742part5) (by decide)
theorem ARow9742part3 : blocks rTable aTable 9742 9646 98 = (1586 : Int) := by
  exact blocks_piece rTable aTable 9742 9646 98 32 144 (-199) (1785) (1586)
    (by decide) (by decide) (by decide) (ARow9742part4) (by decide)
theorem ARow9742part2 : blocks rTable aTable 9742 9678 66 = (1130 : Int) := by
  exact blocks_piece rTable aTable 9742 9678 66 32 98 (-456) (1586) (1130)
    (by decide) (by decide) (by decide) (ARow9742part3) (by decide)
theorem ARow9742part1 : blocks rTable aTable 9742 9710 34 = (750 : Int) := by
  exact blocks_piece rTable aTable 9742 9710 34 32 66 (-380) (1130) (750)
    (by decide) (by decide) (by decide) (ARow9742part2) (by decide)
theorem ARow9742part0 : blocks rTable aTable 9742 9742 2 = (211 : Int) := by
  exact blocks_piece rTable aTable 9742 9742 2 32 34 (-539) (750) (211)
    (by decide) (by decide) (by decide) (ARow9742part1) (by decide)
theorem ARow9742 : checkA 9742 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (9742 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow9742part0]
  decide
theorem RHigh04single0 : (List.range' 65 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 11990 && true) = true
  simp only [RRow11990, Bool.true_and]
theorem RHigh04prefix0 : (List.range' 65 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh04single0
theorem RHigh04single1 : (List.range' 66 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 11809 && true) = true
  simp only [RRow11809, Bool.true_and]
theorem RHigh04prefix1 : (List.range' 65 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 1 1 RHigh04prefix0 RHigh04single1
theorem RHigh04single2 : (List.range' 67 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 11633 && true) = true
  simp only [RRow11633, Bool.true_and]
theorem RHigh04prefix2 : (List.range' 65 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 2 1 RHigh04prefix1 RHigh04single2
theorem RHigh04single3 : (List.range' 68 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 11461 && true) = true
  simp only [RRow11461, Bool.true_and]
theorem RHigh04prefix3 : (List.range' 65 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 3 1 RHigh04prefix2 RHigh04single3
theorem RHigh04single4 : (List.range' 69 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 11295 && true) = true
  simp only [RRow11295, Bool.true_and]
theorem RHigh04prefix4 : (List.range' 65 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 4 1 RHigh04prefix3 RHigh04single4
theorem RHigh04single5 : (List.range' 70 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 11134 && true) = true
  simp only [RRow11134, Bool.true_and]
theorem RHigh04prefix5 : (List.range' 65 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 5 1 RHigh04prefix4 RHigh04single5
theorem RHigh04single6 : (List.range' 71 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10977 && true) = true
  simp only [RRow10977, Bool.true_and]
theorem RHigh04prefix6 : (List.range' 65 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 6 1 RHigh04prefix5 RHigh04single6
theorem RHigh04single7 : (List.range' 72 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10825 && true) = true
  simp only [RRow10825, Bool.true_and]
theorem RHigh04prefix7 : (List.range' 65 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 7 1 RHigh04prefix6 RHigh04single7
theorem RHigh04single8 : (List.range' 73 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10676 && true) = true
  simp only [RRow10676, Bool.true_and]
theorem RHigh04prefix8 : (List.range' 65 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 8 1 RHigh04prefix7 RHigh04single8
theorem RHigh04single9 : (List.range' 74 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10532 && true) = true
  simp only [RRow10532, Bool.true_and]
theorem RHigh04prefix9 : (List.range' 65 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 9 1 RHigh04prefix8 RHigh04single9
theorem RHigh04single10 : (List.range' 75 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10392 && true) = true
  simp only [RRow10392, Bool.true_and]
theorem RHigh04prefix10 : (List.range' 65 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 10 1 RHigh04prefix9 RHigh04single10
theorem RHigh04single11 : (List.range' 76 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10255 && true) = true
  simp only [RRow10255, Bool.true_and]
theorem RHigh04prefix11 : (List.range' 65 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 11 1 RHigh04prefix10 RHigh04single11
theorem RHigh04single12 : (List.range' 77 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 10122 && true) = true
  simp only [RRow10122, Bool.true_and]
theorem RHigh04prefix12 : (List.range' 65 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 12 1 RHigh04prefix11 RHigh04single12
theorem RHigh04single13 : (List.range' 78 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9992 && true) = true
  simp only [RRow9992, Bool.true_and]
theorem RHigh04prefix13 : (List.range' 65 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 13 1 RHigh04prefix12 RHigh04single13
theorem RHigh04single14 : (List.range' 79 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9865 && true) = true
  simp only [RRow9865, Bool.true_and]
theorem RHigh04prefix14 : (List.range' 65 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 14 1 RHigh04prefix13 RHigh04single14
theorem RHigh04single15 : (List.range' 80 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 9742 && true) = true
  simp only [RRow9742, Bool.true_and]
theorem RHigh04prefix15 : (List.range' 65 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 65 15 1 RHigh04prefix14 RHigh04single15
theorem RHigh04 : (List.range' 65 16).all (fun k => checkR (limit/k)) = true := RHigh04prefix15
theorem AHigh04single0 : (List.range' 65 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 11990 && true) = true
  simp only [ARow11990, Bool.true_and]
theorem AHigh04prefix0 : (List.range' 65 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh04single0
theorem AHigh04single1 : (List.range' 66 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 11809 && true) = true
  simp only [ARow11809, Bool.true_and]
theorem AHigh04prefix1 : (List.range' 65 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 1 1 AHigh04prefix0 AHigh04single1
theorem AHigh04single2 : (List.range' 67 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 11633 && true) = true
  simp only [ARow11633, Bool.true_and]
theorem AHigh04prefix2 : (List.range' 65 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 2 1 AHigh04prefix1 AHigh04single2
theorem AHigh04single3 : (List.range' 68 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 11461 && true) = true
  simp only [ARow11461, Bool.true_and]
theorem AHigh04prefix3 : (List.range' 65 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 3 1 AHigh04prefix2 AHigh04single3
theorem AHigh04single4 : (List.range' 69 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 11295 && true) = true
  simp only [ARow11295, Bool.true_and]
theorem AHigh04prefix4 : (List.range' 65 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 4 1 AHigh04prefix3 AHigh04single4
theorem AHigh04single5 : (List.range' 70 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 11134 && true) = true
  simp only [ARow11134, Bool.true_and]
theorem AHigh04prefix5 : (List.range' 65 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 5 1 AHigh04prefix4 AHigh04single5
theorem AHigh04single6 : (List.range' 71 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10977 && true) = true
  simp only [ARow10977, Bool.true_and]
theorem AHigh04prefix6 : (List.range' 65 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 6 1 AHigh04prefix5 AHigh04single6
theorem AHigh04single7 : (List.range' 72 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10825 && true) = true
  simp only [ARow10825, Bool.true_and]
theorem AHigh04prefix7 : (List.range' 65 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 7 1 AHigh04prefix6 AHigh04single7
theorem AHigh04single8 : (List.range' 73 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10676 && true) = true
  simp only [ARow10676, Bool.true_and]
theorem AHigh04prefix8 : (List.range' 65 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 8 1 AHigh04prefix7 AHigh04single8
theorem AHigh04single9 : (List.range' 74 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10532 && true) = true
  simp only [ARow10532, Bool.true_and]
theorem AHigh04prefix9 : (List.range' 65 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 9 1 AHigh04prefix8 AHigh04single9
theorem AHigh04single10 : (List.range' 75 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10392 && true) = true
  simp only [ARow10392, Bool.true_and]
theorem AHigh04prefix10 : (List.range' 65 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 10 1 AHigh04prefix9 AHigh04single10
theorem AHigh04single11 : (List.range' 76 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10255 && true) = true
  simp only [ARow10255, Bool.true_and]
theorem AHigh04prefix11 : (List.range' 65 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 11 1 AHigh04prefix10 AHigh04single11
theorem AHigh04single12 : (List.range' 77 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 10122 && true) = true
  simp only [ARow10122, Bool.true_and]
theorem AHigh04prefix12 : (List.range' 65 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 12 1 AHigh04prefix11 AHigh04single12
theorem AHigh04single13 : (List.range' 78 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9992 && true) = true
  simp only [ARow9992, Bool.true_and]
theorem AHigh04prefix13 : (List.range' 65 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 13 1 AHigh04prefix12 AHigh04single13
theorem AHigh04single14 : (List.range' 79 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9865 && true) = true
  simp only [ARow9865, Bool.true_and]
theorem AHigh04prefix14 : (List.range' 65 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 14 1 AHigh04prefix13 AHigh04single14
theorem AHigh04single15 : (List.range' 80 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 9742 && true) = true
  simp only [ARow9742, Bool.true_and]
theorem AHigh04prefix15 : (List.range' 65 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 65 15 1 AHigh04prefix14 AHigh04single15
theorem AHigh04 : (List.range' 65 16).all (fun k => checkA (limit/k)) = true := AHigh04prefix15
end SunIdealNumeric

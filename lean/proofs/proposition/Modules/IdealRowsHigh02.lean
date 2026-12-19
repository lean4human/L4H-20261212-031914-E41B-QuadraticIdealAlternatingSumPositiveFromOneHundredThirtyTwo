import IdealNumericParts
namespace SunIdealNumeric
theorem RRow23618part9 : blocks chiPrefix (fun q => (q : Int)) 23618 23330 1244 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23330 1244 18 23619 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 23618 23312 23619 (by decide)) (by decide)
theorem RRow23618part8 : blocks chiPrefix (fun q => (q : Int)) 23618 23362 464 = (47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23362 464 32 1244 (71) (-24) (47)
    (by decide) (by decide) (by decide) (RRow23618part9) (by decide)
theorem RRow23618part7 : blocks chiPrefix (fun q => (q : Int)) 23618 23394 285 = (-86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23394 285 32 464 (-133) (47) (-86)
    (by decide) (by decide) (by decide) (RRow23618part8) (by decide)
theorem RRow23618part6 : blocks chiPrefix (fun q => (q : Int)) 23618 23426 206 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23426 206 32 285 (84) (-86) (-2)
    (by decide) (by decide) (by decide) (RRow23618part7) (by decide)
theorem RRow23618part5 : blocks chiPrefix (fun q => (q : Int)) 23618 23458 161 = (146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23458 161 32 206 (148) (-2) (146)
    (by decide) (by decide) (by decide) (RRow23618part6) (by decide)
theorem RRow23618part4 : blocks chiPrefix (fun q => (q : Int)) 23618 23490 129 = (183 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23490 129 32 161 (37) (146) (183)
    (by decide) (by decide) (by decide) (RRow23618part5) (by decide)
theorem RRow23618part3 : blocks chiPrefix (fun q => (q : Int)) 23618 23522 97 = (247 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23522 97 32 129 (64) (183) (247)
    (by decide) (by decide) (by decide) (RRow23618part4) (by decide)
theorem RRow23618part2 : blocks chiPrefix (fun q => (q : Int)) 23618 23554 65 = (371 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23554 65 32 97 (124) (247) (371)
    (by decide) (by decide) (by decide) (RRow23618part3) (by decide)
theorem RRow23618part1 : blocks chiPrefix (fun q => (q : Int)) 23618 23586 33 = (740 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23586 33 32 65 (369) (371) (740)
    (by decide) (by decide) (by decide) (RRow23618part2) (by decide)
theorem RRow23618part0 : blocks chiPrefix (fun q => (q : Int)) 23618 23618 1 = (26239 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 23618 23618 1 32 33 (25499) (740) (26239)
    (by decide) (by decide) (by decide) (RRow23618part1) (by decide)
theorem RRow23618 : checkR 23618 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow23618part0]
  decide
theorem ARow23618part9 : blocks rTable aTable 23618 23330 1313 = (8727 : Int) := by
  exact blocks_piece rTable aTable 23618 23330 1313 17 23619 (8727) (0) (8727)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 23618 23313 23619 (by decide)) (by decide)
theorem ARow23618part8 : blocks rTable aTable 23618 23362 473 = (4118 : Int) := by
  exact blocks_piece rTable aTable 23618 23362 473 32 1313 (-4609) (8727) (4118)
    (by decide) (by decide) (by decide) (ARow23618part9) (by decide)
theorem ARow23618part7 : blocks rTable aTable 23618 23394 289 = (3955 : Int) := by
  exact blocks_piece rTable aTable 23618 23394 289 32 473 (-163) (4118) (3955)
    (by decide) (by decide) (by decide) (ARow23618part8) (by decide)
theorem ARow23618part6 : blocks rTable aTable 23618 23426 208 = (3493 : Int) := by
  exact blocks_piece rTable aTable 23618 23426 208 32 289 (-462) (3955) (3493)
    (by decide) (by decide) (by decide) (ARow23618part7) (by decide)
theorem ARow23618part5 : blocks rTable aTable 23618 23458 162 = (2754 : Int) := by
  exact blocks_piece rTable aTable 23618 23458 162 32 208 (-739) (3493) (2754)
    (by decide) (by decide) (by decide) (ARow23618part6) (by decide)
theorem ARow23618part4 : blocks rTable aTable 23618 23490 130 = (2287 : Int) := by
  exact blocks_piece rTable aTable 23618 23490 130 32 162 (-467) (2754) (2287)
    (by decide) (by decide) (by decide) (ARow23618part5) (by decide)
theorem ARow23618part3 : blocks rTable aTable 23618 23522 98 = (2051 : Int) := by
  exact blocks_piece rTable aTable 23618 23522 98 32 130 (-236) (2287) (2051)
    (by decide) (by decide) (by decide) (ARow23618part4) (by decide)
theorem ARow23618part2 : blocks rTable aTable 23618 23554 66 = (1938 : Int) := by
  exact blocks_piece rTable aTable 23618 23554 66 32 98 (-113) (2051) (1938)
    (by decide) (by decide) (by decide) (ARow23618part3) (by decide)
theorem ARow23618part1 : blocks rTable aTable 23618 23586 34 = (1287 : Int) := by
  exact blocks_piece rTable aTable 23618 23586 34 32 66 (-651) (1938) (1287)
    (by decide) (by decide) (by decide) (ARow23618part2) (by decide)
theorem ARow23618part0 : blocks rTable aTable 23618 23618 2 = (523 : Int) := by
  exact blocks_piece rTable aTable 23618 23618 2 32 34 (-764) (1287) (523)
    (by decide) (by decide) (by decide) (ARow23618part1) (by decide)
theorem ARow23618 : checkA 23618 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (23618 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow23618part0]
  decide
theorem RRow22923part9 : blocks chiPrefix (fun q => (q : Int)) 22923 22635 1638 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22635 1638 13 22924 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 22923 22622 22924 (by decide)) (by decide)
theorem RRow22923part8 : blocks chiPrefix (fun q => (q : Int)) 22923 22667 499 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22667 499 32 1638 (8) (5) (13)
    (by decide) (by decide) (by decide) (RRow22923part9) (by decide)
theorem RRow22923part7 : blocks chiPrefix (fun q => (q : Int)) 22923 22699 294 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22699 294 32 499 (-2) (13) (11)
    (by decide) (by decide) (by decide) (RRow22923part8) (by decide)
theorem RRow22923part6 : blocks chiPrefix (fun q => (q : Int)) 22923 22731 209 = (122 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22731 209 32 294 (111) (11) (122)
    (by decide) (by decide) (by decide) (RRow22923part7) (by decide)
theorem RRow22923part5 : blocks chiPrefix (fun q => (q : Int)) 22923 22763 162 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22763 162 32 209 (-109) (122) (13)
    (by decide) (by decide) (by decide) (RRow22923part6) (by decide)
theorem RRow22923part4 : blocks chiPrefix (fun q => (q : Int)) 22923 22795 129 = (189 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22795 129 32 162 (176) (13) (189)
    (by decide) (by decide) (by decide) (RRow22923part5) (by decide)
theorem RRow22923part3 : blocks chiPrefix (fun q => (q : Int)) 22923 22827 97 = (250 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22827 97 32 129 (61) (189) (250)
    (by decide) (by decide) (by decide) (RRow22923part4) (by decide)
theorem RRow22923part2 : blocks chiPrefix (fun q => (q : Int)) 22923 22859 65 = (370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22859 65 32 97 (120) (250) (370)
    (by decide) (by decide) (by decide) (RRow22923part3) (by decide)
theorem RRow22923part1 : blocks chiPrefix (fun q => (q : Int)) 22923 22891 33 = (728 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22891 33 32 65 (358) (370) (728)
    (by decide) (by decide) (by decide) (RRow22923part2) (by decide)
theorem RRow22923part0 : blocks chiPrefix (fun q => (q : Int)) 22923 22923 1 = (25476 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22923 22923 1 32 33 (24748) (728) (25476)
    (by decide) (by decide) (by decide) (RRow22923part1) (by decide)
theorem RRow22923 : checkR 22923 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow22923part0]
  decide
theorem ARow22923part9 : blocks rTable aTable 22923 22635 1764 = (9021 : Int) := by
  exact blocks_piece rTable aTable 22923 22635 1764 12 22924 (9021) (0) (9021)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 22923 22623 22924 (by decide)) (by decide)
theorem ARow22923part8 : blocks rTable aTable 22923 22667 510 = (4287 : Int) := by
  exact blocks_piece rTable aTable 22923 22667 510 32 1764 (-4734) (9021) (4287)
    (by decide) (by decide) (by decide) (ARow22923part9) (by decide)
theorem ARow22923part7 : blocks rTable aTable 22923 22699 298 = (4047 : Int) := by
  exact blocks_piece rTable aTable 22923 22699 298 32 510 (-240) (4287) (4047)
    (by decide) (by decide) (by decide) (ARow22923part8) (by decide)
theorem ARow22923part6 : blocks rTable aTable 22923 22731 211 = (3568 : Int) := by
  exact blocks_piece rTable aTable 22923 22731 211 32 298 (-479) (4047) (3568)
    (by decide) (by decide) (by decide) (ARow22923part7) (by decide)
theorem ARow22923part5 : blocks rTable aTable 22923 22763 163 = (2715 : Int) := by
  exact blocks_piece rTable aTable 22923 22763 163 32 211 (-853) (3568) (2715)
    (by decide) (by decide) (by decide) (ARow22923part6) (by decide)
theorem ARow22923part4 : blocks rTable aTable 22923 22795 130 = (2308 : Int) := by
  exact blocks_piece rTable aTable 22923 22795 130 32 163 (-407) (2715) (2308)
    (by decide) (by decide) (by decide) (ARow22923part5) (by decide)
theorem ARow22923part3 : blocks rTable aTable 22923 22827 98 = (2014 : Int) := by
  exact blocks_piece rTable aTable 22923 22827 98 32 130 (-294) (2308) (2014)
    (by decide) (by decide) (by decide) (ARow22923part4) (by decide)
theorem ARow22923part2 : blocks rTable aTable 22923 22859 66 = (1882 : Int) := by
  exact blocks_piece rTable aTable 22923 22859 66 32 98 (-132) (2014) (1882)
    (by decide) (by decide) (by decide) (ARow22923part3) (by decide)
theorem ARow22923part1 : blocks rTable aTable 22923 22891 34 = (1295 : Int) := by
  exact blocks_piece rTable aTable 22923 22891 34 32 66 (-587) (1882) (1295)
    (by decide) (by decide) (by decide) (ARow22923part2) (by decide)
theorem ARow22923part0 : blocks rTable aTable 22923 22923 2 = (516 : Int) := by
  exact blocks_piece rTable aTable 22923 22923 2 32 34 (-779) (1295) (516)
    (by decide) (by decide) (by decide) (ARow22923part1) (by decide)
theorem ARow22923 : checkA 22923 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (22923 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow22923part0]
  decide
theorem RRow22268part9 : blocks chiPrefix (fun q => (q : Int)) 22268 21980 2227 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 21980 2227 9 22269 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 22268 21971 22269 (by decide)) (by decide)
theorem RRow22268part8 : blocks chiPrefix (fun q => (q : Int)) 22268 22012 531 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22012 531 32 2227 (-4) (-2) (-6)
    (by decide) (by decide) (by decide) (RRow22268part9) (by decide)
theorem RRow22268part7 : blocks chiPrefix (fun q => (q : Int)) 22268 22044 301 = (-74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22044 301 32 531 (-68) (-6) (-74)
    (by decide) (by decide) (by decide) (RRow22268part8) (by decide)
theorem RRow22268part6 : blocks chiPrefix (fun q => (q : Int)) 22268 22076 211 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22076 211 32 301 (72) (-74) (-2)
    (by decide) (by decide) (by decide) (RRow22268part7) (by decide)
theorem RRow22268part5 : blocks chiPrefix (fun q => (q : Int)) 22268 22108 162 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22108 162 32 211 (1) (-2) (-1)
    (by decide) (by decide) (by decide) (RRow22268part6) (by decide)
theorem RRow22268part4 : blocks chiPrefix (fun q => (q : Int)) 22268 22140 129 = (172 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22140 129 32 162 (173) (-1) (172)
    (by decide) (by decide) (by decide) (RRow22268part5) (by decide)
theorem RRow22268part3 : blocks chiPrefix (fun q => (q : Int)) 22268 22172 97 = (230 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22172 97 32 129 (58) (172) (230)
    (by decide) (by decide) (by decide) (RRow22268part4) (by decide)
theorem RRow22268part2 : blocks chiPrefix (fun q => (q : Int)) 22268 22204 65 = (347 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22204 65 32 97 (117) (230) (347)
    (by decide) (by decide) (by decide) (RRow22268part3) (by decide)
theorem RRow22268part1 : blocks chiPrefix (fun q => (q : Int)) 22268 22236 33 = (694 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22236 33 32 65 (347) (347) (694)
    (by decide) (by decide) (by decide) (RRow22268part2) (by decide)
theorem RRow22268part0 : blocks chiPrefix (fun q => (q : Int)) 22268 22268 1 = (24734 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 22268 22268 1 32 33 (24040) (694) (24734)
    (by decide) (by decide) (by decide) (RRow22268part1) (by decide)
theorem RRow22268 : checkR 22268 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow22268part0]
  decide
theorem ARow22268part9 : blocks rTable aTable 22268 21980 2475 = (7214 : Int) := by
  exact blocks_piece rTable aTable 22268 21980 2475 8 22269 (7214) (0) (7214)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 22268 21972 22269 (by decide)) (by decide)
theorem ARow22268part8 : blocks rTable aTable 22268 22012 544 = (4237 : Int) := by
  exact blocks_piece rTable aTable 22268 22012 544 32 2475 (-2977) (7214) (4237)
    (by decide) (by decide) (by decide) (ARow22268part9) (by decide)
theorem ARow22268part7 : blocks rTable aTable 22268 22044 306 = (4002 : Int) := by
  exact blocks_piece rTable aTable 22268 22044 306 32 544 (-235) (4237) (4002)
    (by decide) (by decide) (by decide) (ARow22268part8) (by decide)
theorem ARow22268part6 : blocks rTable aTable 22268 22076 213 = (3560 : Int) := by
  exact blocks_piece rTable aTable 22268 22076 213 32 306 (-442) (4002) (3560)
    (by decide) (by decide) (by decide) (ARow22268part7) (by decide)
theorem ARow22268part5 : blocks rTable aTable 22268 22108 163 = (2719 : Int) := by
  exact blocks_piece rTable aTable 22268 22108 163 32 213 (-841) (3560) (2719)
    (by decide) (by decide) (by decide) (ARow22268part6) (by decide)
theorem ARow22268part4 : blocks rTable aTable 22268 22140 130 = (2406 : Int) := by
  exact blocks_piece rTable aTable 22268 22140 130 32 163 (-313) (2719) (2406)
    (by decide) (by decide) (by decide) (ARow22268part5) (by decide)
theorem ARow22268part3 : blocks rTable aTable 22268 22172 98 = (1991 : Int) := by
  exact blocks_piece rTable aTable 22268 22172 98 32 130 (-415) (2406) (1991)
    (by decide) (by decide) (by decide) (ARow22268part4) (by decide)
theorem ARow22268part2 : blocks rTable aTable 22268 22204 66 = (1799 : Int) := by
  exact blocks_piece rTable aTable 22268 22204 66 32 98 (-192) (1991) (1799)
    (by decide) (by decide) (by decide) (ARow22268part3) (by decide)
theorem ARow22268part1 : blocks rTable aTable 22268 22236 34 = (1348 : Int) := by
  exact blocks_piece rTable aTable 22268 22236 34 32 66 (-451) (1799) (1348)
    (by decide) (by decide) (by decide) (ARow22268part2) (by decide)
theorem ARow22268part0 : blocks rTable aTable 22268 22268 2 = (508 : Int) := by
  exact blocks_piece rTable aTable 22268 22268 2 32 34 (-840) (1348) (508)
    (by decide) (by decide) (by decide) (ARow22268part1) (by decide)
theorem ARow22268 : checkA 22268 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (22268 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow22268part0]
  decide
theorem RRow21650part9 : blocks chiPrefix (fun q => (q : Int)) 21650 21362 3609 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21362 3609 5 21651 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 21650 21357 21651 (by decide)) (by decide)
theorem RRow21650part8 : blocks chiPrefix (fun q => (q : Int)) 21650 21394 570 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21394 570 32 3609 (-4) (5) (1)
    (by decide) (by decide) (by decide) (RRow21650part9) (by decide)
theorem RRow21650part7 : blocks chiPrefix (fun q => (q : Int)) 21650 21426 310 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21426 310 32 570 (-2) (1) (-1)
    (by decide) (by decide) (by decide) (RRow21650part8) (by decide)
theorem RRow21650part6 : blocks chiPrefix (fun q => (q : Int)) 21650 21458 213 = (-101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21458 213 32 310 (-100) (-1) (-101)
    (by decide) (by decide) (by decide) (RRow21650part7) (by decide)
theorem RRow21650part5 : blocks chiPrefix (fun q => (q : Int)) 21650 21490 162 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21490 162 32 213 (103) (-101) (2)
    (by decide) (by decide) (by decide) (RRow21650part6) (by decide)
theorem RRow21650part4 : blocks chiPrefix (fun q => (q : Int)) 21650 21522 129 = (170 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21522 129 32 162 (168) (2) (170)
    (by decide) (by decide) (by decide) (RRow21650part5) (by decide)
theorem RRow21650part3 : blocks chiPrefix (fun q => (q : Int)) 21650 21554 97 = (226 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21554 97 32 129 (56) (170) (226)
    (by decide) (by decide) (by decide) (RRow21650part4) (by decide)
theorem RRow21650part2 : blocks chiPrefix (fun q => (q : Int)) 21650 21586 65 = (340 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21586 65 32 97 (114) (226) (340)
    (by decide) (by decide) (by decide) (RRow21650part3) (by decide)
theorem RRow21650part1 : blocks chiPrefix (fun q => (q : Int)) 21650 21618 33 = (676 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21618 33 32 65 (336) (340) (676)
    (by decide) (by decide) (by decide) (RRow21650part2) (by decide)
theorem RRow21650part0 : blocks chiPrefix (fun q => (q : Int)) 21650 21650 1 = (24049 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21650 21650 1 32 33 (23373) (676) (24049)
    (by decide) (by decide) (by decide) (RRow21650part1) (by decide)
theorem RRow21650 : checkR 21650 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow21650part0]
  decide
theorem ARow21650part9 : blocks rTable aTable 21650 21362 4331 = (6818 : Int) := by
  exact blocks_piece rTable aTable 21650 21362 4331 4 21651 (6818) (0) (6818)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 21650 21358 21651 (by decide)) (by decide)
theorem ARow21650part8 : blocks rTable aTable 21650 21394 586 = (4054 : Int) := by
  exact blocks_piece rTable aTable 21650 21394 586 32 4331 (-2764) (6818) (4054)
    (by decide) (by decide) (by decide) (ARow21650part9) (by decide)
theorem ARow21650part7 : blocks rTable aTable 21650 21426 314 = (3989 : Int) := by
  exact blocks_piece rTable aTable 21650 21426 314 32 586 (-65) (4054) (3989)
    (by decide) (by decide) (by decide) (ARow21650part8) (by decide)
theorem ARow21650part6 : blocks rTable aTable 21650 21458 215 = (3586 : Int) := by
  exact blocks_piece rTable aTable 21650 21458 215 32 314 (-403) (3989) (3586)
    (by decide) (by decide) (by decide) (ARow21650part7) (by decide)
theorem ARow21650part5 : blocks rTable aTable 21650 21490 163 = (2717 : Int) := by
  exact blocks_piece rTable aTable 21650 21490 163 32 215 (-869) (3586) (2717)
    (by decide) (by decide) (by decide) (ARow21650part6) (by decide)
theorem ARow21650part4 : blocks rTable aTable 21650 21522 130 = (2402 : Int) := by
  exact blocks_piece rTable aTable 21650 21522 130 32 163 (-315) (2717) (2402)
    (by decide) (by decide) (by decide) (ARow21650part5) (by decide)
theorem ARow21650part3 : blocks rTable aTable 21650 21554 98 = (1938 : Int) := by
  exact blocks_piece rTable aTable 21650 21554 98 32 130 (-464) (2402) (1938)
    (by decide) (by decide) (by decide) (ARow21650part4) (by decide)
theorem ARow21650part2 : blocks rTable aTable 21650 21586 66 = (1700 : Int) := by
  exact blocks_piece rTable aTable 21650 21586 66 32 98 (-238) (1938) (1700)
    (by decide) (by decide) (by decide) (ARow21650part3) (by decide)
theorem ARow21650part1 : blocks rTable aTable 21650 21618 34 = (1381 : Int) := by
  exact blocks_piece rTable aTable 21650 21618 34 32 66 (-319) (1700) (1381)
    (by decide) (by decide) (by decide) (ARow21650part2) (by decide)
theorem ARow21650part0 : blocks rTable aTable 21650 21650 2 = (459 : Int) := by
  exact blocks_piece rTable aTable 21650 21650 2 32 34 (-922) (1381) (459)
    (by decide) (by decide) (by decide) (ARow21650part1) (by decide)
theorem ARow21650 : checkA 21650 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (21650 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow21650part0]
  decide
theorem RRow21065part9 : blocks chiPrefix (fun q => (q : Int)) 21065 20777 10533 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20777 10533 1 21066 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 21065 20776 21066 (by decide)) (by decide)
theorem RRow21065part8 : blocks chiPrefix (fun q => (q : Int)) 21065 20809 620 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20809 620 32 10533 (-25) (-1) (-26)
    (by decide) (by decide) (by decide) (RRow21065part9) (by decide)
theorem RRow21065part7 : blocks chiPrefix (fun q => (q : Int)) 21065 20841 320 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20841 320 32 620 (100) (-26) (74)
    (by decide) (by decide) (by decide) (RRow21065part8) (by decide)
theorem RRow21065part6 : blocks chiPrefix (fun q => (q : Int)) 21065 20873 215 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20873 215 32 320 (-67) (74) (7)
    (by decide) (by decide) (by decide) (RRow21065part7) (by decide)
theorem RRow21065part5 : blocks chiPrefix (fun q => (q : Int)) 21065 20905 163 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20905 163 32 215 (2) (7) (9)
    (by decide) (by decide) (by decide) (RRow21065part6) (by decide)
theorem RRow21065part4 : blocks chiPrefix (fun q => (q : Int)) 21065 20937 129 = (170 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20937 129 32 163 (161) (9) (170)
    (by decide) (by decide) (by decide) (RRow21065part5) (by decide)
theorem RRow21065part3 : blocks chiPrefix (fun q => (q : Int)) 21065 20969 97 = (225 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 20969 97 32 129 (55) (170) (225)
    (by decide) (by decide) (by decide) (RRow21065part4) (by decide)
theorem RRow21065part2 : blocks chiPrefix (fun q => (q : Int)) 21065 21001 65 = (335 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 21001 65 32 97 (110) (225) (335)
    (by decide) (by decide) (by decide) (RRow21065part3) (by decide)
theorem RRow21065part1 : blocks chiPrefix (fun q => (q : Int)) 21065 21033 33 = (660 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 21033 33 32 65 (325) (335) (660)
    (by decide) (by decide) (by decide) (RRow21065part2) (by decide)
theorem RRow21065part0 : blocks chiPrefix (fun q => (q : Int)) 21065 21065 1 = (23401 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 21065 21065 1 32 33 (22741) (660) (23401)
    (by decide) (by decide) (by decide) (RRow21065part1) (by decide)
theorem RRow21065 : checkR 21065 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow21065part0]
  decide
theorem ARow21065part8 : blocks rTable aTable 21065 20809 639 = (4094 : Int) := by
  exact blocks_piece rTable aTable 21065 20809 639 32 21066 (4094) (0) (4094)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 21065 20777 21066 (by decide)) (by decide)
theorem ARow21065part7 : blocks rTable aTable 21065 20841 325 = (3849 : Int) := by
  exact blocks_piece rTable aTable 21065 20841 325 32 639 (-245) (4094) (3849)
    (by decide) (by decide) (by decide) (ARow21065part8) (by decide)
theorem ARow21065part6 : blocks rTable aTable 21065 20873 218 = (3509 : Int) := by
  exact blocks_piece rTable aTable 21065 20873 218 32 325 (-340) (3849) (3509)
    (by decide) (by decide) (by decide) (ARow21065part7) (by decide)
theorem ARow21065part5 : blocks rTable aTable 21065 20905 164 = (2711 : Int) := by
  exact blocks_piece rTable aTable 21065 20905 164 32 218 (-798) (3509) (2711)
    (by decide) (by decide) (by decide) (ARow21065part6) (by decide)
theorem ARow21065part4 : blocks rTable aTable 21065 20937 130 = (2414 : Int) := by
  exact blocks_piece rTable aTable 21065 20937 130 32 164 (-297) (2711) (2414)
    (by decide) (by decide) (by decide) (ARow21065part5) (by decide)
theorem ARow21065part3 : blocks rTable aTable 21065 20969 98 = (1831 : Int) := by
  exact blocks_piece rTable aTable 21065 20969 98 32 130 (-583) (2414) (1831)
    (by decide) (by decide) (by decide) (ARow21065part4) (by decide)
theorem ARow21065part2 : blocks rTable aTable 21065 21001 66 = (1571 : Int) := by
  exact blocks_piece rTable aTable 21065 21001 66 32 98 (-260) (1831) (1571)
    (by decide) (by decide) (by decide) (ARow21065part3) (by decide)
theorem ARow21065part1 : blocks rTable aTable 21065 21033 34 = (1334 : Int) := by
  exact blocks_piece rTable aTable 21065 21033 34 32 66 (-237) (1571) (1334)
    (by decide) (by decide) (by decide) (ARow21065part2) (by decide)
theorem ARow21065part0 : blocks rTable aTable 21065 21065 2 = (379 : Int) := by
  exact blocks_piece rTable aTable 21065 21065 2 32 34 (-955) (1334) (379)
    (by decide) (by decide) (by decide) (ARow21065part1) (by decide)
theorem ARow21065 : checkA 21065 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (21065 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow21065part0]
  decide
theorem RRow20510part8 : blocks chiPrefix (fun q => (q : Int)) 20510 20254 684 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20254 684 29 20511 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 20510 20225 20511 (by decide)) (by decide)
theorem RRow20510part7 : blocks chiPrefix (fun q => (q : Int)) 20510 20286 331 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20286 331 32 684 (33) (-26) (7)
    (by decide) (by decide) (by decide) (RRow20510part8) (by decide)
theorem RRow20510part6 : blocks chiPrefix (fun q => (q : Int)) 20510 20318 219 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20318 219 32 331 (2) (7) (9)
    (by decide) (by decide) (by decide) (RRow20510part7) (by decide)
theorem RRow20510part5 : blocks chiPrefix (fun q => (q : Int)) 20510 20350 163 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20350 163 32 219 (-2) (9) (7)
    (by decide) (by decide) (by decide) (RRow20510part6) (by decide)
theorem RRow20510part4 : blocks chiPrefix (fun q => (q : Int)) 20510 20382 129 = (167 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20382 129 32 163 (160) (7) (167)
    (by decide) (by decide) (by decide) (RRow20510part5) (by decide)
theorem RRow20510part3 : blocks chiPrefix (fun q => (q : Int)) 20510 20414 97 = (219 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20414 97 32 129 (52) (167) (219)
    (by decide) (by decide) (by decide) (RRow20510part4) (by decide)
theorem RRow20510part2 : blocks chiPrefix (fun q => (q : Int)) 20510 20446 65 = (327 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20446 65 32 97 (108) (219) (327)
    (by decide) (by decide) (by decide) (RRow20510part3) (by decide)
theorem RRow20510part1 : blocks chiPrefix (fun q => (q : Int)) 20510 20478 33 = (647 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20478 33 32 65 (320) (327) (647)
    (by decide) (by decide) (by decide) (RRow20510part2) (by decide)
theorem RRow20510part0 : blocks chiPrefix (fun q => (q : Int)) 20510 20510 1 = (22788 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 20510 20510 1 32 33 (22141) (647) (22788)
    (by decide) (by decide) (by decide) (RRow20510part1) (by decide)
theorem RRow20510 : checkR 20510 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow20510part0]
  decide
theorem ARow20510part8 : blocks rTable aTable 20510 20254 708 = (4782 : Int) := by
  exact blocks_piece rTable aTable 20510 20254 708 28 20511 (4782) (0) (4782)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 20510 20226 20511 (by decide)) (by decide)
theorem ARow20510part7 : blocks rTable aTable 20510 20286 337 = (3663 : Int) := by
  exact blocks_piece rTable aTable 20510 20286 337 32 708 (-1119) (4782) (3663)
    (by decide) (by decide) (by decide) (ARow20510part8) (by decide)
theorem ARow20510part6 : blocks rTable aTable 20510 20318 221 = (3377 : Int) := by
  exact blocks_piece rTable aTable 20510 20318 221 32 337 (-286) (3663) (3377)
    (by decide) (by decide) (by decide) (ARow20510part7) (by decide)
theorem ARow20510part5 : blocks rTable aTable 20510 20350 165 = (2627 : Int) := by
  exact blocks_piece rTable aTable 20510 20350 165 32 221 (-750) (3377) (2627)
    (by decide) (by decide) (by decide) (ARow20510part6) (by decide)
theorem ARow20510part4 : blocks rTable aTable 20510 20382 130 = (2292 : Int) := by
  exact blocks_piece rTable aTable 20510 20382 130 32 165 (-335) (2627) (2292)
    (by decide) (by decide) (by decide) (ARow20510part5) (by decide)
theorem ARow20510part3 : blocks rTable aTable 20510 20414 98 = (1772 : Int) := by
  exact blocks_piece rTable aTable 20510 20414 98 32 130 (-520) (2292) (1772)
    (by decide) (by decide) (by decide) (ARow20510part4) (by decide)
theorem ARow20510part2 : blocks rTable aTable 20510 20446 66 = (1541 : Int) := by
  exact blocks_piece rTable aTable 20510 20446 66 32 98 (-231) (1772) (1541)
    (by decide) (by decide) (by decide) (ARow20510part3) (by decide)
theorem ARow20510part1 : blocks rTable aTable 20510 20478 34 = (1343 : Int) := by
  exact blocks_piece rTable aTable 20510 20478 34 32 66 (-198) (1541) (1343)
    (by decide) (by decide) (by decide) (ARow20510part2) (by decide)
theorem ARow20510part0 : blocks rTable aTable 20510 20510 2 = (387 : Int) := by
  exact blocks_piece rTable aTable 20510 20510 2 32 34 (-956) (1343) (387)
    (by decide) (by decide) (by decide) (ARow20510part1) (by decide)
theorem ARow20510 : checkA 20510 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (20510 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow20510part0]
  decide
theorem RRow19984part8 : blocks chiPrefix (fun q => (q : Int)) 19984 19728 769 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19728 769 25 19985 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 19984 19703 19985 (by decide)) (by decide)
theorem RRow19984part7 : blocks chiPrefix (fun q => (q : Int)) 19984 19760 345 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19760 345 32 769 (32) (25) (57)
    (by decide) (by decide) (by decide) (RRow19984part8) (by decide)
theorem RRow19984part6 : blocks chiPrefix (fun q => (q : Int)) 19984 19792 223 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19792 223 32 345 (-58) (57) (-1)
    (by decide) (by decide) (by decide) (RRow19984part7) (by decide)
theorem RRow19984part5 : blocks chiPrefix (fun q => (q : Int)) 19984 19824 164 = (-122 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19824 164 32 223 (-121) (-1) (-122)
    (by decide) (by decide) (by decide) (RRow19984part6) (by decide)
theorem RRow19984part4 : blocks chiPrefix (fun q => (q : Int)) 19984 19856 129 = (152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19856 129 32 164 (274) (-122) (152)
    (by decide) (by decide) (by decide) (RRow19984part5) (by decide)
theorem RRow19984part3 : blocks chiPrefix (fun q => (q : Int)) 19984 19888 97 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19888 97 32 129 (52) (152) (204)
    (by decide) (by decide) (by decide) (RRow19984part4) (by decide)
theorem RRow19984part2 : blocks chiPrefix (fun q => (q : Int)) 19984 19920 65 = (308 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19920 65 32 97 (104) (204) (308)
    (by decide) (by decide) (by decide) (RRow19984part3) (by decide)
theorem RRow19984part1 : blocks chiPrefix (fun q => (q : Int)) 19984 19952 33 = (615 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19952 33 32 65 (307) (308) (615)
    (by decide) (by decide) (by decide) (RRow19984part2) (by decide)
theorem RRow19984part0 : blocks chiPrefix (fun q => (q : Int)) 19984 19984 1 = (22190 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19984 19984 1 32 33 (21575) (615) (22190)
    (by decide) (by decide) (by decide) (RRow19984part1) (by decide)
theorem RRow19984 : checkR 19984 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow19984part0]
  decide
theorem ARow19984part8 : blocks rTable aTable 19984 19728 800 = (5400 : Int) := by
  exact blocks_piece rTable aTable 19984 19728 800 24 19985 (5400) (0) (5400)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 19984 19704 19985 (by decide)) (by decide)
theorem ARow19984part7 : blocks rTable aTable 19984 19760 351 = (3441 : Int) := by
  exact blocks_piece rTable aTable 19984 19760 351 32 800 (-1959) (5400) (3441)
    (by decide) (by decide) (by decide) (ARow19984part8) (by decide)
theorem ARow19984part6 : blocks rTable aTable 19984 19792 225 = (3353 : Int) := by
  exact blocks_piece rTable aTable 19984 19792 225 32 351 (-88) (3441) (3353)
    (by decide) (by decide) (by decide) (ARow19984part7) (by decide)
theorem ARow19984part5 : blocks rTable aTable 19984 19824 166 = (2723 : Int) := by
  exact blocks_piece rTable aTable 19984 19824 166 32 225 (-630) (3353) (2723)
    (by decide) (by decide) (by decide) (ARow19984part6) (by decide)
theorem ARow19984part4 : blocks rTable aTable 19984 19856 130 = (2364 : Int) := by
  exact blocks_piece rTable aTable 19984 19856 130 32 166 (-359) (2723) (2364)
    (by decide) (by decide) (by decide) (ARow19984part5) (by decide)
theorem ARow19984part3 : blocks rTable aTable 19984 19888 98 = (1744 : Int) := by
  exact blocks_piece rTable aTable 19984 19888 98 32 130 (-620) (2364) (1744)
    (by decide) (by decide) (by decide) (ARow19984part4) (by decide)
theorem ARow19984part2 : blocks rTable aTable 19984 19920 66 = (1489 : Int) := by
  exact blocks_piece rTable aTable 19984 19920 66 32 98 (-255) (1744) (1489)
    (by decide) (by decide) (by decide) (ARow19984part3) (by decide)
theorem ARow19984part1 : blocks rTable aTable 19984 19952 34 = (1396 : Int) := by
  exact blocks_piece rTable aTable 19984 19952 34 32 66 (-93) (1489) (1396)
    (by decide) (by decide) (by decide) (ARow19984part2) (by decide)
theorem ARow19984part0 : blocks rTable aTable 19984 19984 2 = (283 : Int) := by
  exact blocks_piece rTable aTable 19984 19984 2 32 34 (-1113) (1396) (283)
    (by decide) (by decide) (by decide) (ARow19984part1) (by decide)
theorem ARow19984 : checkA 19984 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (19984 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow19984part0]
  decide
theorem RRow19485part8 : blocks chiPrefix (fun q => (q : Int)) 19485 19229 848 = (19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19229 848 22 19486 (19) (0) (19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 19485 19207 19486 (by decide)) (by decide)
theorem RRow19485part7 : blocks chiPrefix (fun q => (q : Int)) 19485 19261 355 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19261 355 32 848 (-26) (19) (-7)
    (by decide) (by decide) (by decide) (RRow19485part8) (by decide)
theorem RRow19485part6 : blocks chiPrefix (fun q => (q : Int)) 19485 19293 224 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19293 224 32 355 (83) (-7) (76)
    (by decide) (by decide) (by decide) (RRow19485part7) (by decide)
theorem RRow19485part5 : blocks chiPrefix (fun q => (q : Int)) 19485 19325 164 = (-132 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19325 164 32 224 (-208) (76) (-132)
    (by decide) (by decide) (by decide) (RRow19485part6) (by decide)
theorem RRow19485part4 : blocks chiPrefix (fun q => (q : Int)) 19485 19357 129 = (138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19357 129 32 164 (270) (-132) (138)
    (by decide) (by decide) (by decide) (RRow19485part5) (by decide)
theorem RRow19485part3 : blocks chiPrefix (fun q => (q : Int)) 19485 19389 97 = (190 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19389 97 32 129 (52) (138) (190)
    (by decide) (by decide) (by decide) (RRow19485part4) (by decide)
theorem RRow19485part2 : blocks chiPrefix (fun q => (q : Int)) 19485 19421 65 = (289 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19421 65 32 97 (99) (190) (289)
    (by decide) (by decide) (by decide) (RRow19485part3) (by decide)
theorem RRow19485part1 : blocks chiPrefix (fun q => (q : Int)) 19485 19453 33 = (592 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19453 33 32 65 (303) (289) (592)
    (by decide) (by decide) (by decide) (RRow19485part2) (by decide)
theorem RRow19485part0 : blocks chiPrefix (fun q => (q : Int)) 19485 19485 1 = (21629 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19485 19485 1 32 33 (21037) (592) (21629)
    (by decide) (by decide) (by decide) (RRow19485part1) (by decide)
theorem RRow19485 : checkR 19485 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow19485part0]
  decide
theorem ARow19485part8 : blocks rTable aTable 19485 19229 886 = (5778 : Int) := by
  exact blocks_piece rTable aTable 19485 19229 886 21 19486 (5778) (0) (5778)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 19485 19208 19486 (by decide)) (by decide)
theorem ARow19485part7 : blocks rTable aTable 19485 19261 361 = (3309 : Int) := by
  exact blocks_piece rTable aTable 19485 19261 361 32 886 (-2469) (5778) (3309)
    (by decide) (by decide) (by decide) (ARow19485part8) (by decide)
theorem ARow19485part6 : blocks rTable aTable 19485 19293 227 = (3231 : Int) := by
  exact blocks_piece rTable aTable 19485 19293 227 32 361 (-78) (3309) (3231)
    (by decide) (by decide) (by decide) (ARow19485part7) (by decide)
theorem ARow19485part5 : blocks rTable aTable 19485 19325 166 = (2734 : Int) := by
  exact blocks_piece rTable aTable 19485 19325 166 32 227 (-497) (3231) (2734)
    (by decide) (by decide) (by decide) (ARow19485part6) (by decide)
theorem ARow19485part4 : blocks rTable aTable 19485 19357 130 = (2274 : Int) := by
  exact blocks_piece rTable aTable 19485 19357 130 32 166 (-460) (2734) (2274)
    (by decide) (by decide) (by decide) (ARow19485part5) (by decide)
theorem ARow19485part3 : blocks rTable aTable 19485 19389 98 = (1689 : Int) := by
  exact blocks_piece rTable aTable 19485 19389 98 32 130 (-585) (2274) (1689)
    (by decide) (by decide) (by decide) (ARow19485part4) (by decide)
theorem ARow19485part2 : blocks rTable aTable 19485 19421 66 = (1451 : Int) := by
  exact blocks_piece rTable aTable 19485 19421 66 32 98 (-238) (1689) (1451)
    (by decide) (by decide) (by decide) (ARow19485part3) (by decide)
theorem ARow19485part1 : blocks rTable aTable 19485 19453 34 = (1368 : Int) := by
  exact blocks_piece rTable aTable 19485 19453 34 32 66 (-83) (1451) (1368)
    (by decide) (by decide) (by decide) (ARow19485part2) (by decide)
theorem ARow19485part0 : blocks rTable aTable 19485 19485 2 = (200 : Int) := by
  exact blocks_piece rTable aTable 19485 19485 2 32 34 (-1168) (1368) (200)
    (by decide) (by decide) (by decide) (ARow19485part1) (by decide)
theorem ARow19485 : checkA 19485 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (19485 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow19485part0]
  decide
theorem RRow19010part8 : blocks chiPrefix (fun q => (q : Int)) 19010 18754 1001 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18754 1001 18 19011 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 19010 18736 19011 (by decide)) (by decide)
theorem RRow19010part7 : blocks chiPrefix (fun q => (q : Int)) 19010 18786 373 = (-60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18786 373 32 1001 (-73) (13) (-60)
    (by decide) (by decide) (by decide) (RRow19010part8) (by decide)
theorem RRow19010part6 : blocks chiPrefix (fun q => (q : Int)) 19010 18818 230 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18818 230 32 373 (49) (-60) (-11)
    (by decide) (by decide) (by decide) (RRow19010part7) (by decide)
theorem RRow19010part5 : blocks chiPrefix (fun q => (q : Int)) 19010 18850 166 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18850 166 32 230 (-1) (-11) (-12)
    (by decide) (by decide) (by decide) (RRow19010part6) (by decide)
theorem RRow19010part4 : blocks chiPrefix (fun q => (q : Int)) 19010 18882 129 = (139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18882 129 32 166 (151) (-12) (139)
    (by decide) (by decide) (by decide) (RRow19010part5) (by decide)
theorem RRow19010part3 : blocks chiPrefix (fun q => (q : Int)) 19010 18914 97 = (189 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18914 97 32 129 (50) (139) (189)
    (by decide) (by decide) (by decide) (RRow19010part4) (by decide)
theorem RRow19010part2 : blocks chiPrefix (fun q => (q : Int)) 19010 18946 65 = (288 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18946 65 32 97 (99) (189) (288)
    (by decide) (by decide) (by decide) (RRow19010part3) (by decide)
theorem RRow19010part1 : blocks chiPrefix (fun q => (q : Int)) 19010 18978 33 = (585 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 18978 33 32 65 (297) (288) (585)
    (by decide) (by decide) (by decide) (RRow19010part2) (by decide)
theorem RRow19010part0 : blocks chiPrefix (fun q => (q : Int)) 19010 19010 1 = (21108 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 19010 19010 1 32 33 (20523) (585) (21108)
    (by decide) (by decide) (by decide) (RRow19010part1) (by decide)
theorem RRow19010 : checkR 19010 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow19010part0]
  decide
theorem ARow19010part8 : blocks rTable aTable 19010 18754 1057 = (7022 : Int) := by
  exact blocks_piece rTable aTable 19010 18754 1057 17 19011 (7022) (0) (7022)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 19010 18737 19011 (by decide)) (by decide)
theorem ARow19010part7 : blocks rTable aTable 19010 18786 381 = (3285 : Int) := by
  exact blocks_piece rTable aTable 19010 18786 381 32 1057 (-3737) (7022) (3285)
    (by decide) (by decide) (by decide) (ARow19010part8) (by decide)
theorem ARow19010part6 : blocks rTable aTable 19010 18818 232 = (3185 : Int) := by
  exact blocks_piece rTable aTable 19010 18818 232 32 381 (-100) (3285) (3185)
    (by decide) (by decide) (by decide) (ARow19010part7) (by decide)
theorem ARow19010part5 : blocks rTable aTable 19010 18850 167 = (2821 : Int) := by
  exact blocks_piece rTable aTable 19010 18850 167 32 232 (-364) (3185) (2821)
    (by decide) (by decide) (by decide) (ARow19010part6) (by decide)
theorem ARow19010part4 : blocks rTable aTable 19010 18882 130 = (2261 : Int) := by
  exact blocks_piece rTable aTable 19010 18882 130 32 167 (-560) (2821) (2261)
    (by decide) (by decide) (by decide) (ARow19010part5) (by decide)
theorem ARow19010part3 : blocks rTable aTable 19010 18914 98 = (1693 : Int) := by
  exact blocks_piece rTable aTable 19010 18914 98 32 130 (-568) (2261) (1693)
    (by decide) (by decide) (by decide) (ARow19010part4) (by decide)
theorem ARow19010part2 : blocks rTable aTable 19010 18946 66 = (1443 : Int) := by
  exact blocks_piece rTable aTable 19010 18946 66 32 98 (-250) (1693) (1443)
    (by decide) (by decide) (by decide) (ARow19010part3) (by decide)
theorem ARow19010part1 : blocks rTable aTable 19010 18978 34 = (1414 : Int) := by
  exact blocks_piece rTable aTable 19010 18978 34 32 66 (-29) (1443) (1414)
    (by decide) (by decide) (by decide) (ARow19010part2) (by decide)
theorem ARow19010part0 : blocks rTable aTable 19010 19010 2 = (135 : Int) := by
  exact blocks_piece rTable aTable 19010 19010 2 32 34 (-1279) (1414) (135)
    (by decide) (by decide) (by decide) (ARow19010part1) (by decide)
theorem ARow19010 : checkA 19010 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (19010 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow19010part0]
  decide
theorem RRow18557part8 : blocks chiPrefix (fun q => (q : Int)) 18557 18301 1160 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18301 1160 15 18558 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 18557 18286 18558 (by decide)) (by decide)
theorem RRow18557part7 : blocks chiPrefix (fun q => (q : Int)) 18557 18333 387 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18333 387 32 1160 (-14) (13) (-1)
    (by decide) (by decide) (by decide) (RRow18557part8) (by decide)
theorem RRow18557part6 : blocks chiPrefix (fun q => (q : Int)) 18557 18365 232 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18365 232 32 387 (82) (-1) (81)
    (by decide) (by decide) (by decide) (RRow18557part7) (by decide)
theorem RRow18557part5 : blocks chiPrefix (fun q => (q : Int)) 18557 18397 166 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18397 166 32 232 (-84) (81) (-3)
    (by decide) (by decide) (by decide) (RRow18557part6) (by decide)
theorem RRow18557part4 : blocks chiPrefix (fun q => (q : Int)) 18557 18429 129 = (142 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18429 129 32 166 (145) (-3) (142)
    (by decide) (by decide) (by decide) (RRow18557part5) (by decide)
theorem RRow18557part3 : blocks chiPrefix (fun q => (q : Int)) 18557 18461 97 = (190 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18461 97 32 129 (48) (142) (190)
    (by decide) (by decide) (by decide) (RRow18557part4) (by decide)
theorem RRow18557part2 : blocks chiPrefix (fun q => (q : Int)) 18557 18493 65 = (286 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18493 65 32 97 (96) (190) (286)
    (by decide) (by decide) (by decide) (RRow18557part3) (by decide)
theorem RRow18557part1 : blocks chiPrefix (fun q => (q : Int)) 18557 18525 33 = (574 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18525 33 32 65 (288) (286) (574)
    (by decide) (by decide) (by decide) (RRow18557part2) (by decide)
theorem RRow18557part0 : blocks chiPrefix (fun q => (q : Int)) 18557 18557 1 = (20608 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18557 18557 1 32 33 (20034) (574) (20608)
    (by decide) (by decide) (by decide) (RRow18557part1) (by decide)
theorem RRow18557 : checkR 18557 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow18557part0]
  decide
theorem ARow18557part8 : blocks rTable aTable 18557 18301 1238 = (7080 : Int) := by
  exact blocks_piece rTable aTable 18557 18301 1238 14 18558 (7080) (0) (7080)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 18557 18287 18558 (by decide)) (by decide)
theorem ARow18557part7 : blocks rTable aTable 18557 18333 395 = (3366 : Int) := by
  exact blocks_piece rTable aTable 18557 18333 395 32 1238 (-3714) (7080) (3366)
    (by decide) (by decide) (by decide) (ARow18557part8) (by decide)
theorem ARow18557part6 : blocks rTable aTable 18557 18365 235 = (3196 : Int) := by
  exact blocks_piece rTable aTable 18557 18365 235 32 395 (-170) (3366) (3196)
    (by decide) (by decide) (by decide) (ARow18557part7) (by decide)
theorem ARow18557part5 : blocks rTable aTable 18557 18397 168 = (2840 : Int) := by
  exact blocks_piece rTable aTable 18557 18397 168 32 235 (-356) (3196) (2840)
    (by decide) (by decide) (by decide) (ARow18557part6) (by decide)
theorem ARow18557part4 : blocks rTable aTable 18557 18429 130 = (2232 : Int) := by
  exact blocks_piece rTable aTable 18557 18429 130 32 168 (-608) (2840) (2232)
    (by decide) (by decide) (by decide) (ARow18557part5) (by decide)
theorem ARow18557part3 : blocks rTable aTable 18557 18461 98 = (1676 : Int) := by
  exact blocks_piece rTable aTable 18557 18461 98 32 130 (-556) (2232) (1676)
    (by decide) (by decide) (by decide) (ARow18557part4) (by decide)
theorem ARow18557part2 : blocks rTable aTable 18557 18493 66 = (1428 : Int) := by
  exact blocks_piece rTable aTable 18557 18493 66 32 98 (-248) (1676) (1428)
    (by decide) (by decide) (by decide) (ARow18557part3) (by decide)
theorem ARow18557part1 : blocks rTable aTable 18557 18525 34 = (1459 : Int) := by
  exact blocks_piece rTable aTable 18557 18525 34 32 66 (31) (1428) (1459)
    (by decide) (by decide) (by decide) (ARow18557part2) (by decide)
theorem ARow18557part0 : blocks rTable aTable 18557 18557 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 18557 18557 2 32 34 (-1360) (1459) (99)
    (by decide) (by decide) (by decide) (ARow18557part1) (by decide)
theorem ARow18557 : checkA 18557 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (18557 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow18557part0]
  decide
theorem RRow18125part8 : blocks chiPrefix (fun q => (q : Int)) 18125 17869 1395 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 17869 1395 12 18126 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 18125 17857 18126 (by decide)) (by decide)
theorem RRow18125part7 : blocks chiPrefix (fun q => (q : Int)) 18125 17901 403 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 17901 403 32 1395 (-3) (2) (-1)
    (by decide) (by decide) (by decide) (RRow18125part8) (by decide)
theorem RRow18125part6 : blocks chiPrefix (fun q => (q : Int)) 18125 17933 236 = (-74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 17933 236 32 403 (-73) (-1) (-74)
    (by decide) (by decide) (by decide) (RRow18125part7) (by decide)
theorem RRow18125part5 : blocks chiPrefix (fun q => (q : Int)) 18125 17965 167 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 17965 167 32 236 (71) (-74) (-3)
    (by decide) (by decide) (by decide) (RRow18125part6) (by decide)
theorem RRow18125part4 : blocks chiPrefix (fun q => (q : Int)) 18125 17997 129 = (140 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 17997 129 32 167 (143) (-3) (140)
    (by decide) (by decide) (by decide) (RRow18125part5) (by decide)
theorem RRow18125part3 : blocks chiPrefix (fun q => (q : Int)) 18125 18029 97 = (187 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 18029 97 32 129 (47) (140) (187)
    (by decide) (by decide) (by decide) (RRow18125part4) (by decide)
theorem RRow18125part2 : blocks chiPrefix (fun q => (q : Int)) 18125 18061 65 = (281 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 18061 65 32 97 (94) (187) (281)
    (by decide) (by decide) (by decide) (RRow18125part3) (by decide)
theorem RRow18125part1 : blocks chiPrefix (fun q => (q : Int)) 18125 18093 33 = (564 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 18093 33 32 65 (283) (281) (564)
    (by decide) (by decide) (by decide) (RRow18125part2) (by decide)
theorem RRow18125part0 : blocks chiPrefix (fun q => (q : Int)) 18125 18125 1 = (20129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 18125 18125 1 32 33 (19565) (564) (20129)
    (by decide) (by decide) (by decide) (RRow18125part1) (by decide)
theorem RRow18125 : checkR 18125 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow18125part0]
  decide
theorem ARow18125part8 : blocks rTable aTable 18125 17869 1511 = (7231 : Int) := by
  exact blocks_piece rTable aTable 18125 17869 1511 11 18126 (7231) (0) (7231)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 18125 17858 18126 (by decide)) (by decide)
theorem ARow18125part7 : blocks rTable aTable 18125 17901 412 = (3476 : Int) := by
  exact blocks_piece rTable aTable 18125 17901 412 32 1511 (-3755) (7231) (3476)
    (by decide) (by decide) (by decide) (ARow18125part8) (by decide)
theorem ARow18125part6 : blocks rTable aTable 18125 17933 239 = (3145 : Int) := by
  exact blocks_piece rTable aTable 18125 17933 239 32 412 (-331) (3476) (3145)
    (by decide) (by decide) (by decide) (ARow18125part7) (by decide)
theorem ARow18125part5 : blocks rTable aTable 18125 17965 168 = (2788 : Int) := by
  exact blocks_piece rTable aTable 18125 17965 168 32 239 (-357) (3145) (2788)
    (by decide) (by decide) (by decide) (ARow18125part6) (by decide)
theorem ARow18125part4 : blocks rTable aTable 18125 17997 130 = (2179 : Int) := by
  exact blocks_piece rTable aTable 18125 17997 130 32 168 (-609) (2788) (2179)
    (by decide) (by decide) (by decide) (ARow18125part5) (by decide)
theorem ARow18125part3 : blocks rTable aTable 18125 18029 98 = (1700 : Int) := by
  exact blocks_piece rTable aTable 18125 18029 98 32 130 (-479) (2179) (1700)
    (by decide) (by decide) (by decide) (ARow18125part4) (by decide)
theorem ARow18125part2 : blocks rTable aTable 18125 18061 66 = (1460 : Int) := by
  exact blocks_piece rTable aTable 18125 18061 66 32 98 (-240) (1700) (1460)
    (by decide) (by decide) (by decide) (ARow18125part3) (by decide)
theorem ARow18125part1 : blocks rTable aTable 18125 18093 34 = (1362 : Int) := by
  exact blocks_piece rTable aTable 18125 18093 34 32 66 (-98) (1460) (1362)
    (by decide) (by decide) (by decide) (ARow18125part2) (by decide)
theorem ARow18125part0 : blocks rTable aTable 18125 18125 2 = (136 : Int) := by
  exact blocks_piece rTable aTable 18125 18125 2 32 34 (-1226) (1362) (136)
    (by decide) (by decide) (by decide) (ARow18125part1) (by decide)
theorem ARow18125 : checkA 18125 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (18125 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow18125part0]
  decide
theorem RRow17713part8 : blocks chiPrefix (fun q => (q : Int)) 17713 17457 1772 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17457 1772 9 17714 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 17713 17448 17714 (by decide)) (by decide)
theorem RRow17713part7 : blocks chiPrefix (fun q => (q : Int)) 17713 17489 422 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17489 422 32 1772 (12) (-12) (0)
    (by decide) (by decide) (by decide) (RRow17713part8) (by decide)
theorem RRow17713part6 : blocks chiPrefix (fun q => (q : Int)) 17713 17521 240 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17521 240 32 422 (75) (0) (75)
    (by decide) (by decide) (by decide) (RRow17713part7) (by decide)
theorem RRow17713part5 : blocks chiPrefix (fun q => (q : Int)) 17713 17553 168 = (105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17553 168 32 240 (30) (75) (105)
    (by decide) (by decide) (by decide) (RRow17713part6) (by decide)
theorem RRow17713part4 : blocks chiPrefix (fun q => (q : Int)) 17713 17585 129 = (139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17585 129 32 168 (34) (105) (139)
    (by decide) (by decide) (by decide) (RRow17713part5) (by decide)
theorem RRow17713part3 : blocks chiPrefix (fun q => (q : Int)) 17713 17617 97 = (186 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17617 97 32 129 (47) (139) (186)
    (by decide) (by decide) (by decide) (RRow17713part4) (by decide)
theorem RRow17713part2 : blocks chiPrefix (fun q => (q : Int)) 17713 17649 65 = (278 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17649 65 32 97 (92) (186) (278)
    (by decide) (by decide) (by decide) (RRow17713part3) (by decide)
theorem RRow17713part1 : blocks chiPrefix (fun q => (q : Int)) 17713 17681 33 = (553 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17681 33 32 65 (275) (278) (553)
    (by decide) (by decide) (by decide) (RRow17713part2) (by decide)
theorem RRow17713part0 : blocks chiPrefix (fun q => (q : Int)) 17713 17713 1 = (19677 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17713 17713 1 32 33 (19124) (553) (19677)
    (by decide) (by decide) (by decide) (RRow17713part1) (by decide)
theorem RRow17713 : checkR 17713 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow17713part0]
  decide
theorem ARow17713part8 : blocks rTable aTable 17713 17457 1969 = (5756 : Int) := by
  exact blocks_piece rTable aTable 17713 17457 1969 8 17714 (5756) (0) (5756)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 17713 17449 17714 (by decide)) (by decide)
theorem ARow17713part7 : blocks rTable aTable 17713 17489 433 = (3396 : Int) := by
  exact blocks_piece rTable aTable 17713 17489 433 32 1969 (-2360) (5756) (3396)
    (by decide) (by decide) (by decide) (ARow17713part8) (by decide)
theorem ARow17713part6 : blocks rTable aTable 17713 17521 243 = (3170 : Int) := by
  exact blocks_piece rTable aTable 17713 17521 243 32 433 (-226) (3396) (3170)
    (by decide) (by decide) (by decide) (ARow17713part7) (by decide)
theorem ARow17713part5 : blocks rTable aTable 17713 17553 169 = (2789 : Int) := by
  exact blocks_piece rTable aTable 17713 17553 169 32 243 (-381) (3170) (2789)
    (by decide) (by decide) (by decide) (ARow17713part6) (by decide)
theorem ARow17713part4 : blocks rTable aTable 17713 17585 130 = (2136 : Int) := by
  exact blocks_piece rTable aTable 17713 17585 130 32 169 (-653) (2789) (2136)
    (by decide) (by decide) (by decide) (ARow17713part5) (by decide)
theorem ARow17713part3 : blocks rTable aTable 17713 17617 98 = (1647 : Int) := by
  exact blocks_piece rTable aTable 17713 17617 98 32 130 (-489) (2136) (1647)
    (by decide) (by decide) (by decide) (ARow17713part4) (by decide)
theorem ARow17713part2 : blocks rTable aTable 17713 17649 66 = (1355 : Int) := by
  exact blocks_piece rTable aTable 17713 17649 66 32 98 (-292) (1647) (1355)
    (by decide) (by decide) (by decide) (ARow17713part3) (by decide)
theorem ARow17713part1 : blocks rTable aTable 17713 17681 34 = (1356 : Int) := by
  exact blocks_piece rTable aTable 17713 17681 34 32 66 (1) (1355) (1356)
    (by decide) (by decide) (by decide) (ARow17713part2) (by decide)
theorem ARow17713part0 : blocks rTable aTable 17713 17713 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 17713 17713 2 32 34 (-1266) (1356) (90)
    (by decide) (by decide) (by decide) (ARow17713part1) (by decide)
theorem ARow17713 : checkA 17713 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (17713 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow17713part0]
  decide
theorem RRow17320part8 : blocks chiPrefix (fun q => (q : Int)) 17320 17064 2475 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17064 2475 6 17321 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 17320 17058 17321 (by decide)) (by decide)
theorem RRow17320part7 : blocks chiPrefix (fun q => (q : Int)) 17320 17096 445 = (-34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17096 445 32 2475 (-33) (-1) (-34)
    (by decide) (by decide) (by decide) (RRow17320part8) (by decide)
theorem RRow17320part6 : blocks chiPrefix (fun q => (q : Int)) 17320 17128 244 = (-70 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17128 244 32 445 (-36) (-34) (-70)
    (by decide) (by decide) (by decide) (RRow17320part7) (by decide)
theorem RRow17320part5 : blocks chiPrefix (fun q => (q : Int)) 17320 17160 169 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17160 169 32 244 (173) (-70) (103)
    (by decide) (by decide) (by decide) (RRow17320part6) (by decide)
theorem RRow17320part4 : blocks chiPrefix (fun q => (q : Int)) 17320 17192 129 = (136 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17192 129 32 169 (33) (103) (136)
    (by decide) (by decide) (by decide) (RRow17320part5) (by decide)
theorem RRow17320part3 : blocks chiPrefix (fun q => (q : Int)) 17320 17224 97 = (179 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17224 97 32 129 (43) (136) (179)
    (by decide) (by decide) (by decide) (RRow17320part4) (by decide)
theorem RRow17320part2 : blocks chiPrefix (fun q => (q : Int)) 17320 17256 65 = (268 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17256 65 32 97 (89) (179) (268)
    (by decide) (by decide) (by decide) (RRow17320part3) (by decide)
theorem RRow17320part1 : blocks chiPrefix (fun q => (q : Int)) 17320 17288 33 = (537 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17288 33 32 65 (269) (268) (537)
    (by decide) (by decide) (by decide) (RRow17320part2) (by decide)
theorem RRow17320part0 : blocks chiPrefix (fun q => (q : Int)) 17320 17320 1 = (19234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 17320 17320 1 32 33 (18697) (537) (19234)
    (by decide) (by decide) (by decide) (RRow17320part1) (by decide)
theorem RRow17320 : checkR 17320 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow17320part0]
  decide
theorem ARow17320part8 : blocks rTable aTable 17320 17064 2887 = (4809 : Int) := by
  exact blocks_piece rTable aTable 17320 17064 2887 5 17321 (4809) (0) (4809)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 17320 17059 17321 (by decide)) (by decide)
theorem ARow17320part7 : blocks rTable aTable 17320 17096 456 = (3227 : Int) := by
  exact blocks_piece rTable aTable 17320 17096 456 32 2887 (-1582) (4809) (3227)
    (by decide) (by decide) (by decide) (ARow17320part8) (by decide)
theorem ARow17320part6 : blocks rTable aTable 17320 17128 248 = (3138 : Int) := by
  exact blocks_piece rTable aTable 17320 17128 248 32 456 (-89) (3227) (3138)
    (by decide) (by decide) (by decide) (ARow17320part7) (by decide)
theorem ARow17320part5 : blocks rTable aTable 17320 17160 170 = (2803 : Int) := by
  exact blocks_piece rTable aTable 17320 17160 170 32 248 (-335) (3138) (2803)
    (by decide) (by decide) (by decide) (ARow17320part6) (by decide)
theorem ARow17320part4 : blocks rTable aTable 17320 17192 130 = (2146 : Int) := by
  exact blocks_piece rTable aTable 17320 17192 130 32 170 (-657) (2803) (2146)
    (by decide) (by decide) (by decide) (ARow17320part5) (by decide)
theorem ARow17320part3 : blocks rTable aTable 17320 17224 98 = (1702 : Int) := by
  exact blocks_piece rTable aTable 17320 17224 98 32 130 (-444) (2146) (1702)
    (by decide) (by decide) (by decide) (ARow17320part4) (by decide)
theorem ARow17320part2 : blocks rTable aTable 17320 17256 66 = (1409 : Int) := by
  exact blocks_piece rTable aTable 17320 17256 66 32 98 (-293) (1702) (1409)
    (by decide) (by decide) (by decide) (ARow17320part3) (by decide)
theorem ARow17320part1 : blocks rTable aTable 17320 17288 34 = (1270 : Int) := by
  exact blocks_piece rTable aTable 17320 17288 34 32 66 (-139) (1409) (1270)
    (by decide) (by decide) (by decide) (ARow17320part2) (by decide)
theorem ARow17320part0 : blocks rTable aTable 17320 17320 2 = (163 : Int) := by
  exact blocks_piece rTable aTable 17320 17320 2 32 34 (-1107) (1270) (163)
    (by decide) (by decide) (by decide) (ARow17320part1) (by decide)
theorem ARow17320 : checkA 17320 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (17320 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow17320part0]
  decide
theorem RRow16943part8 : blocks chiPrefix (fun q => (q : Int)) 16943 16687 4236 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16687 4236 3 16944 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 16943 16684 16944 (by decide)) (by decide)
theorem RRow16943part7 : blocks chiPrefix (fun q => (q : Int)) 16943 16719 471 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16719 471 32 4236 (9) (-6) (3)
    (by decide) (by decide) (by decide) (RRow16943part8) (by decide)
theorem RRow16943part6 : blocks chiPrefix (fun q => (q : Int)) 16943 16751 250 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16751 250 32 471 (-2) (3) (1)
    (by decide) (by decide) (by decide) (RRow16943part7) (by decide)
theorem RRow16943part5 : blocks chiPrefix (fun q => (q : Int)) 16943 16783 170 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16783 170 32 250 (4) (1) (5)
    (by decide) (by decide) (by decide) (RRow16943part6) (by decide)
theorem RRow16943part4 : blocks chiPrefix (fun q => (q : Int)) 16943 16815 129 = (136 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16815 129 32 170 (131) (5) (136)
    (by decide) (by decide) (by decide) (RRow16943part5) (by decide)
theorem RRow16943part3 : blocks chiPrefix (fun q => (q : Int)) 16943 16847 97 = (181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16847 97 32 129 (45) (136) (181)
    (by decide) (by decide) (by decide) (RRow16943part4) (by decide)
theorem RRow16943part2 : blocks chiPrefix (fun q => (q : Int)) 16943 16879 65 = (269 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16879 65 32 97 (88) (181) (269)
    (by decide) (by decide) (by decide) (RRow16943part3) (by decide)
theorem RRow16943part1 : blocks chiPrefix (fun q => (q : Int)) 16943 16911 33 = (535 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16911 33 32 65 (266) (269) (535)
    (by decide) (by decide) (by decide) (RRow16943part2) (by decide)
theorem RRow16943part0 : blocks chiPrefix (fun q => (q : Int)) 16943 16943 1 = (18826 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16943 16943 1 32 33 (18291) (535) (18826)
    (by decide) (by decide) (by decide) (RRow16943part1) (by decide)
theorem RRow16943 : checkR 16943 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow16943part0]
  decide
theorem ARow16943part8 : blocks rTable aTable 16943 16687 5648 = (9419 : Int) := by
  exact blocks_piece rTable aTable 16943 16687 5648 2 16944 (9419) (0) (9419)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 16943 16685 16944 (by decide)) (by decide)
theorem ARow16943part7 : blocks rTable aTable 16943 16719 485 = (3167 : Int) := by
  exact blocks_piece rTable aTable 16943 16719 485 32 5648 (-6252) (9419) (3167)
    (by decide) (by decide) (by decide) (ARow16943part8) (by decide)
theorem ARow16943part6 : blocks rTable aTable 16943 16751 253 = (3153 : Int) := by
  exact blocks_piece rTable aTable 16943 16751 253 32 485 (-14) (3167) (3153)
    (by decide) (by decide) (by decide) (ARow16943part7) (by decide)
theorem ARow16943part5 : blocks rTable aTable 16943 16783 172 = (2828 : Int) := by
  exact blocks_piece rTable aTable 16943 16783 172 32 253 (-325) (3153) (2828)
    (by decide) (by decide) (by decide) (ARow16943part6) (by decide)
theorem ARow16943part4 : blocks rTable aTable 16943 16815 130 = (2131 : Int) := by
  exact blocks_piece rTable aTable 16943 16815 130 32 172 (-697) (2828) (2131)
    (by decide) (by decide) (by decide) (ARow16943part5) (by decide)
theorem ARow16943part3 : blocks rTable aTable 16943 16847 98 = (1705 : Int) := by
  exact blocks_piece rTable aTable 16943 16847 98 32 130 (-426) (2131) (1705)
    (by decide) (by decide) (by decide) (ARow16943part4) (by decide)
theorem ARow16943part2 : blocks rTable aTable 16943 16879 66 = (1428 : Int) := by
  exact blocks_piece rTable aTable 16943 16879 66 32 98 (-277) (1705) (1428)
    (by decide) (by decide) (by decide) (ARow16943part3) (by decide)
theorem ARow16943part1 : blocks rTable aTable 16943 16911 34 = (1255 : Int) := by
  exact blocks_piece rTable aTable 16943 16911 34 32 66 (-173) (1428) (1255)
    (by decide) (by decide) (by decide) (ARow16943part2) (by decide)
theorem ARow16943part0 : blocks rTable aTable 16943 16943 2 = (197 : Int) := by
  exact blocks_piece rTable aTable 16943 16943 2 32 34 (-1058) (1255) (197)
    (by decide) (by decide) (by decide) (ARow16943part1) (by decide)
theorem ARow16943 : checkA 16943 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (16943 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow16943part0]
  decide
theorem RRow16583part7 : blocks chiPrefix (fun q => (q : Int)) 16583 16359 503 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16359 503 32 16584 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 16583 16327 16584 (by decide)) (by decide)
theorem RRow16583part6 : blocks chiPrefix (fun q => (q : Int)) 16583 16391 256 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16391 256 32 503 (62) (-2) (60)
    (by decide) (by decide) (by decide) (RRow16583part7) (by decide)
theorem RRow16583part5 : blocks chiPrefix (fun q => (q : Int)) 16583 16423 171 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16423 171 32 256 (-64) (60) (-4)
    (by decide) (by decide) (by decide) (RRow16583part6) (by decide)
theorem RRow16583part4 : blocks chiPrefix (fun q => (q : Int)) 16583 16455 129 = (126 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16455 129 32 171 (130) (-4) (126)
    (by decide) (by decide) (by decide) (RRow16583part5) (by decide)
theorem RRow16583part3 : blocks chiPrefix (fun q => (q : Int)) 16583 16487 97 = (167 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16487 97 32 129 (41) (126) (167)
    (by decide) (by decide) (by decide) (RRow16583part4) (by decide)
theorem RRow16583part2 : blocks chiPrefix (fun q => (q : Int)) 16583 16519 65 = (254 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16519 65 32 97 (87) (167) (254)
    (by decide) (by decide) (by decide) (RRow16583part3) (by decide)
theorem RRow16583part1 : blocks chiPrefix (fun q => (q : Int)) 16583 16551 33 = (512 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16551 33 32 65 (258) (254) (512)
    (by decide) (by decide) (by decide) (RRow16583part2) (by decide)
theorem RRow16583part0 : blocks chiPrefix (fun q => (q : Int)) 16583 16583 1 = (18415 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16583 16583 1 32 33 (17903) (512) (18415)
    (by decide) (by decide) (by decide) (RRow16583part1) (by decide)
theorem RRow16583 : checkR 16583 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow16583part0]
  decide
theorem ARow16583part7 : blocks rTable aTable 16583 16359 519 = (3398 : Int) := by
  exact blocks_piece rTable aTable 16583 16359 519 31 16584 (3398) (0) (3398)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 16583 16328 16584 (by decide)) (by decide)
theorem ARow16583part6 : blocks rTable aTable 16583 16391 260 = (3029 : Int) := by
  exact blocks_piece rTable aTable 16583 16391 260 32 519 (-369) (3398) (3029)
    (by decide) (by decide) (by decide) (ARow16583part7) (by decide)
theorem ARow16583part5 : blocks rTable aTable 16583 16423 173 = (2763 : Int) := by
  exact blocks_piece rTable aTable 16583 16423 173 32 260 (-266) (3029) (2763)
    (by decide) (by decide) (by decide) (ARow16583part6) (by decide)
theorem ARow16583part4 : blocks rTable aTable 16583 16455 130 = (2139 : Int) := by
  exact blocks_piece rTable aTable 16583 16455 130 32 173 (-624) (2763) (2139)
    (by decide) (by decide) (by decide) (ARow16583part5) (by decide)
theorem ARow16583part3 : blocks rTable aTable 16583 16487 98 = (1746 : Int) := by
  exact blocks_piece rTable aTable 16583 16487 98 32 130 (-393) (2139) (1746)
    (by decide) (by decide) (by decide) (ARow16583part4) (by decide)
theorem ARow16583part2 : blocks rTable aTable 16583 16519 66 = (1429 : Int) := by
  exact blocks_piece rTable aTable 16583 16519 66 32 98 (-317) (1746) (1429)
    (by decide) (by decide) (by decide) (ARow16583part3) (by decide)
theorem ARow16583part1 : blocks rTable aTable 16583 16551 34 = (1249 : Int) := by
  exact blocks_piece rTable aTable 16583 16551 34 32 66 (-180) (1429) (1249)
    (by decide) (by decide) (by decide) (ARow16583part2) (by decide)
theorem ARow16583part0 : blocks rTable aTable 16583 16583 2 = (184 : Int) := by
  exact blocks_piece rTable aTable 16583 16583 2 32 34 (-1065) (1249) (184)
    (by decide) (by decide) (by decide) (ARow16583part1) (by decide)
theorem ARow16583 : checkA 16583 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (16583 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow16583part0]
  decide
theorem RRow16237part7 : blocks chiPrefix (fun q => (q : Int)) 16237 16013 542 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16013 542 29 16238 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 16237 15984 16238 (by decide)) (by decide)
theorem RRow16237part6 : blocks chiPrefix (fun q => (q : Int)) 16237 16045 262 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16045 262 32 542 (4) (2) (6)
    (by decide) (by decide) (by decide) (RRow16237part7) (by decide)
theorem RRow16237part5 : blocks chiPrefix (fun q => (q : Int)) 16237 16077 173 = (-88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16077 173 32 262 (-94) (6) (-88)
    (by decide) (by decide) (by decide) (RRow16237part6) (by decide)
theorem RRow16237part4 : blocks chiPrefix (fun q => (q : Int)) 16237 16109 129 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16109 129 32 173 (217) (-88) (129)
    (by decide) (by decide) (by decide) (RRow16237part5) (by decide)
theorem RRow16237part3 : blocks chiPrefix (fun q => (q : Int)) 16237 16141 97 = (174 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16141 97 32 129 (45) (129) (174)
    (by decide) (by decide) (by decide) (RRow16237part4) (by decide)
theorem RRow16237part2 : blocks chiPrefix (fun q => (q : Int)) 16237 16173 65 = (259 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16173 65 32 97 (85) (174) (259)
    (by decide) (by decide) (by decide) (RRow16237part3) (by decide)
theorem RRow16237part1 : blocks chiPrefix (fun q => (q : Int)) 16237 16205 33 = (512 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16205 33 32 65 (253) (259) (512)
    (by decide) (by decide) (by decide) (RRow16237part2) (by decide)
theorem RRow16237part0 : blocks chiPrefix (fun q => (q : Int)) 16237 16237 1 = (18043 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 16237 16237 1 32 33 (17531) (512) (18043)
    (by decide) (by decide) (by decide) (RRow16237part1) (by decide)
theorem RRow16237 : checkR 16237 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow16237part0]
  decide
theorem ARow16237part7 : blocks rTable aTable 16237 16013 560 = (3753 : Int) := by
  exact blocks_piece rTable aTable 16237 16013 560 28 16238 (3753) (0) (3753)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 16237 15985 16238 (by decide)) (by decide)
theorem ARow16237part6 : blocks rTable aTable 16237 16045 267 = (2884 : Int) := by
  exact blocks_piece rTable aTable 16237 16045 267 32 560 (-869) (3753) (2884)
    (by decide) (by decide) (by decide) (ARow16237part7) (by decide)
theorem ARow16237part5 : blocks rTable aTable 16237 16077 175 = (2695 : Int) := by
  exact blocks_piece rTable aTable 16237 16077 175 32 267 (-189) (2884) (2695)
    (by decide) (by decide) (by decide) (ARow16237part6) (by decide)
theorem ARow16237part4 : blocks rTable aTable 16237 16109 130 = (2136 : Int) := by
  exact blocks_piece rTable aTable 16237 16109 130 32 175 (-559) (2695) (2136)
    (by decide) (by decide) (by decide) (ARow16237part5) (by decide)
theorem ARow16237part3 : blocks rTable aTable 16237 16141 98 = (1753 : Int) := by
  exact blocks_piece rTable aTable 16237 16141 98 32 130 (-383) (2136) (1753)
    (by decide) (by decide) (by decide) (ARow16237part4) (by decide)
theorem ARow16237part2 : blocks rTable aTable 16237 16173 66 = (1398 : Int) := by
  exact blocks_piece rTable aTable 16237 16173 66 32 98 (-355) (1753) (1398)
    (by decide) (by decide) (by decide) (ARow16237part3) (by decide)
theorem ARow16237part1 : blocks rTable aTable 16237 16205 34 = (1150 : Int) := by
  exact blocks_piece rTable aTable 16237 16205 34 32 66 (-248) (1398) (1150)
    (by decide) (by decide) (by decide) (ARow16237part2) (by decide)
theorem ARow16237part0 : blocks rTable aTable 16237 16237 2 = (233 : Int) := by
  exact blocks_piece rTable aTable 16237 16237 2 32 34 (-917) (1150) (233)
    (by decide) (by decide) (by decide) (ARow16237part1) (by decide)
theorem ARow16237 : checkA 16237 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (16237 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow16237part0]
  decide
theorem RHigh02single0 : (List.range' 33 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 23618 && true) = true
  simp only [RRow23618, Bool.true_and]
theorem RHigh02prefix0 : (List.range' 33 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh02single0
theorem RHigh02single1 : (List.range' 34 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 22923 && true) = true
  simp only [RRow22923, Bool.true_and]
theorem RHigh02prefix1 : (List.range' 33 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 1 1 RHigh02prefix0 RHigh02single1
theorem RHigh02single2 : (List.range' 35 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 22268 && true) = true
  simp only [RRow22268, Bool.true_and]
theorem RHigh02prefix2 : (List.range' 33 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 2 1 RHigh02prefix1 RHigh02single2
theorem RHigh02single3 : (List.range' 36 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 21650 && true) = true
  simp only [RRow21650, Bool.true_and]
theorem RHigh02prefix3 : (List.range' 33 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 3 1 RHigh02prefix2 RHigh02single3
theorem RHigh02single4 : (List.range' 37 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 21065 && true) = true
  simp only [RRow21065, Bool.true_and]
theorem RHigh02prefix4 : (List.range' 33 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 4 1 RHigh02prefix3 RHigh02single4
theorem RHigh02single5 : (List.range' 38 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 20510 && true) = true
  simp only [RRow20510, Bool.true_and]
theorem RHigh02prefix5 : (List.range' 33 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 5 1 RHigh02prefix4 RHigh02single5
theorem RHigh02single6 : (List.range' 39 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 19984 && true) = true
  simp only [RRow19984, Bool.true_and]
theorem RHigh02prefix6 : (List.range' 33 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 6 1 RHigh02prefix5 RHigh02single6
theorem RHigh02single7 : (List.range' 40 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 19485 && true) = true
  simp only [RRow19485, Bool.true_and]
theorem RHigh02prefix7 : (List.range' 33 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 7 1 RHigh02prefix6 RHigh02single7
theorem RHigh02single8 : (List.range' 41 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 19010 && true) = true
  simp only [RRow19010, Bool.true_and]
theorem RHigh02prefix8 : (List.range' 33 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 8 1 RHigh02prefix7 RHigh02single8
theorem RHigh02single9 : (List.range' 42 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 18557 && true) = true
  simp only [RRow18557, Bool.true_and]
theorem RHigh02prefix9 : (List.range' 33 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 9 1 RHigh02prefix8 RHigh02single9
theorem RHigh02single10 : (List.range' 43 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 18125 && true) = true
  simp only [RRow18125, Bool.true_and]
theorem RHigh02prefix10 : (List.range' 33 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 10 1 RHigh02prefix9 RHigh02single10
theorem RHigh02single11 : (List.range' 44 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 17713 && true) = true
  simp only [RRow17713, Bool.true_and]
theorem RHigh02prefix11 : (List.range' 33 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 11 1 RHigh02prefix10 RHigh02single11
theorem RHigh02single12 : (List.range' 45 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 17320 && true) = true
  simp only [RRow17320, Bool.true_and]
theorem RHigh02prefix12 : (List.range' 33 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 12 1 RHigh02prefix11 RHigh02single12
theorem RHigh02single13 : (List.range' 46 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 16943 && true) = true
  simp only [RRow16943, Bool.true_and]
theorem RHigh02prefix13 : (List.range' 33 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 13 1 RHigh02prefix12 RHigh02single13
theorem RHigh02single14 : (List.range' 47 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 16583 && true) = true
  simp only [RRow16583, Bool.true_and]
theorem RHigh02prefix14 : (List.range' 33 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 14 1 RHigh02prefix13 RHigh02single14
theorem RHigh02single15 : (List.range' 48 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 16237 && true) = true
  simp only [RRow16237, Bool.true_and]
theorem RHigh02prefix15 : (List.range' 33 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 33 15 1 RHigh02prefix14 RHigh02single15
theorem RHigh02 : (List.range' 33 16).all (fun k => checkR (limit/k)) = true := RHigh02prefix15
theorem AHigh02single0 : (List.range' 33 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 23618 && true) = true
  simp only [ARow23618, Bool.true_and]
theorem AHigh02prefix0 : (List.range' 33 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh02single0
theorem AHigh02single1 : (List.range' 34 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 22923 && true) = true
  simp only [ARow22923, Bool.true_and]
theorem AHigh02prefix1 : (List.range' 33 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 1 1 AHigh02prefix0 AHigh02single1
theorem AHigh02single2 : (List.range' 35 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 22268 && true) = true
  simp only [ARow22268, Bool.true_and]
theorem AHigh02prefix2 : (List.range' 33 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 2 1 AHigh02prefix1 AHigh02single2
theorem AHigh02single3 : (List.range' 36 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 21650 && true) = true
  simp only [ARow21650, Bool.true_and]
theorem AHigh02prefix3 : (List.range' 33 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 3 1 AHigh02prefix2 AHigh02single3
theorem AHigh02single4 : (List.range' 37 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 21065 && true) = true
  simp only [ARow21065, Bool.true_and]
theorem AHigh02prefix4 : (List.range' 33 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 4 1 AHigh02prefix3 AHigh02single4
theorem AHigh02single5 : (List.range' 38 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 20510 && true) = true
  simp only [ARow20510, Bool.true_and]
theorem AHigh02prefix5 : (List.range' 33 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 5 1 AHigh02prefix4 AHigh02single5
theorem AHigh02single6 : (List.range' 39 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 19984 && true) = true
  simp only [ARow19984, Bool.true_and]
theorem AHigh02prefix6 : (List.range' 33 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 6 1 AHigh02prefix5 AHigh02single6
theorem AHigh02single7 : (List.range' 40 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 19485 && true) = true
  simp only [ARow19485, Bool.true_and]
theorem AHigh02prefix7 : (List.range' 33 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 7 1 AHigh02prefix6 AHigh02single7
theorem AHigh02single8 : (List.range' 41 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 19010 && true) = true
  simp only [ARow19010, Bool.true_and]
theorem AHigh02prefix8 : (List.range' 33 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 8 1 AHigh02prefix7 AHigh02single8
theorem AHigh02single9 : (List.range' 42 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 18557 && true) = true
  simp only [ARow18557, Bool.true_and]
theorem AHigh02prefix9 : (List.range' 33 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 9 1 AHigh02prefix8 AHigh02single9
theorem AHigh02single10 : (List.range' 43 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 18125 && true) = true
  simp only [ARow18125, Bool.true_and]
theorem AHigh02prefix10 : (List.range' 33 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 10 1 AHigh02prefix9 AHigh02single10
theorem AHigh02single11 : (List.range' 44 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 17713 && true) = true
  simp only [ARow17713, Bool.true_and]
theorem AHigh02prefix11 : (List.range' 33 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 11 1 AHigh02prefix10 AHigh02single11
theorem AHigh02single12 : (List.range' 45 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 17320 && true) = true
  simp only [ARow17320, Bool.true_and]
theorem AHigh02prefix12 : (List.range' 33 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 12 1 AHigh02prefix11 AHigh02single12
theorem AHigh02single13 : (List.range' 46 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 16943 && true) = true
  simp only [ARow16943, Bool.true_and]
theorem AHigh02prefix13 : (List.range' 33 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 13 1 AHigh02prefix12 AHigh02single13
theorem AHigh02single14 : (List.range' 47 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 16583 && true) = true
  simp only [ARow16583, Bool.true_and]
theorem AHigh02prefix14 : (List.range' 33 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 14 1 AHigh02prefix13 AHigh02single14
theorem AHigh02single15 : (List.range' 48 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 16237 && true) = true
  simp only [ARow16237, Bool.true_and]
theorem AHigh02prefix15 : (List.range' 33 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 33 15 1 AHigh02prefix14 AHigh02single15
theorem AHigh02 : (List.range' 33 16).all (fun k => checkA (limit/k)) = true := AHigh02prefix15
end SunIdealNumeric

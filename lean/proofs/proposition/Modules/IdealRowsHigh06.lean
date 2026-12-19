import IdealNumericParts
namespace SunIdealNumeric
theorem RRow8035part5 : blocks chiPrefix (fun q => (q : Int)) 8035 7875 423 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8035 7875 423 18 8036 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 8035 7857 8036 (by decide)) (by decide)
theorem RRow8035part4 : blocks chiPrefix (fun q => (q : Int)) 8035 7907 158 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8035 7907 158 32 423 (3) (2) (5)
    (by decide) (by decide) (by decide) (RRow8035part5) (by decide)
theorem RRow8035part3 : blocks chiPrefix (fun q => (q : Int)) 8035 7939 97 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8035 7939 97 32 158 (83) (5) (88)
    (by decide) (by decide) (by decide) (RRow8035part4) (by decide)
theorem RRow8035part2 : blocks chiPrefix (fun q => (q : Int)) 8035 7971 65 = (130 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8035 7971 65 32 97 (42) (88) (130)
    (by decide) (by decide) (by decide) (RRow8035part3) (by decide)
theorem RRow8035part1 : blocks chiPrefix (fun q => (q : Int)) 8035 8003 33 = (253 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8035 8003 33 32 65 (123) (130) (253)
    (by decide) (by decide) (by decide) (RRow8035part2) (by decide)
theorem RRow8035part0 : blocks chiPrefix (fun q => (q : Int)) 8035 8035 1 = (8926 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 8035 8035 1 32 33 (8673) (253) (8926)
    (by decide) (by decide) (by decide) (RRow8035part1) (by decide)
theorem RRow8035 : checkR 8035 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow8035part0]
  decide
theorem ARow8035part5 : blocks rTable aTable 8035 7875 447 = (2952 : Int) := by
  exact blocks_piece rTable aTable 8035 7875 447 17 8036 (2952) (0) (2952)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 8035 7858 8036 (by decide)) (by decide)
theorem ARow8035part4 : blocks rTable aTable 8035 7907 161 = (1377 : Int) := by
  exact blocks_piece rTable aTable 8035 7907 161 32 447 (-1575) (2952) (1377)
    (by decide) (by decide) (by decide) (ARow8035part5) (by decide)
theorem ARow8035part3 : blocks rTable aTable 8035 7939 98 = (1349 : Int) := by
  exact blocks_piece rTable aTable 8035 7939 98 32 161 (-28) (1377) (1349)
    (by decide) (by decide) (by decide) (ARow8035part4) (by decide)
theorem ARow8035part2 : blocks rTable aTable 8035 7971 66 = (1016 : Int) := by
  exact blocks_piece rTable aTable 8035 7971 66 32 98 (-333) (1349) (1016)
    (by decide) (by decide) (by decide) (ARow8035part3) (by decide)
theorem ARow8035part1 : blocks rTable aTable 8035 8003 34 = (751 : Int) := by
  exact blocks_piece rTable aTable 8035 8003 34 32 66 (-265) (1016) (751)
    (by decide) (by decide) (by decide) (ARow8035part2) (by decide)
theorem ARow8035part0 : blocks rTable aTable 8035 8035 2 = (117 : Int) := by
  exact blocks_piece rTable aTable 8035 8035 2 32 34 (-634) (751) (117)
    (by decide) (by decide) (by decide) (ARow8035part1) (by decide)
theorem ARow8035 : checkA 8035 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (8035 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow8035part0]
  decide
theorem RRow7953part5 : blocks chiPrefix (fun q => (q : Int)) 7953 7793 442 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7953 7793 442 17 7954 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7953 7776 7954 (by decide)) (by decide)
theorem RRow7953part4 : blocks chiPrefix (fun q => (q : Int)) 7953 7825 160 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7953 7825 160 32 442 (52) (4) (56)
    (by decide) (by decide) (by decide) (RRow7953part5) (by decide)
theorem RRow7953part3 : blocks chiPrefix (fun q => (q : Int)) 7953 7857 97 = (91 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7953 7857 97 32 160 (35) (56) (91)
    (by decide) (by decide) (by decide) (RRow7953part4) (by decide)
theorem RRow7953part2 : blocks chiPrefix (fun q => (q : Int)) 7953 7889 65 = (132 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7953 7889 65 32 97 (41) (91) (132)
    (by decide) (by decide) (by decide) (RRow7953part3) (by decide)
theorem RRow7953part1 : blocks chiPrefix (fun q => (q : Int)) 7953 7921 33 = (255 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7953 7921 33 32 65 (123) (132) (255)
    (by decide) (by decide) (by decide) (RRow7953part2) (by decide)
theorem RRow7953part0 : blocks chiPrefix (fun q => (q : Int)) 7953 7953 1 = (8842 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7953 7953 1 32 33 (8587) (255) (8842)
    (by decide) (by decide) (by decide) (RRow7953part1) (by decide)
theorem RRow7953 : checkR 7953 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7953part0]
  decide
theorem ARow7953part5 : blocks rTable aTable 7953 7793 468 = (2994 : Int) := by
  exact blocks_piece rTable aTable 7953 7793 468 16 7954 (2994) (0) (2994)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7953 7777 7954 (by decide)) (by decide)
theorem ARow7953part4 : blocks rTable aTable 7953 7825 163 = (1398 : Int) := by
  exact blocks_piece rTable aTable 7953 7825 163 32 468 (-1596) (2994) (1398)
    (by decide) (by decide) (by decide) (ARow7953part5) (by decide)
theorem ARow7953part3 : blocks rTable aTable 7953 7857 99 = (1324 : Int) := by
  exact blocks_piece rTable aTable 7953 7857 99 32 163 (-74) (1398) (1324)
    (by decide) (by decide) (by decide) (ARow7953part4) (by decide)
theorem ARow7953part2 : blocks rTable aTable 7953 7889 66 = (1006 : Int) := by
  exact blocks_piece rTable aTable 7953 7889 66 32 99 (-318) (1324) (1006)
    (by decide) (by decide) (by decide) (ARow7953part3) (by decide)
theorem ARow7953part1 : blocks rTable aTable 7953 7921 34 = (739 : Int) := by
  exact blocks_piece rTable aTable 7953 7921 34 32 66 (-267) (1006) (739)
    (by decide) (by decide) (by decide) (ARow7953part2) (by decide)
theorem ARow7953part0 : blocks rTable aTable 7953 7953 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 7953 7953 2 32 34 (-654) (739) (85)
    (by decide) (by decide) (by decide) (ARow7953part1) (by decide)
theorem ARow7953 : checkA 7953 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7953 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7953part0]
  decide
theorem RRow7872part5 : blocks chiPrefix (fun q => (q : Int)) 7872 7712 464 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7872 7712 464 16 7873 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7872 7696 7873 (by decide)) (by decide)
theorem RRow7872part4 : blocks chiPrefix (fun q => (q : Int)) 7872 7744 161 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7872 7744 161 32 464 (29) (14) (43)
    (by decide) (by decide) (by decide) (RRow7872part5) (by decide)
theorem RRow7872part3 : blocks chiPrefix (fun q => (q : Int)) 7872 7776 98 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7872 7776 98 32 161 (-47) (43) (-4)
    (by decide) (by decide) (by decide) (RRow7872part4) (by decide)
theorem RRow7872part2 : blocks chiPrefix (fun q => (q : Int)) 7872 7808 65 = (118 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7872 7808 65 32 98 (122) (-4) (118)
    (by decide) (by decide) (by decide) (RRow7872part3) (by decide)
theorem RRow7872part1 : blocks chiPrefix (fun q => (q : Int)) 7872 7840 33 = (242 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7872 7840 33 32 65 (124) (118) (242)
    (by decide) (by decide) (by decide) (RRow7872part2) (by decide)
theorem RRow7872part0 : blocks chiPrefix (fun q => (q : Int)) 7872 7872 1 = (8742 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7872 7872 1 32 33 (8500) (242) (8742)
    (by decide) (by decide) (by decide) (RRow7872part1) (by decide)
theorem RRow7872 : checkR 7872 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7872part0]
  decide
theorem ARow7872part5 : blocks rTable aTable 7872 7712 493 = (2964 : Int) := by
  exact blocks_piece rTable aTable 7872 7712 493 15 7873 (2964) (0) (2964)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7872 7697 7873 (by decide)) (by decide)
theorem ARow7872part4 : blocks rTable aTable 7872 7744 165 = (1415 : Int) := by
  exact blocks_piece rTable aTable 7872 7744 165 32 493 (-1549) (2964) (1415)
    (by decide) (by decide) (by decide) (ARow7872part5) (by decide)
theorem ARow7872part3 : blocks rTable aTable 7872 7776 99 = (1314 : Int) := by
  exact blocks_piece rTable aTable 7872 7776 99 32 165 (-101) (1415) (1314)
    (by decide) (by decide) (by decide) (ARow7872part4) (by decide)
theorem ARow7872part2 : blocks rTable aTable 7872 7808 66 = (994 : Int) := by
  exact blocks_piece rTable aTable 7872 7808 66 32 99 (-320) (1314) (994)
    (by decide) (by decide) (by decide) (ARow7872part3) (by decide)
theorem ARow7872part1 : blocks rTable aTable 7872 7840 34 = (712 : Int) := by
  exact blocks_piece rTable aTable 7872 7840 34 32 66 (-282) (994) (712)
    (by decide) (by decide) (by decide) (ARow7872part2) (by decide)
theorem ARow7872part0 : blocks rTable aTable 7872 7872 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 7872 7872 2 32 34 (-641) (712) (71)
    (by decide) (by decide) (by decide) (ARow7872part1) (by decide)
theorem ARow7872 : checkA 7872 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7872 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7872part0]
  decide
theorem RRow7794part5 : blocks chiPrefix (fun q => (q : Int)) 7794 7634 488 = (18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7794 7634 488 15 7795 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7794 7619 7795 (by decide)) (by decide)
theorem RRow7794part4 : blocks chiPrefix (fun q => (q : Int)) 7794 7666 163 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7794 7666 163 32 488 (-12) (18) (6)
    (by decide) (by decide) (by decide) (RRow7794part5) (by decide)
theorem RRow7794part3 : blocks chiPrefix (fun q => (q : Int)) 7794 7698 98 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7794 7698 98 32 163 (-1) (6) (5)
    (by decide) (by decide) (by decide) (RRow7794part4) (by decide)
theorem RRow7794part2 : blocks chiPrefix (fun q => (q : Int)) 7794 7730 65 = (125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7794 7730 65 32 98 (120) (5) (125)
    (by decide) (by decide) (by decide) (RRow7794part3) (by decide)
theorem RRow7794part1 : blocks chiPrefix (fun q => (q : Int)) 7794 7762 33 = (248 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7794 7762 33 32 65 (123) (125) (248)
    (by decide) (by decide) (by decide) (RRow7794part2) (by decide)
theorem RRow7794part0 : blocks chiPrefix (fun q => (q : Int)) 7794 7794 1 = (8664 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7794 7794 1 32 33 (8416) (248) (8664)
    (by decide) (by decide) (by decide) (RRow7794part1) (by decide)
theorem RRow7794 : checkR 7794 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7794part0]
  decide
theorem ARow7794part5 : blocks rTable aTable 7794 7634 520 = (2965 : Int) := by
  exact blocks_piece rTable aTable 7794 7634 520 14 7795 (2965) (0) (2965)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7794 7620 7795 (by decide)) (by decide)
theorem ARow7794part4 : blocks rTable aTable 7794 7666 166 = (1435 : Int) := by
  exact blocks_piece rTable aTable 7794 7666 166 32 520 (-1530) (2965) (1435)
    (by decide) (by decide) (by decide) (ARow7794part5) (by decide)
theorem ARow7794part3 : blocks rTable aTable 7794 7698 99 = (1310 : Int) := by
  exact blocks_piece rTable aTable 7794 7698 99 32 166 (-125) (1435) (1310)
    (by decide) (by decide) (by decide) (ARow7794part4) (by decide)
theorem ARow7794part2 : blocks rTable aTable 7794 7730 66 = (986 : Int) := by
  exact blocks_piece rTable aTable 7794 7730 66 32 99 (-324) (1310) (986)
    (by decide) (by decide) (by decide) (ARow7794part3) (by decide)
theorem ARow7794part1 : blocks rTable aTable 7794 7762 34 = (740 : Int) := by
  exact blocks_piece rTable aTable 7794 7762 34 32 66 (-246) (986) (740)
    (by decide) (by decide) (by decide) (ARow7794part2) (by decide)
theorem ARow7794part0 : blocks rTable aTable 7794 7794 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 7794 7794 2 32 34 (-683) (740) (57)
    (by decide) (by decide) (by decide) (ARow7794part1) (by decide)
theorem ARow7794 : checkA 7794 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7794 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7794part0]
  decide
theorem RRow7716part5 : blocks chiPrefix (fun q => (q : Int)) 7716 7556 515 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7716 7556 515 14 7717 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7716 7542 7717 (by decide)) (by decide)
theorem RRow7716part4 : blocks chiPrefix (fun q => (q : Int)) 7716 7588 165 = (-44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7716 7588 165 32 515 (-47) (3) (-44)
    (by decide) (by decide) (by decide) (RRow7716part5) (by decide)
theorem RRow7716part3 : blocks chiPrefix (fun q => (q : Int)) 7716 7620 98 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7716 7620 98 32 165 (48) (-44) (4)
    (by decide) (by decide) (by decide) (RRow7716part4) (by decide)
theorem RRow7716part2 : blocks chiPrefix (fun q => (q : Int)) 7716 7652 65 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7716 7652 65 32 98 (119) (4) (123)
    (by decide) (by decide) (by decide) (RRow7716part3) (by decide)
theorem RRow7716part1 : blocks chiPrefix (fun q => (q : Int)) 7716 7684 33 = (243 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7716 7684 33 32 65 (120) (123) (243)
    (by decide) (by decide) (by decide) (RRow7716part2) (by decide)
theorem RRow7716part0 : blocks chiPrefix (fun q => (q : Int)) 7716 7716 1 = (8573 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7716 7716 1 32 33 (8330) (243) (8573)
    (by decide) (by decide) (by decide) (RRow7716part1) (by decide)
theorem RRow7716 : checkR 7716 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7716part0]
  decide
theorem ARow7716part5 : blocks rTable aTable 7716 7556 552 = (2994 : Int) := by
  exact blocks_piece rTable aTable 7716 7556 552 13 7717 (2994) (0) (2994)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7716 7543 7717 (by decide)) (by decide)
theorem ARow7716part4 : blocks rTable aTable 7716 7588 168 = (1431 : Int) := by
  exact blocks_piece rTable aTable 7716 7588 168 32 552 (-1563) (2994) (1431)
    (by decide) (by decide) (by decide) (ARow7716part5) (by decide)
theorem ARow7716part3 : blocks rTable aTable 7716 7620 99 = (1325 : Int) := by
  exact blocks_piece rTable aTable 7716 7620 99 32 168 (-106) (1431) (1325)
    (by decide) (by decide) (by decide) (ARow7716part4) (by decide)
theorem ARow7716part2 : blocks rTable aTable 7716 7652 66 = (997 : Int) := by
  exact blocks_piece rTable aTable 7716 7652 66 32 99 (-328) (1325) (997)
    (by decide) (by decide) (by decide) (ARow7716part3) (by decide)
theorem ARow7716part1 : blocks rTable aTable 7716 7684 34 = (698 : Int) := by
  exact blocks_piece rTable aTable 7716 7684 34 32 66 (-299) (997) (698)
    (by decide) (by decide) (by decide) (ARow7716part2) (by decide)
theorem ARow7716part0 : blocks rTable aTable 7716 7716 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 7716 7716 2 32 34 (-636) (698) (62)
    (by decide) (by decide) (by decide) (ARow7716part1) (by decide)
theorem ARow7716 : checkA 7716 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7716 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7716part0]
  decide
theorem RRow7641part5 : blocks chiPrefix (fun q => (q : Int)) 7641 7481 546 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7641 7481 546 13 7642 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7641 7468 7642 (by decide)) (by decide)
theorem RRow7641part4 : blocks chiPrefix (fun q => (q : Int)) 7641 7513 167 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7641 7513 167 32 546 (0) (6) (6)
    (by decide) (by decide) (by decide) (RRow7641part5) (by decide)
theorem RRow7641part3 : blocks chiPrefix (fun q => (q : Int)) 7641 7545 98 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7641 7545 98 32 167 (-2) (6) (4)
    (by decide) (by decide) (by decide) (RRow7641part4) (by decide)
theorem RRow7641part2 : blocks chiPrefix (fun q => (q : Int)) 7641 7577 65 = (122 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7641 7577 65 32 98 (118) (4) (122)
    (by decide) (by decide) (by decide) (RRow7641part3) (by decide)
theorem RRow7641part1 : blocks chiPrefix (fun q => (q : Int)) 7641 7609 33 = (241 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7641 7609 33 32 65 (119) (122) (241)
    (by decide) (by decide) (by decide) (RRow7641part2) (by decide)
theorem RRow7641part0 : blocks chiPrefix (fun q => (q : Int)) 7641 7641 1 = (8492 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7641 7641 1 32 33 (8251) (241) (8492)
    (by decide) (by decide) (by decide) (RRow7641part1) (by decide)
theorem RRow7641 : checkR 7641 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7641part0]
  decide
theorem ARow7641part5 : blocks rTable aTable 7641 7481 588 = (3010 : Int) := by
  exact blocks_piece rTable aTable 7641 7481 588 12 7642 (3010) (0) (3010)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7641 7469 7642 (by decide)) (by decide)
theorem ARow7641part4 : blocks rTable aTable 7641 7513 170 = (1433 : Int) := by
  exact blocks_piece rTable aTable 7641 7513 170 32 588 (-1577) (3010) (1433)
    (by decide) (by decide) (by decide) (ARow7641part5) (by decide)
theorem ARow7641part3 : blocks rTable aTable 7641 7545 100 = (1359 : Int) := by
  exact blocks_piece rTable aTable 7641 7545 100 32 170 (-74) (1433) (1359)
    (by decide) (by decide) (by decide) (ARow7641part4) (by decide)
theorem ARow7641part2 : blocks rTable aTable 7641 7577 66 = (1001 : Int) := by
  exact blocks_piece rTable aTable 7641 7577 66 32 100 (-358) (1359) (1001)
    (by decide) (by decide) (by decide) (ARow7641part3) (by decide)
theorem ARow7641part1 : blocks rTable aTable 7641 7609 34 = (704 : Int) := by
  exact blocks_piece rTable aTable 7641 7609 34 32 66 (-297) (1001) (704)
    (by decide) (by decide) (by decide) (ARow7641part2) (by decide)
theorem ARow7641part0 : blocks rTable aTable 7641 7641 2 = (43 : Int) := by
  exact blocks_piece rTable aTable 7641 7641 2 32 34 (-661) (704) (43)
    (by decide) (by decide) (by decide) (ARow7641part1) (by decide)
theorem ARow7641 : checkA 7641 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7641 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7641part0]
  decide
theorem RRow7567part5 : blocks chiPrefix (fun q => (q : Int)) 7567 7407 583 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7567 7407 583 12 7568 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7567 7395 7568 (by decide)) (by decide)
theorem RRow7567part4 : blocks chiPrefix (fun q => (q : Int)) 7567 7439 169 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7567 7439 169 32 583 (46) (-2) (44)
    (by decide) (by decide) (by decide) (RRow7567part5) (by decide)
theorem RRow7567part3 : blocks chiPrefix (fun q => (q : Int)) 7567 7471 99 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7567 7471 99 32 169 (-43) (44) (1)
    (by decide) (by decide) (by decide) (RRow7567part4) (by decide)
theorem RRow7567part2 : blocks chiPrefix (fun q => (q : Int)) 7567 7503 65 = (119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7567 7503 65 32 99 (118) (1) (119)
    (by decide) (by decide) (by decide) (RRow7567part3) (by decide)
theorem RRow7567part1 : blocks chiPrefix (fun q => (q : Int)) 7567 7535 33 = (235 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7567 7535 33 32 65 (116) (119) (235)
    (by decide) (by decide) (by decide) (RRow7567part2) (by decide)
theorem RRow7567part0 : blocks chiPrefix (fun q => (q : Int)) 7567 7567 1 = (8403 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7567 7567 1 32 33 (8168) (235) (8403)
    (by decide) (by decide) (by decide) (RRow7567part1) (by decide)
theorem RRow7567 : checkR 7567 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7567part0]
  decide
theorem ARow7567part5 : blocks rTable aTable 7567 7407 631 = (3025 : Int) := by
  exact blocks_piece rTable aTable 7567 7407 631 11 7568 (3025) (0) (3025)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7567 7396 7568 (by decide)) (by decide)
theorem ARow7567part4 : blocks rTable aTable 7567 7439 172 = (1453 : Int) := by
  exact blocks_piece rTable aTable 7567 7439 172 32 631 (-1572) (3025) (1453)
    (by decide) (by decide) (by decide) (ARow7567part5) (by decide)
theorem ARow7567part3 : blocks rTable aTable 7567 7471 100 = (1367 : Int) := by
  exact blocks_piece rTable aTable 7567 7471 100 32 172 (-86) (1453) (1367)
    (by decide) (by decide) (by decide) (ARow7567part4) (by decide)
theorem ARow7567part2 : blocks rTable aTable 7567 7503 66 = (1015 : Int) := by
  exact blocks_piece rTable aTable 7567 7503 66 32 100 (-352) (1367) (1015)
    (by decide) (by decide) (by decide) (ARow7567part3) (by decide)
theorem ARow7567part1 : blocks rTable aTable 7567 7535 34 = (696 : Int) := by
  exact blocks_piece rTable aTable 7567 7535 34 32 66 (-319) (1015) (696)
    (by decide) (by decide) (by decide) (ARow7567part2) (by decide)
theorem ARow7567part0 : blocks rTable aTable 7567 7567 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 7567 7567 2 32 34 (-618) (696) (78)
    (by decide) (by decide) (by decide) (ARow7567part1) (by decide)
theorem ARow7567 : checkA 7567 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7567 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7567part0]
  decide
theorem RRow7494part5 : blocks chiPrefix (fun q => (q : Int)) 7494 7334 577 = (10 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7494 7334 577 12 7495 (10) (0) (10)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7494 7322 7495 (by decide)) (by decide)
theorem RRow7494part4 : blocks chiPrefix (fun q => (q : Int)) 7494 7366 167 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7494 7366 167 32 577 (-11) (10) (-1)
    (by decide) (by decide) (by decide) (RRow7494part5) (by decide)
theorem RRow7494part3 : blocks chiPrefix (fun q => (q : Int)) 7494 7398 98 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7494 7398 98 32 167 (-1) (-1) (-2)
    (by decide) (by decide) (by decide) (RRow7494part4) (by decide)
theorem RRow7494part2 : blocks chiPrefix (fun q => (q : Int)) 7494 7430 65 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7494 7430 65 32 98 (116) (-2) (114)
    (by decide) (by decide) (by decide) (RRow7494part3) (by decide)
theorem RRow7494part1 : blocks chiPrefix (fun q => (q : Int)) 7494 7462 33 = (231 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7494 7462 33 32 65 (117) (114) (231)
    (by decide) (by decide) (by decide) (RRow7494part2) (by decide)
theorem RRow7494part0 : blocks chiPrefix (fun q => (q : Int)) 7494 7494 1 = (8323 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7494 7494 1 32 33 (8092) (231) (8323)
    (by decide) (by decide) (by decide) (RRow7494part1) (by decide)
theorem RRow7494 : checkR 7494 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7494part0]
  decide
theorem ARow7494part5 : blocks rTable aTable 7494 7334 625 = (2980 : Int) := by
  exact blocks_piece rTable aTable 7494 7334 625 11 7495 (2980) (0) (2980)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7494 7323 7495 (by decide)) (by decide)
theorem ARow7494part4 : blocks rTable aTable 7494 7366 171 = (1413 : Int) := by
  exact blocks_piece rTable aTable 7494 7366 171 32 625 (-1567) (2980) (1413)
    (by decide) (by decide) (by decide) (ARow7494part5) (by decide)
theorem ARow7494part3 : blocks rTable aTable 7494 7398 99 = (1301 : Int) := by
  exact blocks_piece rTable aTable 7494 7398 99 32 171 (-112) (1413) (1301)
    (by decide) (by decide) (by decide) (ARow7494part4) (by decide)
theorem ARow7494part2 : blocks rTable aTable 7494 7430 66 = (1027 : Int) := by
  exact blocks_piece rTable aTable 7494 7430 66 32 99 (-274) (1301) (1027)
    (by decide) (by decide) (by decide) (ARow7494part3) (by decide)
theorem ARow7494part1 : blocks rTable aTable 7494 7462 34 = (688 : Int) := by
  exact blocks_piece rTable aTable 7494 7462 34 32 66 (-339) (1027) (688)
    (by decide) (by decide) (by decide) (ARow7494part2) (by decide)
theorem ARow7494part0 : blocks rTable aTable 7494 7494 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 7494 7494 2 32 34 (-598) (688) (90)
    (by decide) (by decide) (by decide) (ARow7494part1) (by decide)
theorem ARow7494 : checkA 7494 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7494 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7494part0]
  decide
theorem RRow7422part5 : blocks chiPrefix (fun q => (q : Int)) 7422 7262 619 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7422 7262 619 11 7423 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7422 7251 7423 (by decide)) (by decide)
theorem RRow7422part4 : blocks chiPrefix (fun q => (q : Int)) 7422 7294 169 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7422 7294 169 32 619 (40) (-2) (38)
    (by decide) (by decide) (by decide) (RRow7422part5) (by decide)
theorem RRow7422part3 : blocks chiPrefix (fun q => (q : Int)) 7422 7326 98 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7422 7326 98 32 169 (-42) (38) (-4)
    (by decide) (by decide) (by decide) (RRow7422part4) (by decide)
theorem RRow7422part2 : blocks chiPrefix (fun q => (q : Int)) 7422 7358 65 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7422 7358 65 32 98 (114) (-4) (110)
    (by decide) (by decide) (by decide) (RRow7422part3) (by decide)
theorem RRow7422part1 : blocks chiPrefix (fun q => (q : Int)) 7422 7390 33 = (227 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7422 7390 33 32 65 (117) (110) (227)
    (by decide) (by decide) (by decide) (RRow7422part2) (by decide)
theorem RRow7422part0 : blocks chiPrefix (fun q => (q : Int)) 7422 7422 1 = (8240 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7422 7422 1 32 33 (8013) (227) (8240)
    (by decide) (by decide) (by decide) (RRow7422part1) (by decide)
theorem RRow7422 : checkR 7422 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7422part0]
  decide
theorem ARow7422part5 : blocks rTable aTable 7422 7262 675 = (2916 : Int) := by
  exact blocks_piece rTable aTable 7422 7262 675 10 7423 (2916) (0) (2916)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7422 7252 7423 (by decide)) (by decide)
theorem ARow7422part4 : blocks rTable aTable 7422 7294 173 = (1409 : Int) := by
  exact blocks_piece rTable aTable 7422 7294 173 32 675 (-1507) (2916) (1409)
    (by decide) (by decide) (by decide) (ARow7422part5) (by decide)
theorem ARow7422part3 : blocks rTable aTable 7422 7326 99 = (1273 : Int) := by
  exact blocks_piece rTable aTable 7422 7326 99 32 173 (-136) (1409) (1273)
    (by decide) (by decide) (by decide) (ARow7422part4) (by decide)
theorem ARow7422part2 : blocks rTable aTable 7422 7358 66 = (1027 : Int) := by
  exact blocks_piece rTable aTable 7422 7358 66 32 99 (-246) (1273) (1027)
    (by decide) (by decide) (by decide) (ARow7422part3) (by decide)
theorem ARow7422part1 : blocks rTable aTable 7422 7390 34 = (682 : Int) := by
  exact blocks_piece rTable aTable 7422 7390 34 32 66 (-345) (1027) (682)
    (by decide) (by decide) (by decide) (ARow7422part2) (by decide)
theorem ARow7422part0 : blocks rTable aTable 7422 7422 2 = (65 : Int) := by
  exact blocks_piece rTable aTable 7422 7422 2 32 34 (-617) (682) (65)
    (by decide) (by decide) (by decide) (ARow7422part1) (by decide)
theorem ARow7422 : checkA 7422 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7422 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7422part0]
  decide
theorem RRow7352part5 : blocks chiPrefix (fun q => (q : Int)) 7352 7192 669 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7352 7192 669 10 7353 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7352 7182 7353 (by decide)) (by decide)
theorem RRow7352part4 : blocks chiPrefix (fun q => (q : Int)) 7352 7224 171 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7352 7224 171 32 669 (8) (-13) (-5)
    (by decide) (by decide) (by decide) (RRow7352part5) (by decide)
theorem RRow7352part3 : blocks chiPrefix (fun q => (q : Int)) 7352 7256 99 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7352 7256 99 32 171 (1) (-5) (-4)
    (by decide) (by decide) (by decide) (RRow7352part4) (by decide)
theorem RRow7352part2 : blocks chiPrefix (fun q => (q : Int)) 7352 7288 65 = (108 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7352 7288 65 32 99 (112) (-4) (108)
    (by decide) (by decide) (by decide) (RRow7352part3) (by decide)
theorem RRow7352part1 : blocks chiPrefix (fun q => (q : Int)) 7352 7320 33 = (223 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7352 7320 33 32 65 (115) (108) (223)
    (by decide) (by decide) (by decide) (RRow7352part2) (by decide)
theorem RRow7352part0 : blocks chiPrefix (fun q => (q : Int)) 7352 7352 1 = (8159 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7352 7352 1 32 33 (7936) (223) (8159)
    (by decide) (by decide) (by decide) (RRow7352part1) (by decide)
theorem RRow7352 : checkR 7352 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7352part0]
  decide
theorem ARow7352part5 : blocks rTable aTable 7352 7192 736 = (2646 : Int) := by
  exact blocks_piece rTable aTable 7352 7192 736 9 7353 (2646) (0) (2646)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7352 7183 7353 (by decide)) (by decide)
theorem ARow7352part4 : blocks rTable aTable 7352 7224 176 = (1402 : Int) := by
  exact blocks_piece rTable aTable 7352 7224 176 32 736 (-1244) (2646) (1402)
    (by decide) (by decide) (by decide) (ARow7352part5) (by decide)
theorem ARow7352part3 : blocks rTable aTable 7352 7256 100 = (1306 : Int) := by
  exact blocks_piece rTable aTable 7352 7256 100 32 176 (-96) (1402) (1306)
    (by decide) (by decide) (by decide) (ARow7352part4) (by decide)
theorem ARow7352part2 : blocks rTable aTable 7352 7288 66 = (1024 : Int) := by
  exact blocks_piece rTable aTable 7352 7288 66 32 100 (-282) (1306) (1024)
    (by decide) (by decide) (by decide) (ARow7352part3) (by decide)
theorem ARow7352part1 : blocks rTable aTable 7352 7320 34 = (683 : Int) := by
  exact blocks_piece rTable aTable 7352 7320 34 32 66 (-341) (1024) (683)
    (by decide) (by decide) (by decide) (ARow7352part2) (by decide)
theorem ARow7352part0 : blocks rTable aTable 7352 7352 2 = (96 : Int) := by
  exact blocks_piece rTable aTable 7352 7352 2 32 34 (-587) (683) (96)
    (by decide) (by decide) (by decide) (ARow7352part1) (by decide)
theorem ARow7352 : checkA 7352 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7352 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7352part0]
  decide
theorem RRow7284part5 : blocks chiPrefix (fun q => (q : Int)) 7284 7124 729 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7284 7124 729 9 7285 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7284 7115 7285 (by decide)) (by decide)
theorem RRow7284part4 : blocks chiPrefix (fun q => (q : Int)) 7284 7156 174 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7284 7156 174 32 729 (-8) (9) (1)
    (by decide) (by decide) (by decide) (RRow7284part5) (by decide)
theorem RRow7284part3 : blocks chiPrefix (fun q => (q : Int)) 7284 7188 99 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7284 7188 99 32 174 (3) (1) (4)
    (by decide) (by decide) (by decide) (RRow7284part4) (by decide)
theorem RRow7284part2 : blocks chiPrefix (fun q => (q : Int)) 7284 7220 65 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7284 7220 65 32 99 (113) (4) (117)
    (by decide) (by decide) (by decide) (RRow7284part3) (by decide)
theorem RRow7284part1 : blocks chiPrefix (fun q => (q : Int)) 7284 7252 33 = (231 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7284 7252 33 32 65 (114) (117) (231)
    (by decide) (by decide) (by decide) (RRow7284part2) (by decide)
theorem RRow7284part0 : blocks chiPrefix (fun q => (q : Int)) 7284 7284 1 = (8097 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7284 7284 1 32 33 (7866) (231) (8097)
    (by decide) (by decide) (by decide) (RRow7284part1) (by decide)
theorem RRow7284 : checkR 7284 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7284part0]
  decide
theorem ARow7284part5 : blocks rTable aTable 7284 7124 810 = (2364 : Int) := by
  exact blocks_piece rTable aTable 7284 7124 810 8 7285 (2364) (0) (2364)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7284 7116 7285 (by decide)) (by decide)
theorem ARow7284part4 : blocks rTable aTable 7284 7156 178 = (1382 : Int) := by
  exact blocks_piece rTable aTable 7284 7156 178 32 810 (-982) (2364) (1382)
    (by decide) (by decide) (by decide) (ARow7284part5) (by decide)
theorem ARow7284part3 : blocks rTable aTable 7284 7188 100 = (1298 : Int) := by
  exact blocks_piece rTable aTable 7284 7188 100 32 178 (-84) (1382) (1298)
    (by decide) (by decide) (by decide) (ARow7284part4) (by decide)
theorem ARow7284part2 : blocks rTable aTable 7284 7220 66 = (1034 : Int) := by
  exact blocks_piece rTable aTable 7284 7220 66 32 100 (-264) (1298) (1034)
    (by decide) (by decide) (by decide) (ARow7284part3) (by decide)
theorem ARow7284part1 : blocks rTable aTable 7284 7252 34 = (671 : Int) := by
  exact blocks_piece rTable aTable 7284 7252 34 32 66 (-363) (1034) (671)
    (by decide) (by decide) (by decide) (ARow7284part2) (by decide)
theorem ARow7284part0 : blocks rTable aTable 7284 7284 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 7284 7284 2 32 34 (-585) (671) (86)
    (by decide) (by decide) (by decide) (ARow7284part1) (by decide)
theorem ARow7284 : checkA 7284 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7284 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7284part0]
  decide
theorem RRow7216part5 : blocks chiPrefix (fun q => (q : Int)) 7216 7056 802 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7216 7056 802 8 7217 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7216 7048 7217 (by decide)) (by decide)
theorem RRow7216part4 : blocks chiPrefix (fun q => (q : Int)) 7216 7088 177 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7216 7088 177 32 802 (38) (0) (38)
    (by decide) (by decide) (by decide) (RRow7216part5) (by decide)
theorem RRow7216part3 : blocks chiPrefix (fun q => (q : Int)) 7216 7120 99 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7216 7120 99 32 177 (-42) (38) (-4)
    (by decide) (by decide) (by decide) (RRow7216part4) (by decide)
theorem RRow7216part2 : blocks chiPrefix (fun q => (q : Int)) 7216 7152 65 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7216 7152 65 32 99 (114) (-4) (110)
    (by decide) (by decide) (by decide) (RRow7216part3) (by decide)
theorem RRow7216part1 : blocks chiPrefix (fun q => (q : Int)) 7216 7184 33 = (221 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7216 7184 33 32 65 (111) (110) (221)
    (by decide) (by decide) (by decide) (RRow7216part2) (by decide)
theorem RRow7216part0 : blocks chiPrefix (fun q => (q : Int)) 7216 7216 1 = (8012 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7216 7216 1 32 33 (7791) (221) (8012)
    (by decide) (by decide) (by decide) (RRow7216part1) (by decide)
theorem RRow7216 : checkR 7216 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7216part0]
  decide
theorem ARow7216part5 : blocks rTable aTable 7216 7056 903 = (2341 : Int) := by
  exact blocks_piece rTable aTable 7216 7056 903 7 7217 (2341) (0) (2341)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7216 7049 7217 (by decide)) (by decide)
theorem ARow7216part4 : blocks rTable aTable 7216 7088 181 = (1352 : Int) := by
  exact blocks_piece rTable aTable 7216 7088 181 32 903 (-989) (2341) (1352)
    (by decide) (by decide) (by decide) (ARow7216part5) (by decide)
theorem ARow7216part3 : blocks rTable aTable 7216 7120 101 = (1302 : Int) := by
  exact blocks_piece rTable aTable 7216 7120 101 32 181 (-50) (1352) (1302)
    (by decide) (by decide) (by decide) (ARow7216part4) (by decide)
theorem ARow7216part2 : blocks rTable aTable 7216 7152 66 = (1068 : Int) := by
  exact blocks_piece rTable aTable 7216 7152 66 32 101 (-234) (1302) (1068)
    (by decide) (by decide) (by decide) (ARow7216part3) (by decide)
theorem ARow7216part1 : blocks rTable aTable 7216 7184 34 = (669 : Int) := by
  exact blocks_piece rTable aTable 7216 7184 34 32 66 (-399) (1068) (669)
    (by decide) (by decide) (by decide) (ARow7216part2) (by decide)
theorem ARow7216part0 : blocks rTable aTable 7216 7216 2 = (101 : Int) := by
  exact blocks_piece rTable aTable 7216 7216 2 32 34 (-568) (669) (101)
    (by decide) (by decide) (by decide) (ARow7216part1) (by decide)
theorem ARow7216 : checkA 7216 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7216 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7216part0]
  decide
theorem RRow7150part5 : blocks chiPrefix (fun q => (q : Int)) 7150 6990 795 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7150 6990 795 8 7151 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7150 6982 7151 (by decide)) (by decide)
theorem RRow7150part4 : blocks chiPrefix (fun q => (q : Int)) 7150 7022 175 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7150 7022 175 32 795 (2) (-2) (0)
    (by decide) (by decide) (by decide) (RRow7150part5) (by decide)
theorem RRow7150part3 : blocks chiPrefix (fun q => (q : Int)) 7150 7054 98 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7150 7054 98 32 175 (3) (0) (3)
    (by decide) (by decide) (by decide) (RRow7150part4) (by decide)
theorem RRow7150part2 : blocks chiPrefix (fun q => (q : Int)) 7150 7086 65 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7150 7086 65 32 98 (111) (3) (114)
    (by decide) (by decide) (by decide) (RRow7150part3) (by decide)
theorem RRow7150part1 : blocks chiPrefix (fun q => (q : Int)) 7150 7118 33 = (225 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7150 7118 33 32 65 (111) (114) (225)
    (by decide) (by decide) (by decide) (RRow7150part2) (by decide)
theorem RRow7150part0 : blocks chiPrefix (fun q => (q : Int)) 7150 7150 1 = (7945 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7150 7150 1 32 33 (7720) (225) (7945)
    (by decide) (by decide) (by decide) (RRow7150part1) (by decide)
theorem RRow7150 : checkR 7150 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7150part0]
  decide
theorem ARow7150part5 : blocks rTable aTable 7150 6990 894 = (2321 : Int) := by
  exact blocks_piece rTable aTable 7150 6990 894 7 7151 (2321) (0) (2321)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7150 6983 7151 (by decide)) (by decide)
theorem ARow7150part4 : blocks rTable aTable 7150 7022 179 = (1336 : Int) := by
  exact blocks_piece rTable aTable 7150 7022 179 32 894 (-985) (2321) (1336)
    (by decide) (by decide) (by decide) (ARow7150part5) (by decide)
theorem ARow7150part3 : blocks rTable aTable 7150 7054 100 = (1300 : Int) := by
  exact blocks_piece rTable aTable 7150 7054 100 32 179 (-36) (1336) (1300)
    (by decide) (by decide) (by decide) (ARow7150part4) (by decide)
theorem ARow7150part2 : blocks rTable aTable 7150 7086 66 = (1063 : Int) := by
  exact blocks_piece rTable aTable 7150 7086 66 32 100 (-237) (1300) (1063)
    (by decide) (by decide) (by decide) (ARow7150part3) (by decide)
theorem ARow7150part1 : blocks rTable aTable 7150 7118 34 = (674 : Int) := by
  exact blocks_piece rTable aTable 7150 7118 34 32 66 (-389) (1063) (674)
    (by decide) (by decide) (by decide) (ARow7150part2) (by decide)
theorem ARow7150part0 : blocks rTable aTable 7150 7150 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 7150 7150 2 32 34 (-582) (674) (92)
    (by decide) (by decide) (by decide) (ARow7150part1) (by decide)
theorem ARow7150 : checkA 7150 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7150 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7150part0]
  decide
theorem RRow7085part5 : blocks chiPrefix (fun q => (q : Int)) 7085 6925 886 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7085 6925 886 7 7086 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7085 6918 7086 (by decide)) (by decide)
theorem RRow7085part4 : blocks chiPrefix (fun q => (q : Int)) 7085 6957 178 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7085 6957 178 32 886 (4) (3) (7)
    (by decide) (by decide) (by decide) (RRow7085part5) (by decide)
theorem RRow7085part3 : blocks chiPrefix (fun q => (q : Int)) 7085 6989 99 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7085 6989 99 32 178 (1) (7) (8)
    (by decide) (by decide) (by decide) (RRow7085part4) (by decide)
theorem RRow7085part2 : blocks chiPrefix (fun q => (q : Int)) 7085 7021 65 = (118 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7085 7021 65 32 99 (110) (8) (118)
    (by decide) (by decide) (by decide) (RRow7085part3) (by decide)
theorem RRow7085part1 : blocks chiPrefix (fun q => (q : Int)) 7085 7053 33 = (228 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7085 7053 33 32 65 (110) (118) (228)
    (by decide) (by decide) (by decide) (RRow7085part2) (by decide)
theorem RRow7085part0 : blocks chiPrefix (fun q => (q : Int)) 7085 7085 1 = (7875 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7085 7085 1 32 33 (7647) (228) (7875)
    (by decide) (by decide) (by decide) (RRow7085part1) (by decide)
theorem RRow7085 : checkR 7085 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7085part0]
  decide
theorem ARow7085part5 : blocks rTable aTable 7085 6925 1013 = (2158 : Int) := by
  exact blocks_piece rTable aTable 7085 6925 1013 6 7086 (2158) (0) (2158)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7085 6919 7086 (by decide)) (by decide)
theorem ARow7085part4 : blocks rTable aTable 7085 6957 182 = (1314 : Int) := by
  exact blocks_piece rTable aTable 7085 6957 182 32 1013 (-844) (2158) (1314)
    (by decide) (by decide) (by decide) (ARow7085part5) (by decide)
theorem ARow7085part3 : blocks rTable aTable 7085 6989 100 = (1294 : Int) := by
  exact blocks_piece rTable aTable 7085 6989 100 32 182 (-20) (1314) (1294)
    (by decide) (by decide) (by decide) (ARow7085part4) (by decide)
theorem ARow7085part2 : blocks rTable aTable 7085 7021 66 = (1089 : Int) := by
  exact blocks_piece rTable aTable 7085 7021 66 32 100 (-205) (1294) (1089)
    (by decide) (by decide) (by decide) (ARow7085part3) (by decide)
theorem ARow7085part1 : blocks rTable aTable 7085 7053 34 = (658 : Int) := by
  exact blocks_piece rTable aTable 7085 7053 34 32 66 (-431) (1089) (658)
    (by decide) (by decide) (by decide) (ARow7085part2) (by decide)
theorem ARow7085part0 : blocks rTable aTable 7085 7085 2 = (98 : Int) := by
  exact blocks_piece rTable aTable 7085 7085 2 32 34 (-560) (658) (98)
    (by decide) (by decide) (by decide) (ARow7085part1) (by decide)
theorem ARow7085 : checkA 7085 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7085 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7085part0]
  decide
theorem RRow7021part5 : blocks chiPrefix (fun q => (q : Int)) 7021 6861 1004 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7021 6861 1004 6 7022 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 7021 6855 7022 (by decide)) (by decide)
theorem RRow7021part4 : blocks chiPrefix (fun q => (q : Int)) 7021 6893 181 = (-31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7021 6893 181 32 1004 (-28) (-3) (-31)
    (by decide) (by decide) (by decide) (RRow7021part5) (by decide)
theorem RRow7021part3 : blocks chiPrefix (fun q => (q : Int)) 7021 6925 99 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7021 6925 99 32 181 (37) (-31) (6)
    (by decide) (by decide) (by decide) (RRow7021part4) (by decide)
theorem RRow7021part2 : blocks chiPrefix (fun q => (q : Int)) 7021 6957 65 = (116 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7021 6957 65 32 99 (110) (6) (116)
    (by decide) (by decide) (by decide) (RRow7021part3) (by decide)
theorem RRow7021part1 : blocks chiPrefix (fun q => (q : Int)) 7021 6989 33 = (225 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7021 6989 33 32 65 (109) (116) (225)
    (by decide) (by decide) (by decide) (RRow7021part2) (by decide)
theorem RRow7021part0 : blocks chiPrefix (fun q => (q : Int)) 7021 7021 1 = (7804 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 7021 7021 1 32 33 (7579) (225) (7804)
    (by decide) (by decide) (by decide) (RRow7021part1) (by decide)
theorem RRow7021 : checkR 7021 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow7021part0]
  decide
theorem ARow7021part5 : blocks rTable aTable 7021 6861 1171 = (1946 : Int) := by
  exact blocks_piece rTable aTable 7021 6861 1171 5 7022 (1946) (0) (1946)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 7021 6856 7022 (by decide)) (by decide)
theorem ARow7021part4 : blocks rTable aTable 7021 6893 185 = (1290 : Int) := by
  exact blocks_piece rTable aTable 7021 6893 185 32 1171 (-656) (1946) (1290)
    (by decide) (by decide) (by decide) (ARow7021part5) (by decide)
theorem ARow7021part3 : blocks rTable aTable 7021 6925 101 = (1288 : Int) := by
  exact blocks_piece rTable aTable 7021 6925 101 32 185 (-2) (1290) (1288)
    (by decide) (by decide) (by decide) (ARow7021part4) (by decide)
theorem ARow7021part2 : blocks rTable aTable 7021 6957 66 = (1088 : Int) := by
  exact blocks_piece rTable aTable 7021 6957 66 32 101 (-200) (1288) (1088)
    (by decide) (by decide) (by decide) (ARow7021part3) (by decide)
theorem ARow7021part1 : blocks rTable aTable 7021 6989 34 = (669 : Int) := by
  exact blocks_piece rTable aTable 7021 6989 34 32 66 (-419) (1088) (669)
    (by decide) (by decide) (by decide) (ARow7021part2) (by decide)
theorem ARow7021part0 : blocks rTable aTable 7021 7021 2 = (115 : Int) := by
  exact blocks_piece rTable aTable 7021 7021 2 32 34 (-554) (669) (115)
    (by decide) (by decide) (by decide) (ARow7021part1) (by decide)
theorem ARow7021 : checkA 7021 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (7021 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow7021part0]
  decide
theorem RRow6959part5 : blocks chiPrefix (fun q => (q : Int)) 6959 6799 1160 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6959 6799 1160 5 6960 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6959 6794 6960 (by decide)) (by decide)
theorem RRow6959part4 : blocks chiPrefix (fun q => (q : Int)) 6959 6831 184 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6959 6831 184 32 1160 (30) (2) (32)
    (by decide) (by decide) (by decide) (RRow6959part5) (by decide)
theorem RRow6959part3 : blocks chiPrefix (fun q => (q : Int)) 6959 6863 100 = (-74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6959 6863 100 32 184 (-106) (32) (-74)
    (by decide) (by decide) (by decide) (RRow6959part4) (by decide)
theorem RRow6959part2 : blocks chiPrefix (fun q => (q : Int)) 6959 6895 65 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6959 6895 65 32 100 (177) (-74) (103)
    (by decide) (by decide) (by decide) (RRow6959part3) (by decide)
theorem RRow6959part1 : blocks chiPrefix (fun q => (q : Int)) 6959 6927 33 = (209 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6959 6927 33 32 65 (106) (103) (209)
    (by decide) (by decide) (by decide) (RRow6959part2) (by decide)
theorem RRow6959part0 : blocks chiPrefix (fun q => (q : Int)) 6959 6959 1 = (7723 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6959 6959 1 32 33 (7514) (209) (7723)
    (by decide) (by decide) (by decide) (RRow6959part1) (by decide)
theorem RRow6959 : checkR 6959 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6959part0]
  decide
theorem ARow6959part5 : blocks rTable aTable 6959 6799 1392 = (2201 : Int) := by
  exact blocks_piece rTable aTable 6959 6799 1392 4 6960 (2201) (0) (2201)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6959 6795 6960 (by decide)) (by decide)
theorem ARow6959part4 : blocks rTable aTable 6959 6831 189 = (1294 : Int) := by
  exact blocks_piece rTable aTable 6959 6831 189 32 1392 (-907) (2201) (1294)
    (by decide) (by decide) (by decide) (ARow6959part5) (by decide)
theorem ARow6959part3 : blocks rTable aTable 6959 6863 101 = (1286 : Int) := by
  exact blocks_piece rTable aTable 6959 6863 101 32 189 (-8) (1294) (1286)
    (by decide) (by decide) (by decide) (ARow6959part4) (by decide)
theorem ARow6959part2 : blocks rTable aTable 6959 6895 66 = (1078 : Int) := by
  exact blocks_piece rTable aTable 6959 6895 66 32 101 (-208) (1286) (1078)
    (by decide) (by decide) (by decide) (ARow6959part3) (by decide)
theorem ARow6959part1 : blocks rTable aTable 6959 6927 34 = (647 : Int) := by
  exact blocks_piece rTable aTable 6959 6927 34 32 66 (-431) (1078) (647)
    (by decide) (by decide) (by decide) (ARow6959part2) (by decide)
theorem ARow6959part0 : blocks rTable aTable 6959 6959 2 = (114 : Int) := by
  exact blocks_piece rTable aTable 6959 6959 2 32 34 (-533) (647) (114)
    (by decide) (by decide) (by decide) (ARow6959part1) (by decide)
theorem ARow6959 : checkA 6959 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6959 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6959part0]
  decide
theorem RHigh06single0 : (List.range' 97 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 8035 && true) = true
  simp only [RRow8035, Bool.true_and]
theorem RHigh06prefix0 : (List.range' 97 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh06single0
theorem RHigh06single1 : (List.range' 98 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7953 && true) = true
  simp only [RRow7953, Bool.true_and]
theorem RHigh06prefix1 : (List.range' 97 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 1 1 RHigh06prefix0 RHigh06single1
theorem RHigh06single2 : (List.range' 99 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7872 && true) = true
  simp only [RRow7872, Bool.true_and]
theorem RHigh06prefix2 : (List.range' 97 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 2 1 RHigh06prefix1 RHigh06single2
theorem RHigh06single3 : (List.range' 100 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7794 && true) = true
  simp only [RRow7794, Bool.true_and]
theorem RHigh06prefix3 : (List.range' 97 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 3 1 RHigh06prefix2 RHigh06single3
theorem RHigh06single4 : (List.range' 101 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7716 && true) = true
  simp only [RRow7716, Bool.true_and]
theorem RHigh06prefix4 : (List.range' 97 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 4 1 RHigh06prefix3 RHigh06single4
theorem RHigh06single5 : (List.range' 102 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7641 && true) = true
  simp only [RRow7641, Bool.true_and]
theorem RHigh06prefix5 : (List.range' 97 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 5 1 RHigh06prefix4 RHigh06single5
theorem RHigh06single6 : (List.range' 103 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7567 && true) = true
  simp only [RRow7567, Bool.true_and]
theorem RHigh06prefix6 : (List.range' 97 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 6 1 RHigh06prefix5 RHigh06single6
theorem RHigh06single7 : (List.range' 104 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7494 && true) = true
  simp only [RRow7494, Bool.true_and]
theorem RHigh06prefix7 : (List.range' 97 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 7 1 RHigh06prefix6 RHigh06single7
theorem RHigh06single8 : (List.range' 105 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7422 && true) = true
  simp only [RRow7422, Bool.true_and]
theorem RHigh06prefix8 : (List.range' 97 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 8 1 RHigh06prefix7 RHigh06single8
theorem RHigh06single9 : (List.range' 106 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7352 && true) = true
  simp only [RRow7352, Bool.true_and]
theorem RHigh06prefix9 : (List.range' 97 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 9 1 RHigh06prefix8 RHigh06single9
theorem RHigh06single10 : (List.range' 107 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7284 && true) = true
  simp only [RRow7284, Bool.true_and]
theorem RHigh06prefix10 : (List.range' 97 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 10 1 RHigh06prefix9 RHigh06single10
theorem RHigh06single11 : (List.range' 108 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7216 && true) = true
  simp only [RRow7216, Bool.true_and]
theorem RHigh06prefix11 : (List.range' 97 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 11 1 RHigh06prefix10 RHigh06single11
theorem RHigh06single12 : (List.range' 109 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7150 && true) = true
  simp only [RRow7150, Bool.true_and]
theorem RHigh06prefix12 : (List.range' 97 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 12 1 RHigh06prefix11 RHigh06single12
theorem RHigh06single13 : (List.range' 110 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7085 && true) = true
  simp only [RRow7085, Bool.true_and]
theorem RHigh06prefix13 : (List.range' 97 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 13 1 RHigh06prefix12 RHigh06single13
theorem RHigh06single14 : (List.range' 111 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 7021 && true) = true
  simp only [RRow7021, Bool.true_and]
theorem RHigh06prefix14 : (List.range' 97 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 14 1 RHigh06prefix13 RHigh06single14
theorem RHigh06single15 : (List.range' 112 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6959 && true) = true
  simp only [RRow6959, Bool.true_and]
theorem RHigh06prefix15 : (List.range' 97 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 97 15 1 RHigh06prefix14 RHigh06single15
theorem RHigh06 : (List.range' 97 16).all (fun k => checkR (limit/k)) = true := RHigh06prefix15
theorem AHigh06single0 : (List.range' 97 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 8035 && true) = true
  simp only [ARow8035, Bool.true_and]
theorem AHigh06prefix0 : (List.range' 97 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh06single0
theorem AHigh06single1 : (List.range' 98 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7953 && true) = true
  simp only [ARow7953, Bool.true_and]
theorem AHigh06prefix1 : (List.range' 97 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 1 1 AHigh06prefix0 AHigh06single1
theorem AHigh06single2 : (List.range' 99 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7872 && true) = true
  simp only [ARow7872, Bool.true_and]
theorem AHigh06prefix2 : (List.range' 97 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 2 1 AHigh06prefix1 AHigh06single2
theorem AHigh06single3 : (List.range' 100 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7794 && true) = true
  simp only [ARow7794, Bool.true_and]
theorem AHigh06prefix3 : (List.range' 97 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 3 1 AHigh06prefix2 AHigh06single3
theorem AHigh06single4 : (List.range' 101 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7716 && true) = true
  simp only [ARow7716, Bool.true_and]
theorem AHigh06prefix4 : (List.range' 97 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 4 1 AHigh06prefix3 AHigh06single4
theorem AHigh06single5 : (List.range' 102 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7641 && true) = true
  simp only [ARow7641, Bool.true_and]
theorem AHigh06prefix5 : (List.range' 97 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 5 1 AHigh06prefix4 AHigh06single5
theorem AHigh06single6 : (List.range' 103 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7567 && true) = true
  simp only [ARow7567, Bool.true_and]
theorem AHigh06prefix6 : (List.range' 97 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 6 1 AHigh06prefix5 AHigh06single6
theorem AHigh06single7 : (List.range' 104 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7494 && true) = true
  simp only [ARow7494, Bool.true_and]
theorem AHigh06prefix7 : (List.range' 97 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 7 1 AHigh06prefix6 AHigh06single7
theorem AHigh06single8 : (List.range' 105 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7422 && true) = true
  simp only [ARow7422, Bool.true_and]
theorem AHigh06prefix8 : (List.range' 97 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 8 1 AHigh06prefix7 AHigh06single8
theorem AHigh06single9 : (List.range' 106 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7352 && true) = true
  simp only [ARow7352, Bool.true_and]
theorem AHigh06prefix9 : (List.range' 97 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 9 1 AHigh06prefix8 AHigh06single9
theorem AHigh06single10 : (List.range' 107 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7284 && true) = true
  simp only [ARow7284, Bool.true_and]
theorem AHigh06prefix10 : (List.range' 97 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 10 1 AHigh06prefix9 AHigh06single10
theorem AHigh06single11 : (List.range' 108 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7216 && true) = true
  simp only [ARow7216, Bool.true_and]
theorem AHigh06prefix11 : (List.range' 97 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 11 1 AHigh06prefix10 AHigh06single11
theorem AHigh06single12 : (List.range' 109 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7150 && true) = true
  simp only [ARow7150, Bool.true_and]
theorem AHigh06prefix12 : (List.range' 97 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 12 1 AHigh06prefix11 AHigh06single12
theorem AHigh06single13 : (List.range' 110 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7085 && true) = true
  simp only [ARow7085, Bool.true_and]
theorem AHigh06prefix13 : (List.range' 97 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 13 1 AHigh06prefix12 AHigh06single13
theorem AHigh06single14 : (List.range' 111 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 7021 && true) = true
  simp only [ARow7021, Bool.true_and]
theorem AHigh06prefix14 : (List.range' 97 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 14 1 AHigh06prefix13 AHigh06single14
theorem AHigh06single15 : (List.range' 112 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6959 && true) = true
  simp only [ARow6959, Bool.true_and]
theorem AHigh06prefix15 : (List.range' 97 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 97 15 1 AHigh06prefix14 AHigh06single15
theorem AHigh06 : (List.range' 97 16).all (fun k => checkA (limit/k)) = true := AHigh06prefix15
end SunIdealNumeric

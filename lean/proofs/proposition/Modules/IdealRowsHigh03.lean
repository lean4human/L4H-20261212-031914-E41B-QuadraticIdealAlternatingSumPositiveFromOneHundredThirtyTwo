import IdealNumericParts
namespace SunIdealNumeric
theorem RRow15906part7 : blocks chiPrefix (fun q => (q : Int)) 15906 15682 569 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15682 569 27 15907 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 15906 15655 15907 (by decide)) (by decide)
theorem RRow15906part6 : blocks chiPrefix (fun q => (q : Int)) 15906 15714 266 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15714 266 32 569 (-24) (30) (6)
    (by decide) (by decide) (by decide) (RRow15906part7) (by decide)
theorem RRow15906part5 : blocks chiPrefix (fun q => (q : Int)) 15906 15746 173 = (-81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15746 173 32 266 (-87) (6) (-81)
    (by decide) (by decide) (by decide) (RRow15906part6) (by decide)
theorem RRow15906part4 : blocks chiPrefix (fun q => (q : Int)) 15906 15778 129 = (135 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15778 129 32 173 (216) (-81) (135)
    (by decide) (by decide) (by decide) (RRow15906part5) (by decide)
theorem RRow15906part3 : blocks chiPrefix (fun q => (q : Int)) 15906 15810 97 = (176 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15810 97 32 129 (41) (135) (176)
    (by decide) (by decide) (by decide) (RRow15906part4) (by decide)
theorem RRow15906part2 : blocks chiPrefix (fun q => (q : Int)) 15906 15842 65 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15842 65 32 97 (81) (176) (257)
    (by decide) (by decide) (by decide) (RRow15906part3) (by decide)
theorem RRow15906part1 : blocks chiPrefix (fun q => (q : Int)) 15906 15874 33 = (504 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15874 33 32 65 (247) (257) (504)
    (by decide) (by decide) (by decide) (RRow15906part2) (by decide)
theorem RRow15906part0 : blocks chiPrefix (fun q => (q : Int)) 15906 15906 1 = (17677 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15906 15906 1 32 33 (17173) (504) (17677)
    (by decide) (by decide) (by decide) (RRow15906part1) (by decide)
theorem RRow15906 : checkR 15906 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow15906part0]
  decide
theorem ARow15906part7 : blocks rTable aTable 15906 15682 590 = (4101 : Int) := by
  exact blocks_piece rTable aTable 15906 15682 590 26 15907 (4101) (0) (4101)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 15906 15656 15907 (by decide)) (by decide)
theorem ARow15906part6 : blocks rTable aTable 15906 15714 270 = (2770 : Int) := by
  exact blocks_piece rTable aTable 15906 15714 270 32 590 (-1331) (4101) (2770)
    (by decide) (by decide) (by decide) (ARow15906part7) (by decide)
theorem ARow15906part5 : blocks rTable aTable 15906 15746 175 = (2629 : Int) := by
  exact blocks_piece rTable aTable 15906 15746 175 32 270 (-141) (2770) (2629)
    (by decide) (by decide) (by decide) (ARow15906part6) (by decide)
theorem ARow15906part4 : blocks rTable aTable 15906 15778 130 = (2089 : Int) := by
  exact blocks_piece rTable aTable 15906 15778 130 32 175 (-540) (2629) (2089)
    (by decide) (by decide) (by decide) (ARow15906part5) (by decide)
theorem ARow15906part3 : blocks rTable aTable 15906 15810 98 = (1755 : Int) := by
  exact blocks_piece rTable aTable 15906 15810 98 32 130 (-334) (2089) (1755)
    (by decide) (by decide) (by decide) (ARow15906part4) (by decide)
theorem ARow15906part2 : blocks rTable aTable 15906 15842 66 = (1408 : Int) := by
  exact blocks_piece rTable aTable 15906 15842 66 32 98 (-347) (1755) (1408)
    (by decide) (by decide) (by decide) (ARow15906part3) (by decide)
theorem ARow15906part1 : blocks rTable aTable 15906 15874 34 = (1138 : Int) := by
  exact blocks_piece rTable aTable 15906 15874 34 32 66 (-270) (1408) (1138)
    (by decide) (by decide) (by decide) (ARow15906part2) (by decide)
theorem ARow15906part0 : blocks rTable aTable 15906 15906 2 = (253 : Int) := by
  exact blocks_piece rTable aTable 15906 15906 2 32 34 (-885) (1138) (253)
    (by decide) (by decide) (by decide) (ARow15906part1) (by decide)
theorem ARow15906 : checkA 15906 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (15906 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow15906part0]
  decide
theorem RRow15588part7 : blocks chiPrefix (fun q => (q : Int)) 15588 15364 624 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15364 624 24 15589 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 15588 15340 15589 (by decide)) (by decide)
theorem RRow15588part6 : blocks chiPrefix (fun q => (q : Int)) 15588 15396 274 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15396 274 32 624 (-25) (31) (6)
    (by decide) (by decide) (by decide) (RRow15588part7) (by decide)
theorem RRow15588part5 : blocks chiPrefix (fun q => (q : Int)) 15588 15428 176 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15428 176 32 274 (86) (6) (92)
    (by decide) (by decide) (by decide) (RRow15588part6) (by decide)
theorem RRow15588part4 : blocks chiPrefix (fun q => (q : Int)) 15588 15460 129 = (122 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15460 129 32 176 (30) (92) (122)
    (by decide) (by decide) (by decide) (RRow15588part5) (by decide)
theorem RRow15588part3 : blocks chiPrefix (fun q => (q : Int)) 15588 15492 97 = (161 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15492 97 32 129 (39) (122) (161)
    (by decide) (by decide) (by decide) (RRow15588part4) (by decide)
theorem RRow15588part2 : blocks chiPrefix (fun q => (q : Int)) 15588 15524 65 = (241 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15524 65 32 97 (80) (161) (241)
    (by decide) (by decide) (by decide) (RRow15588part3) (by decide)
theorem RRow15588part1 : blocks chiPrefix (fun q => (q : Int)) 15588 15556 33 = (484 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15556 33 32 65 (243) (241) (484)
    (by decide) (by decide) (by decide) (RRow15588part2) (by decide)
theorem RRow15588part0 : blocks chiPrefix (fun q => (q : Int)) 15588 15588 1 = (17314 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15588 15588 1 32 33 (16830) (484) (17314)
    (by decide) (by decide) (by decide) (RRow15588part1) (by decide)
theorem RRow15588 : checkR 15588 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow15588part0]
  decide
theorem ARow15588part7 : blocks rTable aTable 15588 15364 650 = (4328 : Int) := by
  exact blocks_piece rTable aTable 15588 15364 650 23 15589 (4328) (0) (4328)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 15588 15341 15589 (by decide)) (by decide)
theorem ARow15588part6 : blocks rTable aTable 15588 15396 279 = (2687 : Int) := by
  exact blocks_piece rTable aTable 15588 15396 279 32 650 (-1641) (4328) (2687)
    (by decide) (by decide) (by decide) (ARow15588part7) (by decide)
theorem ARow15588part5 : blocks rTable aTable 15588 15428 178 = (2587 : Int) := by
  exact blocks_piece rTable aTable 15588 15428 178 32 279 (-100) (2687) (2587)
    (by decide) (by decide) (by decide) (ARow15588part6) (by decide)
theorem ARow15588part4 : blocks rTable aTable 15588 15460 130 = (2112 : Int) := by
  exact blocks_piece rTable aTable 15588 15460 130 32 178 (-475) (2587) (2112)
    (by decide) (by decide) (by decide) (ARow15588part5) (by decide)
theorem ARow15588part3 : blocks rTable aTable 15588 15492 98 = (1749 : Int) := by
  exact blocks_piece rTable aTable 15588 15492 98 32 130 (-363) (2112) (1749)
    (by decide) (by decide) (by decide) (ARow15588part4) (by decide)
theorem ARow15588part2 : blocks rTable aTable 15588 15524 66 = (1413 : Int) := by
  exact blocks_piece rTable aTable 15588 15524 66 32 98 (-336) (1749) (1413)
    (by decide) (by decide) (by decide) (ARow15588part3) (by decide)
theorem ARow15588part1 : blocks rTable aTable 15588 15556 34 = (1095 : Int) := by
  exact blocks_piece rTable aTable 15588 15556 34 32 66 (-318) (1413) (1095)
    (by decide) (by decide) (by decide) (ARow15588part2) (by decide)
theorem ARow15588part0 : blocks rTable aTable 15588 15588 2 = (278 : Int) := by
  exact blocks_piece rTable aTable 15588 15588 2 32 34 (-817) (1095) (278)
    (by decide) (by decide) (by decide) (ARow15588part1) (by decide)
theorem ARow15588 : checkA 15588 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (15588 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow15588part0]
  decide
theorem RRow15282part7 : blocks chiPrefix (fun q => (q : Int)) 15282 15058 665 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15058 665 22 15283 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 15282 15036 15283 (by decide)) (by decide)
theorem RRow15282part6 : blocks chiPrefix (fun q => (q : Int)) 15282 15090 278 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15090 278 32 665 (-15) (23) (8)
    (by decide) (by decide) (by decide) (RRow15282part7) (by decide)
theorem RRow15282part5 : blocks chiPrefix (fun q => (q : Int)) 15282 15122 176 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15122 176 32 278 (88) (8) (96)
    (by decide) (by decide) (by decide) (RRow15282part6) (by decide)
theorem RRow15282part4 : blocks chiPrefix (fun q => (q : Int)) 15282 15154 129 = (126 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15154 129 32 176 (30) (96) (126)
    (by decide) (by decide) (by decide) (RRow15282part5) (by decide)
theorem RRow15282part3 : blocks chiPrefix (fun q => (q : Int)) 15282 15186 97 = (165 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15186 97 32 129 (39) (126) (165)
    (by decide) (by decide) (by decide) (RRow15282part4) (by decide)
theorem RRow15282part2 : blocks chiPrefix (fun q => (q : Int)) 15282 15218 65 = (245 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15218 65 32 97 (80) (165) (245)
    (by decide) (by decide) (by decide) (RRow15282part3) (by decide)
theorem RRow15282part1 : blocks chiPrefix (fun q => (q : Int)) 15282 15250 33 = (483 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15250 33 32 65 (238) (245) (483)
    (by decide) (by decide) (by decide) (RRow15282part2) (by decide)
theorem RRow15282part0 : blocks chiPrefix (fun q => (q : Int)) 15282 15282 1 = (16984 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 15282 15282 1 32 33 (16501) (483) (16984)
    (by decide) (by decide) (by decide) (RRow15282part1) (by decide)
theorem RRow15282 : checkR 15282 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow15282part0]
  decide
theorem ARow15282part7 : blocks rTable aTable 15282 15058 695 = (4539 : Int) := by
  exact blocks_piece rTable aTable 15282 15058 695 21 15283 (4539) (0) (4539)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 15282 15037 15283 (by decide)) (by decide)
theorem ARow15282part6 : blocks rTable aTable 15282 15090 284 = (2606 : Int) := by
  exact blocks_piece rTable aTable 15282 15090 284 32 695 (-1933) (4539) (2606)
    (by decide) (by decide) (by decide) (ARow15282part7) (by decide)
theorem ARow15282part5 : blocks rTable aTable 15282 15122 178 = (2549 : Int) := by
  exact blocks_piece rTable aTable 15282 15122 178 32 284 (-57) (2606) (2549)
    (by decide) (by decide) (by decide) (ARow15282part6) (by decide)
theorem ARow15282part4 : blocks rTable aTable 15282 15154 130 = (2100 : Int) := by
  exact blocks_piece rTable aTable 15282 15154 130 32 178 (-449) (2549) (2100)
    (by decide) (by decide) (by decide) (ARow15282part5) (by decide)
theorem ARow15282part3 : blocks rTable aTable 15282 15186 98 = (1713 : Int) := by
  exact blocks_piece rTable aTable 15282 15186 98 32 130 (-387) (2100) (1713)
    (by decide) (by decide) (by decide) (ARow15282part4) (by decide)
theorem ARow15282part2 : blocks rTable aTable 15282 15218 66 = (1365 : Int) := by
  exact blocks_piece rTable aTable 15282 15218 66 32 98 (-348) (1713) (1365)
    (by decide) (by decide) (by decide) (ARow15282part3) (by decide)
theorem ARow15282part1 : blocks rTable aTable 15282 15250 34 = (1096 : Int) := by
  exact blocks_piece rTable aTable 15282 15250 34 32 66 (-269) (1365) (1096)
    (by decide) (by decide) (by decide) (ARow15282part2) (by decide)
theorem ARow15282part0 : blocks rTable aTable 15282 15282 2 = (304 : Int) := by
  exact blocks_piece rTable aTable 15282 15282 2 32 34 (-792) (1096) (304)
    (by decide) (by decide) (by decide) (ARow15282part1) (by decide)
theorem ARow15282 : checkA 15282 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (15282 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow15282part0]
  decide
theorem RRow14988part7 : blocks chiPrefix (fun q => (q : Int)) 14988 14764 750 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14764 750 19 14989 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 14988 14745 14989 (by decide)) (by decide)
theorem RRow14988part6 : blocks chiPrefix (fun q => (q : Int)) 14988 14796 289 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14796 289 32 750 (54) (0) (54)
    (by decide) (by decide) (by decide) (RRow14988part7) (by decide)
theorem RRow14988part5 : blocks chiPrefix (fun q => (q : Int)) 14988 14828 179 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14828 179 32 289 (-51) (54) (3)
    (by decide) (by decide) (by decide) (RRow14988part6) (by decide)
theorem RRow14988part4 : blocks chiPrefix (fun q => (q : Int)) 14988 14860 130 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14860 130 32 179 (-1) (3) (2)
    (by decide) (by decide) (by decide) (RRow14988part5) (by decide)
theorem RRow14988part3 : blocks chiPrefix (fun q => (q : Int)) 14988 14892 97 = (156 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14892 97 32 130 (154) (2) (156)
    (by decide) (by decide) (by decide) (RRow14988part4) (by decide)
theorem RRow14988part2 : blocks chiPrefix (fun q => (q : Int)) 14988 14924 65 = (233 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14924 65 32 97 (77) (156) (233)
    (by decide) (by decide) (by decide) (RRow14988part3) (by decide)
theorem RRow14988part1 : blocks chiPrefix (fun q => (q : Int)) 14988 14956 33 = (466 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14956 33 32 65 (233) (233) (466)
    (by decide) (by decide) (by decide) (RRow14988part2) (by decide)
theorem RRow14988part0 : blocks chiPrefix (fun q => (q : Int)) 14988 14988 1 = (16648 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14988 14988 1 32 33 (16182) (466) (16648)
    (by decide) (by decide) (by decide) (RRow14988part1) (by decide)
theorem RRow14988 : checkR 14988 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow14988part0]
  decide
theorem ARow14988part7 : blocks rTable aTable 14988 14764 789 = (5290 : Int) := by
  exact blocks_piece rTable aTable 14988 14764 789 18 14989 (5290) (0) (5290)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 14988 14746 14989 (by decide)) (by decide)
theorem ARow14988part6 : blocks rTable aTable 14988 14796 294 = (2570 : Int) := by
  exact blocks_piece rTable aTable 14988 14796 294 32 789 (-2720) (5290) (2570)
    (by decide) (by decide) (by decide) (ARow14988part7) (by decide)
theorem ARow14988part5 : blocks rTable aTable 14988 14828 181 = (2505 : Int) := by
  exact blocks_piece rTable aTable 14988 14828 181 32 294 (-65) (2570) (2505)
    (by decide) (by decide) (by decide) (ARow14988part6) (by decide)
theorem ARow14988part4 : blocks rTable aTable 14988 14860 131 = (2120 : Int) := by
  exact blocks_piece rTable aTable 14988 14860 131 32 181 (-385) (2505) (2120)
    (by decide) (by decide) (by decide) (ARow14988part5) (by decide)
theorem ARow14988part3 : blocks rTable aTable 14988 14892 98 = (1703 : Int) := by
  exact blocks_piece rTable aTable 14988 14892 98 32 131 (-417) (2120) (1703)
    (by decide) (by decide) (by decide) (ARow14988part4) (by decide)
theorem ARow14988part2 : blocks rTable aTable 14988 14924 66 = (1297 : Int) := by
  exact blocks_piece rTable aTable 14988 14924 66 32 98 (-406) (1703) (1297)
    (by decide) (by decide) (by decide) (ARow14988part3) (by decide)
theorem ARow14988part1 : blocks rTable aTable 14988 14956 34 = (1080 : Int) := by
  exact blocks_piece rTable aTable 14988 14956 34 32 66 (-217) (1297) (1080)
    (by decide) (by decide) (by decide) (ARow14988part2) (by decide)
theorem ARow14988part0 : blocks rTable aTable 14988 14988 2 = (296 : Int) := by
  exact blocks_piece rTable aTable 14988 14988 2 32 34 (-784) (1080) (296)
    (by decide) (by decide) (by decide) (ARow14988part1) (by decide)
theorem ARow14988 : checkA 14988 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (14988 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow14988part0]
  decide
theorem RRow14705part7 : blocks chiPrefix (fun q => (q : Int)) 14705 14481 817 = (18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14481 817 17 14706 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 14705 14464 14706 (by decide)) (by decide)
theorem RRow14705part6 : blocks chiPrefix (fun q => (q : Int)) 14705 14513 295 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14513 295 32 817 (-18) (18) (0)
    (by decide) (by decide) (by decide) (RRow14705part7) (by decide)
theorem RRow14705part5 : blocks chiPrefix (fun q => (q : Int)) 14705 14545 180 = (-81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14545 180 32 295 (-81) (0) (-81)
    (by decide) (by decide) (by decide) (RRow14705part6) (by decide)
theorem RRow14705part4 : blocks chiPrefix (fun q => (q : Int)) 14705 14577 129 = (115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14577 129 32 180 (196) (-81) (115)
    (by decide) (by decide) (by decide) (RRow14705part5) (by decide)
theorem RRow14705part3 : blocks chiPrefix (fun q => (q : Int)) 14705 14609 97 = (155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14609 97 32 129 (40) (115) (155)
    (by decide) (by decide) (by decide) (RRow14705part4) (by decide)
theorem RRow14705part2 : blocks chiPrefix (fun q => (q : Int)) 14705 14641 65 = (231 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14641 65 32 97 (76) (155) (231)
    (by decide) (by decide) (by decide) (RRow14705part3) (by decide)
theorem RRow14705part1 : blocks chiPrefix (fun q => (q : Int)) 14705 14673 33 = (459 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14673 33 32 65 (228) (231) (459)
    (by decide) (by decide) (by decide) (RRow14705part2) (by decide)
theorem RRow14705part0 : blocks chiPrefix (fun q => (q : Int)) 14705 14705 1 = (16332 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14705 14705 1 32 33 (15873) (459) (16332)
    (by decide) (by decide) (by decide) (RRow14705part1) (by decide)
theorem RRow14705 : checkR 14705 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow14705part0]
  decide
theorem ARow14705part7 : blocks rTable aTable 14705 14481 866 = (5546 : Int) := by
  exact blocks_piece rTable aTable 14705 14481 866 16 14706 (5546) (0) (5546)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 14705 14465 14706 (by decide)) (by decide)
theorem ARow14705part6 : blocks rTable aTable 14705 14513 301 = (2623 : Int) := by
  exact blocks_piece rTable aTable 14705 14513 301 32 866 (-2923) (5546) (2623)
    (by decide) (by decide) (by decide) (ARow14705part7) (by decide)
theorem ARow14705part5 : blocks rTable aTable 14705 14545 182 = (2440 : Int) := by
  exact blocks_piece rTable aTable 14705 14545 182 32 301 (-183) (2623) (2440)
    (by decide) (by decide) (by decide) (ARow14705part6) (by decide)
theorem ARow14705part4 : blocks rTable aTable 14705 14577 131 = (2115 : Int) := by
  exact blocks_piece rTable aTable 14705 14577 131 32 182 (-325) (2440) (2115)
    (by decide) (by decide) (by decide) (ARow14705part5) (by decide)
theorem ARow14705part3 : blocks rTable aTable 14705 14609 98 = (1692 : Int) := by
  exact blocks_piece rTable aTable 14705 14609 98 32 131 (-423) (2115) (1692)
    (by decide) (by decide) (by decide) (ARow14705part4) (by decide)
theorem ARow14705part2 : blocks rTable aTable 14705 14641 66 = (1290 : Int) := by
  exact blocks_piece rTable aTable 14705 14641 66 32 98 (-402) (1692) (1290)
    (by decide) (by decide) (by decide) (ARow14705part3) (by decide)
theorem ARow14705part1 : blocks rTable aTable 14705 14673 34 = (1049 : Int) := by
  exact blocks_piece rTable aTable 14705 14673 34 32 66 (-241) (1290) (1049)
    (by decide) (by decide) (by decide) (ARow14705part2) (by decide)
theorem ARow14705part0 : blocks rTable aTable 14705 14705 2 = (324 : Int) := by
  exact blocks_piece rTable aTable 14705 14705 2 32 34 (-725) (1049) (324)
    (by decide) (by decide) (by decide) (ARow14705part1) (by decide)
theorem ARow14705 : checkA 14705 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (14705 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow14705part0]
  decide
theorem RRow14433part7 : blocks chiPrefix (fun q => (q : Int)) 14433 14209 903 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14209 903 15 14434 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 14433 14194 14434 (by decide)) (by decide)
theorem RRow14433part6 : blocks chiPrefix (fun q => (q : Int)) 14433 14241 301 = (-50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14241 301 32 903 (-51) (1) (-50)
    (by decide) (by decide) (by decide) (RRow14433part7) (by decide)
theorem RRow14433part5 : blocks chiPrefix (fun q => (q : Int)) 14433 14273 181 = (-81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14273 181 32 301 (-31) (-50) (-81)
    (by decide) (by decide) (by decide) (RRow14433part6) (by decide)
theorem RRow14433part4 : blocks chiPrefix (fun q => (q : Int)) 14433 14305 129 = (113 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14305 129 32 181 (194) (-81) (113)
    (by decide) (by decide) (by decide) (RRow14433part5) (by decide)
theorem RRow14433part3 : blocks chiPrefix (fun q => (q : Int)) 14433 14337 97 = (149 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14337 97 32 129 (36) (113) (149)
    (by decide) (by decide) (by decide) (RRow14433part4) (by decide)
theorem RRow14433part2 : blocks chiPrefix (fun q => (q : Int)) 14433 14369 65 = (225 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14369 65 32 97 (76) (149) (225)
    (by decide) (by decide) (by decide) (RRow14433part3) (by decide)
theorem RRow14433part1 : blocks chiPrefix (fun q => (q : Int)) 14433 14401 33 = (449 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14401 33 32 65 (224) (225) (449)
    (by decide) (by decide) (by decide) (RRow14433part2) (by decide)
theorem RRow14433part0 : blocks chiPrefix (fun q => (q : Int)) 14433 14433 1 = (16032 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14433 14433 1 32 33 (15583) (449) (16032)
    (by decide) (by decide) (by decide) (RRow14433part1) (by decide)
theorem RRow14433 : checkR 14433 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow14433part0]
  decide
theorem ARow14433part7 : blocks rTable aTable 14433 14209 963 = (5488 : Int) := by
  exact blocks_piece rTable aTable 14433 14209 963 14 14434 (5488) (0) (5488)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 14433 14195 14434 (by decide)) (by decide)
theorem ARow14433part6 : blocks rTable aTable 14433 14241 308 = (2643 : Int) := by
  exact blocks_piece rTable aTable 14433 14241 308 32 963 (-2845) (5488) (2643)
    (by decide) (by decide) (by decide) (ARow14433part7) (by decide)
theorem ARow14433part5 : blocks rTable aTable 14433 14273 183 = (2475 : Int) := by
  exact blocks_piece rTable aTable 14433 14273 183 32 308 (-168) (2643) (2475)
    (by decide) (by decide) (by decide) (ARow14433part6) (by decide)
theorem ARow14433part4 : blocks rTable aTable 14433 14305 131 = (2188 : Int) := by
  exact blocks_piece rTable aTable 14433 14305 131 32 183 (-287) (2475) (2188)
    (by decide) (by decide) (by decide) (ARow14433part5) (by decide)
theorem ARow14433part3 : blocks rTable aTable 14433 14337 98 = (1698 : Int) := by
  exact blocks_piece rTable aTable 14433 14337 98 32 131 (-490) (2188) (1698)
    (by decide) (by decide) (by decide) (ARow14433part4) (by decide)
theorem ARow14433part2 : blocks rTable aTable 14433 14369 66 = (1232 : Int) := by
  exact blocks_piece rTable aTable 14433 14369 66 32 98 (-466) (1698) (1232)
    (by decide) (by decide) (by decide) (ARow14433part3) (by decide)
theorem ARow14433part1 : blocks rTable aTable 14433 14401 34 = (1042 : Int) := by
  exact blocks_piece rTable aTable 14433 14401 34 32 66 (-190) (1232) (1042)
    (by decide) (by decide) (by decide) (ARow14433part2) (by decide)
theorem ARow14433part0 : blocks rTable aTable 14433 14433 2 = (265 : Int) := by
  exact blocks_piece rTable aTable 14433 14433 2 32 34 (-777) (1042) (265)
    (by decide) (by decide) (by decide) (ARow14433part1) (by decide)
theorem ARow14433 : checkA 14433 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (14433 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow14433part0]
  decide
theorem RRow14171part7 : blocks chiPrefix (fun q => (q : Int)) 14171 13947 1013 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 13947 1013 13 14172 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 14171 13934 14172 (by decide)) (by decide)
theorem RRow14171part6 : blocks chiPrefix (fun q => (q : Int)) 14171 13979 309 = (-41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 13979 309 32 1013 (-30) (-11) (-41)
    (by decide) (by decide) (by decide) (RRow14171part7) (by decide)
theorem RRow14171part5 : blocks chiPrefix (fun q => (q : Int)) 14171 14011 182 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 14011 182 32 309 (44) (-41) (3)
    (by decide) (by decide) (by decide) (RRow14171part6) (by decide)
theorem RRow14171part4 : blocks chiPrefix (fun q => (q : Int)) 14171 14043 129 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 14043 129 32 182 (111) (3) (114)
    (by decide) (by decide) (by decide) (RRow14171part5) (by decide)
theorem RRow14171part3 : blocks chiPrefix (fun q => (q : Int)) 14171 14075 97 = (151 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 14075 97 32 129 (37) (114) (151)
    (by decide) (by decide) (by decide) (RRow14171part4) (by decide)
theorem RRow14171part2 : blocks chiPrefix (fun q => (q : Int)) 14171 14107 65 = (224 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 14107 65 32 97 (73) (151) (224)
    (by decide) (by decide) (by decide) (RRow14171part3) (by decide)
theorem RRow14171part1 : blocks chiPrefix (fun q => (q : Int)) 14171 14139 33 = (444 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 14139 33 32 65 (220) (224) (444)
    (by decide) (by decide) (by decide) (RRow14171part2) (by decide)
theorem RRow14171part0 : blocks chiPrefix (fun q => (q : Int)) 14171 14171 1 = (15741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 14171 14171 1 32 33 (15297) (444) (15741)
    (by decide) (by decide) (by decide) (RRow14171part1) (by decide)
theorem RRow14171 : checkR 14171 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow14171part0]
  decide
theorem ARow14171part7 : blocks rTable aTable 14171 13947 1091 = (5571 : Int) := by
  exact blocks_piece rTable aTable 14171 13947 1091 12 14172 (5571) (0) (5571)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 14171 13935 14172 (by decide)) (by decide)
theorem ARow14171part6 : blocks rTable aTable 14171 13979 315 = (2647 : Int) := by
  exact blocks_piece rTable aTable 14171 13979 315 32 1091 (-2924) (5571) (2647)
    (by decide) (by decide) (by decide) (ARow14171part7) (by decide)
theorem ARow14171part5 : blocks rTable aTable 14171 14011 185 = (2494 : Int) := by
  exact blocks_piece rTable aTable 14171 14011 185 32 315 (-153) (2647) (2494)
    (by decide) (by decide) (by decide) (ARow14171part6) (by decide)
theorem ARow14171part4 : blocks rTable aTable 14171 14043 131 = (2212 : Int) := by
  exact blocks_piece rTable aTable 14171 14043 131 32 185 (-282) (2494) (2212)
    (by decide) (by decide) (by decide) (ARow14171part5) (by decide)
theorem ARow14171part3 : blocks rTable aTable 14171 14075 98 = (1673 : Int) := by
  exact blocks_piece rTable aTable 14171 14075 98 32 131 (-539) (2212) (1673)
    (by decide) (by decide) (by decide) (ARow14171part4) (by decide)
theorem ARow14171part2 : blocks rTable aTable 14171 14107 66 = (1184 : Int) := by
  exact blocks_piece rTable aTable 14171 14107 66 32 98 (-489) (1673) (1184)
    (by decide) (by decide) (by decide) (ARow14171part3) (by decide)
theorem ARow14171part1 : blocks rTable aTable 14171 14139 34 = (1017 : Int) := by
  exact blocks_piece rTable aTable 14171 14139 34 32 66 (-167) (1184) (1017)
    (by decide) (by decide) (by decide) (ARow14171part2) (by decide)
theorem ARow14171part0 : blocks rTable aTable 14171 14171 2 = (274 : Int) := by
  exact blocks_piece rTable aTable 14171 14171 2 32 34 (-743) (1017) (274)
    (by decide) (by decide) (by decide) (ARow14171part1) (by decide)
theorem ARow14171 : checkA 14171 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (14171 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow14171part0]
  decide
theorem RRow13918part7 : blocks chiPrefix (fun q => (q : Int)) 13918 13694 1266 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13694 1266 10 13919 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 13918 13684 13919 (by decide)) (by decide)
theorem RRow13918part6 : blocks chiPrefix (fun q => (q : Int)) 13918 13726 324 = (-47 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13726 324 32 1266 (-43) (-4) (-47)
    (by decide) (by decide) (by decide) (RRow13918part7) (by decide)
theorem RRow13918part5 : blocks chiPrefix (fun q => (q : Int)) 13918 13758 186 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13758 186 32 324 (46) (-47) (-1)
    (by decide) (by decide) (by decide) (RRow13918part6) (by decide)
theorem RRow13918part4 : blocks chiPrefix (fun q => (q : Int)) 13918 13790 131 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13790 131 32 186 (-1) (-1) (-2)
    (by decide) (by decide) (by decide) (RRow13918part5) (by decide)
theorem RRow13918part3 : blocks chiPrefix (fun q => (q : Int)) 13918 13822 97 = (144 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13822 97 32 131 (146) (-2) (144)
    (by decide) (by decide) (by decide) (RRow13918part4) (by decide)
theorem RRow13918part2 : blocks chiPrefix (fun q => (q : Int)) 13918 13854 65 = (216 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13854 65 32 97 (72) (144) (216)
    (by decide) (by decide) (by decide) (RRow13918part3) (by decide)
theorem RRow13918part1 : blocks chiPrefix (fun q => (q : Int)) 13918 13886 33 = (431 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13886 33 32 65 (215) (216) (431)
    (by decide) (by decide) (by decide) (RRow13918part2) (by decide)
theorem RRow13918part0 : blocks chiPrefix (fun q => (q : Int)) 13918 13918 1 = (15458 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13918 13918 1 32 33 (15027) (431) (15458)
    (by decide) (by decide) (by decide) (RRow13918part1) (by decide)
theorem RRow13918 : checkR 13918 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow13918part0]
  decide
theorem ARow13918part7 : blocks rTable aTable 13918 13694 1392 = (5013 : Int) := by
  exact blocks_piece rTable aTable 13918 13694 1392 9 13919 (5013) (0) (5013)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 13918 13685 13919 (by decide)) (by decide)
theorem ARow13918part6 : blocks rTable aTable 13918 13726 332 = (2646 : Int) := by
  exact blocks_piece rTable aTable 13918 13726 332 32 1392 (-2367) (5013) (2646)
    (by decide) (by decide) (by decide) (ARow13918part7) (by decide)
theorem ARow13918part5 : blocks rTable aTable 13918 13758 189 = (2512 : Int) := by
  exact blocks_piece rTable aTable 13918 13758 189 32 332 (-134) (2646) (2512)
    (by decide) (by decide) (by decide) (ARow13918part6) (by decide)
theorem ARow13918part4 : blocks rTable aTable 13918 13790 132 = (2205 : Int) := by
  exact blocks_piece rTable aTable 13918 13790 132 32 189 (-307) (2512) (2205)
    (by decide) (by decide) (by decide) (ARow13918part5) (by decide)
theorem ARow13918part3 : blocks rTable aTable 13918 13822 98 = (1649 : Int) := by
  exact blocks_piece rTable aTable 13918 13822 98 32 132 (-556) (2205) (1649)
    (by decide) (by decide) (by decide) (ARow13918part4) (by decide)
theorem ARow13918part2 : blocks rTable aTable 13918 13854 66 = (1177 : Int) := by
  exact blocks_piece rTable aTable 13918 13854 66 32 98 (-472) (1649) (1177)
    (by decide) (by decide) (by decide) (ARow13918part3) (by decide)
theorem ARow13918part1 : blocks rTable aTable 13918 13886 34 = (993 : Int) := by
  exact blocks_piece rTable aTable 13918 13886 34 32 66 (-184) (1177) (993)
    (by decide) (by decide) (by decide) (ARow13918part2) (by decide)
theorem ARow13918part0 : blocks rTable aTable 13918 13918 2 = (293 : Int) := by
  exact blocks_piece rTable aTable 13918 13918 2 32 34 (-700) (993) (293)
    (by decide) (by decide) (by decide) (ARow13918part1) (by decide)
theorem ARow13918 : checkA 13918 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (13918 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow13918part0]
  decide
theorem RRow13673part7 : blocks chiPrefix (fun q => (q : Int)) 13673 13449 1520 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13449 1520 8 13674 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 13673 13441 13674 (by decide)) (by decide)
theorem RRow13673part6 : blocks chiPrefix (fun q => (q : Int)) 13673 13481 334 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13481 334 32 1520 (-10) (9) (-1)
    (by decide) (by decide) (by decide) (RRow13673part7) (by decide)
theorem RRow13673part5 : blocks chiPrefix (fun q => (q : Int)) 13673 13513 188 = (-73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13513 188 32 334 (-72) (-1) (-73)
    (by decide) (by decide) (by decide) (RRow13673part6) (by decide)
theorem RRow13673part4 : blocks chiPrefix (fun q => (q : Int)) 13673 13545 131 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13545 131 32 188 (74) (-73) (1)
    (by decide) (by decide) (by decide) (RRow13673part5) (by decide)
theorem RRow13673part3 : blocks chiPrefix (fun q => (q : Int)) 13673 13577 97 = (143 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13577 97 32 131 (142) (1) (143)
    (by decide) (by decide) (by decide) (RRow13673part4) (by decide)
theorem RRow13673part2 : blocks chiPrefix (fun q => (q : Int)) 13673 13609 65 = (214 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13609 65 32 97 (71) (143) (214)
    (by decide) (by decide) (by decide) (RRow13673part3) (by decide)
theorem RRow13673part1 : blocks chiPrefix (fun q => (q : Int)) 13673 13641 33 = (427 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13641 33 32 65 (213) (214) (427)
    (by decide) (by decide) (by decide) (RRow13673part2) (by decide)
theorem RRow13673part0 : blocks chiPrefix (fun q => (q : Int)) 13673 13673 1 = (15188 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13673 13673 1 32 33 (14761) (427) (15188)
    (by decide) (by decide) (by decide) (RRow13673part1) (by decide)
theorem RRow13673 : checkR 13673 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow13673part0]
  decide
theorem ARow13673part7 : blocks rTable aTable 13673 13449 1710 = (4437 : Int) := by
  exact blocks_piece rTable aTable 13673 13449 1710 7 13674 (4437) (0) (4437)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 13673 13442 13674 (by decide)) (by decide)
theorem ARow13673part6 : blocks rTable aTable 13673 13481 342 = (2596 : Int) := by
  exact blocks_piece rTable aTable 13673 13481 342 32 1710 (-1841) (4437) (2596)
    (by decide) (by decide) (by decide) (ARow13673part7) (by decide)
theorem ARow13673part5 : blocks rTable aTable 13673 13513 190 = (2476 : Int) := by
  exact blocks_piece rTable aTable 13673 13513 190 32 342 (-120) (2596) (2476)
    (by decide) (by decide) (by decide) (ARow13673part6) (by decide)
theorem ARow13673part4 : blocks rTable aTable 13673 13545 132 = (2154 : Int) := by
  exact blocks_piece rTable aTable 13673 13545 132 32 190 (-322) (2476) (2154)
    (by decide) (by decide) (by decide) (ARow13673part5) (by decide)
theorem ARow13673part3 : blocks rTable aTable 13673 13577 98 = (1618 : Int) := by
  exact blocks_piece rTable aTable 13673 13577 98 32 132 (-536) (2154) (1618)
    (by decide) (by decide) (by decide) (ARow13673part4) (by decide)
theorem ARow13673part2 : blocks rTable aTable 13673 13609 66 = (1161 : Int) := by
  exact blocks_piece rTable aTable 13673 13609 66 32 98 (-457) (1618) (1161)
    (by decide) (by decide) (by decide) (ARow13673part3) (by decide)
theorem ARow13673part1 : blocks rTable aTable 13673 13641 34 = (1017 : Int) := by
  exact blocks_piece rTable aTable 13673 13641 34 32 66 (-144) (1161) (1017)
    (by decide) (by decide) (by decide) (ARow13673part2) (by decide)
theorem ARow13673part0 : blocks rTable aTable 13673 13673 2 = (243 : Int) := by
  exact blocks_piece rTable aTable 13673 13673 2 32 34 (-774) (1017) (243)
    (by decide) (by decide) (by decide) (ARow13673part1) (by decide)
theorem ARow13673 : checkA 13673 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (13673 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow13673part0]
  decide
theorem RRow13438part7 : blocks chiPrefix (fun q => (q : Int)) 13438 13214 1920 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13214 1920 6 13439 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 13438 13208 13439 (by decide)) (by decide)
theorem RRow13438part6 : blocks chiPrefix (fun q => (q : Int)) 13438 13246 345 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13246 345 32 1920 (21) (1) (22)
    (by decide) (by decide) (by decide) (RRow13438part7) (by decide)
theorem RRow13438part5 : blocks chiPrefix (fun q => (q : Int)) 13438 13278 190 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13278 190 32 345 (-45) (22) (-23)
    (by decide) (by decide) (by decide) (RRow13438part6) (by decide)
theorem RRow13438part4 : blocks chiPrefix (fun q => (q : Int)) 13438 13310 131 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13310 131 32 190 (0) (-23) (-23)
    (by decide) (by decide) (by decide) (RRow13438part5) (by decide)
theorem RRow13438part3 : blocks chiPrefix (fun q => (q : Int)) 13438 13342 97 = (115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13342 97 32 131 (138) (-23) (115)
    (by decide) (by decide) (by decide) (RRow13438part4) (by decide)
theorem RRow13438part2 : blocks chiPrefix (fun q => (q : Int)) 13438 13374 65 = (183 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13374 65 32 97 (68) (115) (183)
    (by decide) (by decide) (by decide) (RRow13438part3) (by decide)
theorem RRow13438part1 : blocks chiPrefix (fun q => (q : Int)) 13438 13406 33 = (391 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13406 33 32 65 (208) (183) (391)
    (by decide) (by decide) (by decide) (RRow13438part2) (by decide)
theorem RRow13438part0 : blocks chiPrefix (fun q => (q : Int)) 13438 13438 1 = (14900 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13438 13438 1 32 33 (14509) (391) (14900)
    (by decide) (by decide) (by decide) (RRow13438part1) (by decide)
theorem RRow13438 : checkR 13438 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow13438part0]
  decide
theorem ARow13438part7 : blocks rTable aTable 13438 13214 2240 = (3725 : Int) := by
  exact blocks_piece rTable aTable 13438 13214 2240 5 13439 (3725) (0) (3725)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 13438 13209 13439 (by decide)) (by decide)
theorem ARow13438part6 : blocks rTable aTable 13438 13246 354 = (2495 : Int) := by
  exact blocks_piece rTable aTable 13438 13246 354 32 2240 (-1230) (3725) (2495)
    (by decide) (by decide) (by decide) (ARow13438part7) (by decide)
theorem ARow13438part5 : blocks rTable aTable 13438 13278 192 = (2433 : Int) := by
  exact blocks_piece rTable aTable 13438 13278 192 32 354 (-62) (2495) (2433)
    (by decide) (by decide) (by decide) (ARow13438part6) (by decide)
theorem ARow13438part4 : blocks rTable aTable 13438 13310 132 = (2203 : Int) := by
  exact blocks_piece rTable aTable 13438 13310 132 32 192 (-230) (2433) (2203)
    (by decide) (by decide) (by decide) (ARow13438part5) (by decide)
theorem ARow13438part3 : blocks rTable aTable 13438 13342 98 = (1643 : Int) := by
  exact blocks_piece rTable aTable 13438 13342 98 32 132 (-560) (2203) (1643)
    (by decide) (by decide) (by decide) (ARow13438part4) (by decide)
theorem ARow13438part2 : blocks rTable aTable 13438 13374 66 = (1136 : Int) := by
  exact blocks_piece rTable aTable 13438 13374 66 32 98 (-507) (1643) (1136)
    (by decide) (by decide) (by decide) (ARow13438part3) (by decide)
theorem ARow13438part1 : blocks rTable aTable 13438 13406 34 = (1052 : Int) := by
  exact blocks_piece rTable aTable 13438 13406 34 32 66 (-84) (1136) (1052)
    (by decide) (by decide) (by decide) (ARow13438part2) (by decide)
theorem ARow13438part0 : blocks rTable aTable 13438 13438 2 = (215 : Int) := by
  exact blocks_piece rTable aTable 13438 13438 2 32 34 (-837) (1052) (215)
    (by decide) (by decide) (by decide) (ARow13438part1) (by decide)
theorem ARow13438 : checkA 13438 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (13438 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow13438part0]
  decide
theorem RRow13210part7 : blocks chiPrefix (fun q => (q : Int)) 13210 12986 2643 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 12986 2643 4 13211 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 13210 12982 13211 (by decide)) (by decide)
theorem RRow13210part6 : blocks chiPrefix (fun q => (q : Int)) 13210 13018 358 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13018 358 32 2643 (-5) (1) (-4)
    (by decide) (by decide) (by decide) (RRow13210part7) (by decide)
theorem RRow13210part5 : blocks chiPrefix (fun q => (q : Int)) 13210 13050 192 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13050 192 32 358 (71) (-4) (67)
    (by decide) (by decide) (by decide) (RRow13210part6) (by decide)
theorem RRow13210part4 : blocks chiPrefix (fun q => (q : Int)) 13210 13082 131 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13082 131 32 192 (-67) (67) (0)
    (by decide) (by decide) (by decide) (RRow13210part5) (by decide)
theorem RRow13210part3 : blocks chiPrefix (fun q => (q : Int)) 13210 13114 97 = (135 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13114 97 32 131 (135) (0) (135)
    (by decide) (by decide) (by decide) (RRow13210part4) (by decide)
theorem RRow13210part2 : blocks chiPrefix (fun q => (q : Int)) 13210 13146 65 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13146 65 32 97 (69) (135) (204)
    (by decide) (by decide) (by decide) (RRow13210part3) (by decide)
theorem RRow13210part1 : blocks chiPrefix (fun q => (q : Int)) 13210 13178 33 = (409 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13178 33 32 65 (205) (204) (409)
    (by decide) (by decide) (by decide) (RRow13210part2) (by decide)
theorem RRow13210part0 : blocks chiPrefix (fun q => (q : Int)) 13210 13210 1 = (14669 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 13210 13210 1 32 33 (14260) (409) (14669)
    (by decide) (by decide) (by decide) (RRow13210part1) (by decide)
theorem RRow13210 : checkR 13210 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow13210part0]
  decide
theorem ARow13210part7 : blocks rTable aTable 13210 12986 3303 = (4895 : Int) := by
  exact blocks_piece rTable aTable 13210 12986 3303 3 13211 (4895) (0) (4895)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 13210 12983 13211 (by decide)) (by decide)
theorem ARow13210part6 : blocks rTable aTable 13210 13018 367 = (2455 : Int) := by
  exact blocks_piece rTable aTable 13210 13018 367 32 3303 (-2440) (4895) (2455)
    (by decide) (by decide) (by decide) (ARow13210part7) (by decide)
theorem ARow13210part5 : blocks rTable aTable 13210 13050 195 = (2441 : Int) := by
  exact blocks_piece rTable aTable 13210 13050 195 32 367 (-14) (2455) (2441)
    (by decide) (by decide) (by decide) (ARow13210part6) (by decide)
theorem ARow13210part4 : blocks rTable aTable 13210 13082 133 = (2195 : Int) := by
  exact blocks_piece rTable aTable 13210 13082 133 32 195 (-246) (2441) (2195)
    (by decide) (by decide) (by decide) (ARow13210part5) (by decide)
theorem ARow13210part3 : blocks rTable aTable 13210 13114 98 = (1609 : Int) := by
  exact blocks_piece rTable aTable 13210 13114 98 32 133 (-586) (2195) (1609)
    (by decide) (by decide) (by decide) (ARow13210part4) (by decide)
theorem ARow13210part2 : blocks rTable aTable 13210 13146 66 = (1102 : Int) := by
  exact blocks_piece rTable aTable 13210 13146 66 32 98 (-507) (1609) (1102)
    (by decide) (by decide) (by decide) (ARow13210part3) (by decide)
theorem ARow13210part1 : blocks rTable aTable 13210 13178 34 = (1020 : Int) := by
  exact blocks_piece rTable aTable 13210 13178 34 32 66 (-82) (1102) (1020)
    (by decide) (by decide) (by decide) (ARow13210part2) (by decide)
theorem ARow13210part0 : blocks rTable aTable 13210 13210 2 = (166 : Int) := by
  exact blocks_piece rTable aTable 13210 13210 2 32 34 (-854) (1020) (166)
    (by decide) (by decide) (by decide) (ARow13210part1) (by decide)
theorem ARow13210 : checkA 13210 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (13210 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow13210part0]
  decide
theorem RRow12990part7 : blocks chiPrefix (fun q => (q : Int)) 12990 12766 4331 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12766 4331 2 12991 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 12990 12764 12991 (by decide)) (by decide)
theorem RRow12990part6 : blocks chiPrefix (fun q => (q : Int)) 12990 12798 372 = (-34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12798 372 32 4331 (-33) (-1) (-34)
    (by decide) (by decide) (by decide) (RRow12990part7) (by decide)
theorem RRow12990part5 : blocks chiPrefix (fun q => (q : Int)) 12990 12830 194 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12830 194 32 372 (35) (-34) (1)
    (by decide) (by decide) (by decide) (RRow12990part6) (by decide)
theorem RRow12990part4 : blocks chiPrefix (fun q => (q : Int)) 12990 12862 132 = (-99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12862 132 32 194 (-100) (1) (-99)
    (by decide) (by decide) (by decide) (RRow12990part5) (by decide)
theorem RRow12990part3 : blocks chiPrefix (fun q => (q : Int)) 12990 12894 97 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12894 97 32 132 (230) (-99) (131)
    (by decide) (by decide) (by decide) (RRow12990part4) (by decide)
theorem RRow12990part2 : blocks chiPrefix (fun q => (q : Int)) 12990 12926 65 = (198 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12926 65 32 97 (67) (131) (198)
    (by decide) (by decide) (by decide) (RRow12990part3) (by decide)
theorem RRow12990part1 : blocks chiPrefix (fun q => (q : Int)) 12990 12958 33 = (399 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12958 33 32 65 (201) (198) (399)
    (by decide) (by decide) (by decide) (RRow12990part2) (by decide)
theorem RRow12990part0 : blocks chiPrefix (fun q => (q : Int)) 12990 12990 1 = (14423 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12990 12990 1 32 33 (14024) (399) (14423)
    (by decide) (by decide) (by decide) (RRow12990part1) (by decide)
theorem RRow12990 : checkR 12990 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow12990part0]
  decide
theorem ARow12990part7 : blocks rTable aTable 12990 12766 6496 = (7221 : Int) := by
  exact blocks_piece rTable aTable 12990 12766 6496 1 12991 (7221) (0) (7221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 12990 12765 12991 (by decide)) (by decide)
theorem ARow12990part6 : blocks rTable aTable 12990 12798 383 = (2488 : Int) := by
  exact blocks_piece rTable aTable 12990 12798 383 32 6496 (-4733) (7221) (2488)
    (by decide) (by decide) (by decide) (ARow12990part7) (by decide)
theorem ARow12990part5 : blocks rTable aTable 12990 12830 197 = (2388 : Int) := by
  exact blocks_piece rTable aTable 12990 12830 197 32 383 (-100) (2488) (2388)
    (by decide) (by decide) (by decide) (ARow12990part6) (by decide)
theorem ARow12990part4 : blocks rTable aTable 12990 12862 133 = (2130 : Int) := by
  exact blocks_piece rTable aTable 12990 12862 133 32 197 (-258) (2388) (2130)
    (by decide) (by decide) (by decide) (ARow12990part5) (by decide)
theorem ARow12990part3 : blocks rTable aTable 12990 12894 98 = (1570 : Int) := by
  exact blocks_piece rTable aTable 12990 12894 98 32 133 (-560) (2130) (1570)
    (by decide) (by decide) (by decide) (ARow12990part4) (by decide)
theorem ARow12990part2 : blocks rTable aTable 12990 12926 66 = (1088 : Int) := by
  exact blocks_piece rTable aTable 12990 12926 66 32 98 (-482) (1570) (1088)
    (by decide) (by decide) (by decide) (ARow12990part3) (by decide)
theorem ARow12990part1 : blocks rTable aTable 12990 12958 34 = (1019 : Int) := by
  exact blocks_piece rTable aTable 12990 12958 34 32 66 (-69) (1088) (1019)
    (by decide) (by decide) (by decide) (ARow12990part2) (by decide)
theorem ARow12990part0 : blocks rTable aTable 12990 12990 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 12990 12990 2 32 34 (-917) (1019) (102)
    (by decide) (by decide) (by decide) (ARow12990part1) (by decide)
theorem ARow12990 : checkA 12990 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (12990 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow12990part0]
  decide
theorem RRow12777part7 : blocks chiPrefix (fun q => (q : Int)) 12777 12553 6389 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12553 6389 1 12778 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 12777 12552 12778 (by decide)) (by decide)
theorem RRow12777part6 : blocks chiPrefix (fun q => (q : Int)) 12777 12585 376 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12585 376 32 6389 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow12777part7) (by decide)
theorem RRow12777part5 : blocks chiPrefix (fun q => (q : Int)) 12777 12617 194 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12617 194 32 376 (-38) (35) (-3)
    (by decide) (by decide) (by decide) (RRow12777part6) (by decide)
theorem RRow12777part4 : blocks chiPrefix (fun q => (q : Int)) 12777 12649 131 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12649 131 32 194 (2) (-3) (-1)
    (by decide) (by decide) (by decide) (RRow12777part5) (by decide)
theorem RRow12777part3 : blocks chiPrefix (fun q => (q : Int)) 12777 12681 97 = (130 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12681 97 32 131 (131) (-1) (130)
    (by decide) (by decide) (by decide) (RRow12777part4) (by decide)
theorem RRow12777part2 : blocks chiPrefix (fun q => (q : Int)) 12777 12713 65 = (197 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12713 65 32 97 (67) (130) (197)
    (by decide) (by decide) (by decide) (RRow12777part3) (by decide)
theorem RRow12777part1 : blocks chiPrefix (fun q => (q : Int)) 12777 12745 33 = (397 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12745 33 32 65 (200) (197) (397)
    (by decide) (by decide) (by decide) (RRow12777part2) (by decide)
theorem RRow12777part0 : blocks chiPrefix (fun q => (q : Int)) 12777 12777 1 = (14192 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12777 12777 1 32 33 (13795) (397) (14192)
    (by decide) (by decide) (by decide) (RRow12777part1) (by decide)
theorem RRow12777 : checkR 12777 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow12777part0]
  decide
theorem ARow12777part6 : blocks rTable aTable 12777 12585 388 = (2519 : Int) := by
  exact blocks_piece rTable aTable 12777 12585 388 32 12778 (2519) (0) (2519)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 12777 12553 12778 (by decide)) (by decide)
theorem ARow12777part5 : blocks rTable aTable 12777 12617 197 = (2341 : Int) := by
  exact blocks_piece rTable aTable 12777 12617 197 32 388 (-178) (2519) (2341)
    (by decide) (by decide) (by decide) (ARow12777part6) (by decide)
theorem ARow12777part4 : blocks rTable aTable 12777 12649 132 = (2107 : Int) := by
  exact blocks_piece rTable aTable 12777 12649 132 32 197 (-234) (2341) (2107)
    (by decide) (by decide) (by decide) (ARow12777part5) (by decide)
theorem ARow12777part3 : blocks rTable aTable 12777 12681 98 = (1585 : Int) := by
  exact blocks_piece rTable aTable 12777 12681 98 32 132 (-522) (2107) (1585)
    (by decide) (by decide) (by decide) (ARow12777part4) (by decide)
theorem ARow12777part2 : blocks rTable aTable 12777 12713 66 = (1099 : Int) := by
  exact blocks_piece rTable aTable 12777 12713 66 32 98 (-486) (1585) (1099)
    (by decide) (by decide) (by decide) (ARow12777part3) (by decide)
theorem ARow12777part1 : blocks rTable aTable 12777 12745 34 = (1038 : Int) := by
  exact blocks_piece rTable aTable 12777 12745 34 32 66 (-61) (1099) (1038)
    (by decide) (by decide) (by decide) (ARow12777part2) (by decide)
theorem ARow12777part0 : blocks rTable aTable 12777 12777 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 12777 12777 2 32 34 (-957) (1038) (81)
    (by decide) (by decide) (by decide) (ARow12777part1) (by decide)
theorem ARow12777 : checkA 12777 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (12777 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow12777part0]
  decide
theorem RRow12571part6 : blocks chiPrefix (fun q => (q : Int)) 12571 12379 393 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12379 393 31 12572 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 12571 12348 12572 (by decide)) (by decide)
theorem RRow12571part5 : blocks chiPrefix (fun q => (q : Int)) 12571 12411 197 = (-57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12411 197 32 393 (-94) (37) (-57)
    (by decide) (by decide) (by decide) (RRow12571part6) (by decide)
theorem RRow12571part4 : blocks chiPrefix (fun q => (q : Int)) 12571 12443 131 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12443 131 32 197 (65) (-57) (8)
    (by decide) (by decide) (by decide) (RRow12571part5) (by decide)
theorem RRow12571part3 : blocks chiPrefix (fun q => (q : Int)) 12571 12475 97 = (137 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12475 97 32 131 (129) (8) (137)
    (by decide) (by decide) (by decide) (RRow12571part4) (by decide)
theorem RRow12571part2 : blocks chiPrefix (fun q => (q : Int)) 12571 12507 65 = (202 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12507 65 32 97 (65) (137) (202)
    (by decide) (by decide) (by decide) (RRow12571part3) (by decide)
theorem RRow12571part1 : blocks chiPrefix (fun q => (q : Int)) 12571 12539 33 = (397 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12539 33 32 65 (195) (202) (397)
    (by decide) (by decide) (by decide) (RRow12571part2) (by decide)
theorem RRow12571part0 : blocks chiPrefix (fun q => (q : Int)) 12571 12571 1 = (13967 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12571 12571 1 32 33 (13570) (397) (13967)
    (by decide) (by decide) (by decide) (RRow12571part1) (by decide)
theorem RRow12571 : checkR 12571 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow12571part0]
  decide
theorem ARow12571part6 : blocks rTable aTable 12571 12379 406 = (2683 : Int) := by
  exact blocks_piece rTable aTable 12571 12379 406 30 12572 (2683) (0) (2683)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 12571 12349 12572 (by decide)) (by decide)
theorem ARow12571part5 : blocks rTable aTable 12571 12411 200 = (2266 : Int) := by
  exact blocks_piece rTable aTable 12571 12411 200 32 406 (-417) (2683) (2266)
    (by decide) (by decide) (by decide) (ARow12571part6) (by decide)
theorem ARow12571part4 : blocks rTable aTable 12571 12443 133 = (2102 : Int) := by
  exact blocks_piece rTable aTable 12571 12443 133 32 200 (-164) (2266) (2102)
    (by decide) (by decide) (by decide) (ARow12571part5) (by decide)
theorem ARow12571part3 : blocks rTable aTable 12571 12475 98 = (1584 : Int) := by
  exact blocks_piece rTable aTable 12571 12475 98 32 133 (-518) (2102) (1584)
    (by decide) (by decide) (by decide) (ARow12571part4) (by decide)
theorem ARow12571part2 : blocks rTable aTable 12571 12507 66 = (1096 : Int) := by
  exact blocks_piece rTable aTable 12571 12507 66 32 98 (-488) (1584) (1096)
    (by decide) (by decide) (by decide) (ARow12571part3) (by decide)
theorem ARow12571part1 : blocks rTable aTable 12571 12539 34 = (1047 : Int) := by
  exact blocks_piece rTable aTable 12571 12539 34 32 66 (-49) (1096) (1047)
    (by decide) (by decide) (by decide) (ARow12571part2) (by decide)
theorem ARow12571part0 : blocks rTable aTable 12571 12571 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 12571 12571 2 32 34 (-979) (1047) (68)
    (by decide) (by decide) (by decide) (ARow12571part1) (by decide)
theorem ARow12571 : checkA 12571 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (12571 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow12571part0]
  decide
theorem RRow12371part6 : blocks chiPrefix (fun q => (q : Int)) 12371 12179 413 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12179 413 29 12372 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 12371 12150 12372 (by decide)) (by decide)
theorem RRow12371part5 : blocks chiPrefix (fun q => (q : Int)) 12371 12211 200 = (63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12211 200 32 413 (89) (-26) (63)
    (by decide) (by decide) (by decide) (RRow12371part6) (by decide)
theorem RRow12371part4 : blocks chiPrefix (fun q => (q : Int)) 12371 12243 132 = (-90 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12243 132 32 200 (-153) (63) (-90)
    (by decide) (by decide) (by decide) (RRow12371part5) (by decide)
theorem RRow12371part3 : blocks chiPrefix (fun q => (q : Int)) 12371 12275 97 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12275 97 32 132 (221) (-90) (131)
    (by decide) (by decide) (by decide) (RRow12371part4) (by decide)
theorem RRow12371part2 : blocks chiPrefix (fun q => (q : Int)) 12371 12307 65 = (194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12307 65 32 97 (63) (131) (194)
    (by decide) (by decide) (by decide) (RRow12371part3) (by decide)
theorem RRow12371part1 : blocks chiPrefix (fun q => (q : Int)) 12371 12339 33 = (386 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12339 33 32 65 (192) (194) (386)
    (by decide) (by decide) (by decide) (RRow12371part2) (by decide)
theorem RRow12371part0 : blocks chiPrefix (fun q => (q : Int)) 12371 12371 1 = (13741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12371 12371 1 32 33 (13355) (386) (13741)
    (by decide) (by decide) (by decide) (RRow12371part1) (by decide)
theorem RRow12371 : checkR 12371 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow12371part0]
  decide
theorem ARow12371part6 : blocks rTable aTable 12371 12179 427 = (2890 : Int) := by
  exact blocks_piece rTable aTable 12371 12179 427 28 12372 (2890) (0) (2890)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 12371 12151 12372 (by decide)) (by decide)
theorem ARow12371part5 : blocks rTable aTable 12371 12211 203 = (2225 : Int) := by
  exact blocks_piece rTable aTable 12371 12211 203 32 427 (-665) (2890) (2225)
    (by decide) (by decide) (by decide) (ARow12371part6) (by decide)
theorem ARow12371part4 : blocks rTable aTable 12371 12243 134 = (2060 : Int) := by
  exact blocks_piece rTable aTable 12371 12243 134 32 203 (-165) (2225) (2060)
    (by decide) (by decide) (by decide) (ARow12371part5) (by decide)
theorem ARow12371part3 : blocks rTable aTable 12371 12275 98 = (1544 : Int) := by
  exact blocks_piece rTable aTable 12371 12275 98 32 134 (-516) (2060) (1544)
    (by decide) (by decide) (by decide) (ARow12371part4) (by decide)
theorem ARow12371part2 : blocks rTable aTable 12371 12307 66 = (1092 : Int) := by
  exact blocks_piece rTable aTable 12371 12307 66 32 98 (-452) (1544) (1092)
    (by decide) (by decide) (by decide) (ARow12371part3) (by decide)
theorem ARow12371part1 : blocks rTable aTable 12371 12339 34 = (1071 : Int) := by
  exact blocks_piece rTable aTable 12371 12339 34 32 66 (-21) (1092) (1071)
    (by decide) (by decide) (by decide) (ARow12371part2) (by decide)
theorem ARow12371part0 : blocks rTable aTable 12371 12371 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 12371 12371 2 32 34 (-1035) (1071) (36)
    (by decide) (by decide) (by decide) (ARow12371part1) (by decide)
theorem ARow12371 : checkA 12371 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (12371 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow12371part0]
  decide
theorem RRow12178part6 : blocks chiPrefix (fun q => (q : Int)) 12178 11986 435 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 11986 435 27 12179 (8) (0) (8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 12178 11959 12179 (by decide)) (by decide)
theorem RRow12178part5 : blocks chiPrefix (fun q => (q : Int)) 12178 12018 203 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 12018 203 32 435 (1) (8) (9)
    (by decide) (by decide) (by decide) (RRow12178part6) (by decide)
theorem RRow12178part4 : blocks chiPrefix (fun q => (q : Int)) 12178 12050 133 = (-83 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 12050 133 32 203 (-92) (9) (-83)
    (by decide) (by decide) (by decide) (RRow12178part5) (by decide)
theorem RRow12178part3 : blocks chiPrefix (fun q => (q : Int)) 12178 12082 97 = (134 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 12082 97 32 133 (217) (-83) (134)
    (by decide) (by decide) (by decide) (RRow12178part4) (by decide)
theorem RRow12178part2 : blocks chiPrefix (fun q => (q : Int)) 12178 12114 65 = (196 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 12114 65 32 97 (62) (134) (196)
    (by decide) (by decide) (by decide) (RRow12178part3) (by decide)
theorem RRow12178part1 : blocks chiPrefix (fun q => (q : Int)) 12178 12146 33 = (385 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 12146 33 32 65 (189) (196) (385)
    (by decide) (by decide) (by decide) (RRow12178part2) (by decide)
theorem RRow12178part0 : blocks chiPrefix (fun q => (q : Int)) 12178 12178 1 = (13536 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 12178 12178 1 32 33 (13151) (385) (13536)
    (by decide) (by decide) (by decide) (RRow12178part1) (by decide)
theorem RRow12178 : checkR 12178 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow12178part0]
  decide
theorem ARow12178part6 : blocks rTable aTable 12178 11986 452 = (3142 : Int) := by
  exact blocks_piece rTable aTable 12178 11986 452 26 12179 (3142) (0) (3142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 12178 11960 12179 (by decide)) (by decide)
theorem ARow12178part5 : blocks rTable aTable 12178 12018 207 = (2119 : Int) := by
  exact blocks_piece rTable aTable 12178 12018 207 32 452 (-1023) (3142) (2119)
    (by decide) (by decide) (by decide) (ARow12178part6) (by decide)
theorem ARow12178part4 : blocks rTable aTable 12178 12050 134 = (1998 : Int) := by
  exact blocks_piece rTable aTable 12178 12050 134 32 207 (-121) (2119) (1998)
    (by decide) (by decide) (by decide) (ARow12178part5) (by decide)
theorem ARow12178part3 : blocks rTable aTable 12178 12082 98 = (1544 : Int) := by
  exact blocks_piece rTable aTable 12178 12082 98 32 134 (-454) (1998) (1544)
    (by decide) (by decide) (by decide) (ARow12178part4) (by decide)
theorem ARow12178part2 : blocks rTable aTable 12178 12114 66 = (1118 : Int) := by
  exact blocks_piece rTable aTable 12178 12114 66 32 98 (-426) (1544) (1118)
    (by decide) (by decide) (by decide) (ARow12178part3) (by decide)
theorem ARow12178part1 : blocks rTable aTable 12178 12146 34 = (1023 : Int) := by
  exact blocks_piece rTable aTable 12178 12146 34 32 66 (-95) (1118) (1023)
    (by decide) (by decide) (by decide) (ARow12178part2) (by decide)
theorem ARow12178part0 : blocks rTable aTable 12178 12178 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 12178 12178 2 32 34 (-972) (1023) (51)
    (by decide) (by decide) (by decide) (ARow12178part1) (by decide)
theorem ARow12178 : checkA 12178 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (12178 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow12178part0]
  decide
theorem RHigh03single0 : (List.range' 49 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 15906 && true) = true
  simp only [RRow15906, Bool.true_and]
theorem RHigh03prefix0 : (List.range' 49 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh03single0
theorem RHigh03single1 : (List.range' 50 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 15588 && true) = true
  simp only [RRow15588, Bool.true_and]
theorem RHigh03prefix1 : (List.range' 49 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 1 1 RHigh03prefix0 RHigh03single1
theorem RHigh03single2 : (List.range' 51 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 15282 && true) = true
  simp only [RRow15282, Bool.true_and]
theorem RHigh03prefix2 : (List.range' 49 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 2 1 RHigh03prefix1 RHigh03single2
theorem RHigh03single3 : (List.range' 52 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 14988 && true) = true
  simp only [RRow14988, Bool.true_and]
theorem RHigh03prefix3 : (List.range' 49 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 3 1 RHigh03prefix2 RHigh03single3
theorem RHigh03single4 : (List.range' 53 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 14705 && true) = true
  simp only [RRow14705, Bool.true_and]
theorem RHigh03prefix4 : (List.range' 49 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 4 1 RHigh03prefix3 RHigh03single4
theorem RHigh03single5 : (List.range' 54 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 14433 && true) = true
  simp only [RRow14433, Bool.true_and]
theorem RHigh03prefix5 : (List.range' 49 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 5 1 RHigh03prefix4 RHigh03single5
theorem RHigh03single6 : (List.range' 55 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 14171 && true) = true
  simp only [RRow14171, Bool.true_and]
theorem RHigh03prefix6 : (List.range' 49 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 6 1 RHigh03prefix5 RHigh03single6
theorem RHigh03single7 : (List.range' 56 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 13918 && true) = true
  simp only [RRow13918, Bool.true_and]
theorem RHigh03prefix7 : (List.range' 49 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 7 1 RHigh03prefix6 RHigh03single7
theorem RHigh03single8 : (List.range' 57 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 13673 && true) = true
  simp only [RRow13673, Bool.true_and]
theorem RHigh03prefix8 : (List.range' 49 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 8 1 RHigh03prefix7 RHigh03single8
theorem RHigh03single9 : (List.range' 58 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 13438 && true) = true
  simp only [RRow13438, Bool.true_and]
theorem RHigh03prefix9 : (List.range' 49 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 9 1 RHigh03prefix8 RHigh03single9
theorem RHigh03single10 : (List.range' 59 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 13210 && true) = true
  simp only [RRow13210, Bool.true_and]
theorem RHigh03prefix10 : (List.range' 49 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 10 1 RHigh03prefix9 RHigh03single10
theorem RHigh03single11 : (List.range' 60 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 12990 && true) = true
  simp only [RRow12990, Bool.true_and]
theorem RHigh03prefix11 : (List.range' 49 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 11 1 RHigh03prefix10 RHigh03single11
theorem RHigh03single12 : (List.range' 61 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 12777 && true) = true
  simp only [RRow12777, Bool.true_and]
theorem RHigh03prefix12 : (List.range' 49 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 12 1 RHigh03prefix11 RHigh03single12
theorem RHigh03single13 : (List.range' 62 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 12571 && true) = true
  simp only [RRow12571, Bool.true_and]
theorem RHigh03prefix13 : (List.range' 49 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 13 1 RHigh03prefix12 RHigh03single13
theorem RHigh03single14 : (List.range' 63 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 12371 && true) = true
  simp only [RRow12371, Bool.true_and]
theorem RHigh03prefix14 : (List.range' 49 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 14 1 RHigh03prefix13 RHigh03single14
theorem RHigh03single15 : (List.range' 64 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 12178 && true) = true
  simp only [RRow12178, Bool.true_and]
theorem RHigh03prefix15 : (List.range' 49 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 49 15 1 RHigh03prefix14 RHigh03single15
theorem RHigh03 : (List.range' 49 16).all (fun k => checkR (limit/k)) = true := RHigh03prefix15
theorem AHigh03single0 : (List.range' 49 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 15906 && true) = true
  simp only [ARow15906, Bool.true_and]
theorem AHigh03prefix0 : (List.range' 49 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh03single0
theorem AHigh03single1 : (List.range' 50 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 15588 && true) = true
  simp only [ARow15588, Bool.true_and]
theorem AHigh03prefix1 : (List.range' 49 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 1 1 AHigh03prefix0 AHigh03single1
theorem AHigh03single2 : (List.range' 51 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 15282 && true) = true
  simp only [ARow15282, Bool.true_and]
theorem AHigh03prefix2 : (List.range' 49 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 2 1 AHigh03prefix1 AHigh03single2
theorem AHigh03single3 : (List.range' 52 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 14988 && true) = true
  simp only [ARow14988, Bool.true_and]
theorem AHigh03prefix3 : (List.range' 49 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 3 1 AHigh03prefix2 AHigh03single3
theorem AHigh03single4 : (List.range' 53 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 14705 && true) = true
  simp only [ARow14705, Bool.true_and]
theorem AHigh03prefix4 : (List.range' 49 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 4 1 AHigh03prefix3 AHigh03single4
theorem AHigh03single5 : (List.range' 54 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 14433 && true) = true
  simp only [ARow14433, Bool.true_and]
theorem AHigh03prefix5 : (List.range' 49 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 5 1 AHigh03prefix4 AHigh03single5
theorem AHigh03single6 : (List.range' 55 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 14171 && true) = true
  simp only [ARow14171, Bool.true_and]
theorem AHigh03prefix6 : (List.range' 49 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 6 1 AHigh03prefix5 AHigh03single6
theorem AHigh03single7 : (List.range' 56 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 13918 && true) = true
  simp only [ARow13918, Bool.true_and]
theorem AHigh03prefix7 : (List.range' 49 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 7 1 AHigh03prefix6 AHigh03single7
theorem AHigh03single8 : (List.range' 57 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 13673 && true) = true
  simp only [ARow13673, Bool.true_and]
theorem AHigh03prefix8 : (List.range' 49 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 8 1 AHigh03prefix7 AHigh03single8
theorem AHigh03single9 : (List.range' 58 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 13438 && true) = true
  simp only [ARow13438, Bool.true_and]
theorem AHigh03prefix9 : (List.range' 49 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 9 1 AHigh03prefix8 AHigh03single9
theorem AHigh03single10 : (List.range' 59 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 13210 && true) = true
  simp only [ARow13210, Bool.true_and]
theorem AHigh03prefix10 : (List.range' 49 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 10 1 AHigh03prefix9 AHigh03single10
theorem AHigh03single11 : (List.range' 60 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 12990 && true) = true
  simp only [ARow12990, Bool.true_and]
theorem AHigh03prefix11 : (List.range' 49 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 11 1 AHigh03prefix10 AHigh03single11
theorem AHigh03single12 : (List.range' 61 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 12777 && true) = true
  simp only [ARow12777, Bool.true_and]
theorem AHigh03prefix12 : (List.range' 49 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 12 1 AHigh03prefix11 AHigh03single12
theorem AHigh03single13 : (List.range' 62 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 12571 && true) = true
  simp only [ARow12571, Bool.true_and]
theorem AHigh03prefix13 : (List.range' 49 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 13 1 AHigh03prefix12 AHigh03single13
theorem AHigh03single14 : (List.range' 63 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 12371 && true) = true
  simp only [ARow12371, Bool.true_and]
theorem AHigh03prefix14 : (List.range' 49 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 14 1 AHigh03prefix13 AHigh03single14
theorem AHigh03single15 : (List.range' 64 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 12178 && true) = true
  simp only [ARow12178, Bool.true_and]
theorem AHigh03prefix15 : (List.range' 49 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 49 15 1 AHigh03prefix14 AHigh03single15
theorem AHigh03 : (List.range' 49 16).all (fun k => checkA (limit/k)) = true := AHigh03prefix15
end SunIdealNumeric

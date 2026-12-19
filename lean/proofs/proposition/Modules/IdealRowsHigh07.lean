import IdealNumericParts
namespace SunIdealNumeric
theorem RRow6897part5 : blocks chiPrefix (fun q => (q : Int)) 6897 6737 1150 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6897 6737 1150 5 6898 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6897 6732 6898 (by decide)) (by decide)
theorem RRow6897part4 : blocks chiPrefix (fun q => (q : Int)) 6897 6769 182 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6897 6769 182 32 1150 (-2) (2) (0)
    (by decide) (by decide) (by decide) (RRow6897part5) (by decide)
theorem RRow6897part3 : blocks chiPrefix (fun q => (q : Int)) 6897 6801 99 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6897 6801 99 32 182 (1) (0) (1)
    (by decide) (by decide) (by decide) (RRow6897part4) (by decide)
theorem RRow6897part2 : blocks chiPrefix (fun q => (q : Int)) 6897 6833 65 = (107 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6897 6833 65 32 99 (106) (1) (107)
    (by decide) (by decide) (by decide) (RRow6897part3) (by decide)
theorem RRow6897part1 : blocks chiPrefix (fun q => (q : Int)) 6897 6865 33 = (215 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6897 6865 33 32 65 (108) (107) (215)
    (by decide) (by decide) (by decide) (RRow6897part2) (by decide)
theorem RRow6897part0 : blocks chiPrefix (fun q => (q : Int)) 6897 6897 1 = (7663 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6897 6897 1 32 33 (7448) (215) (7663)
    (by decide) (by decide) (by decide) (RRow6897part1) (by decide)
theorem RRow6897 : checkR 6897 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6897part0]
  decide
theorem ARow6897part5 : blocks rTable aTable 6897 6737 1380 = (2193 : Int) := by
  exact blocks_piece rTable aTable 6897 6737 1380 4 6898 (2193) (0) (2193)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6897 6733 6898 (by decide)) (by decide)
theorem ARow6897part4 : blocks rTable aTable 6897 6769 187 = (1276 : Int) := by
  exact blocks_piece rTable aTable 6897 6769 187 32 1380 (-917) (2193) (1276)
    (by decide) (by decide) (by decide) (ARow6897part5) (by decide)
theorem ARow6897part3 : blocks rTable aTable 6897 6801 100 = (1263 : Int) := by
  exact blocks_piece rTable aTable 6897 6801 100 32 187 (-13) (1276) (1263)
    (by decide) (by decide) (by decide) (ARow6897part4) (by decide)
theorem ARow6897part2 : blocks rTable aTable 6897 6833 66 = (1066 : Int) := by
  exact blocks_piece rTable aTable 6897 6833 66 32 100 (-197) (1263) (1066)
    (by decide) (by decide) (by decide) (ARow6897part3) (by decide)
theorem ARow6897part1 : blocks rTable aTable 6897 6865 34 = (637 : Int) := by
  exact blocks_piece rTable aTable 6897 6865 34 32 66 (-429) (1066) (637)
    (by decide) (by decide) (by decide) (ARow6897part2) (by decide)
theorem ARow6897part0 : blocks rTable aTable 6897 6897 2 = (114 : Int) := by
  exact blocks_piece rTable aTable 6897 6897 2 32 34 (-523) (637) (114)
    (by decide) (by decide) (by decide) (ARow6897part1) (by decide)
theorem ARow6897 : checkA 6897 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6897 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6897part0]
  decide
theorem RRow6836part5 : blocks chiPrefix (fun q => (q : Int)) 6836 6676 1368 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6836 6676 1368 4 6837 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6836 6672 6837 (by decide)) (by decide)
theorem RRow6836part4 : blocks chiPrefix (fun q => (q : Int)) 6836 6708 185 = (40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6836 6708 185 32 1368 (35) (5) (40)
    (by decide) (by decide) (by decide) (RRow6836part5) (by decide)
theorem RRow6836part3 : blocks chiPrefix (fun q => (q : Int)) 6836 6740 100 = (-63 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6836 6740 100 32 185 (-103) (40) (-63)
    (by decide) (by decide) (by decide) (RRow6836part4) (by decide)
theorem RRow6836part2 : blocks chiPrefix (fun q => (q : Int)) 6836 6772 65 = (113 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6836 6772 65 32 100 (176) (-63) (113)
    (by decide) (by decide) (by decide) (RRow6836part3) (by decide)
theorem RRow6836part1 : blocks chiPrefix (fun q => (q : Int)) 6836 6804 33 = (219 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6836 6804 33 32 65 (106) (113) (219)
    (by decide) (by decide) (by decide) (RRow6836part2) (by decide)
theorem RRow6836part0 : blocks chiPrefix (fun q => (q : Int)) 6836 6836 1 = (7600 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6836 6836 1 32 33 (7381) (219) (7600)
    (by decide) (by decide) (by decide) (RRow6836part1) (by decide)
theorem RRow6836 : checkR 6836 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6836part0]
  decide
theorem ARow6836part5 : blocks rTable aTable 6836 6676 1710 = (2531 : Int) := by
  exact blocks_piece rTable aTable 6836 6676 1710 3 6837 (2531) (0) (2531)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6836 6673 6837 (by decide)) (by decide)
theorem ARow6836part4 : blocks rTable aTable 6836 6708 190 = (1277 : Int) := by
  exact blocks_piece rTable aTable 6836 6708 190 32 1710 (-1254) (2531) (1277)
    (by decide) (by decide) (by decide) (ARow6836part5) (by decide)
theorem ARow6836part3 : blocks rTable aTable 6836 6740 101 = (1251 : Int) := by
  exact blocks_piece rTable aTable 6836 6740 101 32 190 (-26) (1277) (1251)
    (by decide) (by decide) (by decide) (ARow6836part4) (by decide)
theorem ARow6836part2 : blocks rTable aTable 6836 6772 66 = (1055 : Int) := by
  exact blocks_piece rTable aTable 6836 6772 66 32 101 (-196) (1251) (1055)
    (by decide) (by decide) (by decide) (ARow6836part3) (by decide)
theorem ARow6836part1 : blocks rTable aTable 6836 6804 34 = (618 : Int) := by
  exact blocks_piece rTable aTable 6836 6804 34 32 66 (-437) (1055) (618)
    (by decide) (by decide) (by decide) (ARow6836part2) (by decide)
theorem ARow6836part0 : blocks rTable aTable 6836 6836 2 = (115 : Int) := by
  exact blocks_piece rTable aTable 6836 6836 2 32 34 (-503) (618) (115)
    (by decide) (by decide) (by decide) (ARow6836part1) (by decide)
theorem ARow6836 : checkA 6836 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6836 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6836part0]
  decide
theorem RRow6777part5 : blocks chiPrefix (fun q => (q : Int)) 6777 6617 1695 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6777 6617 1695 3 6778 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6777 6614 6778 (by decide)) (by decide)
theorem RRow6777part4 : blocks chiPrefix (fun q => (q : Int)) 6777 6649 189 = (-31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6777 6649 189 32 1695 (-33) (2) (-31)
    (by decide) (by decide) (by decide) (RRow6777part5) (by decide)
theorem RRow6777part3 : blocks chiPrefix (fun q => (q : Int)) 6777 6681 100 = (-64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6777 6681 100 32 189 (-33) (-31) (-64)
    (by decide) (by decide) (by decide) (RRow6777part4) (by decide)
theorem RRow6777part2 : blocks chiPrefix (fun q => (q : Int)) 6777 6713 65 = (109 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6777 6713 65 32 100 (173) (-64) (109)
    (by decide) (by decide) (by decide) (RRow6777part3) (by decide)
theorem RRow6777part1 : blocks chiPrefix (fun q => (q : Int)) 6777 6745 33 = (213 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6777 6745 33 32 65 (104) (109) (213)
    (by decide) (by decide) (by decide) (RRow6777part2) (by decide)
theorem RRow6777part0 : blocks chiPrefix (fun q => (q : Int)) 6777 6777 1 = (7532 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6777 6777 1 32 33 (7319) (213) (7532)
    (by decide) (by decide) (by decide) (RRow6777part1) (by decide)
theorem RRow6777 : checkR 6777 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6777part0]
  decide
theorem ARow6777part5 : blocks rTable aTable 6777 6617 2260 = (3763 : Int) := by
  exact blocks_piece rTable aTable 6777 6617 2260 2 6778 (3763) (0) (3763)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6777 6615 6778 (by decide)) (by decide)
theorem ARow6777part4 : blocks rTable aTable 6777 6649 194 = (1277 : Int) := by
  exact blocks_piece rTable aTable 6777 6649 194 32 2260 (-2486) (3763) (1277)
    (by decide) (by decide) (by decide) (ARow6777part5) (by decide)
theorem ARow6777part3 : blocks rTable aTable 6777 6681 102 = (1239 : Int) := by
  exact blocks_piece rTable aTable 6777 6681 102 32 194 (-38) (1277) (1239)
    (by decide) (by decide) (by decide) (ARow6777part4) (by decide)
theorem ARow6777part2 : blocks rTable aTable 6777 6713 66 = (1055 : Int) := by
  exact blocks_piece rTable aTable 6777 6713 66 32 102 (-184) (1239) (1055)
    (by decide) (by decide) (by decide) (ARow6777part3) (by decide)
theorem ARow6777part1 : blocks rTable aTable 6777 6745 34 = (600 : Int) := by
  exact blocks_piece rTable aTable 6777 6745 34 32 66 (-455) (1055) (600)
    (by decide) (by decide) (by decide) (ARow6777part2) (by decide)
theorem ARow6777part0 : blocks rTable aTable 6777 6777 2 = (131 : Int) := by
  exact blocks_piece rTable aTable 6777 6777 2 32 34 (-469) (600) (131)
    (by decide) (by decide) (by decide) (ARow6777part1) (by decide)
theorem ARow6777 : checkA 6777 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6777 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6777part0]
  decide
theorem RRow6719part5 : blocks chiPrefix (fun q => (q : Int)) 6719 6559 2240 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6719 6559 2240 2 6720 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6719 6557 6720 (by decide)) (by decide)
theorem RRow6719part4 : blocks chiPrefix (fun q => (q : Int)) 6719 6591 192 = (20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6719 6591 192 32 2240 (20) (0) (20)
    (by decide) (by decide) (by decide) (RRow6719part5) (by decide)
theorem RRow6719part3 : blocks chiPrefix (fun q => (q : Int)) 6719 6623 101 = (-81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6719 6623 101 32 192 (-101) (20) (-81)
    (by decide) (by decide) (by decide) (RRow6719part4) (by decide)
theorem RRow6719part2 : blocks chiPrefix (fun q => (q : Int)) 6719 6655 65 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6719 6655 65 32 101 (169) (-81) (88)
    (by decide) (by decide) (by decide) (RRow6719part3) (by decide)
theorem RRow6719part1 : blocks chiPrefix (fun q => (q : Int)) 6719 6687 33 = (191 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6719 6687 33 32 65 (103) (88) (191)
    (by decide) (by decide) (by decide) (RRow6719part2) (by decide)
theorem RRow6719part0 : blocks chiPrefix (fun q => (q : Int)) 6719 6719 1 = (7446 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6719 6719 1 32 33 (7255) (191) (7446)
    (by decide) (by decide) (by decide) (RRow6719part1) (by decide)
theorem RRow6719 : checkR 6719 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6719part0]
  decide
theorem ARow6719part5 : blocks rTable aTable 6719 6559 3360 = (3731 : Int) := by
  exact blocks_piece rTable aTable 6719 6559 3360 1 6720 (3731) (0) (3731)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6719 6558 6720 (by decide)) (by decide)
theorem ARow6719part4 : blocks rTable aTable 6719 6591 198 = (1277 : Int) := by
  exact blocks_piece rTable aTable 6719 6591 198 32 3360 (-2454) (3731) (1277)
    (by decide) (by decide) (by decide) (ARow6719part5) (by decide)
theorem ARow6719part3 : blocks rTable aTable 6719 6623 102 = (1222 : Int) := by
  exact blocks_piece rTable aTable 6719 6623 102 32 198 (-55) (1277) (1222)
    (by decide) (by decide) (by decide) (ARow6719part4) (by decide)
theorem ARow6719part2 : blocks rTable aTable 6719 6655 66 = (1082 : Int) := by
  exact blocks_piece rTable aTable 6719 6655 66 32 102 (-140) (1222) (1082)
    (by decide) (by decide) (by decide) (ARow6719part3) (by decide)
theorem ARow6719part1 : blocks rTable aTable 6719 6687 34 = (591 : Int) := by
  exact blocks_piece rTable aTable 6719 6687 34 32 66 (-491) (1082) (591)
    (by decide) (by decide) (by decide) (ARow6719part2) (by decide)
theorem ARow6719part0 : blocks rTable aTable 6719 6719 2 = (151 : Int) := by
  exact blocks_piece rTable aTable 6719 6719 2 32 34 (-440) (591) (151)
    (by decide) (by decide) (by decide) (ARow6719part1) (by decide)
theorem ARow6719 : checkA 6719 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6719 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6719part0]
  decide
theorem RRow6661part5 : blocks chiPrefix (fun q => (q : Int)) 6661 6501 2221 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6661 6501 2221 2 6662 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6661 6499 6662 (by decide)) (by decide)
theorem RRow6661part4 : blocks chiPrefix (fun q => (q : Int)) 6661 6533 191 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6661 6533 191 32 2221 (2) (-2) (0)
    (by decide) (by decide) (by decide) (RRow6661part5) (by decide)
theorem RRow6661part3 : blocks chiPrefix (fun q => (q : Int)) 6661 6565 100 = (-68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6661 6565 100 32 191 (-68) (0) (-68)
    (by decide) (by decide) (by decide) (RRow6661part4) (by decide)
theorem RRow6661part2 : blocks chiPrefix (fun q => (q : Int)) 6661 6597 65 = (102 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6661 6597 65 32 100 (170) (-68) (102)
    (by decide) (by decide) (by decide) (RRow6661part3) (by decide)
theorem RRow6661part1 : blocks chiPrefix (fun q => (q : Int)) 6661 6629 33 = (203 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6661 6629 33 32 65 (101) (102) (203)
    (by decide) (by decide) (by decide) (RRow6661part2) (by decide)
theorem RRow6661part0 : blocks chiPrefix (fun q => (q : Int)) 6661 6661 1 = (7394 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6661 6661 1 32 33 (7191) (203) (7394)
    (by decide) (by decide) (by decide) (RRow6661part1) (by decide)
theorem RRow6661 : checkR 6661 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6661part0]
  decide
theorem ARow6661part5 : blocks rTable aTable 6661 6501 3331 = (3699 : Int) := by
  exact blocks_piece rTable aTable 6661 6501 3331 1 6662 (3699) (0) (3699)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6661 6500 6662 (by decide)) (by decide)
theorem ARow6661part4 : blocks rTable aTable 6661 6533 196 = (1266 : Int) := by
  exact blocks_piece rTable aTable 6661 6533 196 32 3331 (-2433) (3699) (1266)
    (by decide) (by decide) (by decide) (ARow6661part5) (by decide)
theorem ARow6661part3 : blocks rTable aTable 6661 6565 101 = (1220 : Int) := by
  exact blocks_piece rTable aTable 6661 6565 101 32 196 (-46) (1266) (1220)
    (by decide) (by decide) (by decide) (ARow6661part4) (by decide)
theorem ARow6661part2 : blocks rTable aTable 6661 6597 66 = (1084 : Int) := by
  exact blocks_piece rTable aTable 6661 6597 66 32 101 (-136) (1220) (1084)
    (by decide) (by decide) (by decide) (ARow6661part3) (by decide)
theorem ARow6661part1 : blocks rTable aTable 6661 6629 34 = (613 : Int) := by
  exact blocks_piece rTable aTable 6661 6629 34 32 66 (-471) (1084) (613)
    (by decide) (by decide) (by decide) (ARow6661part2) (by decide)
theorem ARow6661part0 : blocks rTable aTable 6661 6661 2 = (147 : Int) := by
  exact blocks_piece rTable aTable 6661 6661 2 32 34 (-466) (613) (147)
    (by decide) (by decide) (by decide) (ARow6661part1) (by decide)
theorem ARow6661 : checkA 6661 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6661 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6661part0]
  decide
theorem RRow6605part5 : blocks chiPrefix (fun q => (q : Int)) 6605 6445 3303 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6605 6445 3303 1 6606 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6605 6444 6606 (by decide)) (by decide)
theorem RRow6605part4 : blocks chiPrefix (fun q => (q : Int)) 6605 6477 195 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6605 6477 195 32 3303 (6) (0) (6)
    (by decide) (by decide) (by decide) (RRow6605part5) (by decide)
theorem RRow6605part3 : blocks chiPrefix (fun q => (q : Int)) 6605 6509 101 = (-60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6605 6509 101 32 195 (-66) (6) (-60)
    (by decide) (by decide) (by decide) (RRow6605part4) (by decide)
theorem RRow6605part2 : blocks chiPrefix (fun q => (q : Int)) 6605 6541 65 = (109 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6605 6541 65 32 101 (169) (-60) (109)
    (by decide) (by decide) (by decide) (RRow6605part3) (by decide)
theorem RRow6605part1 : blocks chiPrefix (fun q => (q : Int)) 6605 6573 33 = (211 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6605 6573 33 32 65 (102) (109) (211)
    (by decide) (by decide) (by decide) (RRow6605part2) (by decide)
theorem RRow6605part0 : blocks chiPrefix (fun q => (q : Int)) 6605 6605 1 = (7340 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6605 6605 1 32 33 (7129) (211) (7340)
    (by decide) (by decide) (by decide) (RRow6605part1) (by decide)
theorem RRow6605 : checkR 6605 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6605part0]
  decide
theorem ARow6605part4 : blocks rTable aTable 6605 6477 201 = (1300 : Int) := by
  exact blocks_piece rTable aTable 6605 6477 201 32 6606 (1300) (0) (1300)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6605 6445 6606 (by decide)) (by decide)
theorem ARow6605part3 : blocks rTable aTable 6605 6509 102 = (1208 : Int) := by
  exact blocks_piece rTable aTable 6605 6509 102 32 201 (-92) (1300) (1208)
    (by decide) (by decide) (by decide) (ARow6605part4) (by decide)
theorem ARow6605part2 : blocks rTable aTable 6605 6541 66 = (1076 : Int) := by
  exact blocks_piece rTable aTable 6605 6541 66 32 102 (-132) (1208) (1076)
    (by decide) (by decide) (by decide) (ARow6605part3) (by decide)
theorem ARow6605part1 : blocks rTable aTable 6605 6573 34 = (599 : Int) := by
  exact blocks_piece rTable aTable 6605 6573 34 32 66 (-477) (1076) (599)
    (by decide) (by decide) (by decide) (ARow6605part2) (by decide)
theorem ARow6605part0 : blocks rTable aTable 6605 6605 2 = (177 : Int) := by
  exact blocks_piece rTable aTable 6605 6605 2 32 34 (-422) (599) (177)
    (by decide) (by decide) (by decide) (ARow6605part1) (by decide)
theorem ARow6605 : checkA 6605 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6605 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6605part0]
  decide
theorem RRow6549part4 : blocks chiPrefix (fun q => (q : Int)) 6549 6421 199 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6549 6421 199 32 6550 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6549 6389 6550 (by decide)) (by decide)
theorem RRow6549part3 : blocks chiPrefix (fun q => (q : Int)) 6549 6453 101 = (-64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6549 6453 101 32 199 (-65) (1) (-64)
    (by decide) (by decide) (by decide) (RRow6549part4) (by decide)
theorem RRow6549part2 : blocks chiPrefix (fun q => (q : Int)) 6549 6485 65 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6549 6485 65 32 101 (165) (-64) (101)
    (by decide) (by decide) (by decide) (RRow6549part3) (by decide)
theorem RRow6549part1 : blocks chiPrefix (fun q => (q : Int)) 6549 6517 33 = (203 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6549 6517 33 32 65 (102) (101) (203)
    (by decide) (by decide) (by decide) (RRow6549part2) (by decide)
theorem RRow6549part0 : blocks chiPrefix (fun q => (q : Int)) 6549 6549 1 = (7275 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6549 6549 1 32 33 (7072) (203) (7275)
    (by decide) (by decide) (by decide) (RRow6549part1) (by decide)
theorem RRow6549 : checkR 6549 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6549part0]
  decide
theorem ARow6549part4 : blocks rTable aTable 6549 6421 205 = (1382 : Int) := by
  exact blocks_piece rTable aTable 6549 6421 205 31 6550 (1382) (0) (1382)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6549 6390 6550 (by decide)) (by decide)
theorem ARow6549part3 : blocks rTable aTable 6549 6453 103 = (1186 : Int) := by
  exact blocks_piece rTable aTable 6549 6453 103 32 205 (-196) (1382) (1186)
    (by decide) (by decide) (by decide) (ARow6549part4) (by decide)
theorem ARow6549part2 : blocks rTable aTable 6549 6485 66 = (1057 : Int) := by
  exact blocks_piece rTable aTable 6549 6485 66 32 103 (-129) (1186) (1057)
    (by decide) (by decide) (by decide) (ARow6549part3) (by decide)
theorem ARow6549part1 : blocks rTable aTable 6549 6517 34 = (580 : Int) := by
  exact blocks_piece rTable aTable 6549 6517 34 32 66 (-477) (1057) (580)
    (by decide) (by decide) (by decide) (ARow6549part2) (by decide)
theorem ARow6549part0 : blocks rTable aTable 6549 6549 2 = (193 : Int) := by
  exact blocks_piece rTable aTable 6549 6549 2 32 34 (-387) (580) (193)
    (by decide) (by decide) (by decide) (ARow6549part1) (by decide)
theorem ARow6549 : checkA 6549 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6549 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6549part0]
  decide
theorem RRow6495part4 : blocks chiPrefix (fun q => (q : Int)) 6495 6367 197 = (-38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6495 6367 197 32 6496 (-38) (0) (-38)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6495 6335 6496 (by decide)) (by decide)
theorem RRow6495part3 : blocks chiPrefix (fun q => (q : Int)) 6495 6399 100 = (-73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6495 6399 100 32 197 (-35) (-38) (-73)
    (by decide) (by decide) (by decide) (RRow6495part4) (by decide)
theorem RRow6495part2 : blocks chiPrefix (fun q => (q : Int)) 6495 6431 65 = (90 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6495 6431 65 32 100 (163) (-73) (90)
    (by decide) (by decide) (by decide) (RRow6495part3) (by decide)
theorem RRow6495part1 : blocks chiPrefix (fun q => (q : Int)) 6495 6463 33 = (190 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6495 6463 33 32 65 (100) (90) (190)
    (by decide) (by decide) (by decide) (RRow6495part2) (by decide)
theorem RRow6495part0 : blocks chiPrefix (fun q => (q : Int)) 6495 6495 1 = (7202 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6495 6495 1 32 33 (7012) (190) (7202)
    (by decide) (by decide) (by decide) (RRow6495part1) (by decide)
theorem RRow6495 : checkR 6495 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6495part0]
  decide
theorem ARow6495part4 : blocks rTable aTable 6495 6367 203 = (1360 : Int) := by
  exact blocks_piece rTable aTable 6495 6367 203 31 6496 (1360) (0) (1360)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6495 6336 6496 (by decide)) (by decide)
theorem ARow6495part3 : blocks rTable aTable 6495 6399 102 = (1148 : Int) := by
  exact blocks_piece rTable aTable 6495 6399 102 32 203 (-212) (1360) (1148)
    (by decide) (by decide) (by decide) (ARow6495part4) (by decide)
theorem ARow6495part2 : blocks rTable aTable 6495 6431 66 = (1063 : Int) := by
  exact blocks_piece rTable aTable 6495 6431 66 32 102 (-85) (1148) (1063)
    (by decide) (by decide) (by decide) (ARow6495part3) (by decide)
theorem ARow6495part1 : blocks rTable aTable 6495 6463 34 = (610 : Int) := by
  exact blocks_piece rTable aTable 6495 6463 34 32 66 (-453) (1063) (610)
    (by decide) (by decide) (by decide) (ARow6495part2) (by decide)
theorem ARow6495part0 : blocks rTable aTable 6495 6495 2 = (204 : Int) := by
  exact blocks_piece rTable aTable 6495 6495 2 32 34 (-406) (610) (204)
    (by decide) (by decide) (by decide) (ARow6495part1) (by decide)
theorem ARow6495 : checkA 6495 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6495 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6495part0]
  decide
theorem RRow6441part4 : blocks chiPrefix (fun q => (q : Int)) 6441 6313 202 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6441 6313 202 31 6442 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6441 6282 6442 (by decide)) (by decide)
theorem RRow6441part3 : blocks chiPrefix (fun q => (q : Int)) 6441 6345 101 = (-62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6441 6345 101 32 202 (-63) (1) (-62)
    (by decide) (by decide) (by decide) (RRow6441part4) (by decide)
theorem RRow6441part2 : blocks chiPrefix (fun q => (q : Int)) 6441 6377 65 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6441 6377 65 32 101 (165) (-62) (103)
    (by decide) (by decide) (by decide) (RRow6441part3) (by decide)
theorem RRow6441part1 : blocks chiPrefix (fun q => (q : Int)) 6441 6409 33 = (203 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6441 6409 33 32 65 (100) (103) (203)
    (by decide) (by decide) (by decide) (RRow6441part2) (by decide)
theorem RRow6441part0 : blocks chiPrefix (fun q => (q : Int)) 6441 6441 1 = (7156 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6441 6441 1 32 33 (6953) (203) (7156)
    (by decide) (by decide) (by decide) (RRow6441part1) (by decide)
theorem RRow6441 : checkR 6441 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6441part0]
  decide
theorem ARow6441part4 : blocks rTable aTable 6441 6313 208 = (1386 : Int) := by
  exact blocks_piece rTable aTable 6441 6313 208 30 6442 (1386) (0) (1386)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6441 6283 6442 (by decide)) (by decide)
theorem ARow6441part3 : blocks rTable aTable 6441 6345 103 = (1124 : Int) := by
  exact blocks_piece rTable aTable 6441 6345 103 32 208 (-262) (1386) (1124)
    (by decide) (by decide) (by decide) (ARow6441part4) (by decide)
theorem ARow6441part2 : blocks rTable aTable 6441 6377 66 = (1047 : Int) := by
  exact blocks_piece rTable aTable 6441 6377 66 32 103 (-77) (1124) (1047)
    (by decide) (by decide) (by decide) (ARow6441part3) (by decide)
theorem ARow6441part1 : blocks rTable aTable 6441 6409 34 = (592 : Int) := by
  exact blocks_piece rTable aTable 6441 6409 34 32 66 (-455) (1047) (592)
    (by decide) (by decide) (by decide) (ARow6441part2) (by decide)
theorem ARow6441part0 : blocks rTable aTable 6441 6441 2 = (206 : Int) := by
  exact blocks_piece rTable aTable 6441 6441 2 32 34 (-386) (592) (206)
    (by decide) (by decide) (by decide) (ARow6441part1) (by decide)
theorem ARow6441 : checkA 6441 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6441 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6441part0]
  decide
theorem RRow6388part4 : blocks chiPrefix (fun q => (q : Int)) 6388 6260 207 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6388 6260 207 30 6389 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6388 6230 6389 (by decide)) (by decide)
theorem RRow6388part3 : blocks chiPrefix (fun q => (q : Int)) 6388 6292 102 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6388 6292 102 32 207 (-3) (-1) (-4)
    (by decide) (by decide) (by decide) (RRow6388part4) (by decide)
theorem RRow6388part2 : blocks chiPrefix (fun q => (q : Int)) 6388 6324 65 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6388 6324 65 32 102 (100) (-4) (96)
    (by decide) (by decide) (by decide) (RRow6388part3) (by decide)
theorem RRow6388part1 : blocks chiPrefix (fun q => (q : Int)) 6388 6356 33 = (197 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6388 6356 33 32 65 (101) (96) (197)
    (by decide) (by decide) (by decide) (RRow6388part2) (by decide)
theorem RRow6388part0 : blocks chiPrefix (fun q => (q : Int)) 6388 6388 1 = (7093 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6388 6388 1 32 33 (6896) (197) (7093)
    (by decide) (by decide) (by decide) (RRow6388part1) (by decide)
theorem RRow6388 : checkR 6388 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6388part0]
  decide
theorem ARow6388part4 : blocks rTable aTable 6388 6260 213 = (1430 : Int) := by
  exact blocks_piece rTable aTable 6388 6260 213 29 6389 (1430) (0) (1430)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6388 6231 6389 (by decide)) (by decide)
theorem ARow6388part3 : blocks rTable aTable 6388 6292 104 = (1110 : Int) := by
  exact blocks_piece rTable aTable 6388 6292 104 32 213 (-320) (1430) (1110)
    (by decide) (by decide) (by decide) (ARow6388part4) (by decide)
theorem ARow6388part2 : blocks rTable aTable 6388 6324 66 = (1060 : Int) := by
  exact blocks_piece rTable aTable 6388 6324 66 32 104 (-50) (1110) (1060)
    (by decide) (by decide) (by decide) (ARow6388part3) (by decide)
theorem ARow6388part1 : blocks rTable aTable 6388 6356 34 = (605 : Int) := by
  exact blocks_piece rTable aTable 6388 6356 34 32 66 (-455) (1060) (605)
    (by decide) (by decide) (by decide) (ARow6388part2) (by decide)
theorem ARow6388part0 : blocks rTable aTable 6388 6388 2 = (215 : Int) := by
  exact blocks_piece rTable aTable 6388 6388 2 32 34 (-390) (605) (215)
    (by decide) (by decide) (by decide) (ARow6388part1) (by decide)
theorem ARow6388 : checkA 6388 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6388 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6388part0]
  decide
theorem RRow6336part4 : blocks chiPrefix (fun q => (q : Int)) 6336 6208 205 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6336 6208 205 30 6337 (-35) (0) (-35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6336 6178 6337 (by decide)) (by decide)
theorem RRow6336part3 : blocks chiPrefix (fun q => (q : Int)) 6336 6240 101 = (-65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6336 6240 101 32 205 (-30) (-35) (-65)
    (by decide) (by decide) (by decide) (RRow6336part4) (by decide)
theorem RRow6336part2 : blocks chiPrefix (fun q => (q : Int)) 6336 6272 65 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6336 6272 65 32 101 (162) (-65) (97)
    (by decide) (by decide) (by decide) (RRow6336part3) (by decide)
theorem RRow6336part1 : blocks chiPrefix (fun q => (q : Int)) 6336 6304 33 = (198 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6336 6304 33 32 65 (101) (97) (198)
    (by decide) (by decide) (by decide) (RRow6336part2) (by decide)
theorem RRow6336part0 : blocks chiPrefix (fun q => (q : Int)) 6336 6336 1 = (7039 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6336 6336 1 32 33 (6841) (198) (7039)
    (by decide) (by decide) (by decide) (RRow6336part1) (by decide)
theorem RRow6336 : checkR 6336 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6336part0]
  decide
theorem ARow6336part4 : blocks rTable aTable 6336 6208 212 = (1450 : Int) := by
  exact blocks_piece rTable aTable 6336 6208 212 29 6337 (1450) (0) (1450)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6336 6179 6337 (by decide)) (by decide)
theorem ARow6336part3 : blocks rTable aTable 6336 6240 103 = (1102 : Int) := by
  exact blocks_piece rTable aTable 6336 6240 103 32 212 (-348) (1450) (1102)
    (by decide) (by decide) (by decide) (ARow6336part4) (by decide)
theorem ARow6336part2 : blocks rTable aTable 6336 6272 66 = (1052 : Int) := by
  exact blocks_piece rTable aTable 6336 6272 66 32 103 (-50) (1102) (1052)
    (by decide) (by decide) (by decide) (ARow6336part3) (by decide)
theorem ARow6336part1 : blocks rTable aTable 6336 6304 34 = (577 : Int) := by
  exact blocks_piece rTable aTable 6336 6304 34 32 66 (-475) (1052) (577)
    (by decide) (by decide) (by decide) (ARow6336part2) (by decide)
theorem ARow6336part0 : blocks rTable aTable 6336 6336 2 = (237 : Int) := by
  exact blocks_piece rTable aTable 6336 6336 2 32 34 (-340) (577) (237)
    (by decide) (by decide) (by decide) (ARow6336part1) (by decide)
theorem ARow6336 : checkA 6336 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6336 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6336part0]
  decide
theorem RRow6285part4 : blocks chiPrefix (fun q => (q : Int)) 6285 6157 210 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6285 6157 210 29 6286 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6285 6128 6286 (by decide)) (by decide)
theorem RRow6285part3 : blocks chiPrefix (fun q => (q : Int)) 6285 6189 102 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6285 6189 102 32 210 (-1) (1) (0)
    (by decide) (by decide) (by decide) (RRow6285part4) (by decide)
theorem RRow6285part2 : blocks chiPrefix (fun q => (q : Int)) 6285 6221 65 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6285 6221 65 32 102 (97) (0) (97)
    (by decide) (by decide) (by decide) (RRow6285part3) (by decide)
theorem RRow6285part1 : blocks chiPrefix (fun q => (q : Int)) 6285 6253 33 = (196 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6285 6253 33 32 65 (99) (97) (196)
    (by decide) (by decide) (by decide) (RRow6285part2) (by decide)
theorem RRow6285part0 : blocks chiPrefix (fun q => (q : Int)) 6285 6285 1 = (6981 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6285 6285 1 32 33 (6785) (196) (6981)
    (by decide) (by decide) (by decide) (RRow6285part1) (by decide)
theorem RRow6285 : checkR 6285 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6285part0]
  decide
theorem ARow6285part4 : blocks rTable aTable 6285 6157 217 = (1476 : Int) := by
  exact blocks_piece rTable aTable 6285 6157 217 28 6286 (1476) (0) (1476)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6285 6129 6286 (by decide)) (by decide)
theorem ARow6285part3 : blocks rTable aTable 6285 6189 104 = (1098 : Int) := by
  exact blocks_piece rTable aTable 6285 6189 104 32 217 (-378) (1476) (1098)
    (by decide) (by decide) (by decide) (ARow6285part4) (by decide)
theorem ARow6285part2 : blocks rTable aTable 6285 6221 66 = (1050 : Int) := by
  exact blocks_piece rTable aTable 6285 6221 66 32 104 (-48) (1098) (1050)
    (by decide) (by decide) (by decide) (ARow6285part3) (by decide)
theorem ARow6285part1 : blocks rTable aTable 6285 6253 34 = (569 : Int) := by
  exact blocks_piece rTable aTable 6285 6253 34 32 66 (-481) (1050) (569)
    (by decide) (by decide) (by decide) (ARow6285part2) (by decide)
theorem ARow6285part0 : blocks rTable aTable 6285 6285 2 = (243 : Int) := by
  exact blocks_piece rTable aTable 6285 6285 2 32 34 (-326) (569) (243)
    (by decide) (by decide) (by decide) (ARow6285part1) (by decide)
theorem ARow6285 : checkA 6285 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6285 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6285part0]
  decide
theorem RRow6235part4 : blocks chiPrefix (fun q => (q : Int)) 6235 6107 216 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6235 6107 216 28 6236 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6235 6079 6236 (by decide)) (by decide)
theorem RRow6235part3 : blocks chiPrefix (fun q => (q : Int)) 6235 6139 103 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6235 6139 103 32 216 (-31) (22) (-9)
    (by decide) (by decide) (by decide) (RRow6235part4) (by decide)
theorem RRow6235part2 : blocks chiPrefix (fun q => (q : Int)) 6235 6171 65 = (90 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6235 6171 65 32 103 (99) (-9) (90)
    (by decide) (by decide) (by decide) (RRow6235part3) (by decide)
theorem RRow6235part1 : blocks chiPrefix (fun q => (q : Int)) 6235 6203 33 = (189 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6235 6203 33 32 65 (99) (90) (189)
    (by decide) (by decide) (by decide) (RRow6235part2) (by decide)
theorem RRow6235part0 : blocks chiPrefix (fun q => (q : Int)) 6235 6235 1 = (6919 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6235 6235 1 32 33 (6730) (189) (6919)
    (by decide) (by decide) (by decide) (RRow6235part1) (by decide)
theorem RRow6235 : checkR 6235 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6235part0]
  decide
theorem ARow6235part4 : blocks rTable aTable 6235 6107 223 = (1506 : Int) := by
  exact blocks_piece rTable aTable 6235 6107 223 27 6236 (1506) (0) (1506)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6235 6080 6236 (by decide)) (by decide)
theorem ARow6235part3 : blocks rTable aTable 6235 6139 104 = (1098 : Int) := by
  exact blocks_piece rTable aTable 6235 6139 104 32 223 (-408) (1506) (1098)
    (by decide) (by decide) (by decide) (ARow6235part4) (by decide)
theorem ARow6235part2 : blocks rTable aTable 6235 6171 66 = (1049 : Int) := by
  exact blocks_piece rTable aTable 6235 6171 66 32 104 (-49) (1098) (1049)
    (by decide) (by decide) (by decide) (ARow6235part3) (by decide)
theorem ARow6235part1 : blocks rTable aTable 6235 6203 34 = (560 : Int) := by
  exact blocks_piece rTable aTable 6235 6203 34 32 66 (-489) (1049) (560)
    (by decide) (by decide) (by decide) (ARow6235part2) (by decide)
theorem ARow6235part0 : blocks rTable aTable 6235 6235 2 = (287 : Int) := by
  exact blocks_piece rTable aTable 6235 6235 2 32 34 (-273) (560) (287)
    (by decide) (by decide) (by decide) (ARow6235part1) (by decide)
theorem ARow6235 : checkA 6235 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6235 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6235part0]
  decide
theorem RRow6185part4 : blocks chiPrefix (fun q => (q : Int)) 6185 6057 214 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6185 6057 214 28 6186 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6185 6029 6186 (by decide)) (by decide)
theorem RRow6185part3 : blocks chiPrefix (fun q => (q : Int)) 6185 6089 102 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6185 6089 102 32 214 (0) (5) (5)
    (by decide) (by decide) (by decide) (RRow6185part4) (by decide)
theorem RRow6185part2 : blocks chiPrefix (fun q => (q : Int)) 6185 6121 65 = (100 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6185 6121 65 32 102 (95) (5) (100)
    (by decide) (by decide) (by decide) (RRow6185part3) (by decide)
theorem RRow6185part1 : blocks chiPrefix (fun q => (q : Int)) 6185 6153 33 = (195 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6185 6153 33 32 65 (95) (100) (195)
    (by decide) (by decide) (by decide) (RRow6185part2) (by decide)
theorem RRow6185part0 : blocks chiPrefix (fun q => (q : Int)) 6185 6185 1 = (6873 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6185 6185 1 32 33 (6678) (195) (6873)
    (by decide) (by decide) (by decide) (RRow6185part1) (by decide)
theorem RRow6185 : checkR 6185 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6185part0]
  decide
theorem ARow6185part4 : blocks rTable aTable 6185 6057 221 = (1498 : Int) := by
  exact blocks_piece rTable aTable 6185 6057 221 27 6186 (1498) (0) (1498)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6185 6030 6186 (by decide)) (by decide)
theorem ARow6185part3 : blocks rTable aTable 6185 6089 104 = (1096 : Int) := by
  exact blocks_piece rTable aTable 6185 6089 104 32 221 (-402) (1498) (1096)
    (by decide) (by decide) (by decide) (ARow6185part4) (by decide)
theorem ARow6185part2 : blocks rTable aTable 6185 6121 66 = (1045 : Int) := by
  exact blocks_piece rTable aTable 6185 6121 66 32 104 (-51) (1096) (1045)
    (by decide) (by decide) (by decide) (ARow6185part3) (by decide)
theorem ARow6185part1 : blocks rTable aTable 6185 6153 34 = (554 : Int) := by
  exact blocks_piece rTable aTable 6185 6153 34 32 66 (-491) (1045) (554)
    (by decide) (by decide) (by decide) (ARow6185part2) (by decide)
theorem ARow6185part0 : blocks rTable aTable 6185 6185 2 = (249 : Int) := by
  exact blocks_piece rTable aTable 6185 6185 2 32 34 (-305) (554) (249)
    (by decide) (by decide) (by decide) (ARow6185part1) (by decide)
theorem ARow6185 : checkA 6185 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6185 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6185part0]
  decide
theorem RRow6137part4 : blocks chiPrefix (fun q => (q : Int)) 6137 6009 220 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6137 6009 220 27 6138 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6137 5982 6138 (by decide)) (by decide)
theorem RRow6137part3 : blocks chiPrefix (fun q => (q : Int)) 6137 6041 103 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6137 6041 103 32 220 (27) (-24) (3)
    (by decide) (by decide) (by decide) (RRow6137part4) (by decide)
theorem RRow6137part2 : blocks chiPrefix (fun q => (q : Int)) 6137 6073 65 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6137 6073 65 32 103 (96) (3) (99)
    (by decide) (by decide) (by decide) (RRow6137part3) (by decide)
theorem RRow6137part1 : blocks chiPrefix (fun q => (q : Int)) 6137 6105 33 = (195 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6137 6105 33 32 65 (96) (99) (195)
    (by decide) (by decide) (by decide) (RRow6137part2) (by decide)
theorem RRow6137part0 : blocks chiPrefix (fun q => (q : Int)) 6137 6137 1 = (6821 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6137 6137 1 32 33 (6626) (195) (6821)
    (by decide) (by decide) (by decide) (RRow6137part1) (by decide)
theorem RRow6137 : checkR 6137 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6137part0]
  decide
theorem ARow6137part4 : blocks rTable aTable 6137 6009 228 = (1608 : Int) := by
  exact blocks_piece rTable aTable 6137 6009 228 26 6138 (1608) (0) (1608)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6137 5983 6138 (by decide)) (by decide)
theorem ARow6137part3 : blocks rTable aTable 6137 6041 105 = (1068 : Int) := by
  exact blocks_piece rTable aTable 6137 6041 105 32 228 (-540) (1608) (1068)
    (by decide) (by decide) (by decide) (ARow6137part4) (by decide)
theorem ARow6137part2 : blocks rTable aTable 6137 6073 66 = (1007 : Int) := by
  exact blocks_piece rTable aTable 6137 6073 66 32 105 (-61) (1068) (1007)
    (by decide) (by decide) (by decide) (ARow6137part3) (by decide)
theorem ARow6137part1 : blocks rTable aTable 6137 6105 34 = (564 : Int) := by
  exact blocks_piece rTable aTable 6137 6105 34 32 66 (-443) (1007) (564)
    (by decide) (by decide) (by decide) (ARow6137part2) (by decide)
theorem ARow6137part0 : blocks rTable aTable 6137 6137 2 = (249 : Int) := by
  exact blocks_piece rTable aTable 6137 6137 2 32 34 (-315) (564) (249)
    (by decide) (by decide) (by decide) (ARow6137part1) (by decide)
theorem ARow6137 : checkA 6137 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6137 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6137part0]
  decide
theorem RRow6089part4 : blocks chiPrefix (fun q => (q : Int)) 6089 5961 218 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6089 5961 218 27 6090 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6089 5934 6090 (by decide)) (by decide)
theorem RRow6089part3 : blocks chiPrefix (fun q => (q : Int)) 6089 5993 102 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6089 5993 102 32 218 (-1) (3) (2)
    (by decide) (by decide) (by decide) (RRow6089part4) (by decide)
theorem RRow6089part2 : blocks chiPrefix (fun q => (q : Int)) 6089 6025 65 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6089 6025 65 32 102 (94) (2) (96)
    (by decide) (by decide) (by decide) (RRow6089part3) (by decide)
theorem RRow6089part1 : blocks chiPrefix (fun q => (q : Int)) 6089 6057 33 = (191 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6089 6057 33 32 65 (95) (96) (191)
    (by decide) (by decide) (by decide) (RRow6089part2) (by decide)
theorem RRow6089part0 : blocks chiPrefix (fun q => (q : Int)) 6089 6089 1 = (6767 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6089 6089 1 32 33 (6576) (191) (6767)
    (by decide) (by decide) (by decide) (RRow6089part1) (by decide)
theorem RRow6089 : checkR 6089 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6089part0]
  decide
theorem ARow6089part4 : blocks rTable aTable 6089 5961 226 = (1584 : Int) := by
  exact blocks_piece rTable aTable 6089 5961 226 26 6090 (1584) (0) (1584)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6089 5935 6090 (by decide)) (by decide)
theorem ARow6089part3 : blocks rTable aTable 6089 5993 104 = (1064 : Int) := by
  exact blocks_piece rTable aTable 6089 5993 104 32 226 (-520) (1584) (1064)
    (by decide) (by decide) (by decide) (ARow6089part4) (by decide)
theorem ARow6089part2 : blocks rTable aTable 6089 6025 66 = (1003 : Int) := by
  exact blocks_piece rTable aTable 6089 6025 66 32 104 (-61) (1064) (1003)
    (by decide) (by decide) (by decide) (ARow6089part3) (by decide)
theorem ARow6089part1 : blocks rTable aTable 6089 6057 34 = (580 : Int) := by
  exact blocks_piece rTable aTable 6089 6057 34 32 66 (-423) (1003) (580)
    (by decide) (by decide) (by decide) (ARow6089part2) (by decide)
theorem ARow6089part0 : blocks rTable aTable 6089 6089 2 = (227 : Int) := by
  exact blocks_piece rTable aTable 6089 6089 2 32 34 (-353) (580) (227)
    (by decide) (by decide) (by decide) (ARow6089part1) (by decide)
theorem ARow6089 : checkA 6089 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6089 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6089part0]
  decide
theorem RHigh07single0 : (List.range' 113 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6897 && true) = true
  simp only [RRow6897, Bool.true_and]
theorem RHigh07prefix0 : (List.range' 113 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh07single0
theorem RHigh07single1 : (List.range' 114 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6836 && true) = true
  simp only [RRow6836, Bool.true_and]
theorem RHigh07prefix1 : (List.range' 113 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 1 1 RHigh07prefix0 RHigh07single1
theorem RHigh07single2 : (List.range' 115 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6777 && true) = true
  simp only [RRow6777, Bool.true_and]
theorem RHigh07prefix2 : (List.range' 113 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 2 1 RHigh07prefix1 RHigh07single2
theorem RHigh07single3 : (List.range' 116 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6719 && true) = true
  simp only [RRow6719, Bool.true_and]
theorem RHigh07prefix3 : (List.range' 113 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 3 1 RHigh07prefix2 RHigh07single3
theorem RHigh07single4 : (List.range' 117 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6661 && true) = true
  simp only [RRow6661, Bool.true_and]
theorem RHigh07prefix4 : (List.range' 113 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 4 1 RHigh07prefix3 RHigh07single4
theorem RHigh07single5 : (List.range' 118 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6605 && true) = true
  simp only [RRow6605, Bool.true_and]
theorem RHigh07prefix5 : (List.range' 113 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 5 1 RHigh07prefix4 RHigh07single5
theorem RHigh07single6 : (List.range' 119 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6549 && true) = true
  simp only [RRow6549, Bool.true_and]
theorem RHigh07prefix6 : (List.range' 113 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 6 1 RHigh07prefix5 RHigh07single6
theorem RHigh07single7 : (List.range' 120 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6495 && true) = true
  simp only [RRow6495, Bool.true_and]
theorem RHigh07prefix7 : (List.range' 113 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 7 1 RHigh07prefix6 RHigh07single7
theorem RHigh07single8 : (List.range' 121 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6441 && true) = true
  simp only [RRow6441, Bool.true_and]
theorem RHigh07prefix8 : (List.range' 113 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 8 1 RHigh07prefix7 RHigh07single8
theorem RHigh07single9 : (List.range' 122 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6388 && true) = true
  simp only [RRow6388, Bool.true_and]
theorem RHigh07prefix9 : (List.range' 113 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 9 1 RHigh07prefix8 RHigh07single9
theorem RHigh07single10 : (List.range' 123 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6336 && true) = true
  simp only [RRow6336, Bool.true_and]
theorem RHigh07prefix10 : (List.range' 113 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 10 1 RHigh07prefix9 RHigh07single10
theorem RHigh07single11 : (List.range' 124 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6285 && true) = true
  simp only [RRow6285, Bool.true_and]
theorem RHigh07prefix11 : (List.range' 113 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 11 1 RHigh07prefix10 RHigh07single11
theorem RHigh07single12 : (List.range' 125 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6235 && true) = true
  simp only [RRow6235, Bool.true_and]
theorem RHigh07prefix12 : (List.range' 113 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 12 1 RHigh07prefix11 RHigh07single12
theorem RHigh07single13 : (List.range' 126 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6185 && true) = true
  simp only [RRow6185, Bool.true_and]
theorem RHigh07prefix13 : (List.range' 113 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 13 1 RHigh07prefix12 RHigh07single13
theorem RHigh07single14 : (List.range' 127 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6137 && true) = true
  simp only [RRow6137, Bool.true_and]
theorem RHigh07prefix14 : (List.range' 113 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 14 1 RHigh07prefix13 RHigh07single14
theorem RHigh07single15 : (List.range' 128 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6089 && true) = true
  simp only [RRow6089, Bool.true_and]
theorem RHigh07prefix15 : (List.range' 113 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 113 15 1 RHigh07prefix14 RHigh07single15
theorem RHigh07 : (List.range' 113 16).all (fun k => checkR (limit/k)) = true := RHigh07prefix15
theorem AHigh07single0 : (List.range' 113 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6897 && true) = true
  simp only [ARow6897, Bool.true_and]
theorem AHigh07prefix0 : (List.range' 113 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh07single0
theorem AHigh07single1 : (List.range' 114 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6836 && true) = true
  simp only [ARow6836, Bool.true_and]
theorem AHigh07prefix1 : (List.range' 113 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 1 1 AHigh07prefix0 AHigh07single1
theorem AHigh07single2 : (List.range' 115 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6777 && true) = true
  simp only [ARow6777, Bool.true_and]
theorem AHigh07prefix2 : (List.range' 113 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 2 1 AHigh07prefix1 AHigh07single2
theorem AHigh07single3 : (List.range' 116 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6719 && true) = true
  simp only [ARow6719, Bool.true_and]
theorem AHigh07prefix3 : (List.range' 113 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 3 1 AHigh07prefix2 AHigh07single3
theorem AHigh07single4 : (List.range' 117 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6661 && true) = true
  simp only [ARow6661, Bool.true_and]
theorem AHigh07prefix4 : (List.range' 113 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 4 1 AHigh07prefix3 AHigh07single4
theorem AHigh07single5 : (List.range' 118 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6605 && true) = true
  simp only [ARow6605, Bool.true_and]
theorem AHigh07prefix5 : (List.range' 113 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 5 1 AHigh07prefix4 AHigh07single5
theorem AHigh07single6 : (List.range' 119 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6549 && true) = true
  simp only [ARow6549, Bool.true_and]
theorem AHigh07prefix6 : (List.range' 113 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 6 1 AHigh07prefix5 AHigh07single6
theorem AHigh07single7 : (List.range' 120 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6495 && true) = true
  simp only [ARow6495, Bool.true_and]
theorem AHigh07prefix7 : (List.range' 113 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 7 1 AHigh07prefix6 AHigh07single7
theorem AHigh07single8 : (List.range' 121 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6441 && true) = true
  simp only [ARow6441, Bool.true_and]
theorem AHigh07prefix8 : (List.range' 113 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 8 1 AHigh07prefix7 AHigh07single8
theorem AHigh07single9 : (List.range' 122 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6388 && true) = true
  simp only [ARow6388, Bool.true_and]
theorem AHigh07prefix9 : (List.range' 113 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 9 1 AHigh07prefix8 AHigh07single9
theorem AHigh07single10 : (List.range' 123 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6336 && true) = true
  simp only [ARow6336, Bool.true_and]
theorem AHigh07prefix10 : (List.range' 113 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 10 1 AHigh07prefix9 AHigh07single10
theorem AHigh07single11 : (List.range' 124 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6285 && true) = true
  simp only [ARow6285, Bool.true_and]
theorem AHigh07prefix11 : (List.range' 113 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 11 1 AHigh07prefix10 AHigh07single11
theorem AHigh07single12 : (List.range' 125 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6235 && true) = true
  simp only [ARow6235, Bool.true_and]
theorem AHigh07prefix12 : (List.range' 113 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 12 1 AHigh07prefix11 AHigh07single12
theorem AHigh07single13 : (List.range' 126 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6185 && true) = true
  simp only [ARow6185, Bool.true_and]
theorem AHigh07prefix13 : (List.range' 113 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 13 1 AHigh07prefix12 AHigh07single13
theorem AHigh07single14 : (List.range' 127 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6137 && true) = true
  simp only [ARow6137, Bool.true_and]
theorem AHigh07prefix14 : (List.range' 113 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 14 1 AHigh07prefix13 AHigh07single14
theorem AHigh07single15 : (List.range' 128 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6089 && true) = true
  simp only [ARow6089, Bool.true_and]
theorem AHigh07prefix15 : (List.range' 113 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 113 15 1 AHigh07prefix14 AHigh07single15
theorem AHigh07 : (List.range' 113 16).all (fun k => checkA (limit/k)) = true := AHigh07prefix15
end SunIdealNumeric

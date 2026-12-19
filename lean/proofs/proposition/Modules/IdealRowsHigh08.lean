import IdealNumericParts
namespace SunIdealNumeric
theorem RRow6041part4 : blocks chiPrefix (fun q => (q : Int)) 6041 5913 224 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6041 5913 224 26 6042 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 6041 5887 6042 (by decide)) (by decide)
theorem RRow6041part3 : blocks chiPrefix (fun q => (q : Int)) 6041 5945 103 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6041 5945 103 32 224 (-28) (22) (-6)
    (by decide) (by decide) (by decide) (RRow6041part4) (by decide)
theorem RRow6041part2 : blocks chiPrefix (fun q => (q : Int)) 6041 5977 65 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6041 5977 65 32 103 (94) (-6) (88)
    (by decide) (by decide) (by decide) (RRow6041part3) (by decide)
theorem RRow6041part1 : blocks chiPrefix (fun q => (q : Int)) 6041 6009 33 = (183 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6041 6009 33 32 65 (95) (88) (183)
    (by decide) (by decide) (by decide) (RRow6041part2) (by decide)
theorem RRow6041part0 : blocks chiPrefix (fun q => (q : Int)) 6041 6041 1 = (6705 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 6041 6041 1 32 33 (6522) (183) (6705)
    (by decide) (by decide) (by decide) (RRow6041part1) (by decide)
theorem RRow6041 : checkR 6041 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow6041part0]
  decide
theorem ARow6041part4 : blocks rTable aTable 6041 5913 233 = (1604 : Int) := by
  exact blocks_piece rTable aTable 6041 5913 233 25 6042 (1604) (0) (1604)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 6041 5888 6042 (by decide)) (by decide)
theorem ARow6041part3 : blocks rTable aTable 6041 5945 105 = (1050 : Int) := by
  exact blocks_piece rTable aTable 6041 5945 105 32 233 (-554) (1604) (1050)
    (by decide) (by decide) (by decide) (ARow6041part4) (by decide)
theorem ARow6041part2 : blocks rTable aTable 6041 5977 66 = (985 : Int) := by
  exact blocks_piece rTable aTable 6041 5977 66 32 105 (-65) (1050) (985)
    (by decide) (by decide) (by decide) (ARow6041part3) (by decide)
theorem ARow6041part1 : blocks rTable aTable 6041 6009 34 = (562 : Int) := by
  exact blocks_piece rTable aTable 6041 6009 34 32 66 (-423) (985) (562)
    (by decide) (by decide) (by decide) (ARow6041part2) (by decide)
theorem ARow6041part0 : blocks rTable aTable 6041 6041 2 = (235 : Int) := by
  exact blocks_piece rTable aTable 6041 6041 2 32 34 (-327) (562) (235)
    (by decide) (by decide) (by decide) (ARow6041part1) (by decide)
theorem ARow6041 : checkA 6041 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (6041 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow6041part0]
  decide
theorem RRow5995part4 : blocks chiPrefix (fun q => (q : Int)) 5995 5867 231 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5995 5867 231 25 5996 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5995 5842 5996 (by decide)) (by decide)
theorem RRow5995part3 : blocks chiPrefix (fun q => (q : Int)) 5995 5899 104 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5995 5899 104 32 231 (57) (-2) (55)
    (by decide) (by decide) (by decide) (RRow5995part4) (by decide)
theorem RRow5995part2 : blocks chiPrefix (fun q => (q : Int)) 5995 5931 65 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5995 5931 65 32 104 (37) (55) (92)
    (by decide) (by decide) (by decide) (RRow5995part3) (by decide)
theorem RRow5995part1 : blocks chiPrefix (fun q => (q : Int)) 5995 5963 33 = (184 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5995 5963 33 32 65 (92) (92) (184)
    (by decide) (by decide) (by decide) (RRow5995part2) (by decide)
theorem RRow5995part0 : blocks chiPrefix (fun q => (q : Int)) 5995 5995 1 = (6657 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5995 5995 1 32 33 (6473) (184) (6657)
    (by decide) (by decide) (by decide) (RRow5995part1) (by decide)
theorem RRow5995 : checkR 5995 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5995part0]
  decide
theorem ARow5995part4 : blocks rTable aTable 5995 5867 240 = (1620 : Int) := by
  exact blocks_piece rTable aTable 5995 5867 240 24 5996 (1620) (0) (1620)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5995 5843 5996 (by decide)) (by decide)
theorem ARow5995part3 : blocks rTable aTable 5995 5899 106 = (1046 : Int) := by
  exact blocks_piece rTable aTable 5995 5899 106 32 240 (-574) (1620) (1046)
    (by decide) (by decide) (by decide) (ARow5995part4) (by decide)
theorem ARow5995part2 : blocks rTable aTable 5995 5931 66 = (989 : Int) := by
  exact blocks_piece rTable aTable 5995 5931 66 32 106 (-57) (1046) (989)
    (by decide) (by decide) (by decide) (ARow5995part3) (by decide)
theorem ARow5995part1 : blocks rTable aTable 5995 5963 34 = (554 : Int) := by
  exact blocks_piece rTable aTable 5995 5963 34 32 66 (-435) (989) (554)
    (by decide) (by decide) (by decide) (ARow5995part2) (by decide)
theorem ARow5995part0 : blocks rTable aTable 5995 5995 2 = (259 : Int) := by
  exact blocks_piece rTable aTable 5995 5995 2 32 34 (-295) (554) (259)
    (by decide) (by decide) (by decide) (ARow5995part1) (by decide)
theorem ARow5995 : checkA 5995 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5995 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5995part0]
  decide
theorem RRow5949part4 : blocks chiPrefix (fun q => (q : Int)) 5949 5821 229 = (-28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5949 5821 229 25 5950 (-28) (0) (-28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5949 5796 5950 (by decide)) (by decide)
theorem RRow5949part3 : blocks chiPrefix (fun q => (q : Int)) 5949 5853 103 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5949 5853 103 32 229 (29) (-28) (1)
    (by decide) (by decide) (by decide) (RRow5949part4) (by decide)
theorem RRow5949part2 : blocks chiPrefix (fun q => (q : Int)) 5949 5885 65 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5949 5885 65 32 103 (94) (1) (95)
    (by decide) (by decide) (by decide) (RRow5949part3) (by decide)
theorem RRow5949part1 : blocks chiPrefix (fun q => (q : Int)) 5949 5917 33 = (187 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5949 5917 33 32 65 (92) (95) (187)
    (by decide) (by decide) (by decide) (RRow5949part2) (by decide)
theorem RRow5949part0 : blocks chiPrefix (fun q => (q : Int)) 5949 5949 1 = (6611 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5949 5949 1 32 33 (6424) (187) (6611)
    (by decide) (by decide) (by decide) (RRow5949part1) (by decide)
theorem RRow5949 : checkR 5949 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5949part0]
  decide
theorem ARow5949part4 : blocks rTable aTable 5949 5821 238 = (1606 : Int) := by
  exact blocks_piece rTable aTable 5949 5821 238 24 5950 (1606) (0) (1606)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5949 5797 5950 (by decide)) (by decide)
theorem ARow5949part3 : blocks rTable aTable 5949 5853 105 = (1038 : Int) := by
  exact blocks_piece rTable aTable 5949 5853 105 32 238 (-568) (1606) (1038)
    (by decide) (by decide) (by decide) (ARow5949part4) (by decide)
theorem ARow5949part2 : blocks rTable aTable 5949 5885 66 = (1001 : Int) := by
  exact blocks_piece rTable aTable 5949 5885 66 32 105 (-37) (1038) (1001)
    (by decide) (by decide) (by decide) (ARow5949part3) (by decide)
theorem ARow5949part1 : blocks rTable aTable 5949 5917 34 = (560 : Int) := by
  exact blocks_piece rTable aTable 5949 5917 34 32 66 (-441) (1001) (560)
    (by decide) (by decide) (by decide) (ARow5949part2) (by decide)
theorem ARow5949part0 : blocks rTable aTable 5949 5949 2 = (277 : Int) := by
  exact blocks_piece rTable aTable 5949 5949 2 32 34 (-283) (560) (277)
    (by decide) (by decide) (by decide) (ARow5949part1) (by decide)
theorem ARow5949 : checkA 5949 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5949 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5949part0]
  decide
theorem RRow5904part4 : blocks chiPrefix (fun q => (q : Int)) 5904 5776 237 = (-27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5904 5776 237 24 5905 (-27) (0) (-27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5904 5752 5905 (by decide)) (by decide)
theorem RRow5904part3 : blocks chiPrefix (fun q => (q : Int)) 5904 5808 104 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5904 5808 104 32 237 (84) (-27) (57)
    (by decide) (by decide) (by decide) (RRow5904part4) (by decide)
theorem RRow5904part2 : blocks chiPrefix (fun q => (q : Int)) 5904 5840 65 = (91 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5904 5840 65 32 104 (34) (57) (91)
    (by decide) (by decide) (by decide) (RRow5904part3) (by decide)
theorem RRow5904part1 : blocks chiPrefix (fun q => (q : Int)) 5904 5872 33 = (183 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5904 5872 33 32 65 (92) (91) (183)
    (by decide) (by decide) (by decide) (RRow5904part2) (by decide)
theorem RRow5904part0 : blocks chiPrefix (fun q => (q : Int)) 5904 5904 1 = (6558 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5904 5904 1 32 33 (6375) (183) (6558)
    (by decide) (by decide) (by decide) (RRow5904part1) (by decide)
theorem RRow5904 : checkR 5904 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5904part0]
  decide
theorem ARow5904part4 : blocks rTable aTable 5904 5776 247 = (1636 : Int) := by
  exact blocks_piece rTable aTable 5904 5776 247 23 5905 (1636) (0) (1636)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5904 5753 5905 (by decide)) (by decide)
theorem ARow5904part3 : blocks rTable aTable 5904 5808 106 = (1034 : Int) := by
  exact blocks_piece rTable aTable 5904 5808 106 32 247 (-602) (1636) (1034)
    (by decide) (by decide) (by decide) (ARow5904part4) (by decide)
theorem ARow5904part2 : blocks rTable aTable 5904 5840 66 = (997 : Int) := by
  exact blocks_piece rTable aTable 5904 5840 66 32 106 (-37) (1034) (997)
    (by decide) (by decide) (by decide) (ARow5904part3) (by decide)
theorem ARow5904part1 : blocks rTable aTable 5904 5872 34 = (553 : Int) := by
  exact blocks_piece rTable aTable 5904 5872 34 32 66 (-444) (997) (553)
    (by decide) (by decide) (by decide) (ARow5904part2) (by decide)
theorem ARow5904part0 : blocks rTable aTable 5904 5904 2 = (260 : Int) := by
  exact blocks_piece rTable aTable 5904 5904 2 32 34 (-293) (553) (260)
    (by decide) (by decide) (by decide) (ARow5904part1) (by decide)
theorem ARow5904 : checkA 5904 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5904 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5904part0]
  decide
theorem RRow5860part4 : blocks chiPrefix (fun q => (q : Int)) 5860 5732 235 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5860 5732 235 24 5861 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5860 5708 5861 (by decide)) (by decide)
theorem RRow5860part3 : blocks chiPrefix (fun q => (q : Int)) 5860 5764 103 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5860 5764 103 32 235 (-2) (3) (1)
    (by decide) (by decide) (by decide) (RRow5860part4) (by decide)
theorem RRow5860part2 : blocks chiPrefix (fun q => (q : Int)) 5860 5796 65 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5860 5796 65 32 103 (92) (1) (93)
    (by decide) (by decide) (by decide) (RRow5860part3) (by decide)
theorem RRow5860part1 : blocks chiPrefix (fun q => (q : Int)) 5860 5828 33 = (182 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5860 5828 33 32 65 (89) (93) (182)
    (by decide) (by decide) (by decide) (RRow5860part2) (by decide)
theorem RRow5860part0 : blocks chiPrefix (fun q => (q : Int)) 5860 5860 1 = (6508 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5860 5860 1 32 33 (6326) (182) (6508)
    (by decide) (by decide) (by decide) (RRow5860part1) (by decide)
theorem RRow5860 : checkR 5860 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5860part0]
  decide
theorem ARow5860part4 : blocks rTable aTable 5860 5732 245 = (1608 : Int) := by
  exact blocks_piece rTable aTable 5860 5732 245 23 5861 (1608) (0) (1608)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5860 5709 5861 (by decide)) (by decide)
theorem ARow5860part3 : blocks rTable aTable 5860 5764 105 = (1020 : Int) := by
  exact blocks_piece rTable aTable 5860 5764 105 32 245 (-588) (1608) (1020)
    (by decide) (by decide) (by decide) (ARow5860part4) (by decide)
theorem ARow5860part2 : blocks rTable aTable 5860 5796 66 = (1001 : Int) := by
  exact blocks_piece rTable aTable 5860 5796 66 32 105 (-19) (1020) (1001)
    (by decide) (by decide) (by decide) (ARow5860part3) (by decide)
theorem ARow5860part1 : blocks rTable aTable 5860 5828 34 = (555 : Int) := by
  exact blocks_piece rTable aTable 5860 5828 34 32 66 (-446) (1001) (555)
    (by decide) (by decide) (by decide) (ARow5860part2) (by decide)
theorem ARow5860part0 : blocks rTable aTable 5860 5860 2 = (258 : Int) := by
  exact blocks_piece rTable aTable 5860 5860 2 32 34 (-297) (555) (258)
    (by decide) (by decide) (by decide) (ARow5860part1) (by decide)
theorem ARow5860 : checkA 5860 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5860 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5860part0]
  decide
theorem RRow5816part4 : blocks chiPrefix (fun q => (q : Int)) 5816 5688 243 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5816 5688 243 23 5817 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5816 5665 5817 (by decide)) (by decide)
theorem RRow5816part3 : blocks chiPrefix (fun q => (q : Int)) 5816 5720 104 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5816 5720 104 32 243 (53) (2) (55)
    (by decide) (by decide) (by decide) (RRow5816part4) (by decide)
theorem RRow5816part2 : blocks chiPrefix (fun q => (q : Int)) 5816 5752 65 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5816 5752 65 32 104 (34) (55) (89)
    (by decide) (by decide) (by decide) (RRow5816part3) (by decide)
theorem RRow5816part1 : blocks chiPrefix (fun q => (q : Int)) 5816 5784 33 = (180 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5816 5784 33 32 65 (91) (89) (180)
    (by decide) (by decide) (by decide) (RRow5816part2) (by decide)
theorem RRow5816part0 : blocks chiPrefix (fun q => (q : Int)) 5816 5816 1 = (6461 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5816 5816 1 32 33 (6281) (180) (6461)
    (by decide) (by decide) (by decide) (RRow5816part1) (by decide)
theorem RRow5816 : checkR 5816 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5816part0]
  decide
theorem ARow5816part4 : blocks rTable aTable 5816 5688 253 = (1664 : Int) := by
  exact blocks_piece rTable aTable 5816 5688 253 22 5817 (1664) (0) (1664)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5816 5666 5817 (by decide)) (by decide)
theorem ARow5816part3 : blocks rTable aTable 5816 5720 106 = (985 : Int) := by
  exact blocks_piece rTable aTable 5816 5720 106 32 253 (-679) (1664) (985)
    (by decide) (by decide) (by decide) (ARow5816part4) (by decide)
theorem ARow5816part2 : blocks rTable aTable 5816 5752 66 = (978 : Int) := by
  exact blocks_piece rTable aTable 5816 5752 66 32 106 (-7) (985) (978)
    (by decide) (by decide) (by decide) (ARow5816part3) (by decide)
theorem ARow5816part1 : blocks rTable aTable 5816 5784 34 = (575 : Int) := by
  exact blocks_piece rTable aTable 5816 5784 34 32 66 (-403) (978) (575)
    (by decide) (by decide) (by decide) (ARow5816part2) (by decide)
theorem ARow5816part0 : blocks rTable aTable 5816 5816 2 = (251 : Int) := by
  exact blocks_piece rTable aTable 5816 5816 2 32 34 (-324) (575) (251)
    (by decide) (by decide) (by decide) (ARow5816part1) (by decide)
theorem ARow5816 : checkA 5816 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5816 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5816part0]
  decide
theorem RRow5773part4 : blocks chiPrefix (fun q => (q : Int)) 5773 5645 252 = (-22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5773 5645 252 22 5774 (-22) (0) (-22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5773 5623 5774 (by decide)) (by decide)
theorem RRow5773part3 : blocks chiPrefix (fun q => (q : Int)) 5773 5677 105 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5773 5677 105 32 252 (76) (-22) (54)
    (by decide) (by decide) (by decide) (RRow5773part4) (by decide)
theorem RRow5773part2 : blocks chiPrefix (fun q => (q : Int)) 5773 5709 65 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5773 5709 65 32 105 (34) (54) (88)
    (by decide) (by decide) (by decide) (RRow5773part3) (by decide)
theorem RRow5773part1 : blocks chiPrefix (fun q => (q : Int)) 5773 5741 33 = (177 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5773 5741 33 32 65 (89) (88) (177)
    (by decide) (by decide) (by decide) (RRow5773part2) (by decide)
theorem RRow5773part0 : blocks chiPrefix (fun q => (q : Int)) 5773 5773 1 = (6408 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5773 5773 1 32 33 (6231) (177) (6408)
    (by decide) (by decide) (by decide) (RRow5773part1) (by decide)
theorem RRow5773 : checkR 5773 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5773part0]
  decide
theorem ARow5773part4 : blocks rTable aTable 5773 5645 263 = (1728 : Int) := by
  exact blocks_piece rTable aTable 5773 5645 263 21 5774 (1728) (0) (1728)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5773 5624 5774 (by decide)) (by decide)
theorem ARow5773part3 : blocks rTable aTable 5773 5677 107 = (958 : Int) := by
  exact blocks_piece rTable aTable 5773 5677 107 32 263 (-770) (1728) (958)
    (by decide) (by decide) (by decide) (ARow5773part4) (by decide)
theorem ARow5773part2 : blocks rTable aTable 5773 5709 66 = (941 : Int) := by
  exact blocks_piece rTable aTable 5773 5709 66 32 107 (-17) (958) (941)
    (by decide) (by decide) (by decide) (ARow5773part3) (by decide)
theorem ARow5773part1 : blocks rTable aTable 5773 5741 34 = (580 : Int) := by
  exact blocks_piece rTable aTable 5773 5741 34 32 66 (-361) (941) (580)
    (by decide) (by decide) (by decide) (ARow5773part2) (by decide)
theorem ARow5773part0 : blocks rTable aTable 5773 5773 2 = (214 : Int) := by
  exact blocks_piece rTable aTable 5773 5773 2 32 34 (-366) (580) (214)
    (by decide) (by decide) (by decide) (ARow5773part1) (by decide)
theorem ARow5773 : checkA 5773 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5773 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5773part0]
  decide
theorem RRow5730part4 : blocks chiPrefix (fun q => (q : Int)) 5730 5602 250 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5730 5602 250 22 5731 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5730 5580 5731 (by decide)) (by decide)
theorem RRow5730part3 : blocks chiPrefix (fun q => (q : Int)) 5730 5634 105 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5730 5634 105 32 250 (54) (0) (54)
    (by decide) (by decide) (by decide) (RRow5730part4) (by decide)
theorem RRow5730part2 : blocks chiPrefix (fun q => (q : Int)) 5730 5666 65 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5730 5666 65 32 105 (35) (54) (89)
    (by decide) (by decide) (by decide) (RRow5730part3) (by decide)
theorem RRow5730part1 : blocks chiPrefix (fun q => (q : Int)) 5730 5698 33 = (179 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5730 5698 33 32 65 (90) (89) (179)
    (by decide) (by decide) (by decide) (RRow5730part2) (by decide)
theorem RRow5730part0 : blocks chiPrefix (fun q => (q : Int)) 5730 5730 1 = (6366 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5730 5730 1 32 33 (6187) (179) (6366)
    (by decide) (by decide) (by decide) (RRow5730part1) (by decide)
theorem RRow5730 : checkR 5730 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5730part0]
  decide
theorem ARow5730part4 : blocks rTable aTable 5730 5602 261 = (1716 : Int) := by
  exact blocks_piece rTable aTable 5730 5602 261 21 5731 (1716) (0) (1716)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5730 5581 5731 (by decide)) (by decide)
theorem ARow5730part3 : blocks rTable aTable 5730 5634 107 = (954 : Int) := by
  exact blocks_piece rTable aTable 5730 5634 107 32 261 (-762) (1716) (954)
    (by decide) (by decide) (by decide) (ARow5730part4) (by decide)
theorem ARow5730part2 : blocks rTable aTable 5730 5666 66 = (937 : Int) := by
  exact blocks_piece rTable aTable 5730 5666 66 32 107 (-17) (954) (937)
    (by decide) (by decide) (by decide) (ARow5730part3) (by decide)
theorem ARow5730part1 : blocks rTable aTable 5730 5698 34 = (586 : Int) := by
  exact blocks_piece rTable aTable 5730 5698 34 32 66 (-351) (937) (586)
    (by decide) (by decide) (by decide) (ARow5730part2) (by decide)
theorem ARow5730part0 : blocks rTable aTable 5730 5730 2 = (204 : Int) := by
  exact blocks_piece rTable aTable 5730 5730 2 32 34 (-382) (586) (204)
    (by decide) (by decide) (by decide) (ARow5730part1) (by decide)
theorem ARow5730 : checkA 5730 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5730 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5730part0]
  decide
theorem RRow5689part4 : blocks chiPrefix (fun q => (q : Int)) 5689 5561 259 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5689 5561 259 21 5690 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5689 5540 5690 (by decide)) (by decide)
theorem RRow5689part3 : blocks chiPrefix (fun q => (q : Int)) 5689 5593 106 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5689 5593 106 32 259 (3) (4) (7)
    (by decide) (by decide) (by decide) (RRow5689part4) (by decide)
theorem RRow5689part2 : blocks chiPrefix (fun q => (q : Int)) 5689 5625 65 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5689 5625 65 32 106 (86) (7) (93)
    (by decide) (by decide) (by decide) (RRow5689part3) (by decide)
theorem RRow5689part1 : blocks chiPrefix (fun q => (q : Int)) 5689 5657 33 = (181 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5689 5657 33 32 65 (88) (93) (181)
    (by decide) (by decide) (by decide) (RRow5689part2) (by decide)
theorem RRow5689part0 : blocks chiPrefix (fun q => (q : Int)) 5689 5689 1 = (6324 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5689 5689 1 32 33 (6143) (181) (6324)
    (by decide) (by decide) (by decide) (RRow5689part1) (by decide)
theorem RRow5689 : checkR 5689 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5689part0]
  decide
theorem ARow5689part4 : blocks rTable aTable 5689 5561 271 = (1782 : Int) := by
  exact blocks_piece rTable aTable 5689 5561 271 20 5690 (1782) (0) (1782)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5689 5541 5690 (by decide)) (by decide)
theorem ARow5689part3 : blocks rTable aTable 5689 5593 108 = (952 : Int) := by
  exact blocks_piece rTable aTable 5689 5593 108 32 271 (-830) (1782) (952)
    (by decide) (by decide) (by decide) (ARow5689part4) (by decide)
theorem ARow5689part2 : blocks rTable aTable 5689 5625 66 = (929 : Int) := by
  exact blocks_piece rTable aTable 5689 5625 66 32 108 (-23) (952) (929)
    (by decide) (by decide) (by decide) (ARow5689part3) (by decide)
theorem ARow5689part1 : blocks rTable aTable 5689 5657 34 = (600 : Int) := by
  exact blocks_piece rTable aTable 5689 5657 34 32 66 (-329) (929) (600)
    (by decide) (by decide) (by decide) (ARow5689part2) (by decide)
theorem ARow5689part0 : blocks rTable aTable 5689 5689 2 = (222 : Int) := by
  exact blocks_piece rTable aTable 5689 5689 2 32 34 (-378) (600) (222)
    (by decide) (by decide) (by decide) (ARow5689part1) (by decide)
theorem ARow5689 : checkA 5689 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5689 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5689part0]
  decide
theorem RRow5647part4 : blocks chiPrefix (fun q => (q : Int)) 5647 5519 257 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5647 5519 257 21 5648 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5647 5498 5648 (by decide)) (by decide)
theorem RRow5647part3 : blocks chiPrefix (fun q => (q : Int)) 5647 5551 105 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5647 5551 105 32 257 (33) (23) (56)
    (by decide) (by decide) (by decide) (RRow5647part4) (by decide)
theorem RRow5647part2 : blocks chiPrefix (fun q => (q : Int)) 5647 5583 65 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5647 5583 65 32 105 (37) (56) (93)
    (by decide) (by decide) (by decide) (RRow5647part3) (by decide)
theorem RRow5647part1 : blocks chiPrefix (fun q => (q : Int)) 5647 5615 33 = (182 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5647 5615 33 32 65 (89) (93) (182)
    (by decide) (by decide) (by decide) (RRow5647part2) (by decide)
theorem RRow5647part0 : blocks chiPrefix (fun q => (q : Int)) 5647 5647 1 = (6280 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5647 5647 1 32 33 (6098) (182) (6280)
    (by decide) (by decide) (by decide) (RRow5647part1) (by decide)
theorem RRow5647 : checkR 5647 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5647part0]
  decide
theorem ARow5647part4 : blocks rTable aTable 5647 5519 269 = (1780 : Int) := by
  exact blocks_piece rTable aTable 5647 5519 269 20 5648 (1780) (0) (1780)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5647 5499 5648 (by decide)) (by decide)
theorem ARow5647part3 : blocks rTable aTable 5647 5551 107 = (948 : Int) := by
  exact blocks_piece rTable aTable 5647 5551 107 32 269 (-832) (1780) (948)
    (by decide) (by decide) (by decide) (ARow5647part4) (by decide)
theorem ARow5647part2 : blocks rTable aTable 5647 5583 66 = (933 : Int) := by
  exact blocks_piece rTable aTable 5647 5583 66 32 107 (-15) (948) (933)
    (by decide) (by decide) (by decide) (ARow5647part3) (by decide)
theorem ARow5647part1 : blocks rTable aTable 5647 5615 34 = (582 : Int) := by
  exact blocks_piece rTable aTable 5647 5615 34 32 66 (-351) (933) (582)
    (by decide) (by decide) (by decide) (ARow5647part2) (by decide)
theorem ARow5647part0 : blocks rTable aTable 5647 5647 2 = (198 : Int) := by
  exact blocks_piece rTable aTable 5647 5647 2 32 34 (-384) (582) (198)
    (by decide) (by decide) (by decide) (ARow5647part1) (by decide)
theorem ARow5647 : checkA 5647 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5647 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5647part0]
  decide
theorem RRow5607part4 : blocks chiPrefix (fun q => (q : Int)) 5607 5479 268 = (-25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5607 5479 268 20 5608 (-25) (0) (-25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5607 5459 5608 (by decide)) (by decide)
theorem RRow5607part3 : blocks chiPrefix (fun q => (q : Int)) 5607 5511 106 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5607 5511 106 32 268 (18) (-25) (-7)
    (by decide) (by decide) (by decide) (RRow5607part4) (by decide)
theorem RRow5607part2 : blocks chiPrefix (fun q => (q : Int)) 5607 5543 65 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5607 5543 65 32 106 (87) (-7) (80)
    (by decide) (by decide) (by decide) (RRow5607part3) (by decide)
theorem RRow5607part1 : blocks chiPrefix (fun q => (q : Int)) 5607 5575 33 = (168 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5607 5575 33 32 65 (88) (80) (168)
    (by decide) (by decide) (by decide) (RRow5607part2) (by decide)
theorem RRow5607part0 : blocks chiPrefix (fun q => (q : Int)) 5607 5607 1 = (6222 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5607 5607 1 32 33 (6054) (168) (6222)
    (by decide) (by decide) (by decide) (RRow5607part1) (by decide)
theorem RRow5607 : checkR 5607 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5607part0]
  decide
theorem ARow5607part4 : blocks rTable aTable 5607 5479 281 = (1838 : Int) := by
  exact blocks_piece rTable aTable 5607 5479 281 19 5608 (1838) (0) (1838)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5607 5460 5608 (by decide)) (by decide)
theorem ARow5607part3 : blocks rTable aTable 5607 5511 108 = (955 : Int) := by
  exact blocks_piece rTable aTable 5607 5511 108 32 281 (-883) (1838) (955)
    (by decide) (by decide) (by decide) (ARow5607part4) (by decide)
theorem ARow5607part2 : blocks rTable aTable 5607 5543 66 = (914 : Int) := by
  exact blocks_piece rTable aTable 5607 5543 66 32 108 (-41) (955) (914)
    (by decide) (by decide) (by decide) (ARow5607part3) (by decide)
theorem ARow5607part1 : blocks rTable aTable 5607 5575 34 = (591 : Int) := by
  exact blocks_piece rTable aTable 5607 5575 34 32 66 (-323) (914) (591)
    (by decide) (by decide) (by decide) (ARow5607part2) (by decide)
theorem ARow5607part0 : blocks rTable aTable 5607 5607 2 = (206 : Int) := by
  exact blocks_piece rTable aTable 5607 5607 2 32 34 (-385) (591) (206)
    (by decide) (by decide) (by decide) (ARow5607part1) (by decide)
theorem ARow5607 : checkA 5607 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5607 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5607part0]
  decide
theorem RRow5567part4 : blocks chiPrefix (fun q => (q : Int)) 5567 5439 266 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5567 5439 266 20 5568 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5567 5419 5568 (by decide)) (by decide)
theorem RRow5567part3 : blocks chiPrefix (fun q => (q : Int)) 5567 5471 106 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5567 5471 106 32 266 (1) (-3) (-2)
    (by decide) (by decide) (by decide) (RRow5567part4) (by decide)
theorem RRow5567part2 : blocks chiPrefix (fun q => (q : Int)) 5567 5503 65 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5567 5503 65 32 106 (88) (-2) (86)
    (by decide) (by decide) (by decide) (RRow5567part3) (by decide)
theorem RRow5567part1 : blocks chiPrefix (fun q => (q : Int)) 5567 5535 33 = (172 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5567 5535 33 32 65 (86) (86) (172)
    (by decide) (by decide) (by decide) (RRow5567part2) (by decide)
theorem RRow5567part0 : blocks chiPrefix (fun q => (q : Int)) 5567 5567 1 = (6182 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5567 5567 1 32 33 (6010) (172) (6182)
    (by decide) (by decide) (by decide) (RRow5567part1) (by decide)
theorem RRow5567 : checkR 5567 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5567part0]
  decide
theorem ARow5567part4 : blocks rTable aTable 5567 5439 279 = (1848 : Int) := by
  exact blocks_piece rTable aTable 5567 5439 279 19 5568 (1848) (0) (1848)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5567 5420 5568 (by decide)) (by decide)
theorem ARow5567part3 : blocks rTable aTable 5567 5471 108 = (957 : Int) := by
  exact blocks_piece rTable aTable 5567 5471 108 32 279 (-891) (1848) (957)
    (by decide) (by decide) (by decide) (ARow5567part4) (by decide)
theorem ARow5567part2 : blocks rTable aTable 5567 5503 66 = (912 : Int) := by
  exact blocks_piece rTable aTable 5567 5503 66 32 108 (-45) (957) (912)
    (by decide) (by decide) (by decide) (ARow5567part3) (by decide)
theorem ARow5567part1 : blocks rTable aTable 5567 5535 34 = (585 : Int) := by
  exact blocks_piece rTable aTable 5567 5535 34 32 66 (-327) (912) (585)
    (by decide) (by decide) (by decide) (ARow5567part2) (by decide)
theorem ARow5567part0 : blocks rTable aTable 5567 5567 2 = (198 : Int) := by
  exact blocks_piece rTable aTable 5567 5567 2 32 34 (-387) (585) (198)
    (by decide) (by decide) (by decide) (ARow5567part1) (by decide)
theorem ARow5567 : checkA 5567 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5567 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5567part0]
  decide
theorem RRow5527part4 : blocks chiPrefix (fun q => (q : Int)) 5527 5399 277 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5527 5399 277 19 5528 (-19) (0) (-19)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5527 5380 5528 (by decide)) (by decide)
theorem RRow5527part3 : blocks chiPrefix (fun q => (q : Int)) 5527 5431 107 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5527 5431 107 32 277 (20) (-19) (1)
    (by decide) (by decide) (by decide) (RRow5527part4) (by decide)
theorem RRow5527part2 : blocks chiPrefix (fun q => (q : Int)) 5527 5463 65 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5527 5463 65 32 107 (85) (1) (86)
    (by decide) (by decide) (by decide) (RRow5527part3) (by decide)
theorem RRow5527part1 : blocks chiPrefix (fun q => (q : Int)) 5527 5495 33 = (171 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5527 5495 33 32 65 (85) (86) (171)
    (by decide) (by decide) (by decide) (RRow5527part2) (by decide)
theorem RRow5527part0 : blocks chiPrefix (fun q => (q : Int)) 5527 5527 1 = (6138 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5527 5527 1 32 33 (5967) (171) (6138)
    (by decide) (by decide) (by decide) (RRow5527part1) (by decide)
theorem RRow5527 : checkR 5527 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5527part0]
  decide
theorem ARow5527part4 : blocks rTable aTable 5527 5399 291 = (1914 : Int) := by
  exact blocks_piece rTable aTable 5527 5399 291 18 5528 (1914) (0) (1914)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5527 5381 5528 (by decide)) (by decide)
theorem ARow5527part3 : blocks rTable aTable 5527 5431 109 = (963 : Int) := by
  exact blocks_piece rTable aTable 5527 5431 109 32 291 (-951) (1914) (963)
    (by decide) (by decide) (by decide) (ARow5527part4) (by decide)
theorem ARow5527part2 : blocks rTable aTable 5527 5463 66 = (918 : Int) := by
  exact blocks_piece rTable aTable 5527 5463 66 32 109 (-45) (963) (918)
    (by decide) (by decide) (by decide) (ARow5527part3) (by decide)
theorem ARow5527part1 : blocks rTable aTable 5527 5495 34 = (593 : Int) := by
  exact blocks_piece rTable aTable 5527 5495 34 32 66 (-325) (918) (593)
    (by decide) (by decide) (by decide) (ARow5527part2) (by decide)
theorem ARow5527part0 : blocks rTable aTable 5527 5527 2 = (182 : Int) := by
  exact blocks_piece rTable aTable 5527 5527 2 32 34 (-411) (593) (182)
    (by decide) (by decide) (by decide) (ARow5527part1) (by decide)
theorem ARow5527 : checkA 5527 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5527 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5527part0]
  decide
theorem RRow5488part4 : blocks chiPrefix (fun q => (q : Int)) 5488 5360 275 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5488 5360 275 19 5489 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5488 5341 5489 (by decide)) (by decide)
theorem RRow5488part3 : blocks chiPrefix (fun q => (q : Int)) 5488 5392 106 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5488 5392 106 32 275 (7) (-5) (2)
    (by decide) (by decide) (by decide) (RRow5488part4) (by decide)
theorem RRow5488part2 : blocks chiPrefix (fun q => (q : Int)) 5488 5424 65 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5488 5424 65 32 106 (84) (2) (86)
    (by decide) (by decide) (by decide) (RRow5488part3) (by decide)
theorem RRow5488part1 : blocks chiPrefix (fun q => (q : Int)) 5488 5456 33 = (173 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5488 5456 33 32 65 (87) (86) (173)
    (by decide) (by decide) (by decide) (RRow5488part2) (by decide)
theorem RRow5488part0 : blocks chiPrefix (fun q => (q : Int)) 5488 5488 1 = (6096 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5488 5488 1 32 33 (5923) (173) (6096)
    (by decide) (by decide) (by decide) (RRow5488part1) (by decide)
theorem RRow5488 : checkR 5488 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5488part0]
  decide
theorem ARow5488part4 : blocks rTable aTable 5488 5360 289 = (1915 : Int) := by
  exact blocks_piece rTable aTable 5488 5360 289 18 5489 (1915) (0) (1915)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5488 5342 5489 (by decide)) (by decide)
theorem ARow5488part3 : blocks rTable aTable 5488 5392 108 = (953 : Int) := by
  exact blocks_piece rTable aTable 5488 5392 108 32 289 (-962) (1915) (953)
    (by decide) (by decide) (by decide) (ARow5488part4) (by decide)
theorem ARow5488part2 : blocks rTable aTable 5488 5424 66 = (898 : Int) := by
  exact blocks_piece rTable aTable 5488 5424 66 32 108 (-55) (953) (898)
    (by decide) (by decide) (by decide) (ARow5488part3) (by decide)
theorem ARow5488part1 : blocks rTable aTable 5488 5456 34 = (629 : Int) := by
  exact blocks_piece rTable aTable 5488 5456 34 32 66 (-269) (898) (629)
    (by decide) (by decide) (by decide) (ARow5488part2) (by decide)
theorem ARow5488part0 : blocks rTable aTable 5488 5488 2 = (168 : Int) := by
  exact blocks_piece rTable aTable 5488 5488 2 32 34 (-461) (629) (168)
    (by decide) (by decide) (by decide) (ARow5488part1) (by decide)
theorem ARow5488 : checkA 5488 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5488 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5488part0]
  decide
theorem RRow5450part4 : blocks chiPrefix (fun q => (q : Int)) 5450 5322 287 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5450 5322 287 18 5451 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5450 5304 5451 (by decide)) (by decide)
theorem RRow5450part3 : blocks chiPrefix (fun q => (q : Int)) 5450 5354 107 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5450 5354 107 32 287 (2) (1) (3)
    (by decide) (by decide) (by decide) (RRow5450part4) (by decide)
theorem RRow5450part2 : blocks chiPrefix (fun q => (q : Int)) 5450 5386 65 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5450 5386 65 32 107 (86) (3) (89)
    (by decide) (by decide) (by decide) (RRow5450part3) (by decide)
theorem RRow5450part1 : blocks chiPrefix (fun q => (q : Int)) 5450 5418 33 = (173 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5450 5418 33 32 65 (84) (89) (173)
    (by decide) (by decide) (by decide) (RRow5450part2) (by decide)
theorem RRow5450part0 : blocks chiPrefix (fun q => (q : Int)) 5450 5450 1 = (6057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5450 5450 1 32 33 (5884) (173) (6057)
    (by decide) (by decide) (by decide) (RRow5450part1) (by decide)
theorem RRow5450 : checkR 5450 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5450part0]
  decide
theorem ARow5450part4 : blocks rTable aTable 5450 5322 303 = (2035 : Int) := by
  exact blocks_piece rTable aTable 5450 5322 303 17 5451 (2035) (0) (2035)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5450 5305 5451 (by decide)) (by decide)
theorem ARow5450part3 : blocks rTable aTable 5450 5354 110 = (980 : Int) := by
  exact blocks_piece rTable aTable 5450 5354 110 32 303 (-1055) (2035) (980)
    (by decide) (by decide) (by decide) (ARow5450part4) (by decide)
theorem ARow5450part2 : blocks rTable aTable 5450 5386 66 = (913 : Int) := by
  exact blocks_piece rTable aTable 5450 5386 66 32 110 (-67) (980) (913)
    (by decide) (by decide) (by decide) (ARow5450part3) (by decide)
theorem ARow5450part1 : blocks rTable aTable 5450 5418 34 = (640 : Int) := by
  exact blocks_piece rTable aTable 5450 5418 34 32 66 (-273) (913) (640)
    (by decide) (by decide) (by decide) (ARow5450part2) (by decide)
theorem ARow5450part0 : blocks rTable aTable 5450 5450 2 = (177 : Int) := by
  exact blocks_piece rTable aTable 5450 5450 2 32 34 (-463) (640) (177)
    (by decide) (by decide) (by decide) (ARow5450part1) (by decide)
theorem ARow5450 : checkA 5450 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5450 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5450part0]
  decide
theorem RRow5412part4 : blocks chiPrefix (fun q => (q : Int)) 5412 5284 285 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5412 5284 285 18 5413 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5412 5266 5413 (by decide)) (by decide)
theorem RRow5412part3 : blocks chiPrefix (fun q => (q : Int)) 5412 5316 107 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5412 5316 107 32 285 (18) (-14) (4)
    (by decide) (by decide) (by decide) (RRow5412part4) (by decide)
theorem RRow5412part2 : blocks chiPrefix (fun q => (q : Int)) 5412 5348 65 = (87 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5412 5348 65 32 107 (83) (4) (87)
    (by decide) (by decide) (by decide) (RRow5412part3) (by decide)
theorem RRow5412part1 : blocks chiPrefix (fun q => (q : Int)) 5412 5380 33 = (171 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5412 5380 33 32 65 (84) (87) (171)
    (by decide) (by decide) (by decide) (RRow5412part2) (by decide)
theorem RRow5412part0 : blocks chiPrefix (fun q => (q : Int)) 5412 5412 1 = (6015 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5412 5412 1 32 33 (5844) (171) (6015)
    (by decide) (by decide) (by decide) (RRow5412part1) (by decide)
theorem RRow5412 : checkR 5412 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5412part0]
  decide
theorem ARow5412part4 : blocks rTable aTable 5412 5284 301 = (2015 : Int) := by
  exact blocks_piece rTable aTable 5412 5284 301 17 5413 (2015) (0) (2015)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5412 5267 5413 (by decide)) (by decide)
theorem ARow5412part3 : blocks rTable aTable 5412 5316 109 = (972 : Int) := by
  exact blocks_piece rTable aTable 5412 5316 109 32 301 (-1043) (2015) (972)
    (by decide) (by decide) (by decide) (ARow5412part4) (by decide)
theorem ARow5412part2 : blocks rTable aTable 5412 5348 66 = (905 : Int) := by
  exact blocks_piece rTable aTable 5412 5348 66 32 109 (-67) (972) (905)
    (by decide) (by decide) (by decide) (ARow5412part3) (by decide)
theorem ARow5412part1 : blocks rTable aTable 5412 5380 34 = (636 : Int) := by
  exact blocks_piece rTable aTable 5412 5380 34 32 66 (-269) (905) (636)
    (by decide) (by decide) (by decide) (ARow5412part2) (by decide)
theorem ARow5412part0 : blocks rTable aTable 5412 5412 2 = (159 : Int) := by
  exact blocks_piece rTable aTable 5412 5412 2 32 34 (-477) (636) (159)
    (by decide) (by decide) (by decide) (ARow5412part1) (by decide)
theorem ARow5412 : checkA 5412 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5412 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5412part0]
  decide
theorem RHigh08single0 : (List.range' 129 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 6041 && true) = true
  simp only [RRow6041, Bool.true_and]
theorem RHigh08prefix0 : (List.range' 129 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh08single0
theorem RHigh08single1 : (List.range' 130 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5995 && true) = true
  simp only [RRow5995, Bool.true_and]
theorem RHigh08prefix1 : (List.range' 129 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 1 1 RHigh08prefix0 RHigh08single1
theorem RHigh08single2 : (List.range' 131 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5949 && true) = true
  simp only [RRow5949, Bool.true_and]
theorem RHigh08prefix2 : (List.range' 129 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 2 1 RHigh08prefix1 RHigh08single2
theorem RHigh08single3 : (List.range' 132 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5904 && true) = true
  simp only [RRow5904, Bool.true_and]
theorem RHigh08prefix3 : (List.range' 129 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 3 1 RHigh08prefix2 RHigh08single3
theorem RHigh08single4 : (List.range' 133 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5860 && true) = true
  simp only [RRow5860, Bool.true_and]
theorem RHigh08prefix4 : (List.range' 129 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 4 1 RHigh08prefix3 RHigh08single4
theorem RHigh08single5 : (List.range' 134 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5816 && true) = true
  simp only [RRow5816, Bool.true_and]
theorem RHigh08prefix5 : (List.range' 129 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 5 1 RHigh08prefix4 RHigh08single5
theorem RHigh08single6 : (List.range' 135 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5773 && true) = true
  simp only [RRow5773, Bool.true_and]
theorem RHigh08prefix6 : (List.range' 129 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 6 1 RHigh08prefix5 RHigh08single6
theorem RHigh08single7 : (List.range' 136 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5730 && true) = true
  simp only [RRow5730, Bool.true_and]
theorem RHigh08prefix7 : (List.range' 129 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 7 1 RHigh08prefix6 RHigh08single7
theorem RHigh08single8 : (List.range' 137 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5689 && true) = true
  simp only [RRow5689, Bool.true_and]
theorem RHigh08prefix8 : (List.range' 129 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 8 1 RHigh08prefix7 RHigh08single8
theorem RHigh08single9 : (List.range' 138 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5647 && true) = true
  simp only [RRow5647, Bool.true_and]
theorem RHigh08prefix9 : (List.range' 129 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 9 1 RHigh08prefix8 RHigh08single9
theorem RHigh08single10 : (List.range' 139 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5607 && true) = true
  simp only [RRow5607, Bool.true_and]
theorem RHigh08prefix10 : (List.range' 129 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 10 1 RHigh08prefix9 RHigh08single10
theorem RHigh08single11 : (List.range' 140 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5567 && true) = true
  simp only [RRow5567, Bool.true_and]
theorem RHigh08prefix11 : (List.range' 129 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 11 1 RHigh08prefix10 RHigh08single11
theorem RHigh08single12 : (List.range' 141 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5527 && true) = true
  simp only [RRow5527, Bool.true_and]
theorem RHigh08prefix12 : (List.range' 129 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 12 1 RHigh08prefix11 RHigh08single12
theorem RHigh08single13 : (List.range' 142 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5488 && true) = true
  simp only [RRow5488, Bool.true_and]
theorem RHigh08prefix13 : (List.range' 129 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 13 1 RHigh08prefix12 RHigh08single13
theorem RHigh08single14 : (List.range' 143 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5450 && true) = true
  simp only [RRow5450, Bool.true_and]
theorem RHigh08prefix14 : (List.range' 129 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 14 1 RHigh08prefix13 RHigh08single14
theorem RHigh08single15 : (List.range' 144 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5412 && true) = true
  simp only [RRow5412, Bool.true_and]
theorem RHigh08prefix15 : (List.range' 129 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 129 15 1 RHigh08prefix14 RHigh08single15
theorem RHigh08 : (List.range' 129 16).all (fun k => checkR (limit/k)) = true := RHigh08prefix15
theorem AHigh08single0 : (List.range' 129 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 6041 && true) = true
  simp only [ARow6041, Bool.true_and]
theorem AHigh08prefix0 : (List.range' 129 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh08single0
theorem AHigh08single1 : (List.range' 130 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5995 && true) = true
  simp only [ARow5995, Bool.true_and]
theorem AHigh08prefix1 : (List.range' 129 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 1 1 AHigh08prefix0 AHigh08single1
theorem AHigh08single2 : (List.range' 131 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5949 && true) = true
  simp only [ARow5949, Bool.true_and]
theorem AHigh08prefix2 : (List.range' 129 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 2 1 AHigh08prefix1 AHigh08single2
theorem AHigh08single3 : (List.range' 132 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5904 && true) = true
  simp only [ARow5904, Bool.true_and]
theorem AHigh08prefix3 : (List.range' 129 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 3 1 AHigh08prefix2 AHigh08single3
theorem AHigh08single4 : (List.range' 133 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5860 && true) = true
  simp only [ARow5860, Bool.true_and]
theorem AHigh08prefix4 : (List.range' 129 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 4 1 AHigh08prefix3 AHigh08single4
theorem AHigh08single5 : (List.range' 134 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5816 && true) = true
  simp only [ARow5816, Bool.true_and]
theorem AHigh08prefix5 : (List.range' 129 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 5 1 AHigh08prefix4 AHigh08single5
theorem AHigh08single6 : (List.range' 135 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5773 && true) = true
  simp only [ARow5773, Bool.true_and]
theorem AHigh08prefix6 : (List.range' 129 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 6 1 AHigh08prefix5 AHigh08single6
theorem AHigh08single7 : (List.range' 136 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5730 && true) = true
  simp only [ARow5730, Bool.true_and]
theorem AHigh08prefix7 : (List.range' 129 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 7 1 AHigh08prefix6 AHigh08single7
theorem AHigh08single8 : (List.range' 137 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5689 && true) = true
  simp only [ARow5689, Bool.true_and]
theorem AHigh08prefix8 : (List.range' 129 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 8 1 AHigh08prefix7 AHigh08single8
theorem AHigh08single9 : (List.range' 138 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5647 && true) = true
  simp only [ARow5647, Bool.true_and]
theorem AHigh08prefix9 : (List.range' 129 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 9 1 AHigh08prefix8 AHigh08single9
theorem AHigh08single10 : (List.range' 139 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5607 && true) = true
  simp only [ARow5607, Bool.true_and]
theorem AHigh08prefix10 : (List.range' 129 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 10 1 AHigh08prefix9 AHigh08single10
theorem AHigh08single11 : (List.range' 140 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5567 && true) = true
  simp only [ARow5567, Bool.true_and]
theorem AHigh08prefix11 : (List.range' 129 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 11 1 AHigh08prefix10 AHigh08single11
theorem AHigh08single12 : (List.range' 141 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5527 && true) = true
  simp only [ARow5527, Bool.true_and]
theorem AHigh08prefix12 : (List.range' 129 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 12 1 AHigh08prefix11 AHigh08single12
theorem AHigh08single13 : (List.range' 142 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5488 && true) = true
  simp only [ARow5488, Bool.true_and]
theorem AHigh08prefix13 : (List.range' 129 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 13 1 AHigh08prefix12 AHigh08single13
theorem AHigh08single14 : (List.range' 143 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5450 && true) = true
  simp only [ARow5450, Bool.true_and]
theorem AHigh08prefix14 : (List.range' 129 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 14 1 AHigh08prefix13 AHigh08single14
theorem AHigh08single15 : (List.range' 144 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5412 && true) = true
  simp only [ARow5412, Bool.true_and]
theorem AHigh08prefix15 : (List.range' 129 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 129 15 1 AHigh08prefix14 AHigh08single15
theorem AHigh08 : (List.range' 129 16).all (fun k => checkA (limit/k)) = true := AHigh08prefix15
end SunIdealNumeric

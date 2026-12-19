import IdealNumericParts
namespace SunIdealNumeric
theorem RRow5375part4 : blocks chiPrefix (fun q => (q : Int)) 5375 5247 299 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5375 5247 299 17 5376 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5375 5230 5376 (by decide)) (by decide)
theorem RRow5375part3 : blocks chiPrefix (fun q => (q : Int)) 5375 5279 108 = (-62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5375 5279 108 32 299 (-53) (-9) (-62)
    (by decide) (by decide) (by decide) (RRow5375part4) (by decide)
theorem RRow5375part2 : blocks chiPrefix (fun q => (q : Int)) 5375 5311 65 = (72 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5375 5311 65 32 108 (134) (-62) (72)
    (by decide) (by decide) (by decide) (RRow5375part3) (by decide)
theorem RRow5375part1 : blocks chiPrefix (fun q => (q : Int)) 5375 5343 33 = (156 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5375 5343 33 32 65 (84) (72) (156)
    (by decide) (by decide) (by decide) (RRow5375part2) (by decide)
theorem RRow5375part0 : blocks chiPrefix (fun q => (q : Int)) 5375 5375 1 = (5960 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5375 5375 1 32 33 (5804) (156) (5960)
    (by decide) (by decide) (by decide) (RRow5375part1) (by decide)
theorem RRow5375 : checkR 5375 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5375part0]
  decide
theorem ARow5375part4 : blocks rTable aTable 5375 5247 317 = (2040 : Int) := by
  exact blocks_piece rTable aTable 5375 5247 317 16 5376 (2040) (0) (2040)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5375 5231 5376 (by decide)) (by decide)
theorem ARow5375part3 : blocks rTable aTable 5375 5279 110 = (972 : Int) := by
  exact blocks_piece rTable aTable 5375 5279 110 32 317 (-1068) (2040) (972)
    (by decide) (by decide) (by decide) (ARow5375part4) (by decide)
theorem ARow5375part2 : blocks rTable aTable 5375 5311 66 = (897 : Int) := by
  exact blocks_piece rTable aTable 5375 5311 66 32 110 (-75) (972) (897)
    (by decide) (by decide) (by decide) (ARow5375part3) (by decide)
theorem ARow5375part1 : blocks rTable aTable 5375 5343 34 = (626 : Int) := by
  exact blocks_piece rTable aTable 5375 5343 34 32 66 (-271) (897) (626)
    (by decide) (by decide) (by decide) (ARow5375part2) (by decide)
theorem ARow5375part0 : blocks rTable aTable 5375 5375 2 = (150 : Int) := by
  exact blocks_piece rTable aTable 5375 5375 2 32 34 (-476) (626) (150)
    (by decide) (by decide) (by decide) (ARow5375part1) (by decide)
theorem ARow5375 : checkA 5375 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5375 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5375part0]
  decide
theorem RRow5338part4 : blocks chiPrefix (fun q => (q : Int)) 5338 5210 297 = (22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5338 5210 297 17 5339 (22) (0) (22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5338 5193 5339 (by decide)) (by decide)
theorem RRow5338part3 : blocks chiPrefix (fun q => (q : Int)) 5338 5242 107 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5338 5242 107 32 297 (-20) (22) (2)
    (by decide) (by decide) (by decide) (RRow5338part4) (by decide)
theorem RRow5338part2 : blocks chiPrefix (fun q => (q : Int)) 5338 5274 65 = (84 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5338 5274 65 32 107 (82) (2) (84)
    (by decide) (by decide) (by decide) (RRow5338part3) (by decide)
theorem RRow5338part1 : blocks chiPrefix (fun q => (q : Int)) 5338 5306 33 = (167 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5338 5306 33 32 65 (83) (84) (167)
    (by decide) (by decide) (by decide) (RRow5338part2) (by decide)
theorem RRow5338part0 : blocks chiPrefix (fun q => (q : Int)) 5338 5338 1 = (5930 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5338 5338 1 32 33 (5763) (167) (5930)
    (by decide) (by decide) (by decide) (RRow5338part1) (by decide)
theorem RRow5338 : checkR 5338 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5338part0]
  decide
theorem ARow5338part4 : blocks rTable aTable 5338 5210 315 = (2018 : Int) := by
  exact blocks_piece rTable aTable 5338 5210 315 16 5339 (2018) (0) (2018)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5338 5194 5339 (by decide)) (by decide)
theorem ARow5338part3 : blocks rTable aTable 5338 5242 109 = (976 : Int) := by
  exact blocks_piece rTable aTable 5338 5242 109 32 315 (-1042) (2018) (976)
    (by decide) (by decide) (by decide) (ARow5338part4) (by decide)
theorem ARow5338part2 : blocks rTable aTable 5338 5274 66 = (875 : Int) := by
  exact blocks_piece rTable aTable 5338 5274 66 32 109 (-101) (976) (875)
    (by decide) (by decide) (by decide) (ARow5338part3) (by decide)
theorem ARow5338part1 : blocks rTable aTable 5338 5306 34 = (634 : Int) := by
  exact blocks_piece rTable aTable 5338 5306 34 32 66 (-241) (875) (634)
    (by decide) (by decide) (by decide) (ARow5338part2) (by decide)
theorem ARow5338part0 : blocks rTable aTable 5338 5338 2 = (148 : Int) := by
  exact blocks_piece rTable aTable 5338 5338 2 32 34 (-486) (634) (148)
    (by decide) (by decide) (by decide) (ARow5338part1) (by decide)
theorem ARow5338 : checkA 5338 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5338 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5338part0]
  decide
theorem RRow5302part4 : blocks chiPrefix (fun q => (q : Int)) 5302 5174 312 = (18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5302 5174 312 16 5303 (18) (0) (18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5302 5158 5303 (by decide)) (by decide)
theorem RRow5302part3 : blocks chiPrefix (fun q => (q : Int)) 5302 5206 109 = (-43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5302 5206 109 32 312 (-61) (18) (-43)
    (by decide) (by decide) (by decide) (RRow5302part4) (by decide)
theorem RRow5302part2 : blocks chiPrefix (fun q => (q : Int)) 5302 5238 65 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5302 5238 65 32 109 (131) (-43) (88)
    (by decide) (by decide) (by decide) (RRow5302part3) (by decide)
theorem RRow5302part1 : blocks chiPrefix (fun q => (q : Int)) 5302 5270 33 = (171 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5302 5270 33 32 65 (83) (88) (171)
    (by decide) (by decide) (by decide) (RRow5302part2) (by decide)
theorem RRow5302part0 : blocks chiPrefix (fun q => (q : Int)) 5302 5302 1 = (5897 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5302 5302 1 32 33 (5726) (171) (5897)
    (by decide) (by decide) (by decide) (RRow5302part1) (by decide)
theorem RRow5302 : checkR 5302 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5302part0]
  decide
theorem ARow5302part4 : blocks rTable aTable 5302 5174 332 = (2005 : Int) := by
  exact blocks_piece rTable aTable 5302 5174 332 15 5303 (2005) (0) (2005)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5302 5159 5303 (by decide)) (by decide)
theorem ARow5302part3 : blocks rTable aTable 5302 5206 111 = (969 : Int) := by
  exact blocks_piece rTable aTable 5302 5206 111 32 332 (-1036) (2005) (969)
    (by decide) (by decide) (by decide) (ARow5302part4) (by decide)
theorem ARow5302part2 : blocks rTable aTable 5302 5238 66 = (870 : Int) := by
  exact blocks_piece rTable aTable 5302 5238 66 32 111 (-99) (969) (870)
    (by decide) (by decide) (by decide) (ARow5302part3) (by decide)
theorem ARow5302part1 : blocks rTable aTable 5302 5270 34 = (625 : Int) := by
  exact blocks_piece rTable aTable 5302 5270 34 32 66 (-245) (870) (625)
    (by decide) (by decide) (by decide) (ARow5302part2) (by decide)
theorem ARow5302part0 : blocks rTable aTable 5302 5302 2 = (151 : Int) := by
  exact blocks_piece rTable aTable 5302 5302 2 32 34 (-474) (625) (151)
    (by decide) (by decide) (by decide) (ARow5302part1) (by decide)
theorem ARow5302 : checkA 5302 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5302 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5302part0]
  decide
theorem RRow5266part4 : blocks chiPrefix (fun q => (q : Int)) 5266 5138 310 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5266 5138 310 16 5267 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5266 5122 5267 (by decide)) (by decide)
theorem RRow5266part3 : blocks chiPrefix (fun q => (q : Int)) 5266 5170 108 = (-50 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5266 5170 108 32 310 (-49) (-1) (-50)
    (by decide) (by decide) (by decide) (RRow5266part4) (by decide)
theorem RRow5266part2 : blocks chiPrefix (fun q => (q : Int)) 5266 5202 65 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5266 5202 65 32 108 (132) (-50) (82)
    (by decide) (by decide) (by decide) (RRow5266part3) (by decide)
theorem RRow5266part1 : blocks chiPrefix (fun q => (q : Int)) 5266 5234 33 = (163 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5266 5234 33 32 65 (81) (82) (163)
    (by decide) (by decide) (by decide) (RRow5266part2) (by decide)
theorem RRow5266part0 : blocks chiPrefix (fun q => (q : Int)) 5266 5266 1 = (5849 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5266 5266 1 32 33 (5686) (163) (5849)
    (by decide) (by decide) (by decide) (RRow5266part1) (by decide)
theorem RRow5266 : checkR 5266 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5266part0]
  decide
theorem ARow5266part4 : blocks rTable aTable 5266 5138 330 = (1989 : Int) := by
  exact blocks_piece rTable aTable 5266 5138 330 15 5267 (1989) (0) (1989)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5266 5123 5267 (by decide)) (by decide)
theorem ARow5266part3 : blocks rTable aTable 5266 5170 110 = (971 : Int) := by
  exact blocks_piece rTable aTable 5266 5170 110 32 330 (-1018) (1989) (971)
    (by decide) (by decide) (by decide) (ARow5266part4) (by decide)
theorem ARow5266part2 : blocks rTable aTable 5266 5202 66 = (872 : Int) := by
  exact blocks_piece rTable aTable 5266 5202 66 32 110 (-99) (971) (872)
    (by decide) (by decide) (by decide) (ARow5266part3) (by decide)
theorem ARow5266part1 : blocks rTable aTable 5266 5234 34 = (609 : Int) := by
  exact blocks_piece rTable aTable 5266 5234 34 32 66 (-263) (872) (609)
    (by decide) (by decide) (by decide) (ARow5266part2) (by decide)
theorem ARow5266part0 : blocks rTable aTable 5266 5266 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 5266 5266 2 32 34 (-490) (609) (119)
    (by decide) (by decide) (by decide) (ARow5266part1) (by decide)
theorem ARow5266 : checkA 5266 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5266 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5266part0]
  decide
theorem RRow5230part4 : blocks chiPrefix (fun q => (q : Int)) 5230 5102 327 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5230 5102 327 15 5231 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5230 5087 5231 (by decide)) (by decide)
theorem RRow5230part3 : blocks chiPrefix (fun q => (q : Int)) 5230 5134 109 = (-40 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5230 5134 109 32 327 (-43) (3) (-40)
    (by decide) (by decide) (by decide) (RRow5230part4) (by decide)
theorem RRow5230part2 : blocks chiPrefix (fun q => (q : Int)) 5230 5166 65 = (88 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5230 5166 65 32 109 (128) (-40) (88)
    (by decide) (by decide) (by decide) (RRow5230part3) (by decide)
theorem RRow5230part1 : blocks chiPrefix (fun q => (q : Int)) 5230 5198 33 = (167 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5230 5198 33 32 65 (79) (88) (167)
    (by decide) (by decide) (by decide) (RRow5230part2) (by decide)
theorem RRow5230part0 : blocks chiPrefix (fun q => (q : Int)) 5230 5230 1 = (5813 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5230 5230 1 32 33 (5646) (167) (5813)
    (by decide) (by decide) (by decide) (RRow5230part1) (by decide)
theorem RRow5230 : checkR 5230 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5230part0]
  decide
theorem ARow5230part4 : blocks rTable aTable 5230 5102 349 = (1992 : Int) := by
  exact blocks_piece rTable aTable 5230 5102 349 14 5231 (1992) (0) (1992)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5230 5088 5231 (by decide)) (by decide)
theorem ARow5230part3 : blocks rTable aTable 5230 5134 112 = (967 : Int) := by
  exact blocks_piece rTable aTable 5230 5134 112 32 349 (-1025) (1992) (967)
    (by decide) (by decide) (by decide) (ARow5230part4) (by decide)
theorem ARow5230part2 : blocks rTable aTable 5230 5166 66 = (876 : Int) := by
  exact blocks_piece rTable aTable 5230 5166 66 32 112 (-91) (967) (876)
    (by decide) (by decide) (by decide) (ARow5230part3) (by decide)
theorem ARow5230part1 : blocks rTable aTable 5230 5198 34 = (621 : Int) := by
  exact blocks_piece rTable aTable 5230 5198 34 32 66 (-255) (876) (621)
    (by decide) (by decide) (by decide) (ARow5230part2) (by decide)
theorem ARow5230part0 : blocks rTable aTable 5230 5230 2 = (135 : Int) := by
  exact blocks_piece rTable aTable 5230 5230 2 32 34 (-486) (621) (135)
    (by decide) (by decide) (by decide) (ARow5230part1) (by decide)
theorem ARow5230 : checkA 5230 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5230 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5230part0]
  decide
theorem RRow5196part4 : blocks chiPrefix (fun q => (q : Int)) 5196 5068 325 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5196 5068 325 15 5197 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5196 5053 5197 (by decide)) (by decide)
theorem RRow5196part3 : blocks chiPrefix (fun q => (q : Int)) 5196 5100 109 = (-51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5196 5100 109 32 325 (-36) (-15) (-51)
    (by decide) (by decide) (by decide) (RRow5196part4) (by decide)
theorem RRow5196part2 : blocks chiPrefix (fun q => (q : Int)) 5196 5132 65 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5196 5132 65 32 109 (129) (-51) (78)
    (by decide) (by decide) (by decide) (RRow5196part3) (by decide)
theorem RRow5196part1 : blocks chiPrefix (fun q => (q : Int)) 5196 5164 33 = (158 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5196 5164 33 32 65 (80) (78) (158)
    (by decide) (by decide) (by decide) (RRow5196part2) (by decide)
theorem RRow5196part0 : blocks chiPrefix (fun q => (q : Int)) 5196 5196 1 = (5768 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5196 5196 1 32 33 (5610) (158) (5768)
    (by decide) (by decide) (by decide) (RRow5196part1) (by decide)
theorem RRow5196 : checkR 5196 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5196part0]
  decide
theorem ARow5196part4 : blocks rTable aTable 5196 5068 347 = (1965 : Int) := by
  exact blocks_piece rTable aTable 5196 5068 347 14 5197 (1965) (0) (1965)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5196 5054 5197 (by decide)) (by decide)
theorem ARow5196part3 : blocks rTable aTable 5196 5100 111 = (977 : Int) := by
  exact blocks_piece rTable aTable 5196 5100 111 32 347 (-988) (1965) (977)
    (by decide) (by decide) (by decide) (ARow5196part4) (by decide)
theorem ARow5196part2 : blocks rTable aTable 5196 5132 66 = (870 : Int) := by
  exact blocks_piece rTable aTable 5196 5132 66 32 111 (-107) (977) (870)
    (by decide) (by decide) (by decide) (ARow5196part3) (by decide)
theorem ARow5196part1 : blocks rTable aTable 5196 5164 34 = (641 : Int) := by
  exact blocks_piece rTable aTable 5196 5164 34 32 66 (-229) (870) (641)
    (by decide) (by decide) (by decide) (ARow5196part2) (by decide)
theorem ARow5196part0 : blocks rTable aTable 5196 5196 2 = (122 : Int) := by
  exact blocks_piece rTable aTable 5196 5196 2 32 34 (-519) (641) (122)
    (by decide) (by decide) (by decide) (ARow5196part1) (by decide)
theorem ARow5196 : checkA 5196 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5196 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5196part0]
  decide
theorem RRow5161part4 : blocks chiPrefix (fun q => (q : Int)) 5161 5033 345 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5161 5033 345 14 5162 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5161 5019 5162 (by decide)) (by decide)
theorem RRow5161part3 : blocks chiPrefix (fun q => (q : Int)) 5161 5065 110 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5161 5065 110 32 345 (-21) (14) (-7)
    (by decide) (by decide) (by decide) (RRow5161part4) (by decide)
theorem RRow5161part2 : blocks chiPrefix (fun q => (q : Int)) 5161 5097 65 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5161 5097 65 32 110 (80) (-7) (73)
    (by decide) (by decide) (by decide) (RRow5161part3) (by decide)
theorem RRow5161part1 : blocks chiPrefix (fun q => (q : Int)) 5161 5129 33 = (155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5161 5129 33 32 65 (82) (73) (155)
    (by decide) (by decide) (by decide) (RRow5161part2) (by decide)
theorem RRow5161part0 : blocks chiPrefix (fun q => (q : Int)) 5161 5161 1 = (5727 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5161 5161 1 32 33 (5572) (155) (5727)
    (by decide) (by decide) (by decide) (RRow5161part1) (by decide)
theorem RRow5161 : checkR 5161 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5161part0]
  decide
theorem ARow5161part4 : blocks rTable aTable 5161 5033 369 = (1979 : Int) := by
  exact blocks_piece rTable aTable 5161 5033 369 13 5162 (1979) (0) (1979)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5161 5020 5162 (by decide)) (by decide)
theorem ARow5161part3 : blocks rTable aTable 5161 5065 113 = (964 : Int) := by
  exact blocks_piece rTable aTable 5161 5065 113 32 369 (-1015) (1979) (964)
    (by decide) (by decide) (by decide) (ARow5161part4) (by decide)
theorem ARow5161part2 : blocks rTable aTable 5161 5097 66 = (873 : Int) := by
  exact blocks_piece rTable aTable 5161 5097 66 32 113 (-91) (964) (873)
    (by decide) (by decide) (by decide) (ARow5161part3) (by decide)
theorem ARow5161part1 : blocks rTable aTable 5161 5129 34 = (614 : Int) := by
  exact blocks_piece rTable aTable 5161 5129 34 32 66 (-259) (873) (614)
    (by decide) (by decide) (by decide) (ARow5161part2) (by decide)
theorem ARow5161part0 : blocks rTable aTable 5161 5161 2 = (124 : Int) := by
  exact blocks_piece rTable aTable 5161 5161 2 32 34 (-490) (614) (124)
    (by decide) (by decide) (by decide) (ARow5161part1) (by decide)
theorem ARow5161 : checkA 5161 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5161 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5161part0]
  decide
theorem RRow5127part4 : blocks chiPrefix (fun q => (q : Int)) 5127 4999 342 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5127 4999 342 14 5128 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5127 4985 5128 (by decide)) (by decide)
theorem RRow5127part3 : blocks chiPrefix (fun q => (q : Int)) 5127 5031 110 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5127 5031 110 32 342 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (RRow5127part4) (by decide)
theorem RRow5127part2 : blocks chiPrefix (fun q => (q : Int)) 5127 5063 65 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5127 5063 65 32 110 (79) (-3) (76)
    (by decide) (by decide) (by decide) (RRow5127part3) (by decide)
theorem RRow5127part1 : blocks chiPrefix (fun q => (q : Int)) 5127 5095 33 = (155 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5127 5095 33 32 65 (79) (76) (155)
    (by decide) (by decide) (by decide) (RRow5127part2) (by decide)
theorem RRow5127part0 : blocks chiPrefix (fun q => (q : Int)) 5127 5127 1 = (5691 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5127 5127 1 32 33 (5536) (155) (5691)
    (by decide) (by decide) (by decide) (RRow5127part1) (by decide)
theorem RRow5127 : checkR 5127 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5127part0]
  decide
theorem ARow5127part4 : blocks rTable aTable 5127 4999 367 = (1971 : Int) := by
  exact blocks_piece rTable aTable 5127 4999 367 13 5128 (1971) (0) (1971)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5127 4986 5128 (by decide)) (by decide)
theorem ARow5127part3 : blocks rTable aTable 5127 5031 112 = (948 : Int) := by
  exact blocks_piece rTable aTable 5127 5031 112 32 367 (-1023) (1971) (948)
    (by decide) (by decide) (by decide) (ARow5127part4) (by decide)
theorem ARow5127part2 : blocks rTable aTable 5127 5063 66 = (861 : Int) := by
  exact blocks_piece rTable aTable 5127 5063 66 32 112 (-87) (948) (861)
    (by decide) (by decide) (by decide) (ARow5127part3) (by decide)
theorem ARow5127part1 : blocks rTable aTable 5127 5095 34 = (606 : Int) := by
  exact blocks_piece rTable aTable 5127 5095 34 32 66 (-255) (861) (606)
    (by decide) (by decide) (by decide) (ARow5127part2) (by decide)
theorem ARow5127part0 : blocks rTable aTable 5127 5127 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 5127 5127 2 32 34 (-490) (606) (116)
    (by decide) (by decide) (by decide) (ARow5127part1) (by decide)
theorem ARow5127 : checkA 5127 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5127 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5127part0]
  decide
theorem RRow5094part4 : blocks chiPrefix (fun q => (q : Int)) 5094 4966 364 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5094 4966 364 13 5095 (-15) (0) (-15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5094 4953 5095 (by decide)) (by decide)
theorem RRow5094part3 : blocks chiPrefix (fun q => (q : Int)) 5094 4998 111 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5094 4998 111 32 364 (21) (-15) (6)
    (by decide) (by decide) (by decide) (RRow5094part4) (by decide)
theorem RRow5094part2 : blocks chiPrefix (fun q => (q : Int)) 5094 5030 65 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5094 5030 65 32 111 (80) (6) (86)
    (by decide) (by decide) (by decide) (RRow5094part3) (by decide)
theorem RRow5094part1 : blocks chiPrefix (fun q => (q : Int)) 5094 5062 33 = (165 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5094 5062 33 32 65 (79) (86) (165)
    (by decide) (by decide) (by decide) (RRow5094part2) (by decide)
theorem RRow5094part0 : blocks chiPrefix (fun q => (q : Int)) 5094 5094 1 = (5667 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5094 5094 1 32 33 (5502) (165) (5667)
    (by decide) (by decide) (by decide) (RRow5094part1) (by decide)
theorem RRow5094 : checkR 5094 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5094part0]
  decide
theorem ARow5094part4 : blocks rTable aTable 5094 4966 392 = (1989 : Int) := by
  exact blocks_piece rTable aTable 5094 4966 392 12 5095 (1989) (0) (1989)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5094 4954 5095 (by decide)) (by decide)
theorem ARow5094part3 : blocks rTable aTable 5094 4998 114 = (950 : Int) := by
  exact blocks_piece rTable aTable 5094 4998 114 32 392 (-1039) (1989) (950)
    (by decide) (by decide) (by decide) (ARow5094part4) (by decide)
theorem ARow5094part2 : blocks rTable aTable 5094 5030 66 = (847 : Int) := by
  exact blocks_piece rTable aTable 5094 5030 66 32 114 (-103) (950) (847)
    (by decide) (by decide) (by decide) (ARow5094part3) (by decide)
theorem ARow5094part1 : blocks rTable aTable 5094 5062 34 = (604 : Int) := by
  exact blocks_piece rTable aTable 5094 5062 34 32 66 (-243) (847) (604)
    (by decide) (by decide) (by decide) (ARow5094part2) (by decide)
theorem ARow5094part0 : blocks rTable aTable 5094 5094 2 = (100 : Int) := by
  exact blocks_piece rTable aTable 5094 5094 2 32 34 (-504) (604) (100)
    (by decide) (by decide) (by decide) (ARow5094part1) (by decide)
theorem ARow5094 : checkA 5094 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5094 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5094part0]
  decide
theorem RRow5061part4 : blocks chiPrefix (fun q => (q : Int)) 5061 4933 362 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5061 4933 362 13 5062 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5061 4920 5062 (by decide)) (by decide)
theorem RRow5061part3 : blocks chiPrefix (fun q => (q : Int)) 5061 4965 111 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5061 4965 111 32 362 (4) (2) (6)
    (by decide) (by decide) (by decide) (RRow5061part4) (by decide)
theorem RRow5061part2 : blocks chiPrefix (fun q => (q : Int)) 5061 4997 65 = (83 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5061 4997 65 32 111 (77) (6) (83)
    (by decide) (by decide) (by decide) (RRow5061part3) (by decide)
theorem RRow5061part1 : blocks chiPrefix (fun q => (q : Int)) 5061 5029 33 = (162 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5061 5029 33 32 65 (79) (83) (162)
    (by decide) (by decide) (by decide) (RRow5061part2) (by decide)
theorem RRow5061part0 : blocks chiPrefix (fun q => (q : Int)) 5061 5061 1 = (5625 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5061 5061 1 32 33 (5463) (162) (5625)
    (by decide) (by decide) (by decide) (RRow5061part1) (by decide)
theorem RRow5061 : checkR 5061 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5061part0]
  decide
theorem ARow5061part4 : blocks rTable aTable 5061 4933 390 = (1977 : Int) := by
  exact blocks_piece rTable aTable 5061 4933 390 12 5062 (1977) (0) (1977)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5061 4921 5062 (by decide)) (by decide)
theorem ARow5061part3 : blocks rTable aTable 5061 4965 113 = (944 : Int) := by
  exact blocks_piece rTable aTable 5061 4965 113 32 390 (-1033) (1977) (944)
    (by decide) (by decide) (by decide) (ARow5061part4) (by decide)
theorem ARow5061part2 : blocks rTable aTable 5061 4997 66 = (853 : Int) := by
  exact blocks_piece rTable aTable 5061 4997 66 32 113 (-91) (944) (853)
    (by decide) (by decide) (by decide) (ARow5061part3) (by decide)
theorem ARow5061part1 : blocks rTable aTable 5061 5029 34 = (606 : Int) := by
  exact blocks_piece rTable aTable 5061 5029 34 32 66 (-247) (853) (606)
    (by decide) (by decide) (by decide) (ARow5061part2) (by decide)
theorem ARow5061part0 : blocks rTable aTable 5061 5061 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 5061 5061 2 32 34 (-512) (606) (94)
    (by decide) (by decide) (by decide) (ARow5061part1) (by decide)
theorem ARow5061 : checkA 5061 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5061 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5061part0]
  decide
theorem RRow5028part4 : blocks chiPrefix (fun q => (q : Int)) 5028 4900 387 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5028 4900 387 12 5029 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 5028 4888 5029 (by decide)) (by decide)
theorem RRow5028part3 : blocks chiPrefix (fun q => (q : Int)) 5028 4932 112 = (43 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5028 4932 112 32 387 (39) (4) (43)
    (by decide) (by decide) (by decide) (RRow5028part4) (by decide)
theorem RRow5028part2 : blocks chiPrefix (fun q => (q : Int)) 5028 4964 65 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5028 4964 65 32 112 (34) (43) (77)
    (by decide) (by decide) (by decide) (RRow5028part3) (by decide)
theorem RRow5028part1 : blocks chiPrefix (fun q => (q : Int)) 5028 4996 33 = (157 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5028 4996 33 32 65 (80) (77) (157)
    (by decide) (by decide) (by decide) (RRow5028part2) (by decide)
theorem RRow5028part0 : blocks chiPrefix (fun q => (q : Int)) 5028 5028 1 = (5586 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 5028 5028 1 32 33 (5429) (157) (5586)
    (by decide) (by decide) (by decide) (RRow5028part1) (by decide)
theorem RRow5028 : checkR 5028 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow5028part0]
  decide
theorem ARow5028part4 : blocks rTable aTable 5028 4900 420 = (2002 : Int) := by
  exact blocks_piece rTable aTable 5028 4900 420 11 5029 (2002) (0) (2002)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 5028 4889 5029 (by decide)) (by decide)
theorem ARow5028part3 : blocks rTable aTable 5028 4932 115 = (977 : Int) := by
  exact blocks_piece rTable aTable 5028 4932 115 32 420 (-1025) (2002) (977)
    (by decide) (by decide) (by decide) (ARow5028part4) (by decide)
theorem ARow5028part2 : blocks rTable aTable 5028 4964 66 = (838 : Int) := by
  exact blocks_piece rTable aTable 5028 4964 66 32 115 (-139) (977) (838)
    (by decide) (by decide) (by decide) (ARow5028part3) (by decide)
theorem ARow5028part1 : blocks rTable aTable 5028 4996 34 = (607 : Int) := by
  exact blocks_piece rTable aTable 5028 4996 34 32 66 (-231) (838) (607)
    (by decide) (by decide) (by decide) (ARow5028part2) (by decide)
theorem ARow5028part0 : blocks rTable aTable 5028 5028 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 5028 5028 2 32 34 (-536) (607) (71)
    (by decide) (by decide) (by decide) (ARow5028part1) (by decide)
theorem ARow5028 : checkA 5028 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (5028 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow5028part0]
  decide
theorem RRow4996part4 : blocks chiPrefix (fun q => (q : Int)) 4996 4868 385 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4996 4868 385 12 4997 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4996 4856 4997 (by decide)) (by decide)
theorem RRow4996part3 : blocks chiPrefix (fun q => (q : Int)) 4996 4900 112 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4996 4900 112 32 385 (31) (11) (42)
    (by decide) (by decide) (by decide) (RRow4996part4) (by decide)
theorem RRow4996part2 : blocks chiPrefix (fun q => (q : Int)) 4996 4932 65 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4996 4932 65 32 112 (33) (42) (75)
    (by decide) (by decide) (by decide) (RRow4996part3) (by decide)
theorem RRow4996part1 : blocks chiPrefix (fun q => (q : Int)) 4996 4964 33 = (150 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4996 4964 33 32 65 (75) (75) (150)
    (by decide) (by decide) (by decide) (RRow4996part2) (by decide)
theorem RRow4996part0 : blocks chiPrefix (fun q => (q : Int)) 4996 4996 1 = (5543 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4996 4996 1 32 33 (5393) (150) (5543)
    (by decide) (by decide) (by decide) (RRow4996part1) (by decide)
theorem RRow4996 : checkR 4996 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4996part0]
  decide
theorem ARow4996part4 : blocks rTable aTable 4996 4868 417 = (1998 : Int) := by
  exact blocks_piece rTable aTable 4996 4868 417 11 4997 (1998) (0) (1998)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4996 4857 4997 (by decide)) (by decide)
theorem ARow4996part3 : blocks rTable aTable 4996 4900 114 = (954 : Int) := by
  exact blocks_piece rTable aTable 4996 4900 114 32 417 (-1044) (1998) (954)
    (by decide) (by decide) (by decide) (ARow4996part4) (by decide)
theorem ARow4996part2 : blocks rTable aTable 4996 4932 66 = (838 : Int) := by
  exact blocks_piece rTable aTable 4996 4932 66 32 114 (-116) (954) (838)
    (by decide) (by decide) (by decide) (ARow4996part3) (by decide)
theorem ARow4996part1 : blocks rTable aTable 4996 4964 34 = (602 : Int) := by
  exact blocks_piece rTable aTable 4996 4964 34 32 66 (-236) (838) (602)
    (by decide) (by decide) (by decide) (ARow4996part2) (by decide)
theorem ARow4996part0 : blocks rTable aTable 4996 4996 2 = (76 : Int) := by
  exact blocks_piece rTable aTable 4996 4996 2 32 34 (-526) (602) (76)
    (by decide) (by decide) (by decide) (ARow4996part1) (by decide)
theorem ARow4996 : checkA 4996 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4996 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4996part0]
  decide
theorem RRow4964part4 : blocks chiPrefix (fun q => (q : Int)) 4964 4836 414 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4964 4836 414 11 4965 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4964 4825 4965 (by decide)) (by decide)
theorem RRow4964part3 : blocks chiPrefix (fun q => (q : Int)) 4964 4868 113 = (46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4964 4868 113 32 414 (45) (1) (46)
    (by decide) (by decide) (by decide) (RRow4964part4) (by decide)
theorem RRow4964part2 : blocks chiPrefix (fun q => (q : Int)) 4964 4900 65 = (81 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4964 4900 65 32 113 (35) (46) (81)
    (by decide) (by decide) (by decide) (RRow4964part3) (by decide)
theorem RRow4964part1 : blocks chiPrefix (fun q => (q : Int)) 4964 4932 33 = (159 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4964 4932 33 32 65 (78) (81) (159)
    (by decide) (by decide) (by decide) (RRow4964part2) (by decide)
theorem RRow4964part0 : blocks chiPrefix (fun q => (q : Int)) 4964 4964 1 = (5519 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4964 4964 1 32 33 (5360) (159) (5519)
    (by decide) (by decide) (by decide) (RRow4964part1) (by decide)
theorem RRow4964 : checkR 4964 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4964part0]
  decide
theorem ARow4964part4 : blocks rTable aTable 4964 4836 452 = (1954 : Int) := by
  exact blocks_piece rTable aTable 4964 4836 452 10 4965 (1954) (0) (1954)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4964 4826 4965 (by decide)) (by decide)
theorem ARow4964part3 : blocks rTable aTable 4964 4868 116 = (950 : Int) := by
  exact blocks_piece rTable aTable 4964 4868 116 32 452 (-1004) (1954) (950)
    (by decide) (by decide) (by decide) (ARow4964part4) (by decide)
theorem ARow4964part2 : blocks rTable aTable 4964 4900 66 = (830 : Int) := by
  exact blocks_piece rTable aTable 4964 4900 66 32 116 (-120) (950) (830)
    (by decide) (by decide) (by decide) (ARow4964part3) (by decide)
theorem ARow4964part1 : blocks rTable aTable 4964 4932 34 = (602 : Int) := by
  exact blocks_piece rTable aTable 4964 4932 34 32 66 (-228) (830) (602)
    (by decide) (by decide) (by decide) (ARow4964part2) (by decide)
theorem ARow4964part0 : blocks rTable aTable 4964 4964 2 = (68 : Int) := by
  exact blocks_piece rTable aTable 4964 4964 2 32 34 (-534) (602) (68)
    (by decide) (by decide) (by decide) (ARow4964part1) (by decide)
theorem ARow4964 : checkA 4964 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4964 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4964part0]
  decide
theorem RRow4932part4 : blocks chiPrefix (fun q => (q : Int)) 4932 4804 412 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4932 4804 412 11 4933 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4932 4793 4933 (by decide)) (by decide)
theorem RRow4932part3 : blocks chiPrefix (fun q => (q : Int)) 4932 4836 113 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4932 4836 113 32 412 (55) (-11) (44)
    (by decide) (by decide) (by decide) (RRow4932part4) (by decide)
theorem RRow4932part2 : blocks chiPrefix (fun q => (q : Int)) 4932 4868 65 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4932 4868 65 32 113 (31) (44) (75)
    (by decide) (by decide) (by decide) (RRow4932part3) (by decide)
theorem RRow4932part1 : blocks chiPrefix (fun q => (q : Int)) 4932 4900 33 = (151 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4932 4900 33 32 65 (76) (75) (151)
    (by decide) (by decide) (by decide) (RRow4932part2) (by decide)
theorem RRow4932part0 : blocks chiPrefix (fun q => (q : Int)) 4932 4932 1 = (5477 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4932 4932 1 32 33 (5326) (151) (5477)
    (by decide) (by decide) (by decide) (RRow4932part1) (by decide)
theorem RRow4932 : checkR 4932 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4932part0]
  decide
theorem ARow4932part4 : blocks rTable aTable 4932 4804 449 = (1959 : Int) := by
  exact blocks_piece rTable aTable 4932 4804 449 10 4933 (1959) (0) (1959)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4932 4794 4933 (by decide)) (by decide)
theorem ARow4932part3 : blocks rTable aTable 4932 4836 115 = (958 : Int) := by
  exact blocks_piece rTable aTable 4932 4836 115 32 449 (-1001) (1959) (958)
    (by decide) (by decide) (by decide) (ARow4932part4) (by decide)
theorem ARow4932part2 : blocks rTable aTable 4932 4868 66 = (832 : Int) := by
  exact blocks_piece rTable aTable 4932 4868 66 32 115 (-126) (958) (832)
    (by decide) (by decide) (by decide) (ARow4932part3) (by decide)
theorem ARow4932part1 : blocks rTable aTable 4932 4900 34 = (608 : Int) := by
  exact blocks_piece rTable aTable 4932 4900 34 32 66 (-224) (832) (608)
    (by decide) (by decide) (by decide) (ARow4932part2) (by decide)
theorem ARow4932part0 : blocks rTable aTable 4932 4932 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 4932 4932 2 32 34 (-550) (608) (58)
    (by decide) (by decide) (by decide) (ARow4932part1) (by decide)
theorem ARow4932 : checkA 4932 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4932 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4932part0]
  decide
theorem RRow4901part4 : blocks chiPrefix (fun q => (q : Int)) 4901 4773 409 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4901 4773 409 11 4902 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4901 4762 4902 (by decide)) (by decide)
theorem RRow4901part3 : blocks chiPrefix (fun q => (q : Int)) 4901 4805 112 = (44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4901 4805 112 32 409 (32) (12) (44)
    (by decide) (by decide) (by decide) (RRow4901part4) (by decide)
theorem RRow4901part2 : blocks chiPrefix (fun q => (q : Int)) 4901 4837 65 = (77 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4901 4837 65 32 112 (33) (44) (77)
    (by decide) (by decide) (by decide) (RRow4901part3) (by decide)
theorem RRow4901part1 : blocks chiPrefix (fun q => (q : Int)) 4901 4869 33 = (154 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4901 4869 33 32 65 (77) (77) (154)
    (by decide) (by decide) (by decide) (RRow4901part2) (by decide)
theorem RRow4901part0 : blocks chiPrefix (fun q => (q : Int)) 4901 4901 1 = (5443 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4901 4901 1 32 33 (5289) (154) (5443)
    (by decide) (by decide) (by decide) (RRow4901part1) (by decide)
theorem RRow4901 : checkR 4901 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4901part0]
  decide
theorem ARow4901part4 : blocks rTable aTable 4901 4773 446 = (1933 : Int) := by
  exact blocks_piece rTable aTable 4901 4773 446 10 4902 (1933) (0) (1933)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4901 4763 4902 (by decide)) (by decide)
theorem ARow4901part3 : blocks rTable aTable 4901 4805 114 = (948 : Int) := by
  exact blocks_piece rTable aTable 4901 4805 114 32 446 (-985) (1933) (948)
    (by decide) (by decide) (by decide) (ARow4901part4) (by decide)
theorem ARow4901part2 : blocks rTable aTable 4901 4837 66 = (822 : Int) := by
  exact blocks_piece rTable aTable 4901 4837 66 32 114 (-126) (948) (822)
    (by decide) (by decide) (by decide) (ARow4901part3) (by decide)
theorem ARow4901part1 : blocks rTable aTable 4901 4869 34 = (596 : Int) := by
  exact blocks_piece rTable aTable 4901 4869 34 32 66 (-226) (822) (596)
    (by decide) (by decide) (by decide) (ARow4901part2) (by decide)
theorem ARow4901part0 : blocks rTable aTable 4901 4901 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 4901 4901 2 32 34 (-544) (596) (52)
    (by decide) (by decide) (by decide) (ARow4901part1) (by decide)
theorem ARow4901 : checkA 4901 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4901 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4901part0]
  decide
theorem RRow4871part4 : blocks chiPrefix (fun q => (q : Int)) 4871 4743 443 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4871 4743 443 10 4872 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4871 4733 4872 (by decide)) (by decide)
theorem RRow4871part3 : blocks chiPrefix (fun q => (q : Int)) 4871 4775 114 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4871 4775 114 32 443 (3) (-3) (0)
    (by decide) (by decide) (by decide) (RRow4871part4) (by decide)
theorem RRow4871part2 : blocks chiPrefix (fun q => (q : Int)) 4871 4807 65 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4871 4807 65 32 114 (75) (0) (75)
    (by decide) (by decide) (by decide) (RRow4871part3) (by decide)
theorem RRow4871part1 : blocks chiPrefix (fun q => (q : Int)) 4871 4839 33 = (152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4871 4839 33 32 65 (77) (75) (152)
    (by decide) (by decide) (by decide) (RRow4871part2) (by decide)
theorem RRow4871part0 : blocks chiPrefix (fun q => (q : Int)) 4871 4871 1 = (5412 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4871 4871 1 32 33 (5260) (152) (5412)
    (by decide) (by decide) (by decide) (RRow4871part1) (by decide)
theorem RRow4871 : checkR 4871 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4871part0]
  decide
theorem ARow4871part4 : blocks rTable aTable 4871 4743 488 = (1758 : Int) := by
  exact blocks_piece rTable aTable 4871 4743 488 9 4872 (1758) (0) (1758)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4871 4734 4872 (by decide)) (by decide)
theorem ARow4871part3 : blocks rTable aTable 4871 4775 116 = (932 : Int) := by
  exact blocks_piece rTable aTable 4871 4775 116 32 488 (-826) (1758) (932)
    (by decide) (by decide) (by decide) (ARow4871part4) (by decide)
theorem ARow4871part2 : blocks rTable aTable 4871 4807 66 = (830 : Int) := by
  exact blocks_piece rTable aTable 4871 4807 66 32 116 (-102) (932) (830)
    (by decide) (by decide) (by decide) (ARow4871part3) (by decide)
theorem ARow4871part1 : blocks rTable aTable 4871 4839 34 = (596 : Int) := by
  exact blocks_piece rTable aTable 4871 4839 34 32 66 (-234) (830) (596)
    (by decide) (by decide) (by decide) (ARow4871part2) (by decide)
theorem ARow4871part0 : blocks rTable aTable 4871 4871 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 4871 4871 2 32 34 (-517) (596) (79)
    (by decide) (by decide) (by decide) (ARow4871part1) (by decide)
theorem ARow4871 : checkA 4871 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4871 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4871part0]
  decide
theorem RHigh09single0 : (List.range' 145 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5375 && true) = true
  simp only [RRow5375, Bool.true_and]
theorem RHigh09prefix0 : (List.range' 145 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh09single0
theorem RHigh09single1 : (List.range' 146 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5338 && true) = true
  simp only [RRow5338, Bool.true_and]
theorem RHigh09prefix1 : (List.range' 145 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 1 1 RHigh09prefix0 RHigh09single1
theorem RHigh09single2 : (List.range' 147 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5302 && true) = true
  simp only [RRow5302, Bool.true_and]
theorem RHigh09prefix2 : (List.range' 145 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 2 1 RHigh09prefix1 RHigh09single2
theorem RHigh09single3 : (List.range' 148 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5266 && true) = true
  simp only [RRow5266, Bool.true_and]
theorem RHigh09prefix3 : (List.range' 145 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 3 1 RHigh09prefix2 RHigh09single3
theorem RHigh09single4 : (List.range' 149 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5230 && true) = true
  simp only [RRow5230, Bool.true_and]
theorem RHigh09prefix4 : (List.range' 145 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 4 1 RHigh09prefix3 RHigh09single4
theorem RHigh09single5 : (List.range' 150 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5196 && true) = true
  simp only [RRow5196, Bool.true_and]
theorem RHigh09prefix5 : (List.range' 145 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 5 1 RHigh09prefix4 RHigh09single5
theorem RHigh09single6 : (List.range' 151 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5161 && true) = true
  simp only [RRow5161, Bool.true_and]
theorem RHigh09prefix6 : (List.range' 145 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 6 1 RHigh09prefix5 RHigh09single6
theorem RHigh09single7 : (List.range' 152 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5127 && true) = true
  simp only [RRow5127, Bool.true_and]
theorem RHigh09prefix7 : (List.range' 145 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 7 1 RHigh09prefix6 RHigh09single7
theorem RHigh09single8 : (List.range' 153 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5094 && true) = true
  simp only [RRow5094, Bool.true_and]
theorem RHigh09prefix8 : (List.range' 145 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 8 1 RHigh09prefix7 RHigh09single8
theorem RHigh09single9 : (List.range' 154 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5061 && true) = true
  simp only [RRow5061, Bool.true_and]
theorem RHigh09prefix9 : (List.range' 145 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 9 1 RHigh09prefix8 RHigh09single9
theorem RHigh09single10 : (List.range' 155 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 5028 && true) = true
  simp only [RRow5028, Bool.true_and]
theorem RHigh09prefix10 : (List.range' 145 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 10 1 RHigh09prefix9 RHigh09single10
theorem RHigh09single11 : (List.range' 156 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4996 && true) = true
  simp only [RRow4996, Bool.true_and]
theorem RHigh09prefix11 : (List.range' 145 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 11 1 RHigh09prefix10 RHigh09single11
theorem RHigh09single12 : (List.range' 157 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4964 && true) = true
  simp only [RRow4964, Bool.true_and]
theorem RHigh09prefix12 : (List.range' 145 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 12 1 RHigh09prefix11 RHigh09single12
theorem RHigh09single13 : (List.range' 158 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4932 && true) = true
  simp only [RRow4932, Bool.true_and]
theorem RHigh09prefix13 : (List.range' 145 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 13 1 RHigh09prefix12 RHigh09single13
theorem RHigh09single14 : (List.range' 159 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4901 && true) = true
  simp only [RRow4901, Bool.true_and]
theorem RHigh09prefix14 : (List.range' 145 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 14 1 RHigh09prefix13 RHigh09single14
theorem RHigh09single15 : (List.range' 160 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4871 && true) = true
  simp only [RRow4871, Bool.true_and]
theorem RHigh09prefix15 : (List.range' 145 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 145 15 1 RHigh09prefix14 RHigh09single15
theorem RHigh09 : (List.range' 145 16).all (fun k => checkR (limit/k)) = true := RHigh09prefix15
theorem AHigh09single0 : (List.range' 145 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5375 && true) = true
  simp only [ARow5375, Bool.true_and]
theorem AHigh09prefix0 : (List.range' 145 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh09single0
theorem AHigh09single1 : (List.range' 146 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5338 && true) = true
  simp only [ARow5338, Bool.true_and]
theorem AHigh09prefix1 : (List.range' 145 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 1 1 AHigh09prefix0 AHigh09single1
theorem AHigh09single2 : (List.range' 147 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5302 && true) = true
  simp only [ARow5302, Bool.true_and]
theorem AHigh09prefix2 : (List.range' 145 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 2 1 AHigh09prefix1 AHigh09single2
theorem AHigh09single3 : (List.range' 148 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5266 && true) = true
  simp only [ARow5266, Bool.true_and]
theorem AHigh09prefix3 : (List.range' 145 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 3 1 AHigh09prefix2 AHigh09single3
theorem AHigh09single4 : (List.range' 149 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5230 && true) = true
  simp only [ARow5230, Bool.true_and]
theorem AHigh09prefix4 : (List.range' 145 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 4 1 AHigh09prefix3 AHigh09single4
theorem AHigh09single5 : (List.range' 150 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5196 && true) = true
  simp only [ARow5196, Bool.true_and]
theorem AHigh09prefix5 : (List.range' 145 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 5 1 AHigh09prefix4 AHigh09single5
theorem AHigh09single6 : (List.range' 151 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5161 && true) = true
  simp only [ARow5161, Bool.true_and]
theorem AHigh09prefix6 : (List.range' 145 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 6 1 AHigh09prefix5 AHigh09single6
theorem AHigh09single7 : (List.range' 152 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5127 && true) = true
  simp only [ARow5127, Bool.true_and]
theorem AHigh09prefix7 : (List.range' 145 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 7 1 AHigh09prefix6 AHigh09single7
theorem AHigh09single8 : (List.range' 153 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5094 && true) = true
  simp only [ARow5094, Bool.true_and]
theorem AHigh09prefix8 : (List.range' 145 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 8 1 AHigh09prefix7 AHigh09single8
theorem AHigh09single9 : (List.range' 154 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5061 && true) = true
  simp only [ARow5061, Bool.true_and]
theorem AHigh09prefix9 : (List.range' 145 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 9 1 AHigh09prefix8 AHigh09single9
theorem AHigh09single10 : (List.range' 155 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 5028 && true) = true
  simp only [ARow5028, Bool.true_and]
theorem AHigh09prefix10 : (List.range' 145 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 10 1 AHigh09prefix9 AHigh09single10
theorem AHigh09single11 : (List.range' 156 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4996 && true) = true
  simp only [ARow4996, Bool.true_and]
theorem AHigh09prefix11 : (List.range' 145 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 11 1 AHigh09prefix10 AHigh09single11
theorem AHigh09single12 : (List.range' 157 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4964 && true) = true
  simp only [ARow4964, Bool.true_and]
theorem AHigh09prefix12 : (List.range' 145 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 12 1 AHigh09prefix11 AHigh09single12
theorem AHigh09single13 : (List.range' 158 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4932 && true) = true
  simp only [ARow4932, Bool.true_and]
theorem AHigh09prefix13 : (List.range' 145 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 13 1 AHigh09prefix12 AHigh09single13
theorem AHigh09single14 : (List.range' 159 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4901 && true) = true
  simp only [ARow4901, Bool.true_and]
theorem AHigh09prefix14 : (List.range' 145 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 14 1 AHigh09prefix13 AHigh09single14
theorem AHigh09single15 : (List.range' 160 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4871 && true) = true
  simp only [ARow4871, Bool.true_and]
theorem AHigh09prefix15 : (List.range' 145 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 145 15 1 AHigh09prefix14 AHigh09single15
theorem AHigh09 : (List.range' 145 16).all (fun k => checkA (limit/k)) = true := AHigh09prefix15
end SunIdealNumeric

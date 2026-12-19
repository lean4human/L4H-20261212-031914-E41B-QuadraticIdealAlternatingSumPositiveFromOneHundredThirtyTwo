import IdealNumericParts
namespace SunIdealNumeric
theorem RRow4403part4 : blocks chiPrefix (fun q => (q : Int)) 4403 4275 1101 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4403 4275 1101 3 4404 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4403 4272 4404 (by decide)) (by decide)
theorem RRow4403part3 : blocks chiPrefix (fun q => (q : Int)) 4403 4307 123 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4403 4307 123 32 1101 (0) (-1) (-1)
    (by decide) (by decide) (by decide) (RRow4403part4) (by decide)
theorem RRow4403part2 : blocks chiPrefix (fun q => (q : Int)) 4403 4339 65 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4403 4339 65 32 123 (68) (-1) (67)
    (by decide) (by decide) (by decide) (RRow4403part3) (by decide)
theorem RRow4403part1 : blocks chiPrefix (fun q => (q : Int)) 4403 4371 33 = (135 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4403 4371 33 32 65 (68) (67) (135)
    (by decide) (by decide) (by decide) (RRow4403part2) (by decide)
theorem RRow4403part0 : blocks chiPrefix (fun q => (q : Int)) 4403 4403 1 = (4890 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4403 4403 1 32 33 (4755) (135) (4890)
    (by decide) (by decide) (by decide) (RRow4403part1) (by decide)
theorem RRow4403 : checkR 4403 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4403part0]
  decide
theorem ARow4403part4 : blocks rTable aTable 4403 4275 1468 = (2443 : Int) := by
  exact blocks_piece rTable aTable 4403 4275 1468 2 4404 (2443) (0) (2443)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4403 4273 4404 (by decide)) (by decide)
theorem ARow4403part3 : blocks rTable aTable 4403 4307 126 = (829 : Int) := by
  exact blocks_piece rTable aTable 4403 4307 126 32 1468 (-1614) (2443) (829)
    (by decide) (by decide) (by decide) (ARow4403part4) (by decide)
theorem ARow4403part2 : blocks rTable aTable 4403 4339 66 = (821 : Int) := by
  exact blocks_piece rTable aTable 4403 4339 66 32 126 (-8) (829) (821)
    (by decide) (by decide) (by decide) (ARow4403part3) (by decide)
theorem ARow4403part1 : blocks rTable aTable 4403 4371 34 = (568 : Int) := by
  exact blocks_piece rTable aTable 4403 4371 34 32 66 (-253) (821) (568)
    (by decide) (by decide) (by decide) (ARow4403part2) (by decide)
theorem ARow4403part0 : blocks rTable aTable 4403 4403 2 = (131 : Int) := by
  exact blocks_piece rTable aTable 4403 4403 2 32 34 (-437) (568) (131)
    (by decide) (by decide) (by decide) (ARow4403part1) (by decide)
theorem ARow4403 : checkA 4403 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4403 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4403part0]
  decide
theorem RRow4378part4 : blocks chiPrefix (fun q => (q : Int)) 4378 4250 1095 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4378 4250 1095 3 4379 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4378 4247 4379 (by decide)) (by decide)
theorem RRow4378part3 : blocks chiPrefix (fun q => (q : Int)) 4378 4282 122 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4378 4282 122 32 1095 (-1) (1) (0)
    (by decide) (by decide) (by decide) (RRow4378part4) (by decide)
theorem RRow4378part2 : blocks chiPrefix (fun q => (q : Int)) 4378 4314 65 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4378 4314 65 32 122 (68) (0) (68)
    (by decide) (by decide) (by decide) (RRow4378part3) (by decide)
theorem RRow4378part1 : blocks chiPrefix (fun q => (q : Int)) 4378 4346 33 = (135 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4378 4346 33 32 65 (67) (68) (135)
    (by decide) (by decide) (by decide) (RRow4378part2) (by decide)
theorem RRow4378part0 : blocks chiPrefix (fun q => (q : Int)) 4378 4378 1 = (4864 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4378 4378 1 32 33 (4729) (135) (4864)
    (by decide) (by decide) (by decide) (RRow4378part1) (by decide)
theorem RRow4378 : checkR 4378 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4378part0]
  decide
theorem ARow4378part4 : blocks rTable aTable 4378 4250 1460 = (2431 : Int) := by
  exact blocks_piece rTable aTable 4378 4250 1460 2 4379 (2431) (0) (2431)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4378 4248 4379 (by decide)) (by decide)
theorem ARow4378part3 : blocks rTable aTable 4378 4282 126 = (823 : Int) := by
  exact blocks_piece rTable aTable 4378 4282 126 32 1460 (-1608) (2431) (823)
    (by decide) (by decide) (by decide) (ARow4378part4) (by decide)
theorem ARow4378part2 : blocks rTable aTable 4378 4314 66 = (819 : Int) := by
  exact blocks_piece rTable aTable 4378 4314 66 32 126 (-4) (823) (819)
    (by decide) (by decide) (by decide) (ARow4378part3) (by decide)
theorem ARow4378part1 : blocks rTable aTable 4378 4346 34 = (562 : Int) := by
  exact blocks_piece rTable aTable 4378 4346 34 32 66 (-257) (819) (562)
    (by decide) (by decide) (by decide) (ARow4378part2) (by decide)
theorem ARow4378part0 : blocks rTable aTable 4378 4378 2 = (153 : Int) := by
  exact blocks_piece rTable aTable 4378 4378 2 32 34 (-409) (562) (153)
    (by decide) (by decide) (by decide) (ARow4378part1) (by decide)
theorem ARow4378 : checkA 4378 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4378 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4378part0]
  decide
theorem RRow4354part4 : blocks chiPrefix (fun q => (q : Int)) 4354 4226 1452 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4354 4226 1452 2 4355 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4354 4224 4355 (by decide)) (by decide)
theorem RRow4354part3 : blocks chiPrefix (fun q => (q : Int)) 4354 4258 125 = (-36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4354 4258 125 32 1452 (-34) (-2) (-36)
    (by decide) (by decide) (by decide) (RRow4354part4) (by decide)
theorem RRow4354part2 : blocks chiPrefix (fun q => (q : Int)) 4354 4290 65 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4354 4290 65 32 125 (97) (-36) (61)
    (by decide) (by decide) (by decide) (RRow4354part3) (by decide)
theorem RRow4354part1 : blocks chiPrefix (fun q => (q : Int)) 4354 4322 33 = (128 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4354 4322 33 32 65 (67) (61) (128)
    (by decide) (by decide) (by decide) (RRow4354part2) (by decide)
theorem RRow4354part0 : blocks chiPrefix (fun q => (q : Int)) 4354 4354 1 = (4829 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4354 4354 1 32 33 (4701) (128) (4829)
    (by decide) (by decide) (by decide) (RRow4354part1) (by decide)
theorem RRow4354 : checkR 4354 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4354part0]
  decide
theorem ARow4354part4 : blocks rTable aTable 4354 4226 2178 = (2419 : Int) := by
  exact blocks_piece rTable aTable 4354 4226 2178 1 4355 (2419) (0) (2419)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4354 4225 4355 (by decide)) (by decide)
theorem ARow4354part3 : blocks rTable aTable 4354 4258 129 = (827 : Int) := by
  exact blocks_piece rTable aTable 4354 4258 129 32 2178 (-1592) (2419) (827)
    (by decide) (by decide) (by decide) (ARow4354part4) (by decide)
theorem ARow4354part2 : blocks rTable aTable 4354 4290 66 = (821 : Int) := by
  exact blocks_piece rTable aTable 4354 4290 66 32 129 (-6) (827) (821)
    (by decide) (by decide) (by decide) (ARow4354part3) (by decide)
theorem ARow4354part1 : blocks rTable aTable 4354 4322 34 = (549 : Int) := by
  exact blocks_piece rTable aTable 4354 4322 34 32 66 (-272) (821) (549)
    (by decide) (by decide) (by decide) (ARow4354part2) (by decide)
theorem ARow4354part0 : blocks rTable aTable 4354 4354 2 = (176 : Int) := by
  exact blocks_piece rTable aTable 4354 4354 2 32 34 (-373) (549) (176)
    (by decide) (by decide) (by decide) (ARow4354part1) (by decide)
theorem ARow4354 : checkA 4354 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4354 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4354part0]
  decide
theorem RRow4330part4 : blocks chiPrefix (fun q => (q : Int)) 4330 4202 1444 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4330 4202 1444 2 4331 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4330 4200 4331 (by decide)) (by decide)
theorem RRow4330part3 : blocks chiPrefix (fun q => (q : Int)) 4330 4234 124 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4330 4234 124 32 1444 (-33) (-2) (-35)
    (by decide) (by decide) (by decide) (RRow4330part4) (by decide)
theorem RRow4330part2 : blocks chiPrefix (fun q => (q : Int)) 4330 4266 65 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4330 4266 65 32 124 (102) (-35) (67)
    (by decide) (by decide) (by decide) (RRow4330part3) (by decide)
theorem RRow4330part1 : blocks chiPrefix (fun q => (q : Int)) 4330 4298 33 = (133 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4330 4298 33 32 65 (66) (67) (133)
    (by decide) (by decide) (by decide) (RRow4330part2) (by decide)
theorem RRow4330part0 : blocks chiPrefix (fun q => (q : Int)) 4330 4330 1 = (4807 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4330 4330 1 32 33 (4674) (133) (4807)
    (by decide) (by decide) (by decide) (RRow4330part1) (by decide)
theorem RRow4330 : checkR 4330 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4330part0]
  decide
theorem ARow4330part4 : blocks rTable aTable 4330 4202 2166 = (2411 : Int) := by
  exact blocks_piece rTable aTable 4330 4202 2166 1 4331 (2411) (0) (2411)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4330 4201 4331 (by decide)) (by decide)
theorem ARow4330part3 : blocks rTable aTable 4330 4234 128 = (828 : Int) := by
  exact blocks_piece rTable aTable 4330 4234 128 32 2166 (-1583) (2411) (828)
    (by decide) (by decide) (by decide) (ARow4330part4) (by decide)
theorem ARow4330part2 : blocks rTable aTable 4330 4266 66 = (807 : Int) := by
  exact blocks_piece rTable aTable 4330 4266 66 32 128 (-21) (828) (807)
    (by decide) (by decide) (by decide) (ARow4330part3) (by decide)
theorem ARow4330part1 : blocks rTable aTable 4330 4298 34 = (555 : Int) := by
  exact blocks_piece rTable aTable 4330 4298 34 32 66 (-252) (807) (555)
    (by decide) (by decide) (by decide) (ARow4330part2) (by decide)
theorem ARow4330part0 : blocks rTable aTable 4330 4330 2 = (174 : Int) := by
  exact blocks_piece rTable aTable 4330 4330 2 32 34 (-381) (555) (174)
    (by decide) (by decide) (by decide) (ARow4330part1) (by decide)
theorem ARow4330 : checkA 4330 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4330 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4330part0]
  decide
theorem RRow4306part4 : blocks chiPrefix (fun q => (q : Int)) 4306 4178 1436 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4306 4178 1436 2 4307 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4306 4176 4307 (by decide)) (by decide)
theorem RRow4306part3 : blocks chiPrefix (fun q => (q : Int)) 4306 4210 124 = (-32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4306 4210 124 32 1436 (-30) (-2) (-32)
    (by decide) (by decide) (by decide) (RRow4306part4) (by decide)
theorem RRow4306part2 : blocks chiPrefix (fun q => (q : Int)) 4306 4242 65 = (72 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4306 4242 65 32 124 (104) (-32) (72)
    (by decide) (by decide) (by decide) (RRow4306part3) (by decide)
theorem RRow4306part1 : blocks chiPrefix (fun q => (q : Int)) 4306 4274 33 = (139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4306 4274 33 32 65 (67) (72) (139)
    (by decide) (by decide) (by decide) (RRow4306part2) (by decide)
theorem RRow4306part0 : blocks chiPrefix (fun q => (q : Int)) 4306 4306 1 = (4787 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4306 4306 1 32 33 (4648) (139) (4787)
    (by decide) (by decide) (by decide) (RRow4306part1) (by decide)
theorem RRow4306 : checkR 4306 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4306part0]
  decide
theorem ARow4306part4 : blocks rTable aTable 4306 4178 2154 = (2395 : Int) := by
  exact blocks_piece rTable aTable 4306 4178 2154 1 4307 (2395) (0) (2395)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4306 4177 4307 (by decide)) (by decide)
theorem ARow4306part3 : blocks rTable aTable 4306 4210 127 = (824 : Int) := by
  exact blocks_piece rTable aTable 4306 4210 127 32 2154 (-1571) (2395) (824)
    (by decide) (by decide) (by decide) (ARow4306part4) (by decide)
theorem ARow4306part2 : blocks rTable aTable 4306 4242 66 = (811 : Int) := by
  exact blocks_piece rTable aTable 4306 4242 66 32 127 (-13) (824) (811)
    (by decide) (by decide) (by decide) (ARow4306part3) (by decide)
theorem ARow4306part1 : blocks rTable aTable 4306 4274 34 = (559 : Int) := by
  exact blocks_piece rTable aTable 4306 4274 34 32 66 (-252) (811) (559)
    (by decide) (by decide) (by decide) (ARow4306part2) (by decide)
theorem ARow4306part0 : blocks rTable aTable 4306 4306 2 = (174 : Int) := by
  exact blocks_piece rTable aTable 4306 4306 2 32 34 (-385) (559) (174)
    (by decide) (by decide) (by decide) (ARow4306part1) (by decide)
theorem ARow4306 : checkA 4306 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4306 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4306part0]
  decide
theorem RRow4282part4 : blocks chiPrefix (fun q => (q : Int)) 4282 4154 2142 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4282 4154 2142 1 4283 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4282 4153 4283 (by decide)) (by decide)
theorem RRow4282part3 : blocks chiPrefix (fun q => (q : Int)) 4282 4186 126 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4282 4186 126 32 2142 (8) (0) (8)
    (by decide) (by decide) (by decide) (RRow4282part4) (by decide)
theorem RRow4282part2 : blocks chiPrefix (fun q => (q : Int)) 4282 4218 65 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4282 4218 65 32 126 (65) (8) (73)
    (by decide) (by decide) (by decide) (RRow4282part3) (by decide)
theorem RRow4282part1 : blocks chiPrefix (fun q => (q : Int)) 4282 4250 33 = (140 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4282 4250 33 32 65 (67) (73) (140)
    (by decide) (by decide) (by decide) (RRow4282part2) (by decide)
theorem RRow4282part0 : blocks chiPrefix (fun q => (q : Int)) 4282 4282 1 = (4763 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4282 4282 1 32 33 (4623) (140) (4763)
    (by decide) (by decide) (by decide) (RRow4282part1) (by decide)
theorem RRow4282 : checkR 4282 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4282part0]
  decide
theorem ARow4282part3 : blocks rTable aTable 4282 4186 130 = (847 : Int) := by
  exact blocks_piece rTable aTable 4282 4186 130 32 4283 (847) (0) (847)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4282 4154 4283 (by decide)) (by decide)
theorem ARow4282part2 : blocks rTable aTable 4282 4218 66 = (803 : Int) := by
  exact blocks_piece rTable aTable 4282 4218 66 32 130 (-44) (847) (803)
    (by decide) (by decide) (by decide) (ARow4282part3) (by decide)
theorem ARow4282part1 : blocks rTable aTable 4282 4250 34 = (557 : Int) := by
  exact blocks_piece rTable aTable 4282 4250 34 32 66 (-246) (803) (557)
    (by decide) (by decide) (by decide) (ARow4282part2) (by decide)
theorem ARow4282part0 : blocks rTable aTable 4282 4282 2 = (166 : Int) := by
  exact blocks_piece rTable aTable 4282 4282 2 32 34 (-391) (557) (166)
    (by decide) (by decide) (by decide) (ARow4282part1) (by decide)
theorem ARow4282 : checkA 4282 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4282 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4282part0]
  decide
theorem RRow4259part4 : blocks chiPrefix (fun q => (q : Int)) 4259 4131 2130 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4259 4131 2130 1 4260 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4259 4130 4260 (by decide)) (by decide)
theorem RRow4259part3 : blocks chiPrefix (fun q => (q : Int)) 4259 4163 126 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4259 4163 126 32 2130 (2) (1) (3)
    (by decide) (by decide) (by decide) (RRow4259part4) (by decide)
theorem RRow4259part2 : blocks chiPrefix (fun q => (q : Int)) 4259 4195 65 = (69 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4259 4195 65 32 126 (66) (3) (69)
    (by decide) (by decide) (by decide) (RRow4259part3) (by decide)
theorem RRow4259part1 : blocks chiPrefix (fun q => (q : Int)) 4259 4227 33 = (135 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4259 4227 33 32 65 (66) (69) (135)
    (by decide) (by decide) (by decide) (RRow4259part2) (by decide)
theorem RRow4259part0 : blocks chiPrefix (fun q => (q : Int)) 4259 4259 1 = (4735 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4259 4259 1 32 33 (4600) (135) (4735)
    (by decide) (by decide) (by decide) (RRow4259part1) (by decide)
theorem RRow4259 : checkR 4259 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4259part0]
  decide
theorem ARow4259part3 : blocks rTable aTable 4259 4163 130 = (845 : Int) := by
  exact blocks_piece rTable aTable 4259 4163 130 32 4260 (845) (0) (845)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4259 4131 4260 (by decide)) (by decide)
theorem ARow4259part2 : blocks rTable aTable 4259 4195 66 = (801 : Int) := by
  exact blocks_piece rTable aTable 4259 4195 66 32 130 (-44) (845) (801)
    (by decide) (by decide) (by decide) (ARow4259part3) (by decide)
theorem ARow4259part1 : blocks rTable aTable 4259 4227 34 = (555 : Int) := by
  exact blocks_piece rTable aTable 4259 4227 34 32 66 (-246) (801) (555)
    (by decide) (by decide) (by decide) (ARow4259part2) (by decide)
theorem ARow4259part0 : blocks rTable aTable 4259 4259 2 = (190 : Int) := by
  exact blocks_piece rTable aTable 4259 4259 2 32 34 (-365) (555) (190)
    (by decide) (by decide) (by decide) (ARow4259part1) (by decide)
theorem ARow4259 : checkA 4259 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4259 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4259part0]
  decide
theorem RRow4235part4 : blocks chiPrefix (fun q => (q : Int)) 4235 4107 2118 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4235 4107 2118 1 4236 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4235 4106 4236 (by decide)) (by decide)
theorem RRow4235part3 : blocks chiPrefix (fun q => (q : Int)) 4235 4139 125 = (-37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4235 4139 125 32 2118 (-38) (1) (-37)
    (by decide) (by decide) (by decide) (RRow4235part4) (by decide)
theorem RRow4235part2 : blocks chiPrefix (fun q => (q : Int)) 4235 4171 65 = (64 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4235 4171 65 32 125 (101) (-37) (64)
    (by decide) (by decide) (by decide) (RRow4235part3) (by decide)
theorem RRow4235part1 : blocks chiPrefix (fun q => (q : Int)) 4235 4203 33 = (130 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4235 4203 33 32 65 (66) (64) (130)
    (by decide) (by decide) (by decide) (RRow4235part2) (by decide)
theorem RRow4235part0 : blocks chiPrefix (fun q => (q : Int)) 4235 4235 1 = (4701 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4235 4235 1 32 33 (4571) (130) (4701)
    (by decide) (by decide) (by decide) (RRow4235part1) (by decide)
theorem RRow4235 : checkR 4235 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4235part0]
  decide
theorem ARow4235part3 : blocks rTable aTable 4235 4139 129 = (807 : Int) := by
  exact blocks_piece rTable aTable 4235 4139 129 32 4236 (807) (0) (807)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4235 4107 4236 (by decide)) (by decide)
theorem ARow4235part2 : blocks rTable aTable 4235 4171 66 = (795 : Int) := by
  exact blocks_piece rTable aTable 4235 4171 66 32 129 (-12) (807) (795)
    (by decide) (by decide) (by decide) (ARow4235part3) (by decide)
theorem ARow4235part1 : blocks rTable aTable 4235 4203 34 = (561 : Int) := by
  exact blocks_piece rTable aTable 4235 4203 34 32 66 (-234) (795) (561)
    (by decide) (by decide) (by decide) (ARow4235part2) (by decide)
theorem ARow4235part0 : blocks rTable aTable 4235 4235 2 = (204 : Int) := by
  exact blocks_piece rTable aTable 4235 4235 2 32 34 (-357) (561) (204)
    (by decide) (by decide) (by decide) (ARow4235part1) (by decide)
theorem ARow4235 : checkA 4235 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4235 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4235part0]
  decide
theorem RRow4213part3 : blocks chiPrefix (fun q => (q : Int)) 4213 4117 128 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4213 4117 128 32 4214 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4213 4085 4214 (by decide)) (by decide)
theorem RRow4213part2 : blocks chiPrefix (fun q => (q : Int)) 4213 4149 65 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4213 4149 65 32 128 (33) (28) (61)
    (by decide) (by decide) (by decide) (RRow4213part3) (by decide)
theorem RRow4213part1 : blocks chiPrefix (fun q => (q : Int)) 4213 4181 33 = (125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4213 4181 33 32 65 (64) (61) (125)
    (by decide) (by decide) (by decide) (RRow4213part2) (by decide)
theorem RRow4213part0 : blocks chiPrefix (fun q => (q : Int)) 4213 4213 1 = (4675 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4213 4213 1 32 33 (4550) (125) (4675)
    (by decide) (by decide) (by decide) (RRow4213part1) (by decide)
theorem RRow4213 : checkR 4213 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4213part0]
  decide
theorem ARow4213part3 : blocks rTable aTable 4213 4117 132 = (865 : Int) := by
  exact blocks_piece rTable aTable 4213 4117 132 31 4214 (865) (0) (865)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4213 4086 4214 (by decide)) (by decide)
theorem ARow4213part2 : blocks rTable aTable 4213 4149 66 = (795 : Int) := by
  exact blocks_piece rTable aTable 4213 4149 66 32 132 (-70) (865) (795)
    (by decide) (by decide) (by decide) (ARow4213part3) (by decide)
theorem ARow4213part1 : blocks rTable aTable 4213 4181 34 = (561 : Int) := by
  exact blocks_piece rTable aTable 4213 4181 34 32 66 (-234) (795) (561)
    (by decide) (by decide) (by decide) (ARow4213part2) (by decide)
theorem ARow4213part0 : blocks rTable aTable 4213 4213 2 = (194 : Int) := by
  exact blocks_piece rTable aTable 4213 4213 2 32 34 (-367) (561) (194)
    (by decide) (by decide) (by decide) (ARow4213part1) (by decide)
theorem ARow4213 : checkA 4213 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4213 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4213part0]
  decide
theorem RRow4190part3 : blocks chiPrefix (fun q => (q : Int)) 4190 4094 127 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4190 4094 127 32 4191 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4190 4062 4191 (by decide)) (by decide)
theorem RRow4190part2 : blocks chiPrefix (fun q => (q : Int)) 4190 4126 65 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4190 4126 65 32 127 (65) (0) (65)
    (by decide) (by decide) (by decide) (RRow4190part3) (by decide)
theorem RRow4190part1 : blocks chiPrefix (fun q => (q : Int)) 4190 4158 33 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4190 4158 33 32 65 (64) (65) (129)
    (by decide) (by decide) (by decide) (RRow4190part2) (by decide)
theorem RRow4190part0 : blocks chiPrefix (fun q => (q : Int)) 4190 4190 1 = (4651 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4190 4190 1 32 33 (4522) (129) (4651)
    (by decide) (by decide) (by decide) (RRow4190part1) (by decide)
theorem RRow4190 : checkR 4190 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4190part0]
  decide
theorem ARow4190part3 : blocks rTable aTable 4190 4094 131 = (835 : Int) := by
  exact blocks_piece rTable aTable 4190 4094 131 31 4191 (835) (0) (835)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4190 4063 4191 (by decide)) (by decide)
theorem ARow4190part2 : blocks rTable aTable 4190 4126 66 = (783 : Int) := by
  exact blocks_piece rTable aTable 4190 4126 66 32 131 (-52) (835) (783)
    (by decide) (by decide) (by decide) (ARow4190part3) (by decide)
theorem ARow4190part1 : blocks rTable aTable 4190 4158 34 = (549 : Int) := by
  exact blocks_piece rTable aTable 4190 4158 34 32 66 (-234) (783) (549)
    (by decide) (by decide) (by decide) (ARow4190part2) (by decide)
theorem ARow4190part0 : blocks rTable aTable 4190 4190 2 = (190 : Int) := by
  exact blocks_piece rTable aTable 4190 4190 2 32 34 (-359) (549) (190)
    (by decide) (by decide) (by decide) (ARow4190part1) (by decide)
theorem ARow4190 : checkA 4190 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4190 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4190part0]
  decide
theorem RRow4167part3 : blocks chiPrefix (fun q => (q : Int)) 4167 4071 127 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4167 4071 127 32 4168 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4167 4039 4168 (by decide)) (by decide)
theorem RRow4167part2 : blocks chiPrefix (fun q => (q : Int)) 4167 4103 65 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4167 4103 65 32 127 (64) (-3) (61)
    (by decide) (by decide) (by decide) (RRow4167part3) (by decide)
theorem RRow4167part1 : blocks chiPrefix (fun q => (q : Int)) 4167 4135 33 = (127 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4167 4135 33 32 65 (66) (61) (127)
    (by decide) (by decide) (by decide) (RRow4167part2) (by decide)
theorem RRow4167part0 : blocks chiPrefix (fun q => (q : Int)) 4167 4167 1 = (4627 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4167 4167 1 32 33 (4500) (127) (4627)
    (by decide) (by decide) (by decide) (RRow4167part1) (by decide)
theorem RRow4167 : checkR 4167 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4167part0]
  decide
theorem ARow4167part3 : blocks rTable aTable 4167 4071 131 = (837 : Int) := by
  exact blocks_piece rTable aTable 4167 4071 131 31 4168 (837) (0) (837)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4167 4040 4168 (by decide)) (by decide)
theorem ARow4167part2 : blocks rTable aTable 4167 4103 66 = (781 : Int) := by
  exact blocks_piece rTable aTable 4167 4103 66 32 131 (-56) (837) (781)
    (by decide) (by decide) (by decide) (ARow4167part3) (by decide)
theorem ARow4167part1 : blocks rTable aTable 4167 4135 34 = (543 : Int) := by
  exact blocks_piece rTable aTable 4167 4135 34 32 66 (-238) (781) (543)
    (by decide) (by decide) (by decide) (ARow4167part2) (by decide)
theorem ARow4167part0 : blocks rTable aTable 4167 4167 2 = (210 : Int) := by
  exact blocks_piece rTable aTable 4167 4167 2 32 34 (-333) (543) (210)
    (by decide) (by decide) (by decide) (ARow4167part1) (by decide)
theorem ARow4167 : checkA 4167 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4167 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4167part0]
  decide
theorem RRow4145part3 : blocks chiPrefix (fun q => (q : Int)) 4145 4049 130 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4145 4049 130 31 4146 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4145 4018 4146 (by decide)) (by decide)
theorem RRow4145part2 : blocks chiPrefix (fun q => (q : Int)) 4145 4081 65 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4145 4081 65 32 130 (62) (3) (65)
    (by decide) (by decide) (by decide) (RRow4145part3) (by decide)
theorem RRow4145part1 : blocks chiPrefix (fun q => (q : Int)) 4145 4113 33 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4145 4113 33 32 65 (64) (65) (129)
    (by decide) (by decide) (by decide) (RRow4145part2) (by decide)
theorem RRow4145part0 : blocks chiPrefix (fun q => (q : Int)) 4145 4145 1 = (4603 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4145 4145 1 32 33 (4474) (129) (4603)
    (by decide) (by decide) (by decide) (RRow4145part1) (by decide)
theorem RRow4145 : checkR 4145 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4145part0]
  decide
theorem ARow4145part3 : blocks rTable aTable 4145 4049 134 = (893 : Int) := by
  exact blocks_piece rTable aTable 4145 4049 134 30 4146 (893) (0) (893)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4145 4019 4146 (by decide)) (by decide)
theorem ARow4145part2 : blocks rTable aTable 4145 4081 66 = (779 : Int) := by
  exact blocks_piece rTable aTable 4145 4081 66 32 134 (-114) (893) (779)
    (by decide) (by decide) (by decide) (ARow4145part3) (by decide)
theorem ARow4145part1 : blocks rTable aTable 4145 4113 34 = (551 : Int) := by
  exact blocks_piece rTable aTable 4145 4113 34 32 66 (-228) (779) (551)
    (by decide) (by decide) (by decide) (ARow4145part2) (by decide)
theorem ARow4145part0 : blocks rTable aTable 4145 4145 2 = (202 : Int) := by
  exact blocks_piece rTable aTable 4145 4145 2 32 34 (-349) (551) (202)
    (by decide) (by decide) (by decide) (ARow4145part1) (by decide)
theorem ARow4145 : checkA 4145 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4145 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4145part0]
  decide
theorem RRow4123part3 : blocks chiPrefix (fun q => (q : Int)) 4123 4027 129 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4123 4027 129 31 4124 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4123 3996 4124 (by decide)) (by decide)
theorem RRow4123part2 : blocks chiPrefix (fun q => (q : Int)) 4123 4059 65 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4123 4059 65 32 129 (31) (36) (67)
    (by decide) (by decide) (by decide) (RRow4123part3) (by decide)
theorem RRow4123part1 : blocks chiPrefix (fun q => (q : Int)) 4123 4091 33 = (131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4123 4091 33 32 65 (64) (67) (131)
    (by decide) (by decide) (by decide) (RRow4123part2) (by decide)
theorem RRow4123part0 : blocks chiPrefix (fun q => (q : Int)) 4123 4123 1 = (4581 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4123 4123 1 32 33 (4450) (131) (4581)
    (by decide) (by decide) (by decide) (RRow4123part1) (by decide)
theorem RRow4123 : checkR 4123 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4123part0]
  decide
theorem ARow4123part3 : blocks rTable aTable 4123 4027 134 = (903 : Int) := by
  exact blocks_piece rTable aTable 4123 4027 134 30 4124 (903) (0) (903)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4123 3997 4124 (by decide)) (by decide)
theorem ARow4123part2 : blocks rTable aTable 4123 4059 66 = (781 : Int) := by
  exact blocks_piece rTable aTable 4123 4059 66 32 134 (-122) (903) (781)
    (by decide) (by decide) (by decide) (ARow4123part3) (by decide)
theorem ARow4123part1 : blocks rTable aTable 4123 4091 34 = (525 : Int) := by
  exact blocks_piece rTable aTable 4123 4091 34 32 66 (-256) (781) (525)
    (by decide) (by decide) (by decide) (ARow4123part2) (by decide)
theorem ARow4123part0 : blocks rTable aTable 4123 4123 2 = (204 : Int) := by
  exact blocks_piece rTable aTable 4123 4123 2 32 34 (-321) (525) (204)
    (by decide) (by decide) (by decide) (ARow4123part1) (by decide)
theorem ARow4123 : checkA 4123 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4123 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4123part0]
  decide
theorem RRow4102part3 : blocks chiPrefix (fun q => (q : Int)) 4102 4006 129 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4102 4006 129 31 4103 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4102 3975 4103 (by decide)) (by decide)
theorem RRow4102part2 : blocks chiPrefix (fun q => (q : Int)) 4102 4038 65 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4102 4038 65 32 129 (34) (33) (67)
    (by decide) (by decide) (by decide) (RRow4102part3) (by decide)
theorem RRow4102part1 : blocks chiPrefix (fun q => (q : Int)) 4102 4070 33 = (130 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4102 4070 33 32 65 (63) (67) (130)
    (by decide) (by decide) (by decide) (RRow4102part2) (by decide)
theorem RRow4102part0 : blocks chiPrefix (fun q => (q : Int)) 4102 4102 1 = (4557 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4102 4102 1 32 33 (4427) (130) (4557)
    (by decide) (by decide) (by decide) (RRow4102part1) (by decide)
theorem RRow4102 : checkR 4102 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4102part0]
  decide
theorem ARow4102part3 : blocks rTable aTable 4102 4006 133 = (919 : Int) := by
  exact blocks_piece rTable aTable 4102 4006 133 30 4103 (919) (0) (919)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4102 3976 4103 (by decide)) (by decide)
theorem ARow4102part2 : blocks rTable aTable 4102 4038 66 = (751 : Int) := by
  exact blocks_piece rTable aTable 4102 4038 66 32 133 (-168) (919) (751)
    (by decide) (by decide) (by decide) (ARow4102part3) (by decide)
theorem ARow4102part1 : blocks rTable aTable 4102 4070 34 = (529 : Int) := by
  exact blocks_piece rTable aTable 4102 4070 34 32 66 (-222) (751) (529)
    (by decide) (by decide) (by decide) (ARow4102part2) (by decide)
theorem ARow4102part0 : blocks rTable aTable 4102 4102 2 = (196 : Int) := by
  exact blocks_piece rTable aTable 4102 4102 2 32 34 (-333) (529) (196)
    (by decide) (by decide) (by decide) (ARow4102part1) (by decide)
theorem ARow4102 : checkA 4102 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4102 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4102part0]
  decide
theorem RRow4080part3 : blocks chiPrefix (fun q => (q : Int)) 4080 3984 132 = (-34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4080 3984 132 30 4081 (-34) (0) (-34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4080 3954 4081 (by decide)) (by decide)
theorem RRow4080part2 : blocks chiPrefix (fun q => (q : Int)) 4080 4016 65 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4080 4016 65 32 132 (95) (-34) (61)
    (by decide) (by decide) (by decide) (RRow4080part3) (by decide)
theorem RRow4080part1 : blocks chiPrefix (fun q => (q : Int)) 4080 4048 33 = (126 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4080 4048 33 32 65 (65) (61) (126)
    (by decide) (by decide) (by decide) (RRow4080part2) (by decide)
theorem RRow4080part0 : blocks chiPrefix (fun q => (q : Int)) 4080 4080 1 = (4532 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4080 4080 1 32 33 (4406) (126) (4532)
    (by decide) (by decide) (by decide) (RRow4080part1) (by decide)
theorem RRow4080 : checkR 4080 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4080part0]
  decide
theorem ARow4080part3 : blocks rTable aTable 4080 3984 137 = (946 : Int) := by
  exact blocks_piece rTable aTable 4080 3984 137 29 4081 (946) (0) (946)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4080 3955 4081 (by decide)) (by decide)
theorem ARow4080part2 : blocks rTable aTable 4080 4016 66 = (747 : Int) := by
  exact blocks_piece rTable aTable 4080 4016 66 32 137 (-199) (946) (747)
    (by decide) (by decide) (by decide) (ARow4080part3) (by decide)
theorem ARow4080part1 : blocks rTable aTable 4080 4048 34 = (524 : Int) := by
  exact blocks_piece rTable aTable 4080 4048 34 32 66 (-223) (747) (524)
    (by decide) (by decide) (by decide) (ARow4080part2) (by decide)
theorem ARow4080part0 : blocks rTable aTable 4080 4080 2 = (204 : Int) := by
  exact blocks_piece rTable aTable 4080 4080 2 32 34 (-320) (524) (204)
    (by decide) (by decide) (by decide) (ARow4080part1) (by decide)
theorem ARow4080 : checkA 4080 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4080 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4080part0]
  decide
theorem RRow4059part3 : blocks chiPrefix (fun q => (q : Int)) 4059 3963 131 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4059 3963 131 30 4060 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4059 3933 4060 (by decide)) (by decide)
theorem RRow4059part2 : blocks chiPrefix (fun q => (q : Int)) 4059 3995 65 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4059 3995 65 32 131 (63) (3) (66)
    (by decide) (by decide) (by decide) (RRow4059part3) (by decide)
theorem RRow4059part1 : blocks chiPrefix (fun q => (q : Int)) 4059 4027 33 = (129 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4059 4027 33 32 65 (63) (66) (129)
    (by decide) (by decide) (by decide) (RRow4059part2) (by decide)
theorem RRow4059part0 : blocks chiPrefix (fun q => (q : Int)) 4059 4059 1 = (4514 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4059 4059 1 32 33 (4385) (129) (4514)
    (by decide) (by decide) (by decide) (RRow4059part1) (by decide)
theorem RRow4059 : checkR 4059 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4059part0]
  decide
theorem ARow4059part3 : blocks rTable aTable 4059 3963 136 = (930 : Int) := by
  exact blocks_piece rTable aTable 4059 3963 136 29 4060 (930) (0) (930)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4059 3934 4060 (by decide)) (by decide)
theorem ARow4059part2 : blocks rTable aTable 4059 3995 66 = (739 : Int) := by
  exact blocks_piece rTable aTable 4059 3995 66 32 136 (-191) (930) (739)
    (by decide) (by decide) (by decide) (ARow4059part3) (by decide)
theorem ARow4059part1 : blocks rTable aTable 4059 4027 34 = (528 : Int) := by
  exact blocks_piece rTable aTable 4059 4027 34 32 66 (-211) (739) (528)
    (by decide) (by decide) (by decide) (ARow4059part2) (by decide)
theorem ARow4059part0 : blocks rTable aTable 4059 4059 2 = (194 : Int) := by
  exact blocks_piece rTable aTable 4059 4059 2 32 34 (-334) (528) (194)
    (by decide) (by decide) (by decide) (ARow4059part1) (by decide)
theorem ARow4059 : checkA 4059 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4059 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4059part0]
  decide
theorem RHigh11single0 : (List.range' 177 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4403 && true) = true
  simp only [RRow4403, Bool.true_and]
theorem RHigh11prefix0 : (List.range' 177 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh11single0
theorem RHigh11single1 : (List.range' 178 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4378 && true) = true
  simp only [RRow4378, Bool.true_and]
theorem RHigh11prefix1 : (List.range' 177 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 1 1 RHigh11prefix0 RHigh11single1
theorem RHigh11single2 : (List.range' 179 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4354 && true) = true
  simp only [RRow4354, Bool.true_and]
theorem RHigh11prefix2 : (List.range' 177 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 2 1 RHigh11prefix1 RHigh11single2
theorem RHigh11single3 : (List.range' 180 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4330 && true) = true
  simp only [RRow4330, Bool.true_and]
theorem RHigh11prefix3 : (List.range' 177 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 3 1 RHigh11prefix2 RHigh11single3
theorem RHigh11single4 : (List.range' 181 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4306 && true) = true
  simp only [RRow4306, Bool.true_and]
theorem RHigh11prefix4 : (List.range' 177 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 4 1 RHigh11prefix3 RHigh11single4
theorem RHigh11single5 : (List.range' 182 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4282 && true) = true
  simp only [RRow4282, Bool.true_and]
theorem RHigh11prefix5 : (List.range' 177 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 5 1 RHigh11prefix4 RHigh11single5
theorem RHigh11single6 : (List.range' 183 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4259 && true) = true
  simp only [RRow4259, Bool.true_and]
theorem RHigh11prefix6 : (List.range' 177 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 6 1 RHigh11prefix5 RHigh11single6
theorem RHigh11single7 : (List.range' 184 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4235 && true) = true
  simp only [RRow4235, Bool.true_and]
theorem RHigh11prefix7 : (List.range' 177 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 7 1 RHigh11prefix6 RHigh11single7
theorem RHigh11single8 : (List.range' 185 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4213 && true) = true
  simp only [RRow4213, Bool.true_and]
theorem RHigh11prefix8 : (List.range' 177 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 8 1 RHigh11prefix7 RHigh11single8
theorem RHigh11single9 : (List.range' 186 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4190 && true) = true
  simp only [RRow4190, Bool.true_and]
theorem RHigh11prefix9 : (List.range' 177 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 9 1 RHigh11prefix8 RHigh11single9
theorem RHigh11single10 : (List.range' 187 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4167 && true) = true
  simp only [RRow4167, Bool.true_and]
theorem RHigh11prefix10 : (List.range' 177 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 10 1 RHigh11prefix9 RHigh11single10
theorem RHigh11single11 : (List.range' 188 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4145 && true) = true
  simp only [RRow4145, Bool.true_and]
theorem RHigh11prefix11 : (List.range' 177 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 11 1 RHigh11prefix10 RHigh11single11
theorem RHigh11single12 : (List.range' 189 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4123 && true) = true
  simp only [RRow4123, Bool.true_and]
theorem RHigh11prefix12 : (List.range' 177 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 12 1 RHigh11prefix11 RHigh11single12
theorem RHigh11single13 : (List.range' 190 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4102 && true) = true
  simp only [RRow4102, Bool.true_and]
theorem RHigh11prefix13 : (List.range' 177 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 13 1 RHigh11prefix12 RHigh11single13
theorem RHigh11single14 : (List.range' 191 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4080 && true) = true
  simp only [RRow4080, Bool.true_and]
theorem RHigh11prefix14 : (List.range' 177 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 14 1 RHigh11prefix13 RHigh11single14
theorem RHigh11single15 : (List.range' 192 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4059 && true) = true
  simp only [RRow4059, Bool.true_and]
theorem RHigh11prefix15 : (List.range' 177 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 177 15 1 RHigh11prefix14 RHigh11single15
theorem RHigh11 : (List.range' 177 16).all (fun k => checkR (limit/k)) = true := RHigh11prefix15
theorem AHigh11single0 : (List.range' 177 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4403 && true) = true
  simp only [ARow4403, Bool.true_and]
theorem AHigh11prefix0 : (List.range' 177 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh11single0
theorem AHigh11single1 : (List.range' 178 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4378 && true) = true
  simp only [ARow4378, Bool.true_and]
theorem AHigh11prefix1 : (List.range' 177 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 1 1 AHigh11prefix0 AHigh11single1
theorem AHigh11single2 : (List.range' 179 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4354 && true) = true
  simp only [ARow4354, Bool.true_and]
theorem AHigh11prefix2 : (List.range' 177 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 2 1 AHigh11prefix1 AHigh11single2
theorem AHigh11single3 : (List.range' 180 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4330 && true) = true
  simp only [ARow4330, Bool.true_and]
theorem AHigh11prefix3 : (List.range' 177 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 3 1 AHigh11prefix2 AHigh11single3
theorem AHigh11single4 : (List.range' 181 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4306 && true) = true
  simp only [ARow4306, Bool.true_and]
theorem AHigh11prefix4 : (List.range' 177 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 4 1 AHigh11prefix3 AHigh11single4
theorem AHigh11single5 : (List.range' 182 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4282 && true) = true
  simp only [ARow4282, Bool.true_and]
theorem AHigh11prefix5 : (List.range' 177 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 5 1 AHigh11prefix4 AHigh11single5
theorem AHigh11single6 : (List.range' 183 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4259 && true) = true
  simp only [ARow4259, Bool.true_and]
theorem AHigh11prefix6 : (List.range' 177 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 6 1 AHigh11prefix5 AHigh11single6
theorem AHigh11single7 : (List.range' 184 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4235 && true) = true
  simp only [ARow4235, Bool.true_and]
theorem AHigh11prefix7 : (List.range' 177 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 7 1 AHigh11prefix6 AHigh11single7
theorem AHigh11single8 : (List.range' 185 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4213 && true) = true
  simp only [ARow4213, Bool.true_and]
theorem AHigh11prefix8 : (List.range' 177 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 8 1 AHigh11prefix7 AHigh11single8
theorem AHigh11single9 : (List.range' 186 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4190 && true) = true
  simp only [ARow4190, Bool.true_and]
theorem AHigh11prefix9 : (List.range' 177 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 9 1 AHigh11prefix8 AHigh11single9
theorem AHigh11single10 : (List.range' 187 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4167 && true) = true
  simp only [ARow4167, Bool.true_and]
theorem AHigh11prefix10 : (List.range' 177 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 10 1 AHigh11prefix9 AHigh11single10
theorem AHigh11single11 : (List.range' 188 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4145 && true) = true
  simp only [ARow4145, Bool.true_and]
theorem AHigh11prefix11 : (List.range' 177 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 11 1 AHigh11prefix10 AHigh11single11
theorem AHigh11single12 : (List.range' 189 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4123 && true) = true
  simp only [ARow4123, Bool.true_and]
theorem AHigh11prefix12 : (List.range' 177 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 12 1 AHigh11prefix11 AHigh11single12
theorem AHigh11single13 : (List.range' 190 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4102 && true) = true
  simp only [ARow4102, Bool.true_and]
theorem AHigh11prefix13 : (List.range' 177 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 13 1 AHigh11prefix12 AHigh11single13
theorem AHigh11single14 : (List.range' 191 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4080 && true) = true
  simp only [ARow4080, Bool.true_and]
theorem AHigh11prefix14 : (List.range' 177 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 14 1 AHigh11prefix13 AHigh11single14
theorem AHigh11single15 : (List.range' 192 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4059 && true) = true
  simp only [ARow4059, Bool.true_and]
theorem AHigh11prefix15 : (List.range' 177 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 177 15 1 AHigh11prefix14 AHigh11single15
theorem AHigh11 : (List.range' 177 16).all (fun k => checkA (limit/k)) = true := AHigh11prefix15
end SunIdealNumeric

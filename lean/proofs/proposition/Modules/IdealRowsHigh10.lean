import IdealNumericParts
namespace SunIdealNumeric
theorem RRow4841part4 : blocks chiPrefix (fun q => (q : Int)) 4841 4713 441 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4841 4713 441 10 4842 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4841 4703 4842 (by decide)) (by decide)
theorem RRow4841part3 : blocks chiPrefix (fun q => (q : Int)) 4841 4745 113 = (51 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4841 4745 113 32 441 (39) (12) (51)
    (by decide) (by decide) (by decide) (RRow4841part4) (by decide)
theorem RRow4841part2 : blocks chiPrefix (fun q => (q : Int)) 4841 4777 65 = (84 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4841 4777 65 32 113 (33) (51) (84)
    (by decide) (by decide) (by decide) (RRow4841part3) (by decide)
theorem RRow4841part1 : blocks chiPrefix (fun q => (q : Int)) 4841 4809 33 = (158 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4841 4809 33 32 65 (74) (84) (158)
    (by decide) (by decide) (by decide) (RRow4841part2) (by decide)
theorem RRow4841part0 : blocks chiPrefix (fun q => (q : Int)) 4841 4841 1 = (5384 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4841 4841 1 32 33 (5226) (158) (5384)
    (by decide) (by decide) (by decide) (RRow4841part1) (by decide)
theorem RRow4841 : checkR 4841 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4841part0]
  decide
theorem ARow4841part4 : blocks rTable aTable 4841 4713 485 = (1766 : Int) := by
  exact blocks_piece rTable aTable 4841 4713 485 9 4842 (1766) (0) (1766)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4841 4704 4842 (by decide)) (by decide)
theorem ARow4841part3 : blocks rTable aTable 4841 4745 116 = (922 : Int) := by
  exact blocks_piece rTable aTable 4841 4745 116 32 485 (-844) (1766) (922)
    (by decide) (by decide) (by decide) (ARow4841part4) (by decide)
theorem ARow4841part2 : blocks rTable aTable 4841 4777 66 = (826 : Int) := by
  exact blocks_piece rTable aTable 4841 4777 66 32 116 (-96) (922) (826)
    (by decide) (by decide) (by decide) (ARow4841part3) (by decide)
theorem ARow4841part1 : blocks rTable aTable 4841 4809 34 = (608 : Int) := by
  exact blocks_piece rTable aTable 4841 4809 34 32 66 (-218) (826) (608)
    (by decide) (by decide) (by decide) (ARow4841part2) (by decide)
theorem ARow4841part0 : blocks rTable aTable 4841 4841 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 4841 4841 2 32 34 (-529) (608) (79)
    (by decide) (by decide) (by decide) (ARow4841part1) (by decide)
theorem ARow4841 : checkA 4841 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4841 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4841part0]
  decide
theorem RRow4811part4 : blocks chiPrefix (fun q => (q : Int)) 4811 4683 482 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4811 4683 482 9 4812 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4811 4674 4812 (by decide)) (by decide)
theorem RRow4811part3 : blocks chiPrefix (fun q => (q : Int)) 4811 4715 115 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4811 4715 115 32 482 (-2) (1) (-1)
    (by decide) (by decide) (by decide) (RRow4811part4) (by decide)
theorem RRow4811part2 : blocks chiPrefix (fun q => (q : Int)) 4811 4747 65 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4811 4747 65 32 115 (74) (-1) (73)
    (by decide) (by decide) (by decide) (RRow4811part3) (by decide)
theorem RRow4811part1 : blocks chiPrefix (fun q => (q : Int)) 4811 4779 33 = (148 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4811 4779 33 32 65 (75) (73) (148)
    (by decide) (by decide) (by decide) (RRow4811part2) (by decide)
theorem RRow4811part0 : blocks chiPrefix (fun q => (q : Int)) 4811 4811 1 = (5342 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4811 4811 1 32 33 (5194) (148) (5342)
    (by decide) (by decide) (by decide) (RRow4811part1) (by decide)
theorem RRow4811 : checkR 4811 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4811part0]
  decide
theorem ARow4811part4 : blocks rTable aTable 4811 4683 535 = (1558 : Int) := by
  exact blocks_piece rTable aTable 4811 4683 535 8 4812 (1558) (0) (1558)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4811 4675 4812 (by decide)) (by decide)
theorem ARow4811part3 : blocks rTable aTable 4811 4715 118 = (910 : Int) := by
  exact blocks_piece rTable aTable 4811 4715 118 32 535 (-648) (1558) (910)
    (by decide) (by decide) (by decide) (ARow4811part4) (by decide)
theorem ARow4811part2 : blocks rTable aTable 4811 4747 66 = (846 : Int) := by
  exact blocks_piece rTable aTable 4811 4747 66 32 118 (-64) (910) (846)
    (by decide) (by decide) (by decide) (ARow4811part3) (by decide)
theorem ARow4811part1 : blocks rTable aTable 4811 4779 34 = (614 : Int) := by
  exact blocks_piece rTable aTable 4811 4779 34 32 66 (-232) (846) (614)
    (by decide) (by decide) (by decide) (ARow4811part2) (by decide)
theorem ARow4811part0 : blocks rTable aTable 4811 4811 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 4811 4811 2 32 34 (-505) (614) (109)
    (by decide) (by decide) (by decide) (ARow4811part1) (by decide)
theorem ARow4811 : checkA 4811 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4811 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4811part0]
  decide
theorem RRow4781part4 : blocks chiPrefix (fun q => (q : Int)) 4781 4653 479 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4781 4653 479 9 4782 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4781 4644 4782 (by decide)) (by decide)
theorem RRow4781part3 : blocks chiPrefix (fun q => (q : Int)) 4781 4685 114 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4781 4685 114 32 479 (-4) (5) (1)
    (by decide) (by decide) (by decide) (RRow4781part4) (by decide)
theorem RRow4781part2 : blocks chiPrefix (fun q => (q : Int)) 4781 4717 65 = (74 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4781 4717 65 32 114 (73) (1) (74)
    (by decide) (by decide) (by decide) (RRow4781part3) (by decide)
theorem RRow4781part1 : blocks chiPrefix (fun q => (q : Int)) 4781 4749 33 = (148 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4781 4749 33 32 65 (74) (74) (148)
    (by decide) (by decide) (by decide) (RRow4781part2) (by decide)
theorem RRow4781part0 : blocks chiPrefix (fun q => (q : Int)) 4781 4781 1 = (5311 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4781 4781 1 32 33 (5163) (148) (5311)
    (by decide) (by decide) (by decide) (RRow4781part1) (by decide)
theorem RRow4781 : checkR 4781 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4781part0]
  decide
theorem ARow4781part4 : blocks rTable aTable 4781 4653 532 = (1546 : Int) := by
  exact blocks_piece rTable aTable 4781 4653 532 8 4782 (1546) (0) (1546)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4781 4645 4782 (by decide)) (by decide)
theorem ARow4781part3 : blocks rTable aTable 4781 4685 117 = (912 : Int) := by
  exact blocks_piece rTable aTable 4781 4685 117 32 532 (-634) (1546) (912)
    (by decide) (by decide) (by decide) (ARow4781part4) (by decide)
theorem ARow4781part2 : blocks rTable aTable 4781 4717 66 = (839 : Int) := by
  exact blocks_piece rTable aTable 4781 4717 66 32 117 (-73) (912) (839)
    (by decide) (by decide) (by decide) (ARow4781part3) (by decide)
theorem ARow4781part1 : blocks rTable aTable 4781 4749 34 = (612 : Int) := by
  exact blocks_piece rTable aTable 4781 4749 34 32 66 (-227) (839) (612)
    (by decide) (by decide) (by decide) (ARow4781part2) (by decide)
theorem ARow4781part0 : blocks rTable aTable 4781 4781 2 = (106 : Int) := by
  exact blocks_piece rTable aTable 4781 4781 2 32 34 (-506) (612) (106)
    (by decide) (by decide) (by decide) (ARow4781part1) (by decide)
theorem ARow4781 : checkA 4781 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4781 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4781part0]
  decide
theorem RRow4752part4 : blocks chiPrefix (fun q => (q : Int)) 4752 4624 529 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4752 4624 529 8 4753 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4752 4616 4753 (by decide)) (by decide)
theorem RRow4752part3 : blocks chiPrefix (fun q => (q : Int)) 4752 4656 116 = (-44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4752 4656 116 32 529 (-49) (5) (-44)
    (by decide) (by decide) (by decide) (RRow4752part4) (by decide)
theorem RRow4752part2 : blocks chiPrefix (fun q => (q : Int)) 4752 4688 65 = (72 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4752 4688 65 32 116 (116) (-44) (72)
    (by decide) (by decide) (by decide) (RRow4752part3) (by decide)
theorem RRow4752part1 : blocks chiPrefix (fun q => (q : Int)) 4752 4720 33 = (146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4752 4720 33 32 65 (74) (72) (146)
    (by decide) (by decide) (by decide) (RRow4752part2) (by decide)
theorem RRow4752part0 : blocks chiPrefix (fun q => (q : Int)) 4752 4752 1 = (5280 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4752 4752 1 32 33 (5134) (146) (5280)
    (by decide) (by decide) (by decide) (RRow4752part1) (by decide)
theorem RRow4752 : checkR 4752 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4752part0]
  decide
theorem ARow4752part4 : blocks rTable aTable 4752 4624 595 = (1537 : Int) := by
  exact blocks_piece rTable aTable 4752 4624 595 7 4753 (1537) (0) (1537)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4752 4617 4753 (by decide)) (by decide)
theorem ARow4752part3 : blocks rTable aTable 4752 4656 119 = (906 : Int) := by
  exact blocks_piece rTable aTable 4752 4656 119 32 595 (-631) (1537) (906)
    (by decide) (by decide) (by decide) (ARow4752part4) (by decide)
theorem ARow4752part2 : blocks rTable aTable 4752 4688 66 = (849 : Int) := by
  exact blocks_piece rTable aTable 4752 4688 66 32 119 (-57) (906) (849)
    (by decide) (by decide) (by decide) (ARow4752part3) (by decide)
theorem ARow4752part1 : blocks rTable aTable 4752 4720 34 = (614 : Int) := by
  exact blocks_piece rTable aTable 4752 4720 34 32 66 (-235) (849) (614)
    (by decide) (by decide) (by decide) (ARow4752part2) (by decide)
theorem ARow4752part0 : blocks rTable aTable 4752 4752 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 4752 4752 2 32 34 (-507) (614) (107)
    (by decide) (by decide) (by decide) (ARow4752part1) (by decide)
theorem ARow4752 : checkA 4752 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4752 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4752part0]
  decide
theorem RRow4723part4 : blocks chiPrefix (fun q => (q : Int)) 4723 4595 525 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4723 4595 525 8 4724 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4723 4587 4724 (by decide)) (by decide)
theorem RRow4723part3 : blocks chiPrefix (fun q => (q : Int)) 4723 4627 116 = (-38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4723 4627 116 32 525 (-32) (-6) (-38)
    (by decide) (by decide) (by decide) (RRow4723part4) (by decide)
theorem RRow4723part2 : blocks chiPrefix (fun q => (q : Int)) 4723 4659 65 = (75 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4723 4659 65 32 116 (113) (-38) (75)
    (by decide) (by decide) (by decide) (RRow4723part3) (by decide)
theorem RRow4723part1 : blocks chiPrefix (fun q => (q : Int)) 4723 4691 33 = (149 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4723 4691 33 32 65 (74) (75) (149)
    (by decide) (by decide) (by decide) (RRow4723part2) (by decide)
theorem RRow4723part0 : blocks chiPrefix (fun q => (q : Int)) 4723 4723 1 = (5248 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4723 4723 1 32 33 (5099) (149) (5248)
    (by decide) (by decide) (by decide) (RRow4723part1) (by decide)
theorem RRow4723 : checkR 4723 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4723part0]
  decide
theorem ARow4723part4 : blocks rTable aTable 4723 4595 591 = (1533 : Int) := by
  exact blocks_piece rTable aTable 4723 4595 591 7 4724 (1533) (0) (1533)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4723 4588 4724 (by decide)) (by decide)
theorem ARow4723part3 : blocks rTable aTable 4723 4627 119 = (886 : Int) := by
  exact blocks_piece rTable aTable 4723 4627 119 32 591 (-647) (1533) (886)
    (by decide) (by decide) (by decide) (ARow4723part4) (by decide)
theorem ARow4723part2 : blocks rTable aTable 4723 4659 66 = (857 : Int) := by
  exact blocks_piece rTable aTable 4723 4659 66 32 119 (-29) (886) (857)
    (by decide) (by decide) (by decide) (ARow4723part3) (by decide)
theorem ARow4723part1 : blocks rTable aTable 4723 4691 34 = (634 : Int) := by
  exact blocks_piece rTable aTable 4723 4691 34 32 66 (-223) (857) (634)
    (by decide) (by decide) (by decide) (ARow4723part2) (by decide)
theorem ARow4723part0 : blocks rTable aTable 4723 4723 2 = (107 : Int) := by
  exact blocks_piece rTable aTable 4723 4723 2 32 34 (-527) (634) (107)
    (by decide) (by decide) (by decide) (ARow4723part1) (by decide)
theorem ARow4723 : checkA 4723 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4723 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4723part0]
  decide
theorem RRow4695part4 : blocks chiPrefix (fun q => (q : Int)) 4695 4567 522 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4695 4567 522 8 4696 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4695 4559 4696 (by decide)) (by decide)
theorem RRow4695part3 : blocks chiPrefix (fun q => (q : Int)) 4695 4599 115 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4695 4599 115 32 522 (1) (1) (2)
    (by decide) (by decide) (by decide) (RRow4695part4) (by decide)
theorem RRow4695part2 : blocks chiPrefix (fun q => (q : Int)) 4695 4631 65 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4695 4631 65 32 115 (71) (2) (73)
    (by decide) (by decide) (by decide) (RRow4695part3) (by decide)
theorem RRow4695part1 : blocks chiPrefix (fun q => (q : Int)) 4695 4663 33 = (148 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4695 4663 33 32 65 (75) (73) (148)
    (by decide) (by decide) (by decide) (RRow4695part2) (by decide)
theorem RRow4695part0 : blocks chiPrefix (fun q => (q : Int)) 4695 4695 1 = (5216 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4695 4695 1 32 33 (5068) (148) (5216)
    (by decide) (by decide) (by decide) (RRow4695part1) (by decide)
theorem RRow4695 : checkR 4695 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4695part0]
  decide
theorem ARow4695part4 : blocks rTable aTable 4695 4567 587 = (1521 : Int) := by
  exact blocks_piece rTable aTable 4695 4567 587 7 4696 (1521) (0) (1521)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4695 4560 4696 (by decide)) (by decide)
theorem ARow4695part3 : blocks rTable aTable 4695 4599 118 = (874 : Int) := by
  exact blocks_piece rTable aTable 4695 4599 118 32 587 (-647) (1521) (874)
    (by decide) (by decide) (by decide) (ARow4695part4) (by decide)
theorem ARow4695part2 : blocks rTable aTable 4695 4631 66 = (849 : Int) := by
  exact blocks_piece rTable aTable 4695 4631 66 32 118 (-25) (874) (849)
    (by decide) (by decide) (by decide) (ARow4695part3) (by decide)
theorem ARow4695part1 : blocks rTable aTable 4695 4663 34 = (632 : Int) := by
  exact blocks_piece rTable aTable 4695 4663 34 32 66 (-217) (849) (632)
    (by decide) (by decide) (by decide) (ARow4695part2) (by decide)
theorem ARow4695part0 : blocks rTable aTable 4695 4695 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 4695 4695 2 32 34 (-537) (632) (95)
    (by decide) (by decide) (by decide) (ARow4695part1) (by decide)
theorem ARow4695 : checkA 4695 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4695 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4695part0]
  decide
theorem RRow4667part4 : blocks chiPrefix (fun q => (q : Int)) 4667 4539 584 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4667 4539 584 7 4668 (9) (0) (9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4667 4532 4668 (by decide)) (by decide)
theorem RRow4667part3 : blocks chiPrefix (fun q => (q : Int)) 4667 4571 117 = (-36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4667 4571 117 32 584 (-45) (9) (-36)
    (by decide) (by decide) (by decide) (RRow4667part4) (by decide)
theorem RRow4667part2 : blocks chiPrefix (fun q => (q : Int)) 4667 4603 65 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4667 4603 65 32 117 (112) (-36) (76)
    (by decide) (by decide) (by decide) (RRow4667part3) (by decide)
theorem RRow4667part1 : blocks chiPrefix (fun q => (q : Int)) 4667 4635 33 = (148 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4667 4635 33 32 65 (72) (76) (148)
    (by decide) (by decide) (by decide) (RRow4667part2) (by decide)
theorem RRow4667part0 : blocks chiPrefix (fun q => (q : Int)) 4667 4667 1 = (5186 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4667 4667 1 32 33 (5038) (148) (5186)
    (by decide) (by decide) (by decide) (RRow4667part1) (by decide)
theorem RRow4667 : checkR 4667 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4667part0]
  decide
theorem ARow4667part4 : blocks rTable aTable 4667 4539 667 = (1421 : Int) := by
  exact blocks_piece rTable aTable 4667 4539 667 6 4668 (1421) (0) (1421)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4667 4533 4668 (by decide)) (by decide)
theorem ARow4667part3 : blocks rTable aTable 4667 4571 120 = (868 : Int) := by
  exact blocks_piece rTable aTable 4667 4571 120 32 667 (-553) (1421) (868)
    (by decide) (by decide) (by decide) (ARow4667part4) (by decide)
theorem ARow4667part2 : blocks rTable aTable 4667 4603 66 = (845 : Int) := by
  exact blocks_piece rTable aTable 4667 4603 66 32 120 (-23) (868) (845)
    (by decide) (by decide) (by decide) (ARow4667part3) (by decide)
theorem ARow4667part1 : blocks rTable aTable 4667 4635 34 = (622 : Int) := by
  exact blocks_piece rTable aTable 4667 4635 34 32 66 (-223) (845) (622)
    (by decide) (by decide) (by decide) (ARow4667part2) (by decide)
theorem ARow4667part0 : blocks rTable aTable 4667 4667 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 4667 4667 2 32 34 (-533) (622) (89)
    (by decide) (by decide) (by decide) (ARow4667part1) (by decide)
theorem ARow4667 : checkA 4667 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4667 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4667part0]
  decide
theorem RRow4639part4 : blocks chiPrefix (fun q => (q : Int)) 4639 4511 580 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4639 4511 580 7 4640 (-11) (0) (-11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4639 4504 4640 (by decide)) (by decide)
theorem RRow4639part3 : blocks chiPrefix (fun q => (q : Int)) 4639 4543 116 = (-41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4639 4543 116 32 580 (-30) (-11) (-41)
    (by decide) (by decide) (by decide) (RRow4639part4) (by decide)
theorem RRow4639part2 : blocks chiPrefix (fun q => (q : Int)) 4639 4575 65 = (71 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4639 4575 65 32 116 (112) (-41) (71)
    (by decide) (by decide) (by decide) (RRow4639part3) (by decide)
theorem RRow4639part1 : blocks chiPrefix (fun q => (q : Int)) 4639 4607 33 = (142 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4639 4607 33 32 65 (71) (71) (142)
    (by decide) (by decide) (by decide) (RRow4639part2) (by decide)
theorem RRow4639part0 : blocks chiPrefix (fun q => (q : Int)) 4639 4639 1 = (5152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4639 4639 1 32 33 (5010) (142) (5152)
    (by decide) (by decide) (by decide) (RRow4639part1) (by decide)
theorem RRow4639 : checkR 4639 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4639part0]
  decide
theorem ARow4639part4 : blocks rTable aTable 4639 4511 663 = (1401 : Int) := by
  exact blocks_piece rTable aTable 4639 4511 663 6 4640 (1401) (0) (1401)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4639 4505 4640 (by decide)) (by decide)
theorem ARow4639part3 : blocks rTable aTable 4639 4543 119 = (854 : Int) := by
  exact blocks_piece rTable aTable 4639 4543 119 32 663 (-547) (1401) (854)
    (by decide) (by decide) (by decide) (ARow4639part4) (by decide)
theorem ARow4639part2 : blocks rTable aTable 4639 4575 66 = (835 : Int) := by
  exact blocks_piece rTable aTable 4639 4575 66 32 119 (-19) (854) (835)
    (by decide) (by decide) (by decide) (ARow4639part3) (by decide)
theorem ARow4639part1 : blocks rTable aTable 4639 4607 34 = (608 : Int) := by
  exact blocks_piece rTable aTable 4639 4607 34 32 66 (-227) (835) (608)
    (by decide) (by decide) (by decide) (ARow4639part2) (by decide)
theorem ARow4639part0 : blocks rTable aTable 4639 4639 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 4639 4639 2 32 34 (-521) (608) (87)
    (by decide) (by decide) (by decide) (ARow4639part1) (by decide)
theorem ARow4639 : checkA 4639 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4639 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4639part0]
  decide
theorem RRow4611part4 : blocks chiPrefix (fun q => (q : Int)) 4611 4483 659 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4611 4483 659 6 4612 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4611 4477 4612 (by decide)) (by decide)
theorem RRow4611part3 : blocks chiPrefix (fun q => (q : Int)) 4611 4515 119 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4611 4515 119 32 659 (-5) (-1) (-6)
    (by decide) (by decide) (by decide) (RRow4611part4) (by decide)
theorem RRow4611part2 : blocks chiPrefix (fun q => (q : Int)) 4611 4547 65 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4611 4547 65 32 119 (71) (-6) (65)
    (by decide) (by decide) (by decide) (RRow4611part3) (by decide)
theorem RRow4611part1 : blocks chiPrefix (fun q => (q : Int)) 4611 4579 33 = (136 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4611 4579 33 32 65 (71) (65) (136)
    (by decide) (by decide) (by decide) (RRow4611part2) (by decide)
theorem RRow4611part0 : blocks chiPrefix (fun q => (q : Int)) 4611 4611 1 = (5115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4611 4611 1 32 33 (4979) (136) (5115)
    (by decide) (by decide) (by decide) (RRow4611part1) (by decide)
theorem RRow4611 : checkR 4611 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4611part0]
  decide
theorem ARow4611part4 : blocks rTable aTable 4611 4483 769 = (1285 : Int) := by
  exact blocks_piece rTable aTable 4611 4483 769 5 4612 (1285) (0) (1285)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4611 4478 4612 (by decide)) (by decide)
theorem ARow4611part3 : blocks rTable aTable 4611 4515 122 = (859 : Int) := by
  exact blocks_piece rTable aTable 4611 4515 122 32 769 (-426) (1285) (859)
    (by decide) (by decide) (by decide) (ARow4611part4) (by decide)
theorem ARow4611part2 : blocks rTable aTable 4611 4547 66 = (834 : Int) := by
  exact blocks_piece rTable aTable 4611 4547 66 32 122 (-25) (859) (834)
    (by decide) (by decide) (by decide) (ARow4611part3) (by decide)
theorem ARow4611part1 : blocks rTable aTable 4611 4579 34 = (587 : Int) := by
  exact blocks_piece rTable aTable 4611 4579 34 32 66 (-247) (834) (587)
    (by decide) (by decide) (by decide) (ARow4611part2) (by decide)
theorem ARow4611part0 : blocks rTable aTable 4611 4611 2 = (102 : Int) := by
  exact blocks_piece rTable aTable 4611 4611 2 32 34 (-485) (587) (102)
    (by decide) (by decide) (by decide) (ARow4611part1) (by decide)
theorem ARow4611 : checkA 4611 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4611 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4611part0]
  decide
theorem RRow4584part4 : blocks chiPrefix (fun q => (q : Int)) 4584 4456 655 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4584 4456 655 6 4585 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4584 4450 4585 (by decide)) (by decide)
theorem RRow4584part3 : blocks chiPrefix (fun q => (q : Int)) 4584 4488 118 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4584 4488 118 32 655 (-9) (1) (-8)
    (by decide) (by decide) (by decide) (RRow4584part4) (by decide)
theorem RRow4584part2 : blocks chiPrefix (fun q => (q : Int)) 4584 4520 65 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4584 4520 65 32 118 (70) (-8) (62)
    (by decide) (by decide) (by decide) (RRow4584part3) (by decide)
theorem RRow4584part1 : blocks chiPrefix (fun q => (q : Int)) 4584 4552 33 = (132 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4584 4552 33 32 65 (70) (62) (132)
    (by decide) (by decide) (by decide) (RRow4584part2) (by decide)
theorem RRow4584part0 : blocks chiPrefix (fun q => (q : Int)) 4584 4584 1 = (5082 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4584 4584 1 32 33 (4950) (132) (5082)
    (by decide) (by decide) (by decide) (RRow4584part1) (by decide)
theorem RRow4584 : checkR 4584 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4584part0]
  decide
theorem ARow4584part4 : blocks rTable aTable 4584 4456 765 = (1274 : Int) := by
  exact blocks_piece rTable aTable 4584 4456 765 5 4585 (1274) (0) (1274)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4584 4451 4585 (by decide)) (by decide)
theorem ARow4584part3 : blocks rTable aTable 4584 4488 121 = (856 : Int) := by
  exact blocks_piece rTable aTable 4584 4488 121 32 765 (-418) (1274) (856)
    (by decide) (by decide) (by decide) (ARow4584part4) (by decide)
theorem ARow4584part2 : blocks rTable aTable 4584 4520 66 = (830 : Int) := by
  exact blocks_piece rTable aTable 4584 4520 66 32 121 (-26) (856) (830)
    (by decide) (by decide) (by decide) (ARow4584part3) (by decide)
theorem ARow4584part1 : blocks rTable aTable 4584 4552 34 = (583 : Int) := by
  exact blocks_piece rTable aTable 4584 4552 34 32 66 (-247) (830) (583)
    (by decide) (by decide) (by decide) (ARow4584part2) (by decide)
theorem ARow4584part0 : blocks rTable aTable 4584 4584 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 4584 4584 2 32 34 (-474) (583) (109)
    (by decide) (by decide) (by decide) (ARow4584part1) (by decide)
theorem ARow4584 : checkA 4584 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4584 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4584part0]
  decide
theorem RRow4557part4 : blocks chiPrefix (fun q => (q : Int)) 4557 4429 652 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4557 4429 652 6 4558 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4557 4423 4558 (by decide)) (by decide)
theorem RRow4557part3 : blocks chiPrefix (fun q => (q : Int)) 4557 4461 117 = (-41 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4557 4461 117 32 652 (-33) (-8) (-41)
    (by decide) (by decide) (by decide) (RRow4557part4) (by decide)
theorem RRow4557part2 : blocks chiPrefix (fun q => (q : Int)) 4557 4493 65 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4557 4493 65 32 117 (109) (-41) (68)
    (by decide) (by decide) (by decide) (RRow4557part3) (by decide)
theorem RRow4557part1 : blocks chiPrefix (fun q => (q : Int)) 4557 4525 33 = (141 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4557 4525 33 32 65 (73) (68) (141)
    (by decide) (by decide) (by decide) (RRow4557part2) (by decide)
theorem RRow4557part0 : blocks chiPrefix (fun q => (q : Int)) 4557 4557 1 = (5060 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4557 4557 1 32 33 (4919) (141) (5060)
    (by decide) (by decide) (by decide) (RRow4557part1) (by decide)
theorem RRow4557 : checkR 4557 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4557part0]
  decide
theorem ARow4557part4 : blocks rTable aTable 4557 4429 760 = (1270 : Int) := by
  exact blocks_piece rTable aTable 4557 4429 760 5 4558 (1270) (0) (1270)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4557 4424 4558 (by decide)) (by decide)
theorem ARow4557part3 : blocks rTable aTable 4557 4461 120 = (854 : Int) := by
  exact blocks_piece rTable aTable 4557 4461 120 32 760 (-416) (1270) (854)
    (by decide) (by decide) (by decide) (ARow4557part4) (by decide)
theorem ARow4557part2 : blocks rTable aTable 4557 4493 66 = (828 : Int) := by
  exact blocks_piece rTable aTable 4557 4493 66 32 120 (-26) (854) (828)
    (by decide) (by decide) (by decide) (ARow4557part3) (by decide)
theorem ARow4557part1 : blocks rTable aTable 4557 4525 34 = (581 : Int) := by
  exact blocks_piece rTable aTable 4557 4525 34 32 66 (-247) (828) (581)
    (by decide) (by decide) (by decide) (ARow4557part2) (by decide)
theorem ARow4557part0 : blocks rTable aTable 4557 4557 2 = (119 : Int) := by
  exact blocks_piece rTable aTable 4557 4557 2 32 34 (-462) (581) (119)
    (by decide) (by decide) (by decide) (ARow4557part1) (by decide)
theorem ARow4557 : checkA 4557 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4557 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4557part0]
  decide
theorem RRow4531part4 : blocks chiPrefix (fun q => (q : Int)) 4531 4403 756 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4531 4403 756 5 4532 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4531 4398 4532 (by decide)) (by decide)
theorem RRow4531part3 : blocks chiPrefix (fun q => (q : Int)) 4531 4435 120 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4531 4435 120 32 756 (45) (-3) (42)
    (by decide) (by decide) (by decide) (RRow4531part4) (by decide)
theorem RRow4531part2 : blocks chiPrefix (fun q => (q : Int)) 4531 4467 65 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4531 4467 65 32 120 (34) (42) (76)
    (by decide) (by decide) (by decide) (RRow4531part3) (by decide)
theorem RRow4531part1 : blocks chiPrefix (fun q => (q : Int)) 4531 4499 33 = (146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4531 4499 33 32 65 (70) (76) (146)
    (by decide) (by decide) (by decide) (RRow4531part2) (by decide)
theorem RRow4531part0 : blocks chiPrefix (fun q => (q : Int)) 4531 4531 1 = (5036 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4531 4531 1 32 33 (4890) (146) (5036)
    (by decide) (by decide) (by decide) (RRow4531part1) (by decide)
theorem RRow4531 : checkR 4531 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4531part0]
  decide
theorem ARow4531part4 : blocks rTable aTable 4531 4403 907 = (1423 : Int) := by
  exact blocks_piece rTable aTable 4531 4403 907 4 4532 (1423) (0) (1423)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4531 4399 4532 (by decide)) (by decide)
theorem ARow4531part3 : blocks rTable aTable 4531 4435 123 = (856 : Int) := by
  exact blocks_piece rTable aTable 4531 4435 123 32 907 (-567) (1423) (856)
    (by decide) (by decide) (by decide) (ARow4531part4) (by decide)
theorem ARow4531part2 : blocks rTable aTable 4531 4467 66 = (830 : Int) := by
  exact blocks_piece rTable aTable 4531 4467 66 32 123 (-26) (856) (830)
    (by decide) (by decide) (by decide) (ARow4531part3) (by decide)
theorem ARow4531part1 : blocks rTable aTable 4531 4499 34 = (587 : Int) := by
  exact blocks_piece rTable aTable 4531 4499 34 32 66 (-243) (830) (587)
    (by decide) (by decide) (by decide) (ARow4531part2) (by decide)
theorem ARow4531part0 : blocks rTable aTable 4531 4531 2 = (123 : Int) := by
  exact blocks_piece rTable aTable 4531 4531 2 32 34 (-464) (587) (123)
    (by decide) (by decide) (by decide) (ARow4531part1) (by decide)
theorem ARow4531 : checkA 4531 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4531 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4531part0]
  decide
theorem RRow4505part4 : blocks chiPrefix (fun q => (q : Int)) 4505 4377 751 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4505 4377 751 5 4506 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4505 4372 4506 (by decide)) (by decide)
theorem RRow4505part3 : blocks chiPrefix (fun q => (q : Int)) 4505 4409 119 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4505 4409 119 32 751 (7) (1) (8)
    (by decide) (by decide) (by decide) (RRow4505part4) (by decide)
theorem RRow4505part2 : blocks chiPrefix (fun q => (q : Int)) 4505 4441 65 = (78 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4505 4441 65 32 119 (70) (8) (78)
    (by decide) (by decide) (by decide) (RRow4505part3) (by decide)
theorem RRow4505part1 : blocks chiPrefix (fun q => (q : Int)) 4505 4473 33 = (148 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4505 4473 33 32 65 (70) (78) (148)
    (by decide) (by decide) (by decide) (RRow4505part2) (by decide)
theorem RRow4505part0 : blocks chiPrefix (fun q => (q : Int)) 4505 4505 1 = (5012 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4505 4505 1 32 33 (4864) (148) (5012)
    (by decide) (by decide) (by decide) (RRow4505part1) (by decide)
theorem RRow4505 : checkR 4505 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4505part0]
  decide
theorem ARow4505part4 : blocks rTable aTable 4505 4377 902 = (1415 : Int) := by
  exact blocks_piece rTable aTable 4505 4377 902 4 4506 (1415) (0) (1415)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4505 4373 4506 (by decide)) (by decide)
theorem ARow4505part3 : blocks rTable aTable 4505 4409 122 = (846 : Int) := by
  exact blocks_piece rTable aTable 4505 4409 122 32 902 (-569) (1415) (846)
    (by decide) (by decide) (by decide) (ARow4505part4) (by decide)
theorem ARow4505part2 : blocks rTable aTable 4505 4441 66 = (820 : Int) := by
  exact blocks_piece rTable aTable 4505 4441 66 32 122 (-26) (846) (820)
    (by decide) (by decide) (by decide) (ARow4505part3) (by decide)
theorem ARow4505part1 : blocks rTable aTable 4505 4473 34 = (577 : Int) := by
  exact blocks_piece rTable aTable 4505 4473 34 32 66 (-243) (820) (577)
    (by decide) (by decide) (by decide) (ARow4505part2) (by decide)
theorem ARow4505part0 : blocks rTable aTable 4505 4505 2 = (111 : Int) := by
  exact blocks_piece rTable aTable 4505 4505 2 32 34 (-466) (577) (111)
    (by decide) (by decide) (by decide) (ARow4505part1) (by decide)
theorem ARow4505 : checkA 4505 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4505 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4505part0]
  decide
theorem RRow4479part4 : blocks chiPrefix (fun q => (q : Int)) 4479 4351 896 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4479 4351 896 4 4480 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4479 4347 4480 (by decide)) (by decide)
theorem RRow4479part3 : blocks chiPrefix (fun q => (q : Int)) 4479 4383 122 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4479 4383 122 32 896 (-12) (1) (-11)
    (by decide) (by decide) (by decide) (RRow4479part4) (by decide)
theorem RRow4479part2 : blocks chiPrefix (fun q => (q : Int)) 4479 4415 65 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4479 4415 65 32 122 (67) (-11) (56)
    (by decide) (by decide) (by decide) (RRow4479part3) (by decide)
theorem RRow4479part1 : blocks chiPrefix (fun q => (q : Int)) 4479 4447 33 = (124 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4479 4447 33 32 65 (68) (56) (124)
    (by decide) (by decide) (by decide) (RRow4479part2) (by decide)
theorem RRow4479part0 : blocks chiPrefix (fun q => (q : Int)) 4479 4479 1 = (4961 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4479 4479 1 32 33 (4837) (124) (4961)
    (by decide) (by decide) (by decide) (RRow4479part1) (by decide)
theorem RRow4479 : checkR 4479 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4479part0]
  decide
theorem ARow4479part4 : blocks rTable aTable 4479 4351 1120 = (1645 : Int) := by
  exact blocks_piece rTable aTable 4479 4351 1120 3 4480 (1645) (0) (1645)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4479 4348 4480 (by decide)) (by decide)
theorem ARow4479part3 : blocks rTable aTable 4479 4383 125 = (831 : Int) := by
  exact blocks_piece rTable aTable 4479 4383 125 32 1120 (-814) (1645) (831)
    (by decide) (by decide) (by decide) (ARow4479part4) (by decide)
theorem ARow4479part2 : blocks rTable aTable 4479 4415 66 = (817 : Int) := by
  exact blocks_piece rTable aTable 4479 4415 66 32 125 (-14) (831) (817)
    (by decide) (by decide) (by decide) (ARow4479part3) (by decide)
theorem ARow4479part1 : blocks rTable aTable 4479 4447 34 = (574 : Int) := by
  exact blocks_piece rTable aTable 4479 4447 34 32 66 (-243) (817) (574)
    (by decide) (by decide) (by decide) (ARow4479part2) (by decide)
theorem ARow4479part0 : blocks rTable aTable 4479 4479 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 4479 4479 2 32 34 (-458) (574) (116)
    (by decide) (by decide) (by decide) (ARow4479part1) (by decide)
theorem ARow4479 : checkA 4479 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4479 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4479part0]
  decide
theorem RRow4453part4 : blocks chiPrefix (fun q => (q : Int)) 4453 4325 891 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4453 4325 891 4 4454 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4453 4321 4454 (by decide)) (by decide)
theorem RRow4453part3 : blocks chiPrefix (fun q => (q : Int)) 4453 4357 121 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4453 4357 121 32 891 (41) (1) (42)
    (by decide) (by decide) (by decide) (RRow4453part4) (by decide)
theorem RRow4453part2 : blocks chiPrefix (fun q => (q : Int)) 4453 4389 65 = (73 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4453 4389 65 32 121 (31) (42) (73)
    (by decide) (by decide) (by decide) (RRow4453part3) (by decide)
theorem RRow4453part1 : blocks chiPrefix (fun q => (q : Int)) 4453 4421 33 = (142 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4453 4421 33 32 65 (69) (73) (142)
    (by decide) (by decide) (by decide) (RRow4453part2) (by decide)
theorem RRow4453part0 : blocks chiPrefix (fun q => (q : Int)) 4453 4453 1 = (4949 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4453 4453 1 32 33 (4807) (142) (4949)
    (by decide) (by decide) (by decide) (RRow4453part1) (by decide)
theorem RRow4453 : checkR 4453 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4453part0]
  decide
theorem ARow4453part4 : blocks rTable aTable 4453 4325 1114 = (1641 : Int) := by
  exact blocks_piece rTable aTable 4453 4325 1114 3 4454 (1641) (0) (1641)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4453 4322 4454 (by decide)) (by decide)
theorem ARow4453part3 : blocks rTable aTable 4453 4357 124 = (829 : Int) := by
  exact blocks_piece rTable aTable 4453 4357 124 32 1114 (-812) (1641) (829)
    (by decide) (by decide) (by decide) (ARow4453part4) (by decide)
theorem ARow4453part2 : blocks rTable aTable 4453 4389 66 = (815 : Int) := by
  exact blocks_piece rTable aTable 4453 4389 66 32 124 (-14) (829) (815)
    (by decide) (by decide) (by decide) (ARow4453part3) (by decide)
theorem ARow4453part1 : blocks rTable aTable 4453 4421 34 = (576 : Int) := by
  exact blocks_piece rTable aTable 4453 4421 34 32 66 (-239) (815) (576)
    (by decide) (by decide) (by decide) (ARow4453part2) (by decide)
theorem ARow4453part0 : blocks rTable aTable 4453 4453 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 4453 4453 2 32 34 (-460) (576) (116)
    (by decide) (by decide) (by decide) (ARow4453part1) (by decide)
theorem ARow4453 : checkA 4453 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4453 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4453part0]
  decide
theorem RRow4428part4 : blocks chiPrefix (fun q => (q : Int)) 4428 4300 886 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4428 4300 886 4 4429 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4428 4296 4429 (by decide)) (by decide)
theorem RRow4428part3 : blocks chiPrefix (fun q => (q : Int)) 4428 4332 120 = (42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4428 4332 120 32 886 (39) (3) (42)
    (by decide) (by decide) (by decide) (RRow4428part4) (by decide)
theorem RRow4428part2 : blocks chiPrefix (fun q => (q : Int)) 4428 4364 65 = (76 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4428 4364 65 32 120 (34) (42) (76)
    (by decide) (by decide) (by decide) (RRow4428part3) (by decide)
theorem RRow4428part1 : blocks chiPrefix (fun q => (q : Int)) 4428 4396 33 = (145 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4428 4396 33 32 65 (69) (76) (145)
    (by decide) (by decide) (by decide) (RRow4428part2) (by decide)
theorem RRow4428part0 : blocks chiPrefix (fun q => (q : Int)) 4428 4428 1 = (4929 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4428 4428 1 32 33 (4784) (145) (4929)
    (by decide) (by decide) (by decide) (RRow4428part1) (by decide)
theorem RRow4428 : checkR 4428 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4428part0]
  decide
theorem ARow4428part4 : blocks rTable aTable 4428 4300 1108 = (1637 : Int) := by
  exact blocks_piece rTable aTable 4428 4300 1108 3 4429 (1637) (0) (1637)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4428 4297 4429 (by decide)) (by decide)
theorem ARow4428part3 : blocks rTable aTable 4428 4332 124 = (827 : Int) := by
  exact blocks_piece rTable aTable 4428 4332 124 32 1108 (-810) (1637) (827)
    (by decide) (by decide) (by decide) (ARow4428part4) (by decide)
theorem ARow4428part2 : blocks rTable aTable 4428 4364 66 = (811 : Int) := by
  exact blocks_piece rTable aTable 4428 4364 66 32 124 (-16) (827) (811)
    (by decide) (by decide) (by decide) (ARow4428part3) (by decide)
theorem ARow4428part1 : blocks rTable aTable 4428 4396 34 = (574 : Int) := by
  exact blocks_piece rTable aTable 4428 4396 34 32 66 (-237) (811) (574)
    (by decide) (by decide) (by decide) (ARow4428part2) (by decide)
theorem ARow4428part0 : blocks rTable aTable 4428 4428 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 4428 4428 2 32 34 (-458) (574) (116)
    (by decide) (by decide) (by decide) (ARow4428part1) (by decide)
theorem ARow4428 : checkA 4428 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4428 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4428part0]
  decide
theorem RHigh10single0 : (List.range' 161 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4841 && true) = true
  simp only [RRow4841, Bool.true_and]
theorem RHigh10prefix0 : (List.range' 161 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh10single0
theorem RHigh10single1 : (List.range' 162 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4811 && true) = true
  simp only [RRow4811, Bool.true_and]
theorem RHigh10prefix1 : (List.range' 161 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 1 1 RHigh10prefix0 RHigh10single1
theorem RHigh10single2 : (List.range' 163 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4781 && true) = true
  simp only [RRow4781, Bool.true_and]
theorem RHigh10prefix2 : (List.range' 161 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 2 1 RHigh10prefix1 RHigh10single2
theorem RHigh10single3 : (List.range' 164 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4752 && true) = true
  simp only [RRow4752, Bool.true_and]
theorem RHigh10prefix3 : (List.range' 161 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 3 1 RHigh10prefix2 RHigh10single3
theorem RHigh10single4 : (List.range' 165 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4723 && true) = true
  simp only [RRow4723, Bool.true_and]
theorem RHigh10prefix4 : (List.range' 161 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 4 1 RHigh10prefix3 RHigh10single4
theorem RHigh10single5 : (List.range' 166 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4695 && true) = true
  simp only [RRow4695, Bool.true_and]
theorem RHigh10prefix5 : (List.range' 161 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 5 1 RHigh10prefix4 RHigh10single5
theorem RHigh10single6 : (List.range' 167 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4667 && true) = true
  simp only [RRow4667, Bool.true_and]
theorem RHigh10prefix6 : (List.range' 161 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 6 1 RHigh10prefix5 RHigh10single6
theorem RHigh10single7 : (List.range' 168 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4639 && true) = true
  simp only [RRow4639, Bool.true_and]
theorem RHigh10prefix7 : (List.range' 161 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 7 1 RHigh10prefix6 RHigh10single7
theorem RHigh10single8 : (List.range' 169 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4611 && true) = true
  simp only [RRow4611, Bool.true_and]
theorem RHigh10prefix8 : (List.range' 161 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 8 1 RHigh10prefix7 RHigh10single8
theorem RHigh10single9 : (List.range' 170 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4584 && true) = true
  simp only [RRow4584, Bool.true_and]
theorem RHigh10prefix9 : (List.range' 161 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 9 1 RHigh10prefix8 RHigh10single9
theorem RHigh10single10 : (List.range' 171 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4557 && true) = true
  simp only [RRow4557, Bool.true_and]
theorem RHigh10prefix10 : (List.range' 161 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 10 1 RHigh10prefix9 RHigh10single10
theorem RHigh10single11 : (List.range' 172 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4531 && true) = true
  simp only [RRow4531, Bool.true_and]
theorem RHigh10prefix11 : (List.range' 161 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 11 1 RHigh10prefix10 RHigh10single11
theorem RHigh10single12 : (List.range' 173 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4505 && true) = true
  simp only [RRow4505, Bool.true_and]
theorem RHigh10prefix12 : (List.range' 161 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 12 1 RHigh10prefix11 RHigh10single12
theorem RHigh10single13 : (List.range' 174 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4479 && true) = true
  simp only [RRow4479, Bool.true_and]
theorem RHigh10prefix13 : (List.range' 161 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 13 1 RHigh10prefix12 RHigh10single13
theorem RHigh10single14 : (List.range' 175 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4453 && true) = true
  simp only [RRow4453, Bool.true_and]
theorem RHigh10prefix14 : (List.range' 161 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 14 1 RHigh10prefix13 RHigh10single14
theorem RHigh10single15 : (List.range' 176 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4428 && true) = true
  simp only [RRow4428, Bool.true_and]
theorem RHigh10prefix15 : (List.range' 161 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 161 15 1 RHigh10prefix14 RHigh10single15
theorem RHigh10 : (List.range' 161 16).all (fun k => checkR (limit/k)) = true := RHigh10prefix15
theorem AHigh10single0 : (List.range' 161 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4841 && true) = true
  simp only [ARow4841, Bool.true_and]
theorem AHigh10prefix0 : (List.range' 161 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh10single0
theorem AHigh10single1 : (List.range' 162 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4811 && true) = true
  simp only [ARow4811, Bool.true_and]
theorem AHigh10prefix1 : (List.range' 161 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 1 1 AHigh10prefix0 AHigh10single1
theorem AHigh10single2 : (List.range' 163 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4781 && true) = true
  simp only [ARow4781, Bool.true_and]
theorem AHigh10prefix2 : (List.range' 161 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 2 1 AHigh10prefix1 AHigh10single2
theorem AHigh10single3 : (List.range' 164 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4752 && true) = true
  simp only [ARow4752, Bool.true_and]
theorem AHigh10prefix3 : (List.range' 161 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 3 1 AHigh10prefix2 AHigh10single3
theorem AHigh10single4 : (List.range' 165 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4723 && true) = true
  simp only [ARow4723, Bool.true_and]
theorem AHigh10prefix4 : (List.range' 161 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 4 1 AHigh10prefix3 AHigh10single4
theorem AHigh10single5 : (List.range' 166 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4695 && true) = true
  simp only [ARow4695, Bool.true_and]
theorem AHigh10prefix5 : (List.range' 161 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 5 1 AHigh10prefix4 AHigh10single5
theorem AHigh10single6 : (List.range' 167 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4667 && true) = true
  simp only [ARow4667, Bool.true_and]
theorem AHigh10prefix6 : (List.range' 161 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 6 1 AHigh10prefix5 AHigh10single6
theorem AHigh10single7 : (List.range' 168 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4639 && true) = true
  simp only [ARow4639, Bool.true_and]
theorem AHigh10prefix7 : (List.range' 161 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 7 1 AHigh10prefix6 AHigh10single7
theorem AHigh10single8 : (List.range' 169 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4611 && true) = true
  simp only [ARow4611, Bool.true_and]
theorem AHigh10prefix8 : (List.range' 161 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 8 1 AHigh10prefix7 AHigh10single8
theorem AHigh10single9 : (List.range' 170 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4584 && true) = true
  simp only [ARow4584, Bool.true_and]
theorem AHigh10prefix9 : (List.range' 161 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 9 1 AHigh10prefix8 AHigh10single9
theorem AHigh10single10 : (List.range' 171 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4557 && true) = true
  simp only [ARow4557, Bool.true_and]
theorem AHigh10prefix10 : (List.range' 161 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 10 1 AHigh10prefix9 AHigh10single10
theorem AHigh10single11 : (List.range' 172 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4531 && true) = true
  simp only [ARow4531, Bool.true_and]
theorem AHigh10prefix11 : (List.range' 161 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 11 1 AHigh10prefix10 AHigh10single11
theorem AHigh10single12 : (List.range' 173 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4505 && true) = true
  simp only [ARow4505, Bool.true_and]
theorem AHigh10prefix12 : (List.range' 161 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 12 1 AHigh10prefix11 AHigh10single12
theorem AHigh10single13 : (List.range' 174 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4479 && true) = true
  simp only [ARow4479, Bool.true_and]
theorem AHigh10prefix13 : (List.range' 161 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 13 1 AHigh10prefix12 AHigh10single13
theorem AHigh10single14 : (List.range' 175 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4453 && true) = true
  simp only [ARow4453, Bool.true_and]
theorem AHigh10prefix14 : (List.range' 161 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 14 1 AHigh10prefix13 AHigh10single14
theorem AHigh10single15 : (List.range' 176 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4428 && true) = true
  simp only [ARow4428, Bool.true_and]
theorem AHigh10prefix15 : (List.range' 161 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 161 15 1 AHigh10prefix14 AHigh10single15
theorem AHigh10 : (List.range' 161 16).all (fun k => checkA (limit/k)) = true := AHigh10prefix15
end SunIdealNumeric

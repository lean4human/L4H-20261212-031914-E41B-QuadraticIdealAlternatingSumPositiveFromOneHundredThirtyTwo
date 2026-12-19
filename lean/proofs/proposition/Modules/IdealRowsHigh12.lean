import IdealNumericParts
namespace SunIdealNumeric
theorem RRow4038part3 : blocks chiPrefix (fun q => (q : Int)) 4038 3942 131 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4038 3942 131 30 4039 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4038 3912 4039 (by decide)) (by decide)
theorem RRow4038part2 : blocks chiPrefix (fun q => (q : Int)) 4038 3974 65 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4038 3974 65 32 131 (62) (-7) (55)
    (by decide) (by decide) (by decide) (RRow4038part3) (by decide)
theorem RRow4038part1 : blocks chiPrefix (fun q => (q : Int)) 4038 4006 33 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4038 4006 33 32 65 (62) (55) (117)
    (by decide) (by decide) (by decide) (RRow4038part2) (by decide)
theorem RRow4038part0 : blocks chiPrefix (fun q => (q : Int)) 4038 4038 1 = (4477 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4038 4038 1 32 33 (4360) (117) (4477)
    (by decide) (by decide) (by decide) (RRow4038part1) (by decide)
theorem RRow4038 : checkR 4038 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4038part0]
  decide
theorem ARow4038part3 : blocks rTable aTable 4038 3942 135 = (937 : Int) := by
  exact blocks_piece rTable aTable 4038 3942 135 29 4039 (937) (0) (937)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4038 3913 4039 (by decide)) (by decide)
theorem ARow4038part2 : blocks rTable aTable 4038 3974 66 = (729 : Int) := by
  exact blocks_piece rTable aTable 4038 3974 66 32 135 (-208) (937) (729)
    (by decide) (by decide) (by decide) (ARow4038part3) (by decide)
theorem ARow4038part1 : blocks rTable aTable 4038 4006 34 = (517 : Int) := by
  exact blocks_piece rTable aTable 4038 4006 34 32 66 (-212) (729) (517)
    (by decide) (by decide) (by decide) (ARow4038part2) (by decide)
theorem ARow4038part0 : blocks rTable aTable 4038 4038 2 = (203 : Int) := by
  exact blocks_piece rTable aTable 4038 4038 2 32 34 (-314) (517) (203)
    (by decide) (by decide) (by decide) (ARow4038part1) (by decide)
theorem ARow4038 : checkA 4038 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4038 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4038part0]
  decide
theorem RRow4017part3 : blocks chiPrefix (fun q => (q : Int)) 4017 3921 134 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4017 3921 134 29 4018 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 4017 3892 4018 (by decide)) (by decide)
theorem RRow4017part2 : blocks chiPrefix (fun q => (q : Int)) 4017 3953 65 = (62 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4017 3953 65 32 134 (61) (1) (62)
    (by decide) (by decide) (by decide) (RRow4017part3) (by decide)
theorem RRow4017part1 : blocks chiPrefix (fun q => (q : Int)) 4017 3985 33 = (123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4017 3985 33 32 65 (61) (62) (123)
    (by decide) (by decide) (by decide) (RRow4017part2) (by decide)
theorem RRow4017part0 : blocks chiPrefix (fun q => (q : Int)) 4017 4017 1 = (4461 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 4017 4017 1 32 33 (4338) (123) (4461)
    (by decide) (by decide) (by decide) (RRow4017part1) (by decide)
theorem RRow4017 : checkR 4017 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow4017part0]
  decide
theorem ARow4017part3 : blocks rTable aTable 4017 3921 139 = (963 : Int) := by
  exact blocks_piece rTable aTable 4017 3921 139 28 4018 (963) (0) (963)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 4017 3893 4018 (by decide)) (by decide)
theorem ARow4017part2 : blocks rTable aTable 4017 3953 66 = (727 : Int) := by
  exact blocks_piece rTable aTable 4017 3953 66 32 139 (-236) (963) (727)
    (by decide) (by decide) (by decide) (ARow4017part3) (by decide)
theorem ARow4017part1 : blocks rTable aTable 4017 3985 34 = (511 : Int) := by
  exact blocks_piece rTable aTable 4017 3985 34 32 66 (-216) (727) (511)
    (by decide) (by decide) (by decide) (ARow4017part2) (by decide)
theorem ARow4017part0 : blocks rTable aTable 4017 4017 2 = (195 : Int) := by
  exact blocks_piece rTable aTable 4017 4017 2 32 34 (-316) (511) (195)
    (by decide) (by decide) (by decide) (ARow4017part1) (by decide)
theorem ARow4017 : checkA 4017 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (4017 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow4017part0]
  decide
theorem RRow3996part3 : blocks chiPrefix (fun q => (q : Int)) 3996 3900 134 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3996 3900 134 29 3997 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3996 3871 3997 (by decide)) (by decide)
theorem RRow3996part2 : blocks chiPrefix (fun q => (q : Int)) 3996 3932 65 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3996 3932 65 32 134 (63) (3) (66)
    (by decide) (by decide) (by decide) (RRow3996part3) (by decide)
theorem RRow3996part1 : blocks chiPrefix (fun q => (q : Int)) 3996 3964 33 = (128 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3996 3964 33 32 65 (62) (66) (128)
    (by decide) (by decide) (by decide) (RRow3996part2) (by decide)
theorem RRow3996part0 : blocks chiPrefix (fun q => (q : Int)) 3996 3996 1 = (4445 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3996 3996 1 32 33 (4317) (128) (4445)
    (by decide) (by decide) (by decide) (RRow3996part1) (by decide)
theorem RRow3996 : checkR 3996 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3996part0]
  decide
theorem ARow3996part3 : blocks rTable aTable 3996 3900 138 = (957 : Int) := by
  exact blocks_piece rTable aTable 3996 3900 138 28 3997 (957) (0) (957)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3996 3872 3997 (by decide)) (by decide)
theorem ARow3996part2 : blocks rTable aTable 3996 3932 66 = (721 : Int) := by
  exact blocks_piece rTable aTable 3996 3932 66 32 138 (-236) (957) (721)
    (by decide) (by decide) (by decide) (ARow3996part3) (by decide)
theorem ARow3996part1 : blocks rTable aTable 3996 3964 34 = (505 : Int) := by
  exact blocks_piece rTable aTable 3996 3964 34 32 66 (-216) (721) (505)
    (by decide) (by decide) (by decide) (ARow3996part2) (by decide)
theorem ARow3996part0 : blocks rTable aTable 3996 3996 2 = (199 : Int) := by
  exact blocks_piece rTable aTable 3996 3996 2 32 34 (-306) (505) (199)
    (by decide) (by decide) (by decide) (ARow3996part1) (by decide)
theorem ARow3996 : checkA 3996 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3996 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3996part0]
  decide
theorem RRow3976part3 : blocks chiPrefix (fun q => (q : Int)) 3976 3880 133 = (-26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3976 3880 133 29 3977 (-26) (0) (-26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3976 3851 3977 (by decide)) (by decide)
theorem RRow3976part2 : blocks chiPrefix (fun q => (q : Int)) 3976 3912 65 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3976 3912 65 32 133 (93) (-26) (67)
    (by decide) (by decide) (by decide) (RRow3976part3) (by decide)
theorem RRow3976part1 : blocks chiPrefix (fun q => (q : Int)) 3976 3944 33 = (127 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3976 3944 33 32 65 (60) (67) (127)
    (by decide) (by decide) (by decide) (RRow3976part2) (by decide)
theorem RRow3976part0 : blocks chiPrefix (fun q => (q : Int)) 3976 3976 1 = (4419 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3976 3976 1 32 33 (4292) (127) (4419)
    (by decide) (by decide) (by decide) (RRow3976part1) (by decide)
theorem RRow3976 : checkR 3976 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3976part0]
  decide
theorem ARow3976part3 : blocks rTable aTable 3976 3880 138 = (957 : Int) := by
  exact blocks_piece rTable aTable 3976 3880 138 28 3977 (957) (0) (957)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3976 3852 3977 (by decide)) (by decide)
theorem ARow3976part2 : blocks rTable aTable 3976 3912 66 = (717 : Int) := by
  exact blocks_piece rTable aTable 3976 3912 66 32 138 (-240) (957) (717)
    (by decide) (by decide) (by decide) (ARow3976part3) (by decide)
theorem ARow3976part1 : blocks rTable aTable 3976 3944 34 = (509 : Int) := by
  exact blocks_piece rTable aTable 3976 3944 34 32 66 (-208) (717) (509)
    (by decide) (by decide) (by decide) (ARow3976part2) (by decide)
theorem ARow3976part0 : blocks rTable aTable 3976 3976 2 = (213 : Int) := by
  exact blocks_piece rTable aTable 3976 3976 2 32 34 (-296) (509) (213)
    (by decide) (by decide) (by decide) (ARow3976part1) (by decide)
theorem ARow3976 : checkA 3976 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3976 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3976part0]
  decide
theorem RRow3956part3 : blocks chiPrefix (fun q => (q : Int)) 3956 3860 137 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3956 3860 137 28 3957 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3956 3832 3957 (by decide)) (by decide)
theorem RRow3956part2 : blocks chiPrefix (fun q => (q : Int)) 3956 3892 65 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3956 3892 65 32 137 (31) (27) (58)
    (by decide) (by decide) (by decide) (RRow3956part3) (by decide)
theorem RRow3956part1 : blocks chiPrefix (fun q => (q : Int)) 3956 3924 33 = (122 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3956 3924 33 32 65 (64) (58) (122)
    (by decide) (by decide) (by decide) (RRow3956part2) (by decide)
theorem RRow3956part0 : blocks chiPrefix (fun q => (q : Int)) 3956 3956 1 = (4392 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3956 3956 1 32 33 (4270) (122) (4392)
    (by decide) (by decide) (by decide) (RRow3956part1) (by decide)
theorem RRow3956 : checkR 3956 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3956part0]
  decide
theorem ARow3956part3 : blocks rTable aTable 3956 3860 142 = (983 : Int) := by
  exact blocks_piece rTable aTable 3956 3860 142 27 3957 (983) (0) (983)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3956 3833 3957 (by decide)) (by decide)
theorem ARow3956part2 : blocks rTable aTable 3956 3892 66 = (732 : Int) := by
  exact blocks_piece rTable aTable 3956 3892 66 32 142 (-251) (983) (732)
    (by decide) (by decide) (by decide) (ARow3956part3) (by decide)
theorem ARow3956part1 : blocks rTable aTable 3956 3924 34 = (519 : Int) := by
  exact blocks_piece rTable aTable 3956 3924 34 32 66 (-213) (732) (519)
    (by decide) (by decide) (by decide) (ARow3956part2) (by decide)
theorem ARow3956part0 : blocks rTable aTable 3956 3956 2 = (218 : Int) := by
  exact blocks_piece rTable aTable 3956 3956 2 32 34 (-301) (519) (218)
    (by decide) (by decide) (by decide) (ARow3956part1) (by decide)
theorem ARow3956 : checkA 3956 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3956 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3956part0]
  decide
theorem RRow3936part3 : blocks chiPrefix (fun q => (q : Int)) 3936 3840 136 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3936 3840 136 28 3937 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3936 3812 3937 (by decide)) (by decide)
theorem RRow3936part2 : blocks chiPrefix (fun q => (q : Int)) 3936 3872 65 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3936 3872 65 32 136 (31) (26) (57)
    (by decide) (by decide) (by decide) (RRow3936part3) (by decide)
theorem RRow3936part1 : blocks chiPrefix (fun q => (q : Int)) 3936 3904 33 = (120 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3936 3904 33 32 65 (63) (57) (120)
    (by decide) (by decide) (by decide) (RRow3936part2) (by decide)
theorem RRow3936part0 : blocks chiPrefix (fun q => (q : Int)) 3936 3936 1 = (4370 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3936 3936 1 32 33 (4250) (120) (4370)
    (by decide) (by decide) (by decide) (RRow3936part1) (by decide)
theorem RRow3936 : checkR 3936 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3936part0]
  decide
theorem ARow3936part3 : blocks rTable aTable 3936 3840 141 = (985 : Int) := by
  exact blocks_piece rTable aTable 3936 3840 141 27 3937 (985) (0) (985)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3936 3813 3937 (by decide)) (by decide)
theorem ARow3936part2 : blocks rTable aTable 3936 3872 66 = (730 : Int) := by
  exact blocks_piece rTable aTable 3936 3872 66 32 141 (-255) (985) (730)
    (by decide) (by decide) (by decide) (ARow3936part3) (by decide)
theorem ARow3936part1 : blocks rTable aTable 3936 3904 34 = (529 : Int) := by
  exact blocks_piece rTable aTable 3936 3904 34 32 66 (-201) (730) (529)
    (by decide) (by decide) (by decide) (ARow3936part2) (by decide)
theorem ARow3936part0 : blocks rTable aTable 3936 3936 2 = (204 : Int) := by
  exact blocks_piece rTable aTable 3936 3936 2 32 34 (-325) (529) (204)
    (by decide) (by decide) (by decide) (ARow3936part1) (by decide)
theorem ARow3936 : checkA 3936 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3936 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3936part0]
  decide
theorem RRow3916part3 : blocks chiPrefix (fun q => (q : Int)) 3916 3820 136 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3916 3820 136 28 3917 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3916 3792 3917 (by decide)) (by decide)
theorem RRow3916part2 : blocks chiPrefix (fun q => (q : Int)) 3916 3852 65 = (67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3916 3852 65 32 136 (33) (34) (67)
    (by decide) (by decide) (by decide) (RRow3916part3) (by decide)
theorem RRow3916part1 : blocks chiPrefix (fun q => (q : Int)) 3916 3884 33 = (126 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3916 3884 33 32 65 (59) (67) (126)
    (by decide) (by decide) (by decide) (RRow3916part2) (by decide)
theorem RRow3916part0 : blocks chiPrefix (fun q => (q : Int)) 3916 3916 1 = (4354 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3916 3916 1 32 33 (4228) (126) (4354)
    (by decide) (by decide) (by decide) (RRow3916part1) (by decide)
theorem RRow3916 : checkR 3916 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3916part0]
  decide
theorem ARow3916part3 : blocks rTable aTable 3916 3820 140 = (975 : Int) := by
  exact blocks_piece rTable aTable 3916 3820 140 27 3917 (975) (0) (975)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3916 3793 3917 (by decide)) (by decide)
theorem ARow3916part2 : blocks rTable aTable 3916 3852 66 = (732 : Int) := by
  exact blocks_piece rTable aTable 3916 3852 66 32 140 (-243) (975) (732)
    (by decide) (by decide) (by decide) (ARow3916part3) (by decide)
theorem ARow3916part1 : blocks rTable aTable 3916 3884 34 = (523 : Int) := by
  exact blocks_piece rTable aTable 3916 3884 34 32 66 (-209) (732) (523)
    (by decide) (by decide) (by decide) (ARow3916part2) (by decide)
theorem ARow3916part0 : blocks rTable aTable 3916 3916 2 = (200 : Int) := by
  exact blocks_piece rTable aTable 3916 3916 2 32 34 (-323) (523) (200)
    (by decide) (by decide) (by decide) (ARow3916part1) (by decide)
theorem ARow3916 : checkA 3916 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3916 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3916part0]
  decide
theorem RRow3897part3 : blocks chiPrefix (fun q => (q : Int)) 3897 3801 140 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3897 3801 140 27 3898 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3897 3774 3898 (by decide)) (by decide)
theorem RRow3897part2 : blocks chiPrefix (fun q => (q : Int)) 3897 3833 65 = (68 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3897 3833 65 32 140 (89) (-21) (68)
    (by decide) (by decide) (by decide) (RRow3897part3) (by decide)
theorem RRow3897part1 : blocks chiPrefix (fun q => (q : Int)) 3897 3865 33 = (132 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3897 3865 33 32 65 (64) (68) (132)
    (by decide) (by decide) (by decide) (RRow3897part2) (by decide)
theorem RRow3897part0 : blocks chiPrefix (fun q => (q : Int)) 3897 3897 1 = (4342 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3897 3897 1 32 33 (4210) (132) (4342)
    (by decide) (by decide) (by decide) (RRow3897part1) (by decide)
theorem RRow3897 : checkR 3897 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3897part0]
  decide
theorem ARow3897part3 : blocks rTable aTable 3897 3801 145 = (991 : Int) := by
  exact blocks_piece rTable aTable 3897 3801 145 26 3898 (991) (0) (991)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3897 3775 3898 (by decide)) (by decide)
theorem ARow3897part2 : blocks rTable aTable 3897 3833 67 = (712 : Int) := by
  exact blocks_piece rTable aTable 3897 3833 67 32 145 (-279) (991) (712)
    (by decide) (by decide) (by decide) (ARow3897part3) (by decide)
theorem ARow3897part1 : blocks rTable aTable 3897 3865 34 = (523 : Int) := by
  exact blocks_piece rTable aTable 3897 3865 34 32 67 (-189) (712) (523)
    (by decide) (by decide) (by decide) (ARow3897part2) (by decide)
theorem ARow3897part0 : blocks rTable aTable 3897 3897 2 = (196 : Int) := by
  exact blocks_piece rTable aTable 3897 3897 2 32 34 (-327) (523) (196)
    (by decide) (by decide) (by decide) (ARow3897part1) (by decide)
theorem ARow3897 : checkA 3897 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3897 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3897part0]
  decide
theorem RRow3877part3 : blocks chiPrefix (fun q => (q : Int)) 3877 3781 139 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3877 3781 139 27 3878 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3877 3754 3878 (by decide)) (by decide)
theorem RRow3877part2 : blocks chiPrefix (fun q => (q : Int)) 3877 3813 65 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3877 3813 65 32 139 (59) (1) (60)
    (by decide) (by decide) (by decide) (RRow3877part3) (by decide)
theorem RRow3877part1 : blocks chiPrefix (fun q => (q : Int)) 3877 3845 33 = (121 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3877 3845 33 32 65 (61) (60) (121)
    (by decide) (by decide) (by decide) (RRow3877part2) (by decide)
theorem RRow3877part0 : blocks chiPrefix (fun q => (q : Int)) 3877 3877 1 = (4308 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3877 3877 1 32 33 (4187) (121) (4308)
    (by decide) (by decide) (by decide) (RRow3877part1) (by decide)
theorem RRow3877 : checkR 3877 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3877part0]
  decide
theorem ARow3877part3 : blocks rTable aTable 3877 3781 144 = (963 : Int) := by
  exact blocks_piece rTable aTable 3877 3781 144 26 3878 (963) (0) (963)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3877 3755 3878 (by decide)) (by decide)
theorem ARow3877part2 : blocks rTable aTable 3877 3813 66 = (710 : Int) := by
  exact blocks_piece rTable aTable 3877 3813 66 32 144 (-253) (963) (710)
    (by decide) (by decide) (by decide) (ARow3877part3) (by decide)
theorem ARow3877part1 : blocks rTable aTable 3877 3845 34 = (527 : Int) := by
  exact blocks_piece rTable aTable 3877 3845 34 32 66 (-183) (710) (527)
    (by decide) (by decide) (by decide) (ARow3877part2) (by decide)
theorem ARow3877part0 : blocks rTable aTable 3877 3877 2 = (194 : Int) := by
  exact blocks_piece rTable aTable 3877 3877 2 32 34 (-333) (527) (194)
    (by decide) (by decide) (by decide) (ARow3877part1) (by decide)
theorem ARow3877 : checkA 3877 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3877 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3877part0]
  decide
theorem RRow3858part3 : blocks chiPrefix (fun q => (q : Int)) 3858 3762 138 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3858 3762 138 27 3859 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3858 3735 3859 (by decide)) (by decide)
theorem RRow3858part2 : blocks chiPrefix (fun q => (q : Int)) 3858 3794 65 = (59 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3858 3794 65 32 138 (59) (0) (59)
    (by decide) (by decide) (by decide) (RRow3858part3) (by decide)
theorem RRow3858part1 : blocks chiPrefix (fun q => (q : Int)) 3858 3826 33 = (118 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3858 3826 33 32 65 (59) (59) (118)
    (by decide) (by decide) (by decide) (RRow3858part2) (by decide)
theorem RRow3858part0 : blocks chiPrefix (fun q => (q : Int)) 3858 3858 1 = (4283 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3858 3858 1 32 33 (4165) (118) (4283)
    (by decide) (by decide) (by decide) (RRow3858part1) (by decide)
theorem RRow3858 : checkR 3858 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3858part0]
  decide
theorem ARow3858part3 : blocks rTable aTable 3858 3762 143 = (976 : Int) := by
  exact blocks_piece rTable aTable 3858 3762 143 26 3859 (976) (0) (976)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3858 3736 3859 (by decide)) (by decide)
theorem ARow3858part2 : blocks rTable aTable 3858 3794 66 = (698 : Int) := by
  exact blocks_piece rTable aTable 3858 3794 66 32 143 (-278) (976) (698)
    (by decide) (by decide) (by decide) (ARow3858part3) (by decide)
theorem ARow3858part1 : blocks rTable aTable 3858 3826 34 = (543 : Int) := by
  exact blocks_piece rTable aTable 3858 3826 34 32 66 (-155) (698) (543)
    (by decide) (by decide) (by decide) (ARow3858part2) (by decide)
theorem ARow3858part0 : blocks rTable aTable 3858 3858 2 = (197 : Int) := by
  exact blocks_piece rTable aTable 3858 3858 2 32 34 (-346) (543) (197)
    (by decide) (by decide) (by decide) (ARow3858part1) (by decide)
theorem ARow3858 : checkA 3858 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3858 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3858part0]
  decide
theorem RRow3839part3 : blocks chiPrefix (fun q => (q : Int)) 3839 3743 143 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3839 3743 143 26 3840 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3839 3717 3840 (by decide)) (by decide)
theorem RRow3839part2 : blocks chiPrefix (fun q => (q : Int)) 3839 3775 66 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3839 3775 66 32 143 (0) (-12) (-12)
    (by decide) (by decide) (by decide) (RRow3839part3) (by decide)
theorem RRow3839part1 : blocks chiPrefix (fun q => (q : Int)) 3839 3807 33 = (109 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3839 3807 33 32 66 (121) (-12) (109)
    (by decide) (by decide) (by decide) (RRow3839part2) (by decide)
theorem RRow3839part0 : blocks chiPrefix (fun q => (q : Int)) 3839 3839 1 = (4256 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3839 3839 1 32 33 (4147) (109) (4256)
    (by decide) (by decide) (by decide) (RRow3839part1) (by decide)
theorem RRow3839 : checkR 3839 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3839part0]
  decide
theorem ARow3839part3 : blocks rTable aTable 3839 3743 148 = (1005 : Int) := by
  exact blocks_piece rTable aTable 3839 3743 148 25 3840 (1005) (0) (1005)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3839 3718 3840 (by decide)) (by decide)
theorem ARow3839part2 : blocks rTable aTable 3839 3775 67 = (665 : Int) := by
  exact blocks_piece rTable aTable 3839 3775 67 32 148 (-340) (1005) (665)
    (by decide) (by decide) (by decide) (ARow3839part3) (by decide)
theorem ARow3839part1 : blocks rTable aTable 3839 3807 34 = (544 : Int) := by
  exact blocks_piece rTable aTable 3839 3807 34 32 67 (-121) (665) (544)
    (by decide) (by decide) (by decide) (ARow3839part2) (by decide)
theorem ARow3839part0 : blocks rTable aTable 3839 3839 2 = (178 : Int) := by
  exact blocks_piece rTable aTable 3839 3839 2 32 34 (-366) (544) (178)
    (by decide) (by decide) (by decide) (ARow3839part1) (by decide)
theorem ARow3839 : checkA 3839 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3839 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3839part0]
  decide
theorem RRow3820part3 : blocks chiPrefix (fun q => (q : Int)) 3820 3724 142 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3820 3724 142 26 3821 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3820 3698 3821 (by decide)) (by decide)
theorem RRow3820part2 : blocks chiPrefix (fun q => (q : Int)) 3820 3756 65 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3820 3756 65 32 142 (58) (0) (58)
    (by decide) (by decide) (by decide) (RRow3820part3) (by decide)
theorem RRow3820part1 : blocks chiPrefix (fun q => (q : Int)) 3820 3788 33 = (117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3820 3788 33 32 65 (59) (58) (117)
    (by decide) (by decide) (by decide) (RRow3820part2) (by decide)
theorem RRow3820part0 : blocks chiPrefix (fun q => (q : Int)) 3820 3820 1 = (4242 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3820 3820 1 32 33 (4125) (117) (4242)
    (by decide) (by decide) (by decide) (RRow3820part1) (by decide)
theorem RRow3820 : checkR 3820 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3820part0]
  decide
theorem ARow3820part3 : blocks rTable aTable 3820 3724 147 = (999 : Int) := by
  exact blocks_piece rTable aTable 3820 3724 147 25 3821 (999) (0) (999)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3820 3699 3821 (by decide)) (by decide)
theorem ARow3820part2 : blocks rTable aTable 3820 3756 66 = (687 : Int) := by
  exact blocks_piece rTable aTable 3820 3756 66 32 147 (-312) (999) (687)
    (by decide) (by decide) (by decide) (ARow3820part3) (by decide)
theorem ARow3820part1 : blocks rTable aTable 3820 3788 34 = (538 : Int) := by
  exact blocks_piece rTable aTable 3820 3788 34 32 66 (-149) (687) (538)
    (by decide) (by decide) (by decide) (ARow3820part2) (by decide)
theorem ARow3820part0 : blocks rTable aTable 3820 3820 2 = (188 : Int) := by
  exact blocks_piece rTable aTable 3820 3820 2 32 34 (-350) (538) (188)
    (by decide) (by decide) (by decide) (ARow3820part1) (by decide)
theorem ARow3820 : checkA 3820 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3820 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3820part0]
  decide
theorem RRow3802part3 : blocks chiPrefix (fun q => (q : Int)) 3802 3706 141 = (-25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3802 3706 141 26 3803 (-25) (0) (-25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3802 3680 3803 (by decide)) (by decide)
theorem RRow3802part2 : blocks chiPrefix (fun q => (q : Int)) 3802 3738 65 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3802 3738 65 32 141 (86) (-25) (61)
    (by decide) (by decide) (by decide) (RRow3802part3) (by decide)
theorem RRow3802part1 : blocks chiPrefix (fun q => (q : Int)) 3802 3770 33 = (120 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3802 3770 33 32 65 (59) (61) (120)
    (by decide) (by decide) (by decide) (RRow3802part2) (by decide)
theorem RRow3802part0 : blocks chiPrefix (fun q => (q : Int)) 3802 3802 1 = (4224 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3802 3802 1 32 33 (4104) (120) (4224)
    (by decide) (by decide) (by decide) (RRow3802part1) (by decide)
theorem RRow3802 : checkR 3802 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3802part0]
  decide
theorem ARow3802part3 : blocks rTable aTable 3802 3706 147 = (1003 : Int) := by
  exact blocks_piece rTable aTable 3802 3706 147 25 3803 (1003) (0) (1003)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3802 3681 3803 (by decide)) (by decide)
theorem ARow3802part2 : blocks rTable aTable 3802 3738 66 = (683 : Int) := by
  exact blocks_piece rTable aTable 3802 3738 66 32 147 (-320) (1003) (683)
    (by decide) (by decide) (by decide) (ARow3802part3) (by decide)
theorem ARow3802part1 : blocks rTable aTable 3802 3770 34 = (542 : Int) := by
  exact blocks_piece rTable aTable 3802 3770 34 32 66 (-141) (683) (542)
    (by decide) (by decide) (by decide) (ARow3802part2) (by decide)
theorem ARow3802part0 : blocks rTable aTable 3802 3802 2 = (182 : Int) := by
  exact blocks_piece rTable aTable 3802 3802 2 32 34 (-360) (542) (182)
    (by decide) (by decide) (by decide) (ARow3802part1) (by decide)
theorem ARow3802 : checkA 3802 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3802 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3802part0]
  decide
theorem RRow3783part3 : blocks chiPrefix (fun q => (q : Int)) 3783 3687 141 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3783 3687 141 26 3784 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3783 3661 3784 (by decide)) (by decide)
theorem RRow3783part2 : blocks chiPrefix (fun q => (q : Int)) 3783 3719 65 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3783 3719 65 32 141 (86) (-20) (66)
    (by decide) (by decide) (by decide) (RRow3783part3) (by decide)
theorem RRow3783part1 : blocks chiPrefix (fun q => (q : Int)) 3783 3751 33 = (124 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3783 3751 33 32 65 (58) (66) (124)
    (by decide) (by decide) (by decide) (RRow3783part2) (by decide)
theorem RRow3783part0 : blocks chiPrefix (fun q => (q : Int)) 3783 3783 1 = (4208 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3783 3783 1 32 33 (4084) (124) (4208)
    (by decide) (by decide) (by decide) (RRow3783part1) (by decide)
theorem RRow3783 : checkR 3783 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3783part0]
  decide
theorem ARow3783part3 : blocks rTable aTable 3783 3687 146 = (995 : Int) := by
  exact blocks_piece rTable aTable 3783 3687 146 25 3784 (995) (0) (995)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3783 3662 3784 (by decide)) (by decide)
theorem ARow3783part2 : blocks rTable aTable 3783 3719 66 = (687 : Int) := by
  exact blocks_piece rTable aTable 3783 3719 66 32 146 (-308) (995) (687)
    (by decide) (by decide) (by decide) (ARow3783part3) (by decide)
theorem ARow3783part1 : blocks rTable aTable 3783 3751 34 = (542 : Int) := by
  exact blocks_piece rTable aTable 3783 3751 34 32 66 (-145) (687) (542)
    (by decide) (by decide) (by decide) (ARow3783part2) (by decide)
theorem ARow3783part0 : blocks rTable aTable 3783 3783 2 = (178 : Int) := by
  exact blocks_piece rTable aTable 3783 3783 2 32 34 (-364) (542) (178)
    (by decide) (by decide) (by decide) (ARow3783part1) (by decide)
theorem ARow3783 : checkA 3783 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3783 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3783part0]
  decide
theorem RRow3765part3 : blocks chiPrefix (fun q => (q : Int)) 3765 3669 145 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3765 3669 145 25 3766 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3765 3644 3766 (by decide)) (by decide)
theorem RRow3765part2 : blocks chiPrefix (fun q => (q : Int)) 3765 3701 65 = (66 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3765 3701 65 32 145 (34) (32) (66)
    (by decide) (by decide) (by decide) (RRow3765part3) (by decide)
theorem RRow3765part1 : blocks chiPrefix (fun q => (q : Int)) 3765 3733 33 = (124 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3765 3733 33 32 65 (58) (66) (124)
    (by decide) (by decide) (by decide) (RRow3765part2) (by decide)
theorem RRow3765part0 : blocks chiPrefix (fun q => (q : Int)) 3765 3765 1 = (4190 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3765 3765 1 32 33 (4066) (124) (4190)
    (by decide) (by decide) (by decide) (RRow3765part1) (by decide)
theorem RRow3765 : checkR 3765 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3765part0]
  decide
theorem ARow3765part3 : blocks rTable aTable 3765 3669 151 = (1009 : Int) := by
  exact blocks_piece rTable aTable 3765 3669 151 24 3766 (1009) (0) (1009)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3765 3645 3766 (by decide)) (by decide)
theorem ARow3765part2 : blocks rTable aTable 3765 3701 67 = (655 : Int) := by
  exact blocks_piece rTable aTable 3765 3701 67 32 151 (-354) (1009) (655)
    (by decide) (by decide) (by decide) (ARow3765part3) (by decide)
theorem ARow3765part1 : blocks rTable aTable 3765 3733 34 = (534 : Int) := by
  exact blocks_piece rTable aTable 3765 3733 34 32 67 (-121) (655) (534)
    (by decide) (by decide) (by decide) (ARow3765part2) (by decide)
theorem ARow3765part0 : blocks rTable aTable 3765 3765 2 = (172 : Int) := by
  exact blocks_piece rTable aTable 3765 3765 2 32 34 (-362) (534) (172)
    (by decide) (by decide) (by decide) (ARow3765part1) (by decide)
theorem ARow3765 : checkA 3765 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3765 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3765part0]
  decide
theorem RRow3747part3 : blocks chiPrefix (fun q => (q : Int)) 3747 3651 145 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3747 3651 145 25 3748 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3747 3626 3748 (by decide)) (by decide)
theorem RRow3747part2 : blocks chiPrefix (fun q => (q : Int)) 3747 3683 65 = (56 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3747 3683 65 32 145 (31) (25) (56)
    (by decide) (by decide) (by decide) (RRow3747part3) (by decide)
theorem RRow3747part1 : blocks chiPrefix (fun q => (q : Int)) 3747 3715 33 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3747 3715 33 32 65 (58) (56) (114)
    (by decide) (by decide) (by decide) (RRow3747part2) (by decide)
theorem RRow3747part0 : blocks chiPrefix (fun q => (q : Int)) 3747 3747 1 = (4160 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3747 3747 1 32 33 (4046) (114) (4160)
    (by decide) (by decide) (by decide) (RRow3747part1) (by decide)
theorem RRow3747 : checkR 3747 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3747part0]
  decide
theorem ARow3747part3 : blocks rTable aTable 3747 3651 150 = (1003 : Int) := by
  exact blocks_piece rTable aTable 3747 3651 150 24 3748 (1003) (0) (1003)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3747 3627 3748 (by decide)) (by decide)
theorem ARow3747part2 : blocks rTable aTable 3747 3683 66 = (643 : Int) := by
  exact blocks_piece rTable aTable 3747 3683 66 32 150 (-360) (1003) (643)
    (by decide) (by decide) (by decide) (ARow3747part3) (by decide)
theorem ARow3747part1 : blocks rTable aTable 3747 3715 34 = (524 : Int) := by
  exact blocks_piece rTable aTable 3747 3715 34 32 66 (-119) (643) (524)
    (by decide) (by decide) (by decide) (ARow3747part2) (by decide)
theorem ARow3747part0 : blocks rTable aTable 3747 3747 2 = (170 : Int) := by
  exact blocks_piece rTable aTable 3747 3747 2 32 34 (-354) (524) (170)
    (by decide) (by decide) (by decide) (ARow3747part1) (by decide)
theorem ARow3747 : checkA 3747 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3747 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3747part0]
  decide
theorem RHigh12single0 : (List.range' 193 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4038 && true) = true
  simp only [RRow4038, Bool.true_and]
theorem RHigh12prefix0 : (List.range' 193 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh12single0
theorem RHigh12single1 : (List.range' 194 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 4017 && true) = true
  simp only [RRow4017, Bool.true_and]
theorem RHigh12prefix1 : (List.range' 193 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 1 1 RHigh12prefix0 RHigh12single1
theorem RHigh12single2 : (List.range' 195 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3996 && true) = true
  simp only [RRow3996, Bool.true_and]
theorem RHigh12prefix2 : (List.range' 193 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 2 1 RHigh12prefix1 RHigh12single2
theorem RHigh12single3 : (List.range' 196 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3976 && true) = true
  simp only [RRow3976, Bool.true_and]
theorem RHigh12prefix3 : (List.range' 193 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 3 1 RHigh12prefix2 RHigh12single3
theorem RHigh12single4 : (List.range' 197 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3956 && true) = true
  simp only [RRow3956, Bool.true_and]
theorem RHigh12prefix4 : (List.range' 193 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 4 1 RHigh12prefix3 RHigh12single4
theorem RHigh12single5 : (List.range' 198 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3936 && true) = true
  simp only [RRow3936, Bool.true_and]
theorem RHigh12prefix5 : (List.range' 193 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 5 1 RHigh12prefix4 RHigh12single5
theorem RHigh12single6 : (List.range' 199 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3916 && true) = true
  simp only [RRow3916, Bool.true_and]
theorem RHigh12prefix6 : (List.range' 193 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 6 1 RHigh12prefix5 RHigh12single6
theorem RHigh12single7 : (List.range' 200 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3897 && true) = true
  simp only [RRow3897, Bool.true_and]
theorem RHigh12prefix7 : (List.range' 193 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 7 1 RHigh12prefix6 RHigh12single7
theorem RHigh12single8 : (List.range' 201 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3877 && true) = true
  simp only [RRow3877, Bool.true_and]
theorem RHigh12prefix8 : (List.range' 193 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 8 1 RHigh12prefix7 RHigh12single8
theorem RHigh12single9 : (List.range' 202 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3858 && true) = true
  simp only [RRow3858, Bool.true_and]
theorem RHigh12prefix9 : (List.range' 193 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 9 1 RHigh12prefix8 RHigh12single9
theorem RHigh12single10 : (List.range' 203 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3839 && true) = true
  simp only [RRow3839, Bool.true_and]
theorem RHigh12prefix10 : (List.range' 193 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 10 1 RHigh12prefix9 RHigh12single10
theorem RHigh12single11 : (List.range' 204 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3820 && true) = true
  simp only [RRow3820, Bool.true_and]
theorem RHigh12prefix11 : (List.range' 193 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 11 1 RHigh12prefix10 RHigh12single11
theorem RHigh12single12 : (List.range' 205 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3802 && true) = true
  simp only [RRow3802, Bool.true_and]
theorem RHigh12prefix12 : (List.range' 193 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 12 1 RHigh12prefix11 RHigh12single12
theorem RHigh12single13 : (List.range' 206 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3783 && true) = true
  simp only [RRow3783, Bool.true_and]
theorem RHigh12prefix13 : (List.range' 193 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 13 1 RHigh12prefix12 RHigh12single13
theorem RHigh12single14 : (List.range' 207 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3765 && true) = true
  simp only [RRow3765, Bool.true_and]
theorem RHigh12prefix14 : (List.range' 193 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 14 1 RHigh12prefix13 RHigh12single14
theorem RHigh12single15 : (List.range' 208 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3747 && true) = true
  simp only [RRow3747, Bool.true_and]
theorem RHigh12prefix15 : (List.range' 193 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 193 15 1 RHigh12prefix14 RHigh12single15
theorem RHigh12 : (List.range' 193 16).all (fun k => checkR (limit/k)) = true := RHigh12prefix15
theorem AHigh12single0 : (List.range' 193 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4038 && true) = true
  simp only [ARow4038, Bool.true_and]
theorem AHigh12prefix0 : (List.range' 193 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh12single0
theorem AHigh12single1 : (List.range' 194 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 4017 && true) = true
  simp only [ARow4017, Bool.true_and]
theorem AHigh12prefix1 : (List.range' 193 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 1 1 AHigh12prefix0 AHigh12single1
theorem AHigh12single2 : (List.range' 195 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3996 && true) = true
  simp only [ARow3996, Bool.true_and]
theorem AHigh12prefix2 : (List.range' 193 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 2 1 AHigh12prefix1 AHigh12single2
theorem AHigh12single3 : (List.range' 196 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3976 && true) = true
  simp only [ARow3976, Bool.true_and]
theorem AHigh12prefix3 : (List.range' 193 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 3 1 AHigh12prefix2 AHigh12single3
theorem AHigh12single4 : (List.range' 197 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3956 && true) = true
  simp only [ARow3956, Bool.true_and]
theorem AHigh12prefix4 : (List.range' 193 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 4 1 AHigh12prefix3 AHigh12single4
theorem AHigh12single5 : (List.range' 198 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3936 && true) = true
  simp only [ARow3936, Bool.true_and]
theorem AHigh12prefix5 : (List.range' 193 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 5 1 AHigh12prefix4 AHigh12single5
theorem AHigh12single6 : (List.range' 199 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3916 && true) = true
  simp only [ARow3916, Bool.true_and]
theorem AHigh12prefix6 : (List.range' 193 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 6 1 AHigh12prefix5 AHigh12single6
theorem AHigh12single7 : (List.range' 200 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3897 && true) = true
  simp only [ARow3897, Bool.true_and]
theorem AHigh12prefix7 : (List.range' 193 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 7 1 AHigh12prefix6 AHigh12single7
theorem AHigh12single8 : (List.range' 201 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3877 && true) = true
  simp only [ARow3877, Bool.true_and]
theorem AHigh12prefix8 : (List.range' 193 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 8 1 AHigh12prefix7 AHigh12single8
theorem AHigh12single9 : (List.range' 202 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3858 && true) = true
  simp only [ARow3858, Bool.true_and]
theorem AHigh12prefix9 : (List.range' 193 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 9 1 AHigh12prefix8 AHigh12single9
theorem AHigh12single10 : (List.range' 203 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3839 && true) = true
  simp only [ARow3839, Bool.true_and]
theorem AHigh12prefix10 : (List.range' 193 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 10 1 AHigh12prefix9 AHigh12single10
theorem AHigh12single11 : (List.range' 204 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3820 && true) = true
  simp only [ARow3820, Bool.true_and]
theorem AHigh12prefix11 : (List.range' 193 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 11 1 AHigh12prefix10 AHigh12single11
theorem AHigh12single12 : (List.range' 205 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3802 && true) = true
  simp only [ARow3802, Bool.true_and]
theorem AHigh12prefix12 : (List.range' 193 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 12 1 AHigh12prefix11 AHigh12single12
theorem AHigh12single13 : (List.range' 206 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3783 && true) = true
  simp only [ARow3783, Bool.true_and]
theorem AHigh12prefix13 : (List.range' 193 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 13 1 AHigh12prefix12 AHigh12single13
theorem AHigh12single14 : (List.range' 207 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3765 && true) = true
  simp only [ARow3765, Bool.true_and]
theorem AHigh12prefix14 : (List.range' 193 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 14 1 AHigh12prefix13 AHigh12single14
theorem AHigh12single15 : (List.range' 208 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3747 && true) = true
  simp only [ARow3747, Bool.true_and]
theorem AHigh12prefix15 : (List.range' 193 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 193 15 1 AHigh12prefix14 AHigh12single15
theorem AHigh12 : (List.range' 193 16).all (fun k => checkA (limit/k)) = true := AHigh12prefix15
end SunIdealNumeric

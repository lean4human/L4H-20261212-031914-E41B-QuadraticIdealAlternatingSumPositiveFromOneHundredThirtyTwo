import IdealNumericParts
namespace SunIdealNumeric
theorem RRow3729part3 : blocks chiPrefix (fun q => (q : Int)) 3729 3633 144 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3729 3633 144 25 3730 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3729 3608 3730 (by decide)) (by decide)
theorem RRow3729part2 : blocks chiPrefix (fun q => (q : Int)) 3729 3665 65 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3729 3665 65 32 144 (30) (30) (60)
    (by decide) (by decide) (by decide) (RRow3729part3) (by decide)
theorem RRow3729part1 : blocks chiPrefix (fun q => (q : Int)) 3729 3697 33 = (119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3729 3697 33 32 65 (59) (60) (119)
    (by decide) (by decide) (by decide) (RRow3729part2) (by decide)
theorem RRow3729part0 : blocks chiPrefix (fun q => (q : Int)) 3729 3729 1 = (4148 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3729 3729 1 32 33 (4029) (119) (4148)
    (by decide) (by decide) (by decide) (RRow3729part1) (by decide)
theorem RRow3729 : checkR 3729 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3729part0]
  decide
theorem ARow3729part3 : blocks rTable aTable 3729 3633 150 = (1001 : Int) := by
  exact blocks_piece rTable aTable 3729 3633 150 24 3730 (1001) (0) (1001)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3729 3609 3730 (by decide)) (by decide)
theorem ARow3729part2 : blocks rTable aTable 3729 3665 66 = (641 : Int) := by
  exact blocks_piece rTable aTable 3729 3665 66 32 150 (-360) (1001) (641)
    (by decide) (by decide) (by decide) (ARow3729part3) (by decide)
theorem ARow3729part1 : blocks rTable aTable 3729 3697 34 = (522 : Int) := by
  exact blocks_piece rTable aTable 3729 3697 34 32 66 (-119) (641) (522)
    (by decide) (by decide) (by decide) (ARow3729part2) (by decide)
theorem ARow3729part0 : blocks rTable aTable 3729 3729 2 = (178 : Int) := by
  exact blocks_piece rTable aTable 3729 3729 2 32 34 (-344) (522) (178)
    (by decide) (by decide) (by decide) (ARow3729part1) (by decide)
theorem ARow3729 : checkA 3729 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3729 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3729part0]
  decide
theorem RRow3711part3 : blocks chiPrefix (fun q => (q : Int)) 3711 3615 149 = (-29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3711 3615 149 24 3712 (-29) (0) (-29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3711 3591 3712 (by decide)) (by decide)
theorem RRow3711part2 : blocks chiPrefix (fun q => (q : Int)) 3711 3647 66 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3711 3647 66 32 149 (25) (-29) (-4)
    (by decide) (by decide) (by decide) (RRow3711part3) (by decide)
theorem RRow3711part1 : blocks chiPrefix (fun q => (q : Int)) 3711 3679 33 = (111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3711 3679 33 32 66 (115) (-4) (111)
    (by decide) (by decide) (by decide) (RRow3711part2) (by decide)
theorem RRow3711part0 : blocks chiPrefix (fun q => (q : Int)) 3711 3711 1 = (4119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3711 3711 1 32 33 (4008) (111) (4119)
    (by decide) (by decide) (by decide) (RRow3711part1) (by decide)
theorem RRow3711 : checkR 3711 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3711part0]
  decide
theorem ARow3711part3 : blocks rTable aTable 3711 3615 155 = (1042 : Int) := by
  exact blocks_piece rTable aTable 3711 3615 155 23 3712 (1042) (0) (1042)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3711 3592 3712 (by decide)) (by decide)
theorem ARow3711part2 : blocks rTable aTable 3711 3647 67 = (628 : Int) := by
  exact blocks_piece rTable aTable 3711 3647 67 32 155 (-414) (1042) (628)
    (by decide) (by decide) (by decide) (ARow3711part3) (by decide)
theorem ARow3711part1 : blocks rTable aTable 3711 3679 34 = (525 : Int) := by
  exact blocks_piece rTable aTable 3711 3679 34 32 67 (-103) (628) (525)
    (by decide) (by decide) (by decide) (ARow3711part2) (by decide)
theorem ARow3711part0 : blocks rTable aTable 3711 3711 2 = (153 : Int) := by
  exact blocks_piece rTable aTable 3711 3711 2 32 34 (-372) (525) (153)
    (by decide) (by decide) (by decide) (ARow3711part1) (by decide)
theorem ARow3711 : checkA 3711 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3711 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3711part0]
  decide
theorem RRow3693part3 : blocks chiPrefix (fun q => (q : Int)) 3693 3597 148 = (-30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3693 3597 148 24 3694 (-30) (0) (-30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3693 3573 3694 (by decide)) (by decide)
theorem RRow3693part2 : blocks chiPrefix (fun q => (q : Int)) 3693 3629 65 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3693 3629 65 32 148 (84) (-30) (54)
    (by decide) (by decide) (by decide) (RRow3693part3) (by decide)
theorem RRow3693part1 : blocks chiPrefix (fun q => (q : Int)) 3693 3661 33 = (111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3693 3661 33 32 65 (57) (54) (111)
    (by decide) (by decide) (by decide) (RRow3693part2) (by decide)
theorem RRow3693part0 : blocks chiPrefix (fun q => (q : Int)) 3693 3693 1 = (4098 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3693 3693 1 32 33 (3987) (111) (4098)
    (by decide) (by decide) (by decide) (RRow3693part1) (by decide)
theorem RRow3693 : checkR 3693 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3693part0]
  decide
theorem ARow3693part3 : blocks rTable aTable 3693 3597 154 = (1032 : Int) := by
  exact blocks_piece rTable aTable 3693 3597 154 23 3694 (1032) (0) (1032)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3693 3574 3694 (by decide)) (by decide)
theorem ARow3693part2 : blocks rTable aTable 3693 3629 66 = (638 : Int) := by
  exact blocks_piece rTable aTable 3693 3629 66 32 154 (-394) (1032) (638)
    (by decide) (by decide) (by decide) (ARow3693part3) (by decide)
theorem ARow3693part1 : blocks rTable aTable 3693 3661 34 = (523 : Int) := by
  exact blocks_piece rTable aTable 3693 3661 34 32 66 (-115) (638) (523)
    (by decide) (by decide) (by decide) (ARow3693part2) (by decide)
theorem ARow3693part0 : blocks rTable aTable 3693 3693 2 = (156 : Int) := by
  exact blocks_piece rTable aTable 3693 3693 2 32 34 (-367) (523) (156)
    (by decide) (by decide) (by decide) (ARow3693part1) (by decide)
theorem ARow3693 : checkA 3693 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3693 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3693part0]
  decide
theorem RRow3676part3 : blocks chiPrefix (fun q => (q : Int)) 3676 3580 148 = (-29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3676 3580 148 24 3677 (-29) (0) (-29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3676 3556 3677 (by decide)) (by decide)
theorem RRow3676part2 : blocks chiPrefix (fun q => (q : Int)) 3676 3612 65 = (54 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3676 3612 65 32 148 (83) (-29) (54)
    (by decide) (by decide) (by decide) (RRow3676part3) (by decide)
theorem RRow3676part1 : blocks chiPrefix (fun q => (q : Int)) 3676 3644 33 = (112 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3676 3644 33 32 65 (58) (54) (112)
    (by decide) (by decide) (by decide) (RRow3676part2) (by decide)
theorem RRow3676part0 : blocks chiPrefix (fun q => (q : Int)) 3676 3676 1 = (4082 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3676 3676 1 32 33 (3970) (112) (4082)
    (by decide) (by decide) (by decide) (RRow3676part1) (by decide)
theorem RRow3676 : checkR 3676 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3676part0]
  decide
theorem ARow3676part3 : blocks rTable aTable 3676 3580 154 = (1030 : Int) := by
  exact blocks_piece rTable aTable 3676 3580 154 23 3677 (1030) (0) (1030)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3676 3557 3677 (by decide)) (by decide)
theorem ARow3676part2 : blocks rTable aTable 3676 3612 66 = (632 : Int) := by
  exact blocks_piece rTable aTable 3676 3612 66 32 154 (-398) (1030) (632)
    (by decide) (by decide) (by decide) (ARow3676part3) (by decide)
theorem ARow3676part1 : blocks rTable aTable 3676 3644 34 = (521 : Int) := by
  exact blocks_piece rTable aTable 3676 3644 34 32 66 (-111) (632) (521)
    (by decide) (by decide) (by decide) (ARow3676part2) (by decide)
theorem ARow3676part0 : blocks rTable aTable 3676 3676 2 = (148 : Int) := by
  exact blocks_piece rTable aTable 3676 3676 2 32 34 (-373) (521) (148)
    (by decide) (by decide) (by decide) (ARow3676part1) (by decide)
theorem ARow3676 : checkA 3676 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3676 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3676part0]
  decide
theorem RRow3659part3 : blocks chiPrefix (fun q => (q : Int)) 3659 3563 153 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3659 3563 153 23 3660 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3659 3540 3660 (by decide)) (by decide)
theorem RRow3659part2 : blocks chiPrefix (fun q => (q : Int)) 3659 3595 66 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3659 3595 66 32 153 (-24) (26) (2)
    (by decide) (by decide) (by decide) (RRow3659part3) (by decide)
theorem RRow3659part1 : blocks chiPrefix (fun q => (q : Int)) 3659 3627 33 = (116 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3659 3627 33 32 66 (114) (2) (116)
    (by decide) (by decide) (by decide) (RRow3659part2) (by decide)
theorem RRow3659part0 : blocks chiPrefix (fun q => (q : Int)) 3659 3659 1 = (4066 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3659 3659 1 32 33 (3950) (116) (4066)
    (by decide) (by decide) (by decide) (RRow3659part1) (by decide)
theorem RRow3659 : checkR 3659 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3659part0]
  decide
theorem ARow3659part3 : blocks rTable aTable 3659 3563 160 = (1048 : Int) := by
  exact blocks_piece rTable aTable 3659 3563 160 22 3660 (1048) (0) (1048)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3659 3541 3660 (by decide)) (by decide)
theorem ARow3659part2 : blocks rTable aTable 3659 3595 67 = (602 : Int) := by
  exact blocks_piece rTable aTable 3659 3595 67 32 160 (-446) (1048) (602)
    (by decide) (by decide) (by decide) (ARow3659part3) (by decide)
theorem ARow3659part1 : blocks rTable aTable 3659 3627 34 = (537 : Int) := by
  exact blocks_piece rTable aTable 3659 3627 34 32 67 (-65) (602) (537)
    (by decide) (by decide) (by decide) (ARow3659part2) (by decide)
theorem ARow3659part0 : blocks rTable aTable 3659 3659 2 = (140 : Int) := by
  exact blocks_piece rTable aTable 3659 3659 2 32 34 (-397) (537) (140)
    (by decide) (by decide) (by decide) (ARow3659part1) (by decide)
theorem ARow3659 : checkA 3659 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3659 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3659part0]
  decide
theorem RRow3642part3 : blocks chiPrefix (fun q => (q : Int)) 3642 3546 152 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3642 3546 152 23 3643 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3642 3523 3643 (by decide)) (by decide)
theorem RRow3642part2 : blocks chiPrefix (fun q => (q : Int)) 3642 3578 66 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3642 3578 66 32 152 (-24) (21) (-3)
    (by decide) (by decide) (by decide) (RRow3642part3) (by decide)
theorem RRow3642part1 : blocks chiPrefix (fun q => (q : Int)) 3642 3610 33 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3642 3610 33 32 66 (113) (-3) (110)
    (by decide) (by decide) (by decide) (RRow3642part2) (by decide)
theorem RRow3642part0 : blocks chiPrefix (fun q => (q : Int)) 3642 3642 1 = (4042 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3642 3642 1 32 33 (3932) (110) (4042)
    (by decide) (by decide) (by decide) (RRow3642part1) (by decide)
theorem RRow3642 : checkR 3642 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3642part0]
  decide
theorem ARow3642part3 : blocks rTable aTable 3642 3546 159 = (1040 : Int) := by
  exact blocks_piece rTable aTable 3642 3546 159 22 3643 (1040) (0) (1040)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3642 3524 3643 (by decide)) (by decide)
theorem ARow3642part2 : blocks rTable aTable 3642 3578 67 = (602 : Int) := by
  exact blocks_piece rTable aTable 3642 3578 67 32 159 (-438) (1040) (602)
    (by decide) (by decide) (by decide) (ARow3642part3) (by decide)
theorem ARow3642part1 : blocks rTable aTable 3642 3610 34 = (539 : Int) := by
  exact blocks_piece rTable aTable 3642 3610 34 32 67 (-63) (602) (539)
    (by decide) (by decide) (by decide) (ARow3642part2) (by decide)
theorem ARow3642part0 : blocks rTable aTable 3642 3642 2 = (152 : Int) := by
  exact blocks_piece rTable aTable 3642 3642 2 32 34 (-387) (539) (152)
    (by decide) (by decide) (by decide) (ARow3642part1) (by decide)
theorem ARow3642 : checkA 3642 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3642 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3642part0]
  decide
theorem RRow3625part3 : blocks chiPrefix (fun q => (q : Int)) 3625 3529 152 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3625 3529 152 23 3626 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3625 3506 3626 (by decide)) (by decide)
theorem RRow3625part2 : blocks chiPrefix (fun q => (q : Int)) 3625 3561 65 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3625 3561 65 32 152 (32) (26) (58)
    (by decide) (by decide) (by decide) (RRow3625part3) (by decide)
theorem RRow3625part1 : blocks chiPrefix (fun q => (q : Int)) 3625 3593 33 = (115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3625 3593 33 32 65 (57) (58) (115)
    (by decide) (by decide) (by decide) (RRow3625part2) (by decide)
theorem RRow3625part0 : blocks chiPrefix (fun q => (q : Int)) 3625 3625 1 = (4030 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3625 3625 1 32 33 (3915) (115) (4030)
    (by decide) (by decide) (by decide) (RRow3625part1) (by decide)
theorem RRow3625 : checkR 3625 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3625part0]
  decide
theorem ARow3625part3 : blocks rTable aTable 3625 3529 158 = (1040 : Int) := by
  exact blocks_piece rTable aTable 3625 3529 158 22 3626 (1040) (0) (1040)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3625 3507 3626 (by decide)) (by decide)
theorem ARow3625part2 : blocks rTable aTable 3625 3561 66 = (606 : Int) := by
  exact blocks_piece rTable aTable 3625 3561 66 32 158 (-434) (1040) (606)
    (by decide) (by decide) (by decide) (ARow3625part3) (by decide)
theorem ARow3625part1 : blocks rTable aTable 3625 3593 34 = (539 : Int) := by
  exact blocks_piece rTable aTable 3625 3593 34 32 66 (-67) (606) (539)
    (by decide) (by decide) (by decide) (ARow3625part2) (by decide)
theorem ARow3625part0 : blocks rTable aTable 3625 3625 2 = (148 : Int) := by
  exact blocks_piece rTable aTable 3625 3625 2 32 34 (-391) (539) (148)
    (by decide) (by decide) (by decide) (ARow3625part1) (by decide)
theorem ARow3625 : checkA 3625 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3625 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3625part0]
  decide
theorem RRow3608part3 : blocks chiPrefix (fun q => (q : Int)) 3608 3512 151 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3608 3512 151 23 3609 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3608 3489 3609 (by decide)) (by decide)
theorem RRow3608part2 : blocks chiPrefix (fun q => (q : Int)) 3608 3544 65 = (58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3608 3544 65 32 151 (55) (3) (58)
    (by decide) (by decide) (by decide) (RRow3608part3) (by decide)
theorem RRow3608part1 : blocks chiPrefix (fun q => (q : Int)) 3608 3576 33 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3608 3576 33 32 65 (56) (58) (114)
    (by decide) (by decide) (by decide) (RRow3608part2) (by decide)
theorem RRow3608part0 : blocks chiPrefix (fun q => (q : Int)) 3608 3608 1 = (4010 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3608 3608 1 32 33 (3896) (114) (4010)
    (by decide) (by decide) (by decide) (RRow3608part1) (by decide)
theorem RRow3608 : checkR 3608 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3608part0]
  decide
theorem ARow3608part3 : blocks rTable aTable 3608 3512 157 = (1032 : Int) := by
  exact blocks_piece rTable aTable 3608 3512 157 22 3609 (1032) (0) (1032)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3608 3490 3609 (by decide)) (by decide)
theorem ARow3608part2 : blocks rTable aTable 3608 3544 66 = (600 : Int) := by
  exact blocks_piece rTable aTable 3608 3544 66 32 157 (-432) (1032) (600)
    (by decide) (by decide) (by decide) (ARow3608part3) (by decide)
theorem ARow3608part1 : blocks rTable aTable 3608 3576 34 = (541 : Int) := by
  exact blocks_piece rTable aTable 3608 3576 34 32 66 (-59) (600) (541)
    (by decide) (by decide) (by decide) (ARow3608part2) (by decide)
theorem ARow3608part0 : blocks rTable aTable 3608 3608 2 = (136 : Int) := by
  exact blocks_piece rTable aTable 3608 3608 2 32 34 (-405) (541) (136)
    (by decide) (by decide) (by decide) (ARow3608part1) (by decide)
theorem ARow3608 : checkA 3608 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3608 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3608part0]
  decide
theorem RRow3591part3 : blocks chiPrefix (fun q => (q : Int)) 3591 3495 157 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3591 3495 157 22 3592 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3591 3473 3592 (by decide)) (by decide)
theorem RRow3591part2 : blocks chiPrefix (fun q => (q : Int)) 3591 3527 66 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3591 3527 66 32 157 (24) (-23) (1)
    (by decide) (by decide) (by decide) (RRow3591part3) (by decide)
theorem RRow3591part1 : blocks chiPrefix (fun q => (q : Int)) 3591 3559 33 = (111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3591 3559 33 32 66 (110) (1) (111)
    (by decide) (by decide) (by decide) (RRow3591part2) (by decide)
theorem RRow3591part0 : blocks chiPrefix (fun q => (q : Int)) 3591 3591 1 = (3989 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3591 3591 1 32 33 (3878) (111) (3989)
    (by decide) (by decide) (by decide) (RRow3591part1) (by decide)
theorem RRow3591 : checkR 3591 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3591part0]
  decide
theorem ARow3591part3 : blocks rTable aTable 3591 3495 164 = (1066 : Int) := by
  exact blocks_piece rTable aTable 3591 3495 164 21 3592 (1066) (0) (1066)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3591 3474 3592 (by decide)) (by decide)
theorem ARow3591part2 : blocks rTable aTable 3591 3527 67 = (596 : Int) := by
  exact blocks_piece rTable aTable 3591 3527 67 32 164 (-470) (1066) (596)
    (by decide) (by decide) (by decide) (ARow3591part3) (by decide)
theorem ARow3591part1 : blocks rTable aTable 3591 3559 34 = (539 : Int) := by
  exact blocks_piece rTable aTable 3591 3559 34 32 67 (-57) (596) (539)
    (by decide) (by decide) (by decide) (ARow3591part2) (by decide)
theorem ARow3591part0 : blocks rTable aTable 3591 3591 2 = (131 : Int) := by
  exact blocks_piece rTable aTable 3591 3591 2 32 34 (-408) (539) (131)
    (by decide) (by decide) (by decide) (ARow3591part1) (by decide)
theorem ARow3591 : checkA 3591 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3591 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3591part0]
  decide
theorem RRow3575part3 : blocks chiPrefix (fun q => (q : Int)) 3575 3479 156 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3575 3479 156 22 3576 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3575 3457 3576 (by decide)) (by decide)
theorem RRow3575part2 : blocks chiPrefix (fun q => (q : Int)) 3575 3511 66 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3575 3511 66 32 156 (25) (-21) (4)
    (by decide) (by decide) (by decide) (RRow3575part3) (by decide)
theorem RRow3575part1 : blocks chiPrefix (fun q => (q : Int)) 3575 3543 33 = (115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3575 3543 33 32 66 (111) (4) (115)
    (by decide) (by decide) (by decide) (RRow3575part2) (by decide)
theorem RRow3575part0 : blocks chiPrefix (fun q => (q : Int)) 3575 3575 1 = (3975 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3575 3575 1 32 33 (3860) (115) (3975)
    (by decide) (by decide) (by decide) (RRow3575part1) (by decide)
theorem RRow3575 : checkR 3575 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3575part0]
  decide
theorem ARow3575part3 : blocks rTable aTable 3575 3479 163 = (1054 : Int) := by
  exact blocks_piece rTable aTable 3575 3479 163 21 3576 (1054) (0) (1054)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3575 3458 3576 (by decide)) (by decide)
theorem ARow3575part2 : blocks rTable aTable 3575 3511 67 = (596 : Int) := by
  exact blocks_piece rTable aTable 3575 3511 67 32 163 (-458) (1054) (596)
    (by decide) (by decide) (by decide) (ARow3575part3) (by decide)
theorem ARow3575part1 : blocks rTable aTable 3575 3543 34 = (541 : Int) := by
  exact blocks_piece rTable aTable 3575 3543 34 32 67 (-55) (596) (541)
    (by decide) (by decide) (by decide) (ARow3575part2) (by decide)
theorem ARow3575part0 : blocks rTable aTable 3575 3575 2 = (137 : Int) := by
  exact blocks_piece rTable aTable 3575 3575 2 32 34 (-404) (541) (137)
    (by decide) (by decide) (by decide) (ARow3575part1) (by decide)
theorem ARow3575 : checkA 3575 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3575 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3575part0]
  decide
theorem RRow3558part3 : blocks chiPrefix (fun q => (q : Int)) 3558 3462 155 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3558 3462 155 22 3559 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3558 3440 3559 (by decide)) (by decide)
theorem RRow3558part2 : blocks chiPrefix (fun q => (q : Int)) 3558 3494 65 = (57 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3558 3494 65 32 155 (52) (5) (57)
    (by decide) (by decide) (by decide) (RRow3558part3) (by decide)
theorem RRow3558part1 : blocks chiPrefix (fun q => (q : Int)) 3558 3526 33 = (110 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3558 3526 33 32 65 (53) (57) (110)
    (by decide) (by decide) (by decide) (RRow3558part2) (by decide)
theorem RRow3558part0 : blocks chiPrefix (fun q => (q : Int)) 3558 3558 1 = (3953 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3558 3558 1 32 33 (3843) (110) (3953)
    (by decide) (by decide) (by decide) (RRow3558part1) (by decide)
theorem RRow3558 : checkR 3558 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3558part0]
  decide
theorem ARow3558part3 : blocks rTable aTable 3558 3462 162 = (1029 : Int) := by
  exact blocks_piece rTable aTable 3558 3462 162 21 3559 (1029) (0) (1029)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3558 3441 3559 (by decide)) (by decide)
theorem ARow3558part2 : blocks rTable aTable 3558 3494 66 = (584 : Int) := by
  exact blocks_piece rTable aTable 3558 3494 66 32 162 (-445) (1029) (584)
    (by decide) (by decide) (by decide) (ARow3558part3) (by decide)
theorem ARow3558part1 : blocks rTable aTable 3558 3526 34 = (549 : Int) := by
  exact blocks_piece rTable aTable 3558 3526 34 32 66 (-35) (584) (549)
    (by decide) (by decide) (by decide) (ARow3558part2) (by decide)
theorem ARow3558part0 : blocks rTable aTable 3558 3558 2 = (135 : Int) := by
  exact blocks_piece rTable aTable 3558 3558 2 32 34 (-414) (549) (135)
    (by decide) (by decide) (by decide) (ARow3558part1) (by decide)
theorem ARow3558 : checkA 3558 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3558 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3558part0]
  decide
theorem RRow3542part3 : blocks chiPrefix (fun q => (q : Int)) 3542 3446 155 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3542 3446 155 22 3543 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3542 3424 3543 (by decide)) (by decide)
theorem RRow3542part2 : blocks chiPrefix (fun q => (q : Int)) 3542 3478 65 = (55 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3542 3478 65 32 155 (54) (1) (55)
    (by decide) (by decide) (by decide) (RRow3542part3) (by decide)
theorem RRow3542part1 : blocks chiPrefix (fun q => (q : Int)) 3542 3510 33 = (112 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3542 3510 33 32 65 (57) (55) (112)
    (by decide) (by decide) (by decide) (RRow3542part2) (by decide)
theorem RRow3542part0 : blocks chiPrefix (fun q => (q : Int)) 3542 3542 1 = (3935 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3542 3542 1 32 33 (3823) (112) (3935)
    (by decide) (by decide) (by decide) (RRow3542part1) (by decide)
theorem RRow3542 : checkR 3542 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3542part0]
  decide
theorem ARow3542part3 : blocks rTable aTable 3542 3446 162 = (1043 : Int) := by
  exact blocks_piece rTable aTable 3542 3446 162 21 3543 (1043) (0) (1043)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3542 3425 3543 (by decide)) (by decide)
theorem ARow3542part2 : blocks rTable aTable 3542 3478 66 = (598 : Int) := by
  exact blocks_piece rTable aTable 3542 3478 66 32 162 (-445) (1043) (598)
    (by decide) (by decide) (by decide) (ARow3542part3) (by decide)
theorem ARow3542part1 : blocks rTable aTable 3542 3510 34 = (563 : Int) := by
  exact blocks_piece rTable aTable 3542 3510 34 32 66 (-35) (598) (563)
    (by decide) (by decide) (by decide) (ARow3542part2) (by decide)
theorem ARow3542part0 : blocks rTable aTable 3542 3542 2 = (125 : Int) := by
  exact blocks_piece rTable aTable 3542 3542 2 32 34 (-438) (563) (125)
    (by decide) (by decide) (by decide) (ARow3542part1) (by decide)
theorem ARow3542 : checkA 3542 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3542 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3542part0]
  decide
theorem RRow3526part3 : blocks chiPrefix (fun q => (q : Int)) 3526 3430 161 = (17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3526 3430 161 21 3527 (17) (0) (17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3526 3409 3527 (by decide)) (by decide)
theorem RRow3526part2 : blocks chiPrefix (fun q => (q : Int)) 3526 3462 66 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3526 3462 66 32 161 (-22) (17) (-5)
    (by decide) (by decide) (by decide) (RRow3526part3) (by decide)
theorem RRow3526part1 : blocks chiPrefix (fun q => (q : Int)) 3526 3494 33 = (103 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3526 3494 33 32 66 (108) (-5) (103)
    (by decide) (by decide) (by decide) (RRow3526part2) (by decide)
theorem RRow3526part0 : blocks chiPrefix (fun q => (q : Int)) 3526 3526 1 = (3910 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3526 3526 1 32 33 (3807) (103) (3910)
    (by decide) (by decide) (by decide) (RRow3526part1) (by decide)
theorem RRow3526 : checkR 3526 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3526part0]
  decide
theorem ARow3526part3 : blocks rTable aTable 3526 3430 168 = (1118 : Int) := by
  exact blocks_piece rTable aTable 3526 3430 168 20 3527 (1118) (0) (1118)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3526 3410 3527 (by decide)) (by decide)
theorem ARow3526part2 : blocks rTable aTable 3526 3462 67 = (600 : Int) := by
  exact blocks_piece rTable aTable 3526 3462 67 32 168 (-518) (1118) (600)
    (by decide) (by decide) (by decide) (ARow3526part3) (by decide)
theorem ARow3526part1 : blocks rTable aTable 3526 3494 34 = (557 : Int) := by
  exact blocks_piece rTable aTable 3526 3494 34 32 67 (-43) (600) (557)
    (by decide) (by decide) (by decide) (ARow3526part2) (by decide)
theorem ARow3526part0 : blocks rTable aTable 3526 3526 2 = (122 : Int) := by
  exact blocks_piece rTable aTable 3526 3526 2 32 34 (-435) (557) (122)
    (by decide) (by decide) (by decide) (ARow3526part1) (by decide)
theorem ARow3526 : checkA 3526 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3526 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3526part0]
  decide
theorem RRow3510part3 : blocks chiPrefix (fun q => (q : Int)) 3510 3414 160 = (20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3510 3414 160 21 3511 (20) (0) (20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3510 3393 3511 (by decide)) (by decide)
theorem RRow3510part2 : blocks chiPrefix (fun q => (q : Int)) 3510 3446 66 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3510 3446 66 32 160 (-21) (20) (-1)
    (by decide) (by decide) (by decide) (RRow3510part3) (by decide)
theorem RRow3510part1 : blocks chiPrefix (fun q => (q : Int)) 3510 3478 33 = (107 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3510 3478 33 32 66 (108) (-1) (107)
    (by decide) (by decide) (by decide) (RRow3510part2) (by decide)
theorem RRow3510part0 : blocks chiPrefix (fun q => (q : Int)) 3510 3510 1 = (3896 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3510 3510 1 32 33 (3789) (107) (3896)
    (by decide) (by decide) (by decide) (RRow3510part1) (by decide)
theorem RRow3510 : checkR 3510 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3510part0]
  decide
theorem ARow3510part3 : blocks rTable aTable 3510 3414 168 = (1116 : Int) := by
  exact blocks_piece rTable aTable 3510 3414 168 20 3511 (1116) (0) (1116)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3510 3394 3511 (by decide)) (by decide)
theorem ARow3510part2 : blocks rTable aTable 3510 3446 67 = (606 : Int) := by
  exact blocks_piece rTable aTable 3510 3446 67 32 168 (-510) (1116) (606)
    (by decide) (by decide) (by decide) (ARow3510part3) (by decide)
theorem ARow3510part1 : blocks rTable aTable 3510 3478 34 = (555 : Int) := by
  exact blocks_piece rTable aTable 3510 3478 34 32 67 (-51) (606) (555)
    (by decide) (by decide) (by decide) (ARow3510part2) (by decide)
theorem ARow3510part0 : blocks rTable aTable 3510 3510 2 = (116 : Int) := by
  exact blocks_piece rTable aTable 3510 3510 2 32 34 (-439) (555) (116)
    (by decide) (by decide) (by decide) (ARow3510part1) (by decide)
theorem ARow3510 : checkA 3510 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3510 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3510part0]
  decide
theorem RRow3495part3 : blocks chiPrefix (fun q => (q : Int)) 3495 3399 159 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3495 3399 159 21 3496 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3495 3378 3496 (by decide)) (by decide)
theorem RRow3495part2 : blocks chiPrefix (fun q => (q : Int)) 3495 3431 65 = (60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3495 3431 65 32 159 (55) (5) (60)
    (by decide) (by decide) (by decide) (RRow3495part3) (by decide)
theorem RRow3495part1 : blocks chiPrefix (fun q => (q : Int)) 3495 3463 33 = (115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3495 3463 33 32 65 (55) (60) (115)
    (by decide) (by decide) (by decide) (RRow3495part2) (by decide)
theorem RRow3495part0 : blocks chiPrefix (fun q => (q : Int)) 3495 3495 1 = (3888 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3495 3495 1 32 33 (3773) (115) (3888)
    (by decide) (by decide) (by decide) (RRow3495part1) (by decide)
theorem RRow3495 : checkR 3495 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3495part0]
  decide
theorem ARow3495part3 : blocks rTable aTable 3495 3399 167 = (1114 : Int) := by
  exact blocks_piece rTable aTable 3495 3399 167 20 3496 (1114) (0) (1114)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3495 3379 3496 (by decide)) (by decide)
theorem ARow3495part2 : blocks rTable aTable 3495 3431 66 = (596 : Int) := by
  exact blocks_piece rTable aTable 3495 3431 66 32 167 (-518) (1114) (596)
    (by decide) (by decide) (by decide) (ARow3495part3) (by decide)
theorem ARow3495part1 : blocks rTable aTable 3495 3463 34 = (557 : Int) := by
  exact blocks_piece rTable aTable 3495 3463 34 32 66 (-39) (596) (557)
    (by decide) (by decide) (by decide) (ARow3495part2) (by decide)
theorem ARow3495part0 : blocks rTable aTable 3495 3495 2 = (120 : Int) := by
  exact blocks_piece rTable aTable 3495 3495 2 32 34 (-437) (557) (120)
    (by decide) (by decide) (by decide) (ARow3495part1) (by decide)
theorem ARow3495 : checkA 3495 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3495 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3495part0]
  decide
theorem RRow3479part3 : blocks chiPrefix (fun q => (q : Int)) 3479 3383 166 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3479 3383 166 20 3480 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3479 3363 3480 (by decide)) (by decide)
theorem RRow3479part2 : blocks chiPrefix (fun q => (q : Int)) 3479 3415 66 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3479 3415 66 32 166 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (RRow3479part3) (by decide)
theorem RRow3479part1 : blocks chiPrefix (fun q => (q : Int)) 3479 3447 33 = (104 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3479 3447 33 32 66 (105) (-1) (104)
    (by decide) (by decide) (by decide) (RRow3479part2) (by decide)
theorem RRow3479part0 : blocks chiPrefix (fun q => (q : Int)) 3479 3479 1 = (3861 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3479 3479 1 32 33 (3757) (104) (3861)
    (by decide) (by decide) (by decide) (RRow3479part1) (by decide)
theorem RRow3479 : checkR 3479 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3479part0]
  decide
theorem ARow3479part3 : blocks rTable aTable 3479 3383 174 = (1162 : Int) := by
  exact blocks_piece rTable aTable 3479 3383 174 19 3480 (1162) (0) (1162)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3479 3364 3480 (by decide)) (by decide)
theorem ARow3479part2 : blocks rTable aTable 3479 3415 67 = (609 : Int) := by
  exact blocks_piece rTable aTable 3479 3415 67 32 174 (-553) (1162) (609)
    (by decide) (by decide) (by decide) (ARow3479part3) (by decide)
theorem ARow3479part1 : blocks rTable aTable 3479 3447 34 = (562 : Int) := by
  exact blocks_piece rTable aTable 3479 3447 34 32 67 (-47) (609) (562)
    (by decide) (by decide) (by decide) (ARow3479part2) (by decide)
theorem ARow3479part0 : blocks rTable aTable 3479 3479 2 = (109 : Int) := by
  exact blocks_piece rTable aTable 3479 3479 2 32 34 (-453) (562) (109)
    (by decide) (by decide) (by decide) (ARow3479part1) (by decide)
theorem ARow3479 : checkA 3479 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3479 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3479part0]
  decide
theorem RHigh13single0 : (List.range' 209 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3729 && true) = true
  simp only [RRow3729, Bool.true_and]
theorem RHigh13prefix0 : (List.range' 209 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh13single0
theorem RHigh13single1 : (List.range' 210 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3711 && true) = true
  simp only [RRow3711, Bool.true_and]
theorem RHigh13prefix1 : (List.range' 209 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 1 1 RHigh13prefix0 RHigh13single1
theorem RHigh13single2 : (List.range' 211 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3693 && true) = true
  simp only [RRow3693, Bool.true_and]
theorem RHigh13prefix2 : (List.range' 209 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 2 1 RHigh13prefix1 RHigh13single2
theorem RHigh13single3 : (List.range' 212 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3676 && true) = true
  simp only [RRow3676, Bool.true_and]
theorem RHigh13prefix3 : (List.range' 209 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 3 1 RHigh13prefix2 RHigh13single3
theorem RHigh13single4 : (List.range' 213 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3659 && true) = true
  simp only [RRow3659, Bool.true_and]
theorem RHigh13prefix4 : (List.range' 209 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 4 1 RHigh13prefix3 RHigh13single4
theorem RHigh13single5 : (List.range' 214 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3642 && true) = true
  simp only [RRow3642, Bool.true_and]
theorem RHigh13prefix5 : (List.range' 209 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 5 1 RHigh13prefix4 RHigh13single5
theorem RHigh13single6 : (List.range' 215 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3625 && true) = true
  simp only [RRow3625, Bool.true_and]
theorem RHigh13prefix6 : (List.range' 209 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 6 1 RHigh13prefix5 RHigh13single6
theorem RHigh13single7 : (List.range' 216 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3608 && true) = true
  simp only [RRow3608, Bool.true_and]
theorem RHigh13prefix7 : (List.range' 209 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 7 1 RHigh13prefix6 RHigh13single7
theorem RHigh13single8 : (List.range' 217 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3591 && true) = true
  simp only [RRow3591, Bool.true_and]
theorem RHigh13prefix8 : (List.range' 209 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 8 1 RHigh13prefix7 RHigh13single8
theorem RHigh13single9 : (List.range' 218 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3575 && true) = true
  simp only [RRow3575, Bool.true_and]
theorem RHigh13prefix9 : (List.range' 209 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 9 1 RHigh13prefix8 RHigh13single9
theorem RHigh13single10 : (List.range' 219 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3558 && true) = true
  simp only [RRow3558, Bool.true_and]
theorem RHigh13prefix10 : (List.range' 209 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 10 1 RHigh13prefix9 RHigh13single10
theorem RHigh13single11 : (List.range' 220 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3542 && true) = true
  simp only [RRow3542, Bool.true_and]
theorem RHigh13prefix11 : (List.range' 209 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 11 1 RHigh13prefix10 RHigh13single11
theorem RHigh13single12 : (List.range' 221 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3526 && true) = true
  simp only [RRow3526, Bool.true_and]
theorem RHigh13prefix12 : (List.range' 209 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 12 1 RHigh13prefix11 RHigh13single12
theorem RHigh13single13 : (List.range' 222 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3510 && true) = true
  simp only [RRow3510, Bool.true_and]
theorem RHigh13prefix13 : (List.range' 209 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 13 1 RHigh13prefix12 RHigh13single13
theorem RHigh13single14 : (List.range' 223 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3495 && true) = true
  simp only [RRow3495, Bool.true_and]
theorem RHigh13prefix14 : (List.range' 209 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 14 1 RHigh13prefix13 RHigh13single14
theorem RHigh13single15 : (List.range' 224 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3479 && true) = true
  simp only [RRow3479, Bool.true_and]
theorem RHigh13prefix15 : (List.range' 209 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 209 15 1 RHigh13prefix14 RHigh13single15
theorem RHigh13 : (List.range' 209 16).all (fun k => checkR (limit/k)) = true := RHigh13prefix15
theorem AHigh13single0 : (List.range' 209 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3729 && true) = true
  simp only [ARow3729, Bool.true_and]
theorem AHigh13prefix0 : (List.range' 209 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh13single0
theorem AHigh13single1 : (List.range' 210 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3711 && true) = true
  simp only [ARow3711, Bool.true_and]
theorem AHigh13prefix1 : (List.range' 209 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 1 1 AHigh13prefix0 AHigh13single1
theorem AHigh13single2 : (List.range' 211 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3693 && true) = true
  simp only [ARow3693, Bool.true_and]
theorem AHigh13prefix2 : (List.range' 209 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 2 1 AHigh13prefix1 AHigh13single2
theorem AHigh13single3 : (List.range' 212 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3676 && true) = true
  simp only [ARow3676, Bool.true_and]
theorem AHigh13prefix3 : (List.range' 209 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 3 1 AHigh13prefix2 AHigh13single3
theorem AHigh13single4 : (List.range' 213 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3659 && true) = true
  simp only [ARow3659, Bool.true_and]
theorem AHigh13prefix4 : (List.range' 209 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 4 1 AHigh13prefix3 AHigh13single4
theorem AHigh13single5 : (List.range' 214 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3642 && true) = true
  simp only [ARow3642, Bool.true_and]
theorem AHigh13prefix5 : (List.range' 209 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 5 1 AHigh13prefix4 AHigh13single5
theorem AHigh13single6 : (List.range' 215 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3625 && true) = true
  simp only [ARow3625, Bool.true_and]
theorem AHigh13prefix6 : (List.range' 209 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 6 1 AHigh13prefix5 AHigh13single6
theorem AHigh13single7 : (List.range' 216 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3608 && true) = true
  simp only [ARow3608, Bool.true_and]
theorem AHigh13prefix7 : (List.range' 209 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 7 1 AHigh13prefix6 AHigh13single7
theorem AHigh13single8 : (List.range' 217 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3591 && true) = true
  simp only [ARow3591, Bool.true_and]
theorem AHigh13prefix8 : (List.range' 209 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 8 1 AHigh13prefix7 AHigh13single8
theorem AHigh13single9 : (List.range' 218 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3575 && true) = true
  simp only [ARow3575, Bool.true_and]
theorem AHigh13prefix9 : (List.range' 209 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 9 1 AHigh13prefix8 AHigh13single9
theorem AHigh13single10 : (List.range' 219 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3558 && true) = true
  simp only [ARow3558, Bool.true_and]
theorem AHigh13prefix10 : (List.range' 209 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 10 1 AHigh13prefix9 AHigh13single10
theorem AHigh13single11 : (List.range' 220 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3542 && true) = true
  simp only [ARow3542, Bool.true_and]
theorem AHigh13prefix11 : (List.range' 209 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 11 1 AHigh13prefix10 AHigh13single11
theorem AHigh13single12 : (List.range' 221 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3526 && true) = true
  simp only [ARow3526, Bool.true_and]
theorem AHigh13prefix12 : (List.range' 209 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 12 1 AHigh13prefix11 AHigh13single12
theorem AHigh13single13 : (List.range' 222 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3510 && true) = true
  simp only [ARow3510, Bool.true_and]
theorem AHigh13prefix13 : (List.range' 209 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 13 1 AHigh13prefix12 AHigh13single13
theorem AHigh13single14 : (List.range' 223 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3495 && true) = true
  simp only [ARow3495, Bool.true_and]
theorem AHigh13prefix14 : (List.range' 209 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 14 1 AHigh13prefix13 AHigh13single14
theorem AHigh13single15 : (List.range' 224 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3479 && true) = true
  simp only [ARow3479, Bool.true_and]
theorem AHigh13prefix15 : (List.range' 209 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 209 15 1 AHigh13prefix14 AHigh13single15
theorem AHigh13 : (List.range' 209 16).all (fun k => checkA (limit/k)) = true := AHigh13prefix15
end SunIdealNumeric

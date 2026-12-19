import IdealNumericParts
namespace SunIdealNumeric
theorem RRow704part1 : blocks chiPrefix (fun q => (q : Int)) 704 672 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 704 672 34 20 705 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 704 652 705 (by decide)) (by decide)
theorem RRow704part0 : blocks chiPrefix (fun q => (q : Int)) 704 704 1 = (782 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 704 704 1 32 34 (784) (-2) (782)
    (by decide) (by decide) (by decide) (RRow704part1) (by decide)
theorem RRow704 : checkR 704 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow704part0]
  decide
theorem ARow704part1 : blocks rTable aTable 704 672 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 704 672 36 19 705 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 704 653 705 (by decide)) (by decide)
theorem ARow704part0 : blocks rTable aTable 704 704 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 704 704 2 32 36 (-147) (233) (86)
    (by decide) (by decide) (by decide) (ARow704part1) (by decide)
theorem ARow704 : checkA 704 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (704 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow704part0]
  decide
theorem RRow705part1 : blocks chiPrefix (fun q => (q : Int)) 705 673 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 705 673 34 20 706 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 705 653 706 (by decide)) (by decide)
theorem RRow705part0 : blocks chiPrefix (fun q => (q : Int)) 705 705 1 = (782 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 705 705 1 32 34 (784) (-2) (782)
    (by decide) (by decide) (by decide) (RRow705part1) (by decide)
theorem RRow705 : checkR 705 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow705part0]
  decide
theorem ARow705part1 : blocks rTable aTable 705 673 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 705 673 36 19 706 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 705 654 706 (by decide)) (by decide)
theorem ARow705part0 : blocks rTable aTable 705 705 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 705 705 2 32 36 (-147) (233) (86)
    (by decide) (by decide) (by decide) (ARow705part1) (by decide)
theorem ARow705 : checkA 705 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (705 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow705part0]
  decide
theorem RRow706part1 : blocks chiPrefix (fun q => (q : Int)) 706 674 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 706 674 34 20 707 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 706 654 707 (by decide)) (by decide)
theorem RRow706part0 : blocks chiPrefix (fun q => (q : Int)) 706 706 1 = (784 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 706 706 1 32 34 (785) (-1) (784)
    (by decide) (by decide) (by decide) (RRow706part1) (by decide)
theorem RRow706 : checkR 706 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow706part0]
  decide
theorem ARow706part1 : blocks rTable aTable 706 674 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 706 674 36 19 707 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 706 655 707 (by decide)) (by decide)
theorem ARow706part0 : blocks rTable aTable 706 706 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 706 706 2 32 36 (-149) (233) (84)
    (by decide) (by decide) (by decide) (ARow706part1) (by decide)
theorem ARow706 : checkA 706 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (706 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow706part0]
  decide
theorem RRow707part1 : blocks chiPrefix (fun q => (q : Int)) 707 675 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 707 675 34 20 708 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 707 655 708 (by decide)) (by decide)
theorem RRow707part0 : blocks chiPrefix (fun q => (q : Int)) 707 707 1 = (784 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 707 707 1 32 34 (785) (-1) (784)
    (by decide) (by decide) (by decide) (RRow707part1) (by decide)
theorem RRow707 : checkR 707 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow707part0]
  decide
theorem ARow707part1 : blocks rTable aTable 707 675 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 707 675 36 19 708 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 707 656 708 (by decide)) (by decide)
theorem ARow707part0 : blocks rTable aTable 707 707 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 707 707 2 32 36 (-149) (233) (84)
    (by decide) (by decide) (by decide) (ARow707part1) (by decide)
theorem ARow707 : checkA 707 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (707 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow707part0]
  decide
theorem RRow708part1 : blocks chiPrefix (fun q => (q : Int)) 708 676 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 708 676 34 20 709 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 708 656 709 (by decide)) (by decide)
theorem RRow708part0 : blocks chiPrefix (fun q => (q : Int)) 708 708 1 = (788 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 708 708 1 32 34 (787) (1) (788)
    (by decide) (by decide) (by decide) (RRow708part1) (by decide)
theorem RRow708 : checkR 708 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow708part0]
  decide
theorem ARow708part1 : blocks rTable aTable 708 676 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 708 676 36 19 709 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 708 657 709 (by decide)) (by decide)
theorem ARow708part0 : blocks rTable aTable 708 708 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 708 708 2 32 36 (-153) (233) (80)
    (by decide) (by decide) (by decide) (ARow708part1) (by decide)
theorem ARow708 : checkA 708 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (708 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow708part0]
  decide
theorem RRow709part1 : blocks chiPrefix (fun q => (q : Int)) 709 677 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 709 677 34 20 710 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 709 657 710 (by decide)) (by decide)
theorem RRow709part0 : blocks chiPrefix (fun q => (q : Int)) 709 709 1 = (788 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 709 709 1 32 34 (788) (0) (788)
    (by decide) (by decide) (by decide) (RRow709part1) (by decide)
theorem RRow709 : checkR 709 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow709part0]
  decide
theorem ARow709part1 : blocks rTable aTable 709 677 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 709 677 36 19 710 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 709 658 710 (by decide)) (by decide)
theorem ARow709part0 : blocks rTable aTable 709 709 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 709 709 2 32 36 (-153) (233) (80)
    (by decide) (by decide) (by decide) (ARow709part1) (by decide)
theorem ARow709 : checkA 709 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (709 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow709part0]
  decide
theorem RRow710part1 : blocks chiPrefix (fun q => (q : Int)) 710 678 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 710 678 34 20 711 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 710 658 711 (by decide)) (by decide)
theorem RRow710part0 : blocks chiPrefix (fun q => (q : Int)) 710 710 1 = (788 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 710 710 1 32 34 (788) (0) (788)
    (by decide) (by decide) (by decide) (RRow710part1) (by decide)
theorem RRow710 : checkR 710 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow710part0]
  decide
theorem ARow710part1 : blocks rTable aTable 710 678 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 710 678 36 19 711 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 710 659 711 (by decide)) (by decide)
theorem ARow710part0 : blocks rTable aTable 710 710 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 710 710 2 32 36 (-153) (233) (80)
    (by decide) (by decide) (by decide) (ARow710part1) (by decide)
theorem ARow710 : checkA 710 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (710 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow710part0]
  decide
theorem RRow711part1 : blocks chiPrefix (fun q => (q : Int)) 711 679 34 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 711 679 34 20 712 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 711 659 712 (by decide)) (by decide)
theorem RRow711part0 : blocks chiPrefix (fun q => (q : Int)) 711 711 1 = (788 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 711 711 1 32 34 (791) (-3) (788)
    (by decide) (by decide) (by decide) (RRow711part1) (by decide)
theorem RRow711 : checkR 711 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow711part0]
  decide
theorem ARow711part1 : blocks rTable aTable 711 679 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 711 679 36 19 712 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 711 660 712 (by decide)) (by decide)
theorem ARow711part0 : blocks rTable aTable 711 711 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 711 711 2 32 36 (-153) (233) (80)
    (by decide) (by decide) (by decide) (ARow711part1) (by decide)
theorem ARow711 : checkA 711 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (711 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow711part0]
  decide
theorem RRow712part1 : blocks chiPrefix (fun q => (q : Int)) 712 680 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 712 680 34 20 713 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 712 660 713 (by decide)) (by decide)
theorem RRow712part0 : blocks chiPrefix (fun q => (q : Int)) 712 712 1 = (790 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 712 712 1 32 34 (792) (-2) (790)
    (by decide) (by decide) (by decide) (RRow712part1) (by decide)
theorem RRow712 : checkR 712 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow712part0]
  decide
theorem ARow712part1 : blocks rTable aTable 712 680 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 712 680 36 19 713 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 712 661 713 (by decide)) (by decide)
theorem ARow712part0 : blocks rTable aTable 712 712 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 712 712 2 32 36 (-155) (233) (78)
    (by decide) (by decide) (by decide) (ARow712part1) (by decide)
theorem ARow712 : checkA 712 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (712 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow712part0]
  decide
theorem RRow713part1 : blocks chiPrefix (fun q => (q : Int)) 713 681 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 713 681 34 20 714 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 713 661 714 (by decide)) (by decide)
theorem RRow713part0 : blocks chiPrefix (fun q => (q : Int)) 713 713 1 = (790 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 713 713 1 32 34 (791) (-1) (790)
    (by decide) (by decide) (by decide) (RRow713part1) (by decide)
theorem RRow713 : checkR 713 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow713part0]
  decide
theorem ARow713part1 : blocks rTable aTable 713 681 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 713 681 36 19 714 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 713 662 714 (by decide)) (by decide)
theorem ARow713part0 : blocks rTable aTable 713 713 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 713 713 2 32 36 (-155) (233) (78)
    (by decide) (by decide) (by decide) (ARow713part1) (by decide)
theorem ARow713 : checkA 713 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (713 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow713part0]
  decide
theorem RRow714part1 : blocks chiPrefix (fun q => (q : Int)) 714 682 35 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 714 682 35 20 715 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 714 662 715 (by decide)) (by decide)
theorem RRow714part0 : blocks chiPrefix (fun q => (q : Int)) 714 714 1 = (790 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 714 714 1 32 35 (792) (-2) (790)
    (by decide) (by decide) (by decide) (RRow714part1) (by decide)
theorem RRow714 : checkR 714 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow714part0]
  decide
theorem ARow714part1 : blocks rTable aTable 714 682 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 714 682 36 19 715 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 714 663 715 (by decide)) (by decide)
theorem ARow714part0 : blocks rTable aTable 714 714 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 714 714 2 32 36 (-155) (233) (78)
    (by decide) (by decide) (by decide) (ARow714part1) (by decide)
theorem ARow714 : checkA 714 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (714 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow714part0]
  decide
theorem RRow715part1 : blocks chiPrefix (fun q => (q : Int)) 715 683 35 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 715 683 35 20 716 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 715 663 716 (by decide)) (by decide)
theorem RRow715part0 : blocks chiPrefix (fun q => (q : Int)) 715 715 1 = (790 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 715 715 1 32 35 (792) (-2) (790)
    (by decide) (by decide) (by decide) (RRow715part1) (by decide)
theorem RRow715 : checkR 715 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow715part0]
  decide
theorem ARow715part1 : blocks rTable aTable 715 683 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 715 683 36 19 716 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 715 664 716 (by decide)) (by decide)
theorem ARow715part0 : blocks rTable aTable 715 715 2 = (78 : Int) := by
  exact blocks_piece rTable aTable 715 715 2 32 36 (-155) (233) (78)
    (by decide) (by decide) (by decide) (ARow715part1) (by decide)
theorem ARow715 : checkA 715 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (715 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow715part0]
  decide
theorem RRow716part1 : blocks chiPrefix (fun q => (q : Int)) 716 684 35 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 716 684 35 20 717 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 716 664 717 (by decide)) (by decide)
theorem RRow716part0 : blocks chiPrefix (fun q => (q : Int)) 716 716 1 = (792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 716 716 1 32 35 (793) (-1) (792)
    (by decide) (by decide) (by decide) (RRow716part1) (by decide)
theorem RRow716 : checkR 716 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow716part0]
  decide
theorem ARow716part1 : blocks rTable aTable 716 684 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 716 684 36 19 717 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 716 665 717 (by decide)) (by decide)
theorem ARow716part0 : blocks rTable aTable 716 716 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 716 716 2 32 36 (-155) (235) (80)
    (by decide) (by decide) (by decide) (ARow716part1) (by decide)
theorem ARow716 : checkA 716 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (716 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow716part0]
  decide
theorem RRow717part1 : blocks chiPrefix (fun q => (q : Int)) 717 685 35 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 717 685 35 20 718 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 717 665 718 (by decide)) (by decide)
theorem RRow717part0 : blocks chiPrefix (fun q => (q : Int)) 717 717 1 = (792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 717 717 1 32 35 (795) (-3) (792)
    (by decide) (by decide) (by decide) (RRow717part1) (by decide)
theorem RRow717 : checkR 717 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow717part0]
  decide
theorem ARow717part1 : blocks rTable aTable 717 685 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 717 685 36 19 718 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 717 666 718 (by decide)) (by decide)
theorem ARow717part0 : blocks rTable aTable 717 717 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 717 717 2 32 36 (-155) (235) (80)
    (by decide) (by decide) (by decide) (ARow717part1) (by decide)
theorem ARow717 : checkA 717 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (717 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow717part0]
  decide
theorem RRow718part1 : blocks chiPrefix (fun q => (q : Int)) 718 686 35 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 718 686 35 20 719 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 718 666 719 (by decide)) (by decide)
theorem RRow718part0 : blocks chiPrefix (fun q => (q : Int)) 718 718 1 = (792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 718 718 1 32 35 (796) (-4) (792)
    (by decide) (by decide) (by decide) (RRow718part1) (by decide)
theorem RRow718 : checkR 718 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow718part0]
  decide
theorem ARow718part1 : blocks rTable aTable 718 686 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 718 686 36 19 719 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 718 667 719 (by decide)) (by decide)
theorem ARow718part0 : blocks rTable aTable 718 718 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 718 718 2 32 36 (-155) (235) (80)
    (by decide) (by decide) (by decide) (ARow718part1) (by decide)
theorem ARow718 : checkA 718 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (718 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow718part0]
  decide
theorem RRow719part1 : blocks chiPrefix (fun q => (q : Int)) 719 687 35 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 719 687 35 20 720 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 719 667 720 (by decide)) (by decide)
theorem RRow719part0 : blocks chiPrefix (fun q => (q : Int)) 719 719 1 = (792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 719 719 1 32 35 (797) (-5) (792)
    (by decide) (by decide) (by decide) (RRow719part1) (by decide)
theorem RRow719 : checkR 719 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow719part0]
  decide
theorem ARow719part1 : blocks rTable aTable 719 687 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 719 687 36 19 720 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 719 668 720 (by decide)) (by decide)
theorem ARow719part0 : blocks rTable aTable 719 719 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 719 719 2 32 36 (-155) (235) (80)
    (by decide) (by decide) (by decide) (ARow719part1) (by decide)
theorem ARow719 : checkA 719 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (719 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow719part0]
  decide
theorem RRow720part1 : blocks chiPrefix (fun q => (q : Int)) 720 688 35 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 720 688 35 20 721 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 720 668 721 (by decide)) (by decide)
theorem RRow720part0 : blocks chiPrefix (fun q => (q : Int)) 720 720 1 = (792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 720 720 1 32 35 (798) (-6) (792)
    (by decide) (by decide) (by decide) (RRow720part1) (by decide)
theorem RRow720 : checkR 720 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow720part0]
  decide
theorem ARow720part1 : blocks rTable aTable 720 688 37 = (256 : Int) := by
  exact blocks_piece rTable aTable 720 688 37 19 721 (256) (0) (256)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 720 669 721 (by decide)) (by decide)
theorem ARow720part0 : blocks rTable aTable 720 720 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 720 720 2 32 37 (-176) (256) (80)
    (by decide) (by decide) (by decide) (ARow720part1) (by decide)
theorem ARow720 : checkA 720 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (720 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow720part0]
  decide
theorem RRow721part1 : blocks chiPrefix (fun q => (q : Int)) 721 689 35 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 721 689 35 20 722 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 721 669 722 (by decide)) (by decide)
theorem RRow721part0 : blocks chiPrefix (fun q => (q : Int)) 721 721 1 = (792 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 721 721 1 32 35 (798) (-6) (792)
    (by decide) (by decide) (by decide) (RRow721part1) (by decide)
theorem RRow721 : checkR 721 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow721part0]
  decide
theorem ARow721part1 : blocks rTable aTable 721 689 37 = (256 : Int) := by
  exact blocks_piece rTable aTable 721 689 37 19 722 (256) (0) (256)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 721 670 722 (by decide)) (by decide)
theorem ARow721part0 : blocks rTable aTable 721 721 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 721 721 2 32 37 (-176) (256) (80)
    (by decide) (by decide) (by decide) (ARow721part1) (by decide)
theorem ARow721 : checkA 721 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (721 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow721part0]
  decide
theorem RRow722part1 : blocks chiPrefix (fun q => (q : Int)) 722 690 35 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 722 690 35 20 723 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 722 670 723 (by decide)) (by decide)
theorem RRow722part0 : blocks chiPrefix (fun q => (q : Int)) 722 722 1 = (795 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 722 722 1 32 35 (800) (-5) (795)
    (by decide) (by decide) (by decide) (RRow722part1) (by decide)
theorem RRow722 : checkR 722 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow722part0]
  decide
theorem ARow722part1 : blocks rTable aTable 722 690 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 722 690 37 19 723 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 722 671 723 (by decide)) (by decide)
theorem ARow722part0 : blocks rTable aTable 722 722 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 722 722 2 32 37 (-169) (252) (83)
    (by decide) (by decide) (by decide) (ARow722part1) (by decide)
theorem ARow722 : checkA 722 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (722 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow722part0]
  decide
theorem RRow723part1 : blocks chiPrefix (fun q => (q : Int)) 723 691 35 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 723 691 35 20 724 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 723 671 724 (by decide)) (by decide)
theorem RRow723part0 : blocks chiPrefix (fun q => (q : Int)) 723 723 1 = (799 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 723 723 1 32 35 (802) (-3) (799)
    (by decide) (by decide) (by decide) (RRow723part1) (by decide)
theorem RRow723 : checkR 723 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow723part0]
  decide
theorem ARow723part1 : blocks rTable aTable 723 691 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 723 691 37 19 724 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 723 672 724 (by decide)) (by decide)
theorem ARow723part0 : blocks rTable aTable 723 723 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 723 723 2 32 37 (-173) (252) (79)
    (by decide) (by decide) (by decide) (ARow723part1) (by decide)
theorem ARow723 : checkA 723 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (723 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow723part0]
  decide
theorem RRow724part1 : blocks chiPrefix (fun q => (q : Int)) 724 692 35 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 724 692 35 20 725 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 724 672 725 (by decide)) (by decide)
theorem RRow724part0 : blocks chiPrefix (fun q => (q : Int)) 724 724 1 = (799 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 724 724 1 32 35 (803) (-4) (799)
    (by decide) (by decide) (by decide) (RRow724part1) (by decide)
theorem RRow724 : checkR 724 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow724part0]
  decide
theorem ARow724part1 : blocks rTable aTable 724 692 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 724 692 37 19 725 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 724 673 725 (by decide)) (by decide)
theorem ARow724part0 : blocks rTable aTable 724 724 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 724 724 2 32 37 (-173) (252) (79)
    (by decide) (by decide) (by decide) (ARow724part1) (by decide)
theorem ARow724 : checkA 724 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (724 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow724part0]
  decide
theorem RRow725part1 : blocks chiPrefix (fun q => (q : Int)) 725 693 35 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 725 693 35 20 726 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 725 673 726 (by decide)) (by decide)
theorem RRow725part0 : blocks chiPrefix (fun q => (q : Int)) 725 725 1 = (799 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 725 725 1 32 35 (803) (-4) (799)
    (by decide) (by decide) (by decide) (RRow725part1) (by decide)
theorem RRow725 : checkR 725 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow725part0]
  decide
theorem ARow725part1 : blocks rTable aTable 725 693 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 725 693 37 19 726 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 725 674 726 (by decide)) (by decide)
theorem ARow725part0 : blocks rTable aTable 725 725 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 725 725 2 32 37 (-173) (252) (79)
    (by decide) (by decide) (by decide) (ARow725part1) (by decide)
theorem ARow725 : checkA 725 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (725 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow725part0]
  decide
theorem RRow726part1 : blocks chiPrefix (fun q => (q : Int)) 726 694 35 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 726 694 35 20 727 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 726 674 727 (by decide)) (by decide)
theorem RRow726part0 : blocks chiPrefix (fun q => (q : Int)) 726 726 1 = (805 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 726 726 1 32 35 (807) (-2) (805)
    (by decide) (by decide) (by decide) (RRow726part1) (by decide)
theorem RRow726 : checkR 726 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow726part0]
  decide
theorem ARow726part1 : blocks rTable aTable 726 694 37 = (244 : Int) := by
  exact blocks_piece rTable aTable 726 694 37 19 727 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 726 675 727 (by decide)) (by decide)
theorem ARow726part0 : blocks rTable aTable 726 726 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 726 726 2 32 37 (-171) (244) (73)
    (by decide) (by decide) (by decide) (ARow726part1) (by decide)
theorem ARow726 : checkA 726 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (726 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow726part0]
  decide
theorem RRow727part1 : blocks chiPrefix (fun q => (q : Int)) 727 695 35 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 727 695 35 20 728 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 727 675 728 (by decide)) (by decide)
theorem RRow727part0 : blocks chiPrefix (fun q => (q : Int)) 727 727 1 = (805 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 727 727 1 32 35 (808) (-3) (805)
    (by decide) (by decide) (by decide) (RRow727part1) (by decide)
theorem RRow727 : checkR 727 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow727part0]
  decide
theorem ARow727part1 : blocks rTable aTable 727 695 37 = (244 : Int) := by
  exact blocks_piece rTable aTable 727 695 37 19 728 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 727 676 728 (by decide)) (by decide)
theorem ARow727part0 : blocks rTable aTable 727 727 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 727 727 2 32 37 (-171) (244) (73)
    (by decide) (by decide) (by decide) (ARow727part1) (by decide)
theorem ARow727 : checkA 727 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (727 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow727part0]
  decide
theorem RRow728part1 : blocks chiPrefix (fun q => (q : Int)) 728 696 35 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 728 696 35 20 729 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 728 676 729 (by decide)) (by decide)
theorem RRow728part0 : blocks chiPrefix (fun q => (q : Int)) 728 728 1 = (805 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 728 728 1 32 35 (807) (-2) (805)
    (by decide) (by decide) (by decide) (RRow728part1) (by decide)
theorem RRow728 : checkR 728 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow728part0]
  decide
theorem ARow728part1 : blocks rTable aTable 728 696 37 = (244 : Int) := by
  exact blocks_piece rTable aTable 728 696 37 19 729 (244) (0) (244)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 728 677 729 (by decide)) (by decide)
theorem ARow728part0 : blocks rTable aTable 728 728 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 728 728 2 32 37 (-171) (244) (73)
    (by decide) (by decide) (by decide) (ARow728part1) (by decide)
theorem ARow728 : checkA 728 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (728 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow728part0]
  decide
theorem RRow729part1 : blocks chiPrefix (fun q => (q : Int)) 729 697 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 729 697 34 21 730 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 729 676 730 (by decide)) (by decide)
theorem RRow729part0 : blocks chiPrefix (fun q => (q : Int)) 729 729 1 = (812 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 729 729 1 32 34 (811) (1) (812)
    (by decide) (by decide) (by decide) (RRow729part1) (by decide)
theorem RRow729 : checkR 729 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow729part0]
  decide
theorem ARow729part1 : blocks rTable aTable 729 697 35 = (233 : Int) := by
  exact blocks_piece rTable aTable 729 697 35 20 730 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 729 677 730 (by decide)) (by decide)
theorem ARow729part0 : blocks rTable aTable 729 729 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 729 729 2 32 35 (-163) (233) (70)
    (by decide) (by decide) (by decide) (ARow729part1) (by decide)
theorem ARow729 : checkA 729 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (729 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow729part0]
  decide
theorem RRow730part1 : blocks chiPrefix (fun q => (q : Int)) 730 698 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 730 698 34 21 731 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 730 677 731 (by decide)) (by decide)
theorem RRow730part0 : blocks chiPrefix (fun q => (q : Int)) 730 730 1 = (812 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 730 730 1 32 34 (811) (1) (812)
    (by decide) (by decide) (by decide) (RRow730part1) (by decide)
theorem RRow730 : checkR 730 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow730part0]
  decide
theorem ARow730part1 : blocks rTable aTable 730 698 35 = (233 : Int) := by
  exact blocks_piece rTable aTable 730 698 35 20 731 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 730 678 731 (by decide)) (by decide)
theorem ARow730part0 : blocks rTable aTable 730 730 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 730 730 2 32 35 (-163) (233) (70)
    (by decide) (by decide) (by decide) (ARow730part1) (by decide)
theorem ARow730 : checkA 730 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (730 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow730part0]
  decide
theorem RRow731part1 : blocks chiPrefix (fun q => (q : Int)) 731 699 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 731 699 34 21 732 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 731 678 732 (by decide)) (by decide)
theorem RRow731part0 : blocks chiPrefix (fun q => (q : Int)) 731 731 1 = (816 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 731 731 1 32 34 (813) (3) (816)
    (by decide) (by decide) (by decide) (RRow731part1) (by decide)
theorem RRow731 : checkR 731 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow731part0]
  decide
theorem ARow731part1 : blocks rTable aTable 731 699 35 = (233 : Int) := by
  exact blocks_piece rTable aTable 731 699 35 20 732 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 731 679 732 (by decide)) (by decide)
theorem ARow731part0 : blocks rTable aTable 731 731 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 731 731 2 32 35 (-167) (233) (66)
    (by decide) (by decide) (by decide) (ARow731part1) (by decide)
theorem ARow731 : checkA 731 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (731 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow731part0]
  decide
theorem RRow732part1 : blocks chiPrefix (fun q => (q : Int)) 732 700 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 732 700 34 21 733 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 732 679 733 (by decide)) (by decide)
theorem RRow732part0 : blocks chiPrefix (fun q => (q : Int)) 732 732 1 = (816 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 732 732 1 32 34 (815) (1) (816)
    (by decide) (by decide) (by decide) (RRow732part1) (by decide)
theorem RRow732 : checkR 732 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow732part0]
  decide
theorem ARow732part1 : blocks rTable aTable 732 700 35 = (233 : Int) := by
  exact blocks_piece rTable aTable 732 700 35 20 733 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 732 680 733 (by decide)) (by decide)
theorem ARow732part0 : blocks rTable aTable 732 732 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 732 732 2 32 35 (-167) (233) (66)
    (by decide) (by decide) (by decide) (ARow732part1) (by decide)
theorem ARow732 : checkA 732 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (732 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow732part0]
  decide
theorem RRow733part1 : blocks chiPrefix (fun q => (q : Int)) 733 701 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 733 701 34 21 734 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 733 680 734 (by decide)) (by decide)
theorem RRow733part0 : blocks chiPrefix (fun q => (q : Int)) 733 733 1 = (816 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 733 733 1 32 34 (816) (0) (816)
    (by decide) (by decide) (by decide) (RRow733part1) (by decide)
theorem RRow733 : checkR 733 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow733part0]
  decide
theorem ARow733part1 : blocks rTable aTable 733 701 35 = (233 : Int) := by
  exact blocks_piece rTable aTable 733 701 35 20 734 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 733 681 734 (by decide)) (by decide)
theorem ARow733part0 : blocks rTable aTable 733 733 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 733 733 2 32 35 (-167) (233) (66)
    (by decide) (by decide) (by decide) (ARow733part1) (by decide)
theorem ARow733 : checkA 733 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (733 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow733part0]
  decide
theorem RRow734part1 : blocks chiPrefix (fun q => (q : Int)) 734 702 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 734 702 34 21 735 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 734 681 735 (by decide)) (by decide)
theorem RRow734part0 : blocks chiPrefix (fun q => (q : Int)) 734 734 1 = (816 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 734 734 1 32 34 (817) (-1) (816)
    (by decide) (by decide) (by decide) (RRow734part1) (by decide)
theorem RRow734 : checkR 734 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow734part0]
  decide
theorem ARow734part1 : blocks rTable aTable 734 702 35 = (233 : Int) := by
  exact blocks_piece rTable aTable 734 702 35 20 735 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 734 682 735 (by decide)) (by decide)
theorem ARow734part0 : blocks rTable aTable 734 734 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 734 734 2 32 35 (-167) (233) (66)
    (by decide) (by decide) (by decide) (ARow734part1) (by decide)
theorem ARow734 : checkA 734 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (734 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow734part0]
  decide
theorem RRow735part1 : blocks chiPrefix (fun q => (q : Int)) 735 703 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 735 703 34 21 736 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 735 682 736 (by decide)) (by decide)
theorem RRow735part0 : blocks chiPrefix (fun q => (q : Int)) 735 735 1 = (816 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 735 735 1 32 34 (815) (1) (816)
    (by decide) (by decide) (by decide) (RRow735part1) (by decide)
theorem RRow735 : checkR 735 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow735part0]
  decide
theorem ARow735part1 : blocks rTable aTable 735 703 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 735 703 36 20 736 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 735 683 736 (by decide)) (by decide)
theorem ARow735part0 : blocks rTable aTable 735 735 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 735 735 2 32 36 (-167) (233) (66)
    (by decide) (by decide) (by decide) (ARow735part1) (by decide)
theorem ARow735 : checkA 735 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (735 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow735part0]
  decide
theorem RLow22single0 : (List.range' 704 1).all checkR = true := by
  change (checkR 704 && true) = true
  simp only [RRow704, Bool.true_and]
theorem RLow22prefix0 : (List.range' 704 1).all checkR = true := by
  exact RLow22single0
theorem RLow22single1 : (List.range' 705 1).all checkR = true := by
  change (checkR 705 && true) = true
  simp only [RRow705, Bool.true_and]
theorem RLow22prefix1 : (List.range' 704 2).all checkR = true := by
  exact range_all_combine checkR 704 1 1 RLow22prefix0 RLow22single1
theorem RLow22single2 : (List.range' 706 1).all checkR = true := by
  change (checkR 706 && true) = true
  simp only [RRow706, Bool.true_and]
theorem RLow22prefix2 : (List.range' 704 3).all checkR = true := by
  exact range_all_combine checkR 704 2 1 RLow22prefix1 RLow22single2
theorem RLow22single3 : (List.range' 707 1).all checkR = true := by
  change (checkR 707 && true) = true
  simp only [RRow707, Bool.true_and]
theorem RLow22prefix3 : (List.range' 704 4).all checkR = true := by
  exact range_all_combine checkR 704 3 1 RLow22prefix2 RLow22single3
theorem RLow22single4 : (List.range' 708 1).all checkR = true := by
  change (checkR 708 && true) = true
  simp only [RRow708, Bool.true_and]
theorem RLow22prefix4 : (List.range' 704 5).all checkR = true := by
  exact range_all_combine checkR 704 4 1 RLow22prefix3 RLow22single4
theorem RLow22single5 : (List.range' 709 1).all checkR = true := by
  change (checkR 709 && true) = true
  simp only [RRow709, Bool.true_and]
theorem RLow22prefix5 : (List.range' 704 6).all checkR = true := by
  exact range_all_combine checkR 704 5 1 RLow22prefix4 RLow22single5
theorem RLow22single6 : (List.range' 710 1).all checkR = true := by
  change (checkR 710 && true) = true
  simp only [RRow710, Bool.true_and]
theorem RLow22prefix6 : (List.range' 704 7).all checkR = true := by
  exact range_all_combine checkR 704 6 1 RLow22prefix5 RLow22single6
theorem RLow22single7 : (List.range' 711 1).all checkR = true := by
  change (checkR 711 && true) = true
  simp only [RRow711, Bool.true_and]
theorem RLow22prefix7 : (List.range' 704 8).all checkR = true := by
  exact range_all_combine checkR 704 7 1 RLow22prefix6 RLow22single7
theorem RLow22single8 : (List.range' 712 1).all checkR = true := by
  change (checkR 712 && true) = true
  simp only [RRow712, Bool.true_and]
theorem RLow22prefix8 : (List.range' 704 9).all checkR = true := by
  exact range_all_combine checkR 704 8 1 RLow22prefix7 RLow22single8
theorem RLow22single9 : (List.range' 713 1).all checkR = true := by
  change (checkR 713 && true) = true
  simp only [RRow713, Bool.true_and]
theorem RLow22prefix9 : (List.range' 704 10).all checkR = true := by
  exact range_all_combine checkR 704 9 1 RLow22prefix8 RLow22single9
theorem RLow22single10 : (List.range' 714 1).all checkR = true := by
  change (checkR 714 && true) = true
  simp only [RRow714, Bool.true_and]
theorem RLow22prefix10 : (List.range' 704 11).all checkR = true := by
  exact range_all_combine checkR 704 10 1 RLow22prefix9 RLow22single10
theorem RLow22single11 : (List.range' 715 1).all checkR = true := by
  change (checkR 715 && true) = true
  simp only [RRow715, Bool.true_and]
theorem RLow22prefix11 : (List.range' 704 12).all checkR = true := by
  exact range_all_combine checkR 704 11 1 RLow22prefix10 RLow22single11
theorem RLow22single12 : (List.range' 716 1).all checkR = true := by
  change (checkR 716 && true) = true
  simp only [RRow716, Bool.true_and]
theorem RLow22prefix12 : (List.range' 704 13).all checkR = true := by
  exact range_all_combine checkR 704 12 1 RLow22prefix11 RLow22single12
theorem RLow22single13 : (List.range' 717 1).all checkR = true := by
  change (checkR 717 && true) = true
  simp only [RRow717, Bool.true_and]
theorem RLow22prefix13 : (List.range' 704 14).all checkR = true := by
  exact range_all_combine checkR 704 13 1 RLow22prefix12 RLow22single13
theorem RLow22single14 : (List.range' 718 1).all checkR = true := by
  change (checkR 718 && true) = true
  simp only [RRow718, Bool.true_and]
theorem RLow22prefix14 : (List.range' 704 15).all checkR = true := by
  exact range_all_combine checkR 704 14 1 RLow22prefix13 RLow22single14
theorem RLow22single15 : (List.range' 719 1).all checkR = true := by
  change (checkR 719 && true) = true
  simp only [RRow719, Bool.true_and]
theorem RLow22prefix15 : (List.range' 704 16).all checkR = true := by
  exact range_all_combine checkR 704 15 1 RLow22prefix14 RLow22single15
theorem RLow22single16 : (List.range' 720 1).all checkR = true := by
  change (checkR 720 && true) = true
  simp only [RRow720, Bool.true_and]
theorem RLow22prefix16 : (List.range' 704 17).all checkR = true := by
  exact range_all_combine checkR 704 16 1 RLow22prefix15 RLow22single16
theorem RLow22single17 : (List.range' 721 1).all checkR = true := by
  change (checkR 721 && true) = true
  simp only [RRow721, Bool.true_and]
theorem RLow22prefix17 : (List.range' 704 18).all checkR = true := by
  exact range_all_combine checkR 704 17 1 RLow22prefix16 RLow22single17
theorem RLow22single18 : (List.range' 722 1).all checkR = true := by
  change (checkR 722 && true) = true
  simp only [RRow722, Bool.true_and]
theorem RLow22prefix18 : (List.range' 704 19).all checkR = true := by
  exact range_all_combine checkR 704 18 1 RLow22prefix17 RLow22single18
theorem RLow22single19 : (List.range' 723 1).all checkR = true := by
  change (checkR 723 && true) = true
  simp only [RRow723, Bool.true_and]
theorem RLow22prefix19 : (List.range' 704 20).all checkR = true := by
  exact range_all_combine checkR 704 19 1 RLow22prefix18 RLow22single19
theorem RLow22single20 : (List.range' 724 1).all checkR = true := by
  change (checkR 724 && true) = true
  simp only [RRow724, Bool.true_and]
theorem RLow22prefix20 : (List.range' 704 21).all checkR = true := by
  exact range_all_combine checkR 704 20 1 RLow22prefix19 RLow22single20
theorem RLow22single21 : (List.range' 725 1).all checkR = true := by
  change (checkR 725 && true) = true
  simp only [RRow725, Bool.true_and]
theorem RLow22prefix21 : (List.range' 704 22).all checkR = true := by
  exact range_all_combine checkR 704 21 1 RLow22prefix20 RLow22single21
theorem RLow22single22 : (List.range' 726 1).all checkR = true := by
  change (checkR 726 && true) = true
  simp only [RRow726, Bool.true_and]
theorem RLow22prefix22 : (List.range' 704 23).all checkR = true := by
  exact range_all_combine checkR 704 22 1 RLow22prefix21 RLow22single22
theorem RLow22single23 : (List.range' 727 1).all checkR = true := by
  change (checkR 727 && true) = true
  simp only [RRow727, Bool.true_and]
theorem RLow22prefix23 : (List.range' 704 24).all checkR = true := by
  exact range_all_combine checkR 704 23 1 RLow22prefix22 RLow22single23
theorem RLow22single24 : (List.range' 728 1).all checkR = true := by
  change (checkR 728 && true) = true
  simp only [RRow728, Bool.true_and]
theorem RLow22prefix24 : (List.range' 704 25).all checkR = true := by
  exact range_all_combine checkR 704 24 1 RLow22prefix23 RLow22single24
theorem RLow22single25 : (List.range' 729 1).all checkR = true := by
  change (checkR 729 && true) = true
  simp only [RRow729, Bool.true_and]
theorem RLow22prefix25 : (List.range' 704 26).all checkR = true := by
  exact range_all_combine checkR 704 25 1 RLow22prefix24 RLow22single25
theorem RLow22single26 : (List.range' 730 1).all checkR = true := by
  change (checkR 730 && true) = true
  simp only [RRow730, Bool.true_and]
theorem RLow22prefix26 : (List.range' 704 27).all checkR = true := by
  exact range_all_combine checkR 704 26 1 RLow22prefix25 RLow22single26
theorem RLow22single27 : (List.range' 731 1).all checkR = true := by
  change (checkR 731 && true) = true
  simp only [RRow731, Bool.true_and]
theorem RLow22prefix27 : (List.range' 704 28).all checkR = true := by
  exact range_all_combine checkR 704 27 1 RLow22prefix26 RLow22single27
theorem RLow22single28 : (List.range' 732 1).all checkR = true := by
  change (checkR 732 && true) = true
  simp only [RRow732, Bool.true_and]
theorem RLow22prefix28 : (List.range' 704 29).all checkR = true := by
  exact range_all_combine checkR 704 28 1 RLow22prefix27 RLow22single28
theorem RLow22single29 : (List.range' 733 1).all checkR = true := by
  change (checkR 733 && true) = true
  simp only [RRow733, Bool.true_and]
theorem RLow22prefix29 : (List.range' 704 30).all checkR = true := by
  exact range_all_combine checkR 704 29 1 RLow22prefix28 RLow22single29
theorem RLow22single30 : (List.range' 734 1).all checkR = true := by
  change (checkR 734 && true) = true
  simp only [RRow734, Bool.true_and]
theorem RLow22prefix30 : (List.range' 704 31).all checkR = true := by
  exact range_all_combine checkR 704 30 1 RLow22prefix29 RLow22single30
theorem RLow22single31 : (List.range' 735 1).all checkR = true := by
  change (checkR 735 && true) = true
  simp only [RRow735, Bool.true_and]
theorem RLow22prefix31 : (List.range' 704 32).all checkR = true := by
  exact range_all_combine checkR 704 31 1 RLow22prefix30 RLow22single31
theorem RLow22 : (List.range' 704 32).all checkR = true := RLow22prefix31
theorem ALow22single0 : (List.range' 704 1).all checkA = true := by
  change (checkA 704 && true) = true
  simp only [ARow704, Bool.true_and]
theorem ALow22prefix0 : (List.range' 704 1).all checkA = true := by
  exact ALow22single0
theorem ALow22single1 : (List.range' 705 1).all checkA = true := by
  change (checkA 705 && true) = true
  simp only [ARow705, Bool.true_and]
theorem ALow22prefix1 : (List.range' 704 2).all checkA = true := by
  exact range_all_combine checkA 704 1 1 ALow22prefix0 ALow22single1
theorem ALow22single2 : (List.range' 706 1).all checkA = true := by
  change (checkA 706 && true) = true
  simp only [ARow706, Bool.true_and]
theorem ALow22prefix2 : (List.range' 704 3).all checkA = true := by
  exact range_all_combine checkA 704 2 1 ALow22prefix1 ALow22single2
theorem ALow22single3 : (List.range' 707 1).all checkA = true := by
  change (checkA 707 && true) = true
  simp only [ARow707, Bool.true_and]
theorem ALow22prefix3 : (List.range' 704 4).all checkA = true := by
  exact range_all_combine checkA 704 3 1 ALow22prefix2 ALow22single3
theorem ALow22single4 : (List.range' 708 1).all checkA = true := by
  change (checkA 708 && true) = true
  simp only [ARow708, Bool.true_and]
theorem ALow22prefix4 : (List.range' 704 5).all checkA = true := by
  exact range_all_combine checkA 704 4 1 ALow22prefix3 ALow22single4
theorem ALow22single5 : (List.range' 709 1).all checkA = true := by
  change (checkA 709 && true) = true
  simp only [ARow709, Bool.true_and]
theorem ALow22prefix5 : (List.range' 704 6).all checkA = true := by
  exact range_all_combine checkA 704 5 1 ALow22prefix4 ALow22single5
theorem ALow22single6 : (List.range' 710 1).all checkA = true := by
  change (checkA 710 && true) = true
  simp only [ARow710, Bool.true_and]
theorem ALow22prefix6 : (List.range' 704 7).all checkA = true := by
  exact range_all_combine checkA 704 6 1 ALow22prefix5 ALow22single6
theorem ALow22single7 : (List.range' 711 1).all checkA = true := by
  change (checkA 711 && true) = true
  simp only [ARow711, Bool.true_and]
theorem ALow22prefix7 : (List.range' 704 8).all checkA = true := by
  exact range_all_combine checkA 704 7 1 ALow22prefix6 ALow22single7
theorem ALow22single8 : (List.range' 712 1).all checkA = true := by
  change (checkA 712 && true) = true
  simp only [ARow712, Bool.true_and]
theorem ALow22prefix8 : (List.range' 704 9).all checkA = true := by
  exact range_all_combine checkA 704 8 1 ALow22prefix7 ALow22single8
theorem ALow22single9 : (List.range' 713 1).all checkA = true := by
  change (checkA 713 && true) = true
  simp only [ARow713, Bool.true_and]
theorem ALow22prefix9 : (List.range' 704 10).all checkA = true := by
  exact range_all_combine checkA 704 9 1 ALow22prefix8 ALow22single9
theorem ALow22single10 : (List.range' 714 1).all checkA = true := by
  change (checkA 714 && true) = true
  simp only [ARow714, Bool.true_and]
theorem ALow22prefix10 : (List.range' 704 11).all checkA = true := by
  exact range_all_combine checkA 704 10 1 ALow22prefix9 ALow22single10
theorem ALow22single11 : (List.range' 715 1).all checkA = true := by
  change (checkA 715 && true) = true
  simp only [ARow715, Bool.true_and]
theorem ALow22prefix11 : (List.range' 704 12).all checkA = true := by
  exact range_all_combine checkA 704 11 1 ALow22prefix10 ALow22single11
theorem ALow22single12 : (List.range' 716 1).all checkA = true := by
  change (checkA 716 && true) = true
  simp only [ARow716, Bool.true_and]
theorem ALow22prefix12 : (List.range' 704 13).all checkA = true := by
  exact range_all_combine checkA 704 12 1 ALow22prefix11 ALow22single12
theorem ALow22single13 : (List.range' 717 1).all checkA = true := by
  change (checkA 717 && true) = true
  simp only [ARow717, Bool.true_and]
theorem ALow22prefix13 : (List.range' 704 14).all checkA = true := by
  exact range_all_combine checkA 704 13 1 ALow22prefix12 ALow22single13
theorem ALow22single14 : (List.range' 718 1).all checkA = true := by
  change (checkA 718 && true) = true
  simp only [ARow718, Bool.true_and]
theorem ALow22prefix14 : (List.range' 704 15).all checkA = true := by
  exact range_all_combine checkA 704 14 1 ALow22prefix13 ALow22single14
theorem ALow22single15 : (List.range' 719 1).all checkA = true := by
  change (checkA 719 && true) = true
  simp only [ARow719, Bool.true_and]
theorem ALow22prefix15 : (List.range' 704 16).all checkA = true := by
  exact range_all_combine checkA 704 15 1 ALow22prefix14 ALow22single15
theorem ALow22single16 : (List.range' 720 1).all checkA = true := by
  change (checkA 720 && true) = true
  simp only [ARow720, Bool.true_and]
theorem ALow22prefix16 : (List.range' 704 17).all checkA = true := by
  exact range_all_combine checkA 704 16 1 ALow22prefix15 ALow22single16
theorem ALow22single17 : (List.range' 721 1).all checkA = true := by
  change (checkA 721 && true) = true
  simp only [ARow721, Bool.true_and]
theorem ALow22prefix17 : (List.range' 704 18).all checkA = true := by
  exact range_all_combine checkA 704 17 1 ALow22prefix16 ALow22single17
theorem ALow22single18 : (List.range' 722 1).all checkA = true := by
  change (checkA 722 && true) = true
  simp only [ARow722, Bool.true_and]
theorem ALow22prefix18 : (List.range' 704 19).all checkA = true := by
  exact range_all_combine checkA 704 18 1 ALow22prefix17 ALow22single18
theorem ALow22single19 : (List.range' 723 1).all checkA = true := by
  change (checkA 723 && true) = true
  simp only [ARow723, Bool.true_and]
theorem ALow22prefix19 : (List.range' 704 20).all checkA = true := by
  exact range_all_combine checkA 704 19 1 ALow22prefix18 ALow22single19
theorem ALow22single20 : (List.range' 724 1).all checkA = true := by
  change (checkA 724 && true) = true
  simp only [ARow724, Bool.true_and]
theorem ALow22prefix20 : (List.range' 704 21).all checkA = true := by
  exact range_all_combine checkA 704 20 1 ALow22prefix19 ALow22single20
theorem ALow22single21 : (List.range' 725 1).all checkA = true := by
  change (checkA 725 && true) = true
  simp only [ARow725, Bool.true_and]
theorem ALow22prefix21 : (List.range' 704 22).all checkA = true := by
  exact range_all_combine checkA 704 21 1 ALow22prefix20 ALow22single21
theorem ALow22single22 : (List.range' 726 1).all checkA = true := by
  change (checkA 726 && true) = true
  simp only [ARow726, Bool.true_and]
theorem ALow22prefix22 : (List.range' 704 23).all checkA = true := by
  exact range_all_combine checkA 704 22 1 ALow22prefix21 ALow22single22
theorem ALow22single23 : (List.range' 727 1).all checkA = true := by
  change (checkA 727 && true) = true
  simp only [ARow727, Bool.true_and]
theorem ALow22prefix23 : (List.range' 704 24).all checkA = true := by
  exact range_all_combine checkA 704 23 1 ALow22prefix22 ALow22single23
theorem ALow22single24 : (List.range' 728 1).all checkA = true := by
  change (checkA 728 && true) = true
  simp only [ARow728, Bool.true_and]
theorem ALow22prefix24 : (List.range' 704 25).all checkA = true := by
  exact range_all_combine checkA 704 24 1 ALow22prefix23 ALow22single24
theorem ALow22single25 : (List.range' 729 1).all checkA = true := by
  change (checkA 729 && true) = true
  simp only [ARow729, Bool.true_and]
theorem ALow22prefix25 : (List.range' 704 26).all checkA = true := by
  exact range_all_combine checkA 704 25 1 ALow22prefix24 ALow22single25
theorem ALow22single26 : (List.range' 730 1).all checkA = true := by
  change (checkA 730 && true) = true
  simp only [ARow730, Bool.true_and]
theorem ALow22prefix26 : (List.range' 704 27).all checkA = true := by
  exact range_all_combine checkA 704 26 1 ALow22prefix25 ALow22single26
theorem ALow22single27 : (List.range' 731 1).all checkA = true := by
  change (checkA 731 && true) = true
  simp only [ARow731, Bool.true_and]
theorem ALow22prefix27 : (List.range' 704 28).all checkA = true := by
  exact range_all_combine checkA 704 27 1 ALow22prefix26 ALow22single27
theorem ALow22single28 : (List.range' 732 1).all checkA = true := by
  change (checkA 732 && true) = true
  simp only [ARow732, Bool.true_and]
theorem ALow22prefix28 : (List.range' 704 29).all checkA = true := by
  exact range_all_combine checkA 704 28 1 ALow22prefix27 ALow22single28
theorem ALow22single29 : (List.range' 733 1).all checkA = true := by
  change (checkA 733 && true) = true
  simp only [ARow733, Bool.true_and]
theorem ALow22prefix29 : (List.range' 704 30).all checkA = true := by
  exact range_all_combine checkA 704 29 1 ALow22prefix28 ALow22single29
theorem ALow22single30 : (List.range' 734 1).all checkA = true := by
  change (checkA 734 && true) = true
  simp only [ARow734, Bool.true_and]
theorem ALow22prefix30 : (List.range' 704 31).all checkA = true := by
  exact range_all_combine checkA 704 30 1 ALow22prefix29 ALow22single30
theorem ALow22single31 : (List.range' 735 1).all checkA = true := by
  change (checkA 735 && true) = true
  simp only [ARow735, Bool.true_and]
theorem ALow22prefix31 : (List.range' 704 32).all checkA = true := by
  exact range_all_combine checkA 704 31 1 ALow22prefix30 ALow22single31
theorem ALow22 : (List.range' 704 32).all checkA = true := ALow22prefix31
end SunIdealNumeric

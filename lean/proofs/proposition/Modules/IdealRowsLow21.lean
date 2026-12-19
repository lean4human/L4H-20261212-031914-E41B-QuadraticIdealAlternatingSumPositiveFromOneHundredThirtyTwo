import IdealNumericParts
namespace SunIdealNumeric
theorem RRow672part1 : blocks chiPrefix (fun q => (q : Int)) 672 640 36 = (-23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 672 640 36 18 673 (-23) (0) (-23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 672 622 673 (by decide)) (by decide)
theorem RRow672part0 : blocks chiPrefix (fun q => (q : Int)) 672 672 1 = (741 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 672 672 1 32 36 (764) (-23) (741)
    (by decide) (by decide) (by decide) (RRow672part1) (by decide)
theorem RRow672 : checkR 672 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow672part0]
  decide
theorem ARow672part1 : blocks rTable aTable 672 640 38 = (243 : Int) := by
  exact blocks_piece rTable aTable 672 640 38 17 673 (243) (0) (243)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 672 623 673 (by decide)) (by decide)
theorem ARow672part0 : blocks rTable aTable 672 672 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 672 672 2 32 38 (-158) (243) (85)
    (by decide) (by decide) (by decide) (ARow672part1) (by decide)
theorem ARow672 : checkA 672 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (672 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow672part0]
  decide
theorem RRow673part1 : blocks chiPrefix (fun q => (q : Int)) 673 641 36 = (-22 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 673 641 36 18 674 (-22) (0) (-22)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 673 623 674 (by decide)) (by decide)
theorem RRow673part0 : blocks chiPrefix (fun q => (q : Int)) 673 673 1 = (743 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 673 673 1 32 36 (765) (-22) (743)
    (by decide) (by decide) (by decide) (RRow673part1) (by decide)
theorem RRow673 : checkR 673 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow673part0]
  decide
theorem ARow673part1 : blocks rTable aTable 673 641 38 = (245 : Int) := by
  exact blocks_piece rTable aTable 673 641 38 17 674 (245) (0) (245)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 673 624 674 (by decide)) (by decide)
theorem ARow673part0 : blocks rTable aTable 673 673 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 673 673 2 32 38 (-158) (245) (87)
    (by decide) (by decide) (by decide) (ARow673part1) (by decide)
theorem ARow673 : checkA 673 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (673 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow673part0]
  decide
theorem RRow674part1 : blocks chiPrefix (fun q => (q : Int)) 674 642 36 = (-21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 674 642 36 18 675 (-21) (0) (-21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 674 624 675 (by decide)) (by decide)
theorem RRow674part0 : blocks chiPrefix (fun q => (q : Int)) 674 674 1 = (745 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 674 674 1 32 36 (766) (-21) (745)
    (by decide) (by decide) (by decide) (RRow674part1) (by decide)
theorem RRow674 : checkR 674 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow674part0]
  decide
theorem ARow674part1 : blocks rTable aTable 674 642 38 = (245 : Int) := by
  exact blocks_piece rTable aTable 674 642 38 17 675 (245) (0) (245)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 674 625 675 (by decide)) (by decide)
theorem ARow674part0 : blocks rTable aTable 674 674 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 674 674 2 32 38 (-160) (245) (85)
    (by decide) (by decide) (by decide) (ARow674part1) (by decide)
theorem ARow674 : checkA 674 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (674 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow674part0]
  decide
theorem RRow675part1 : blocks chiPrefix (fun q => (q : Int)) 675 643 36 = (-20 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 675 643 36 18 676 (-20) (0) (-20)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 675 625 676 (by decide)) (by decide)
theorem RRow675part0 : blocks chiPrefix (fun q => (q : Int)) 675 675 1 = (749 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 675 675 1 32 36 (769) (-20) (749)
    (by decide) (by decide) (by decide) (RRow675part1) (by decide)
theorem RRow675 : checkR 675 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow675part0]
  decide
theorem ARow675part1 : blocks rTable aTable 675 643 38 = (249 : Int) := by
  exact blocks_piece rTable aTable 675 643 38 17 676 (249) (0) (249)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 675 626 676 (by decide)) (by decide)
theorem ARow675part0 : blocks rTable aTable 675 675 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 675 675 2 32 38 (-168) (249) (81)
    (by decide) (by decide) (by decide) (ARow675part1) (by decide)
theorem ARow675 : checkA 675 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (675 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow675part0]
  decide
theorem RRow676part1 : blocks chiPrefix (fun q => (q : Int)) 676 644 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 676 644 34 19 677 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 676 625 677 (by decide)) (by decide)
theorem RRow676part0 : blocks chiPrefix (fun q => (q : Int)) 676 676 1 = (750 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 676 676 1 32 34 (750) (0) (750)
    (by decide) (by decide) (by decide) (RRow676part1) (by decide)
theorem RRow676 : checkR 676 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow676part0]
  decide
theorem ARow676part1 : blocks rTable aTable 676 644 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 676 644 36 18 677 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 676 626 677 (by decide)) (by decide)
theorem ARow676part0 : blocks rTable aTable 676 676 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 676 676 2 32 36 (-153) (235) (82)
    (by decide) (by decide) (by decide) (ARow676part1) (by decide)
theorem ARow676 : checkA 676 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (676 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow676part0]
  decide
theorem RRow677part1 : blocks chiPrefix (fun q => (q : Int)) 677 645 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 677 645 34 19 678 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 677 626 678 (by decide)) (by decide)
theorem RRow677part0 : blocks chiPrefix (fun q => (q : Int)) 677 677 1 = (750 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 677 677 1 32 34 (751) (-1) (750)
    (by decide) (by decide) (by decide) (RRow677part1) (by decide)
theorem RRow677 : checkR 677 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow677part0]
  decide
theorem ARow677part1 : blocks rTable aTable 677 645 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 677 645 36 18 678 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 677 627 678 (by decide)) (by decide)
theorem ARow677part0 : blocks rTable aTable 677 677 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 677 677 2 32 36 (-153) (235) (82)
    (by decide) (by decide) (by decide) (ARow677part1) (by decide)
theorem ARow677 : checkA 677 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (677 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow677part0]
  decide
theorem RRow678part1 : blocks chiPrefix (fun q => (q : Int)) 678 646 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 678 646 34 19 679 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 678 627 679 (by decide)) (by decide)
theorem RRow678part0 : blocks chiPrefix (fun q => (q : Int)) 678 678 1 = (754 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 678 678 1 32 34 (753) (1) (754)
    (by decide) (by decide) (by decide) (RRow678part1) (by decide)
theorem RRow678 : checkR 678 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow678part0]
  decide
theorem ARow678part1 : blocks rTable aTable 678 646 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 678 646 36 18 679 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 678 628 679 (by decide)) (by decide)
theorem ARow678part0 : blocks rTable aTable 678 678 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 678 678 2 32 36 (-149) (235) (86)
    (by decide) (by decide) (by decide) (ARow678part1) (by decide)
theorem ARow678 : checkA 678 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (678 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow678part0]
  decide
theorem RRow679part1 : blocks chiPrefix (fun q => (q : Int)) 679 647 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 679 647 34 19 680 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 679 628 680 (by decide)) (by decide)
theorem RRow679part0 : blocks chiPrefix (fun q => (q : Int)) 679 679 1 = (754 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 679 679 1 32 34 (753) (1) (754)
    (by decide) (by decide) (by decide) (RRow679part1) (by decide)
theorem RRow679 : checkR 679 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow679part0]
  decide
theorem ARow679part1 : blocks rTable aTable 679 647 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 679 647 36 18 680 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 679 629 680 (by decide)) (by decide)
theorem ARow679part0 : blocks rTable aTable 679 679 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 679 679 2 32 36 (-149) (235) (86)
    (by decide) (by decide) (by decide) (ARow679part1) (by decide)
theorem ARow679 : checkA 679 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (679 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow679part0]
  decide
theorem RRow680part1 : blocks chiPrefix (fun q => (q : Int)) 680 648 35 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 680 648 35 19 681 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 680 629 681 (by decide)) (by decide)
theorem RRow680part0 : blocks chiPrefix (fun q => (q : Int)) 680 680 1 = (754 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 680 680 1 32 35 (754) (0) (754)
    (by decide) (by decide) (by decide) (RRow680part1) (by decide)
theorem RRow680 : checkR 680 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow680part0]
  decide
theorem ARow680part1 : blocks rTable aTable 680 648 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 680 648 36 18 681 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 680 630 681 (by decide)) (by decide)
theorem ARow680part0 : blocks rTable aTable 680 680 2 = (86 : Int) := by
  exact blocks_piece rTable aTable 680 680 2 32 36 (-149) (235) (86)
    (by decide) (by decide) (by decide) (ARow680part1) (by decide)
theorem ARow680 : checkA 680 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (680 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow680part0]
  decide
theorem RRow681part1 : blocks chiPrefix (fun q => (q : Int)) 681 649 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 681 649 35 19 682 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 681 630 682 (by decide)) (by decide)
theorem RRow681part0 : blocks chiPrefix (fun q => (q : Int)) 681 681 1 = (758 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 681 681 1 32 35 (756) (2) (758)
    (by decide) (by decide) (by decide) (RRow681part1) (by decide)
theorem RRow681 : checkR 681 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow681part0]
  decide
theorem ARow681part1 : blocks rTable aTable 681 649 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 681 649 36 18 682 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 681 631 682 (by decide)) (by decide)
theorem ARow681part0 : blocks rTable aTable 681 681 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 681 681 2 32 36 (-153) (235) (82)
    (by decide) (by decide) (by decide) (ARow681part1) (by decide)
theorem ARow681 : checkA 681 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (681 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow681part0]
  decide
theorem RRow682part1 : blocks chiPrefix (fun q => (q : Int)) 682 650 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 682 650 35 19 683 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 682 631 683 (by decide)) (by decide)
theorem RRow682part0 : blocks chiPrefix (fun q => (q : Int)) 682 682 1 = (758 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 682 682 1 32 35 (757) (1) (758)
    (by decide) (by decide) (by decide) (RRow682part1) (by decide)
theorem RRow682 : checkR 682 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow682part0]
  decide
theorem ARow682part1 : blocks rTable aTable 682 650 36 = (235 : Int) := by
  exact blocks_piece rTable aTable 682 650 36 18 683 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 682 632 683 (by decide)) (by decide)
theorem ARow682part0 : blocks rTable aTable 682 682 2 = (82 : Int) := by
  exact blocks_piece rTable aTable 682 682 2 32 36 (-153) (235) (82)
    (by decide) (by decide) (by decide) (ARow682part1) (by decide)
theorem ARow682 : checkA 682 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (682 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow682part0]
  decide
theorem RRow683part1 : blocks chiPrefix (fun q => (q : Int)) 683 651 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 683 651 35 19 684 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 683 632 684 (by decide)) (by decide)
theorem RRow683part0 : blocks chiPrefix (fun q => (q : Int)) 683 683 1 = (760 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 683 683 1 32 35 (758) (2) (760)
    (by decide) (by decide) (by decide) (RRow683part1) (by decide)
theorem RRow683 : checkR 683 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow683part0]
  decide
theorem ARow683part1 : blocks rTable aTable 683 651 36 = (237 : Int) := by
  exact blocks_piece rTable aTable 683 651 36 18 684 (237) (0) (237)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 683 633 684 (by decide)) (by decide)
theorem ARow683part0 : blocks rTable aTable 683 683 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 683 683 2 32 36 (-153) (237) (84)
    (by decide) (by decide) (by decide) (ARow683part1) (by decide)
theorem ARow683 : checkA 683 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (683 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow683part0]
  decide
theorem RRow684part1 : blocks chiPrefix (fun q => (q : Int)) 684 652 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 684 652 35 19 685 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 684 633 685 (by decide)) (by decide)
theorem RRow684part0 : blocks chiPrefix (fun q => (q : Int)) 684 684 1 = (766 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 684 684 1 32 35 (762) (4) (766)
    (by decide) (by decide) (by decide) (RRow684part1) (by decide)
theorem RRow684 : checkR 684 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow684part0]
  decide
theorem ARow684part1 : blocks rTable aTable 684 652 37 = (250 : Int) := by
  exact blocks_piece rTable aTable 684 652 37 18 685 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 684 634 685 (by decide)) (by decide)
theorem ARow684part0 : blocks rTable aTable 684 684 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 684 684 2 32 37 (-160) (250) (90)
    (by decide) (by decide) (by decide) (ARow684part1) (by decide)
theorem ARow684 : checkA 684 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (684 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow684part0]
  decide
theorem RRow685part1 : blocks chiPrefix (fun q => (q : Int)) 685 653 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 685 653 35 19 686 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 685 634 686 (by decide)) (by decide)
theorem RRow685part0 : blocks chiPrefix (fun q => (q : Int)) 685 685 1 = (766 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 685 685 1 32 35 (762) (4) (766)
    (by decide) (by decide) (by decide) (RRow685part1) (by decide)
theorem RRow685 : checkR 685 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow685part0]
  decide
theorem ARow685part1 : blocks rTable aTable 685 653 37 = (250 : Int) := by
  exact blocks_piece rTable aTable 685 653 37 18 686 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 685 635 686 (by decide)) (by decide)
theorem ARow685part0 : blocks rTable aTable 685 685 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 685 685 2 32 37 (-160) (250) (90)
    (by decide) (by decide) (by decide) (ARow685part1) (by decide)
theorem ARow685 : checkA 685 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (685 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow685part0]
  decide
theorem RRow686part1 : blocks chiPrefix (fun q => (q : Int)) 686 654 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 686 654 35 19 687 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 686 635 687 (by decide)) (by decide)
theorem RRow686part0 : blocks chiPrefix (fun q => (q : Int)) 686 686 1 = (766 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 686 686 1 32 35 (762) (4) (766)
    (by decide) (by decide) (by decide) (RRow686part1) (by decide)
theorem RRow686 : checkR 686 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow686part0]
  decide
theorem ARow686part1 : blocks rTable aTable 686 654 37 = (250 : Int) := by
  exact blocks_piece rTable aTable 686 654 37 18 687 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 686 636 687 (by decide)) (by decide)
theorem ARow686part0 : blocks rTable aTable 686 686 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 686 686 2 32 37 (-160) (250) (90)
    (by decide) (by decide) (by decide) (ARow686part1) (by decide)
theorem ARow686 : checkA 686 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (686 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow686part0]
  decide
theorem RRow687part1 : blocks chiPrefix (fun q => (q : Int)) 687 655 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 687 655 35 19 688 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 687 636 688 (by decide)) (by decide)
theorem RRow687part0 : blocks chiPrefix (fun q => (q : Int)) 687 687 1 = (766 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 687 687 1 32 35 (764) (2) (766)
    (by decide) (by decide) (by decide) (RRow687part1) (by decide)
theorem RRow687 : checkR 687 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow687part0]
  decide
theorem ARow687part1 : blocks rTable aTable 687 655 37 = (250 : Int) := by
  exact blocks_piece rTable aTable 687 655 37 18 688 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 687 637 688 (by decide)) (by decide)
theorem ARow687part0 : blocks rTable aTable 687 687 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 687 687 2 32 37 (-160) (250) (90)
    (by decide) (by decide) (by decide) (ARow687part1) (by decide)
theorem ARow687 : checkA 687 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (687 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow687part0]
  decide
theorem RRow688part1 : blocks chiPrefix (fun q => (q : Int)) 688 656 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 688 656 35 19 689 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 688 637 689 (by decide)) (by decide)
theorem RRow688part0 : blocks chiPrefix (fun q => (q : Int)) 688 688 1 = (768 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 688 688 1 32 35 (765) (3) (768)
    (by decide) (by decide) (by decide) (RRow688part1) (by decide)
theorem RRow688 : checkR 688 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow688part0]
  decide
theorem ARow688part1 : blocks rTable aTable 688 656 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 688 656 37 18 689 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 688 638 689 (by decide)) (by decide)
theorem ARow688part0 : blocks rTable aTable 688 688 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 688 688 2 32 37 (-160) (252) (92)
    (by decide) (by decide) (by decide) (ARow688part1) (by decide)
theorem ARow688 : checkA 688 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (688 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow688part0]
  decide
theorem RRow689part1 : blocks chiPrefix (fun q => (q : Int)) 689 657 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 689 657 35 19 690 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 689 638 690 (by decide)) (by decide)
theorem RRow689part0 : blocks chiPrefix (fun q => (q : Int)) 689 689 1 = (768 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 689 689 1 32 35 (765) (3) (768)
    (by decide) (by decide) (by decide) (RRow689part1) (by decide)
theorem RRow689 : checkR 689 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow689part0]
  decide
theorem ARow689part1 : blocks rTable aTable 689 657 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 689 657 37 18 690 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 689 639 690 (by decide)) (by decide)
theorem ARow689part0 : blocks rTable aTable 689 689 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 689 689 2 32 37 (-160) (252) (92)
    (by decide) (by decide) (by decide) (ARow689part1) (by decide)
theorem ARow689 : checkA 689 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (689 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow689part0]
  decide
theorem RRow690part1 : blocks chiPrefix (fun q => (q : Int)) 690 658 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 690 658 35 19 691 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 690 639 691 (by decide)) (by decide)
theorem RRow690part0 : blocks chiPrefix (fun q => (q : Int)) 690 690 1 = (768 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 690 690 1 32 35 (764) (4) (768)
    (by decide) (by decide) (by decide) (RRow690part1) (by decide)
theorem RRow690 : checkR 690 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow690part0]
  decide
theorem ARow690part1 : blocks rTable aTable 690 658 37 = (252 : Int) := by
  exact blocks_piece rTable aTable 690 658 37 18 691 (252) (0) (252)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 690 640 691 (by decide)) (by decide)
theorem ARow690part0 : blocks rTable aTable 690 690 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 690 690 2 32 37 (-160) (252) (92)
    (by decide) (by decide) (by decide) (ARow690part1) (by decide)
theorem ARow690 : checkA 690 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (690 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow690part0]
  decide
theorem RRow691part1 : blocks chiPrefix (fun q => (q : Int)) 691 659 35 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 691 659 35 19 692 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 691 640 692 (by decide)) (by decide)
theorem RRow691part0 : blocks chiPrefix (fun q => (q : Int)) 691 691 1 = (770 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 691 691 1 32 35 (765) (5) (770)
    (by decide) (by decide) (by decide) (RRow691part1) (by decide)
theorem RRow691 : checkR 691 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow691part0]
  decide
theorem ARow691part1 : blocks rTable aTable 691 659 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 691 659 37 18 692 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 691 641 692 (by decide)) (by decide)
theorem ARow691part0 : blocks rTable aTable 691 691 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 691 691 2 32 37 (-160) (254) (94)
    (by decide) (by decide) (by decide) (ARow691part1) (by decide)
theorem ARow691 : checkA 691 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (691 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow691part0]
  decide
theorem RRow692part1 : blocks chiPrefix (fun q => (q : Int)) 692 660 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 692 660 35 19 693 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 692 641 693 (by decide)) (by decide)
theorem RRow692part0 : blocks chiPrefix (fun q => (q : Int)) 692 692 1 = (770 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 692 692 1 32 35 (766) (4) (770)
    (by decide) (by decide) (by decide) (RRow692part1) (by decide)
theorem RRow692 : checkR 692 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow692part0]
  decide
theorem ARow692part1 : blocks rTable aTable 692 660 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 692 660 37 18 693 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 692 642 693 (by decide)) (by decide)
theorem ARow692part0 : blocks rTable aTable 692 692 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 692 692 2 32 37 (-160) (254) (94)
    (by decide) (by decide) (by decide) (ARow692part1) (by decide)
theorem ARow692 : checkA 692 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (692 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow692part0]
  decide
theorem RRow693part1 : blocks chiPrefix (fun q => (q : Int)) 693 661 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 693 661 35 19 694 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 693 642 694 (by decide)) (by decide)
theorem RRow693part0 : blocks chiPrefix (fun q => (q : Int)) 693 693 1 = (770 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 693 693 1 32 35 (769) (1) (770)
    (by decide) (by decide) (by decide) (RRow693part1) (by decide)
theorem RRow693 : checkR 693 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow693part0]
  decide
theorem ARow693part1 : blocks rTable aTable 693 661 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 693 661 37 18 694 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 693 643 694 (by decide)) (by decide)
theorem ARow693part0 : blocks rTable aTable 693 693 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 693 693 2 32 37 (-160) (254) (94)
    (by decide) (by decide) (by decide) (ARow693part1) (by decide)
theorem ARow693 : checkA 693 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (693 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow693part0]
  decide
theorem RRow694part1 : blocks chiPrefix (fun q => (q : Int)) 694 662 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 694 662 35 19 695 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 694 643 695 (by decide)) (by decide)
theorem RRow694part0 : blocks chiPrefix (fun q => (q : Int)) 694 694 1 = (772 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 694 694 1 32 35 (770) (2) (772)
    (by decide) (by decide) (by decide) (RRow694part1) (by decide)
theorem RRow694 : checkR 694 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow694part0]
  decide
theorem ARow694part1 : blocks rTable aTable 694 662 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 694 662 37 18 695 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 694 644 695 (by decide)) (by decide)
theorem ARow694part0 : blocks rTable aTable 694 694 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 694 694 2 32 37 (-162) (254) (92)
    (by decide) (by decide) (by decide) (ARow694part1) (by decide)
theorem ARow694 : checkA 694 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (694 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow694part0]
  decide
theorem RRow695part1 : blocks chiPrefix (fun q => (q : Int)) 695 663 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 695 663 35 19 696 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 695 644 696 (by decide)) (by decide)
theorem RRow695part0 : blocks chiPrefix (fun q => (q : Int)) 695 695 1 = (772 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 695 695 1 32 35 (770) (2) (772)
    (by decide) (by decide) (by decide) (RRow695part1) (by decide)
theorem RRow695 : checkR 695 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow695part0]
  decide
theorem ARow695part1 : blocks rTable aTable 695 663 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 695 663 37 18 696 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 695 645 696 (by decide)) (by decide)
theorem ARow695part0 : blocks rTable aTable 695 695 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 695 695 2 32 37 (-162) (254) (92)
    (by decide) (by decide) (by decide) (ARow695part1) (by decide)
theorem ARow695 : checkA 695 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (695 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow695part0]
  decide
theorem RRow696part1 : blocks chiPrefix (fun q => (q : Int)) 696 664 35 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 696 664 35 19 697 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 696 645 697 (by decide)) (by decide)
theorem RRow696part0 : blocks chiPrefix (fun q => (q : Int)) 696 696 1 = (772 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 696 696 1 32 35 (771) (1) (772)
    (by decide) (by decide) (by decide) (RRow696part1) (by decide)
theorem RRow696 : checkR 696 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow696part0]
  decide
theorem ARow696part1 : blocks rTable aTable 696 664 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 696 664 37 18 697 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 696 646 697 (by decide)) (by decide)
theorem ARow696part0 : blocks rTable aTable 696 696 2 = (92 : Int) := by
  exact blocks_piece rTable aTable 696 696 2 32 37 (-162) (254) (92)
    (by decide) (by decide) (by decide) (ARow696part1) (by decide)
theorem ARow696 : checkA 696 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (696 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow696part0]
  decide
theorem RRow697part1 : blocks chiPrefix (fun q => (q : Int)) 697 665 35 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 697 665 35 19 698 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 697 646 698 (by decide)) (by decide)
theorem RRow697part0 : blocks chiPrefix (fun q => (q : Int)) 697 697 1 = (776 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 697 697 1 32 35 (773) (3) (776)
    (by decide) (by decide) (by decide) (RRow697part1) (by decide)
theorem RRow697 : checkR 697 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow697part0]
  decide
theorem ARow697part1 : blocks rTable aTable 697 665 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 697 665 37 18 698 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 697 647 698 (by decide)) (by decide)
theorem ARow697part0 : blocks rTable aTable 697 697 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 697 697 2 32 37 (-166) (254) (88)
    (by decide) (by decide) (by decide) (ARow697part1) (by decide)
theorem ARow697 : checkA 697 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (697 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow697part0]
  decide
theorem RRow698part1 : blocks chiPrefix (fun q => (q : Int)) 698 666 35 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 698 666 35 19 699 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 698 647 699 (by decide)) (by decide)
theorem RRow698part0 : blocks chiPrefix (fun q => (q : Int)) 698 698 1 = (776 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 698 698 1 32 35 (774) (2) (776)
    (by decide) (by decide) (by decide) (RRow698part1) (by decide)
theorem RRow698 : checkR 698 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow698part0]
  decide
theorem ARow698part1 : blocks rTable aTable 698 666 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 698 666 37 18 699 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 698 648 699 (by decide)) (by decide)
theorem ARow698part0 : blocks rTable aTable 698 698 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 698 698 2 32 37 (-166) (254) (88)
    (by decide) (by decide) (by decide) (ARow698part1) (by decide)
theorem ARow698 : checkA 698 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (698 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow698part0]
  decide
theorem RRow699part1 : blocks chiPrefix (fun q => (q : Int)) 699 667 35 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 699 667 35 19 700 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 699 648 700 (by decide)) (by decide)
theorem RRow699part0 : blocks chiPrefix (fun q => (q : Int)) 699 699 1 = (780 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 699 699 1 32 35 (776) (4) (780)
    (by decide) (by decide) (by decide) (RRow699part1) (by decide)
theorem RRow699 : checkR 699 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow699part0]
  decide
theorem ARow699part1 : blocks rTable aTable 699 667 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 699 667 37 18 700 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 699 649 700 (by decide)) (by decide)
theorem ARow699part0 : blocks rTable aTable 699 699 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 699 699 2 32 37 (-170) (254) (84)
    (by decide) (by decide) (by decide) (ARow699part1) (by decide)
theorem ARow699 : checkA 699 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (699 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow699part0]
  decide
theorem RRow700part1 : blocks chiPrefix (fun q => (q : Int)) 700 668 36 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 700 668 36 19 701 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 700 649 701 (by decide)) (by decide)
theorem RRow700part0 : blocks chiPrefix (fun q => (q : Int)) 700 700 1 = (780 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 700 700 1 32 36 (796) (-16) (780)
    (by decide) (by decide) (by decide) (RRow700part1) (by decide)
theorem RRow700 : checkR 700 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow700part0]
  decide
theorem ARow700part1 : blocks rTable aTable 700 668 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 700 668 37 18 701 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 700 650 701 (by decide)) (by decide)
theorem ARow700part0 : blocks rTable aTable 700 700 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 700 700 2 32 37 (-170) (254) (84)
    (by decide) (by decide) (by decide) (ARow700part1) (by decide)
theorem ARow700 : checkA 700 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (700 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow700part0]
  decide
theorem RRow701part1 : blocks chiPrefix (fun q => (q : Int)) 701 669 36 = (-17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 701 669 36 19 702 (-17) (0) (-17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 701 650 702 (by decide)) (by decide)
theorem RRow701part0 : blocks chiPrefix (fun q => (q : Int)) 701 701 1 = (780 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 701 701 1 32 36 (797) (-17) (780)
    (by decide) (by decide) (by decide) (RRow701part1) (by decide)
theorem RRow701 : checkR 701 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow701part0]
  decide
theorem ARow701part1 : blocks rTable aTable 701 669 37 = (254 : Int) := by
  exact blocks_piece rTable aTable 701 669 37 18 702 (254) (0) (254)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 701 651 702 (by decide)) (by decide)
theorem ARow701part0 : blocks rTable aTable 701 701 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 701 701 2 32 37 (-170) (254) (84)
    (by decide) (by decide) (by decide) (ARow701part1) (by decide)
theorem ARow701 : checkA 701 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (701 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow701part0]
  decide
theorem RRow702part1 : blocks chiPrefix (fun q => (q : Int)) 702 670 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 702 670 34 20 703 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 702 650 703 (by decide)) (by decide)
theorem RRow702part0 : blocks chiPrefix (fun q => (q : Int)) 702 702 1 = (780 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 702 702 1 32 34 (780) (0) (780)
    (by decide) (by decide) (by decide) (RRow702part1) (by decide)
theorem RRow702 : checkR 702 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow702part0]
  decide
theorem ARow702part1 : blocks rTable aTable 702 670 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 702 670 36 19 703 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 702 651 703 (by decide)) (by decide)
theorem ARow702part0 : blocks rTable aTable 702 702 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 702 702 2 32 36 (-149) (233) (84)
    (by decide) (by decide) (by decide) (ARow702part1) (by decide)
theorem ARow702 : checkA 702 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (702 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow702part0]
  decide
theorem RRow703part1 : blocks chiPrefix (fun q => (q : Int)) 703 671 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 703 671 34 20 704 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 703 651 704 (by decide)) (by decide)
theorem RRow703part0 : blocks chiPrefix (fun q => (q : Int)) 703 703 1 = (780 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 703 703 1 32 34 (782) (-2) (780)
    (by decide) (by decide) (by decide) (RRow703part1) (by decide)
theorem RRow703 : checkR 703 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow703part0]
  decide
theorem ARow703part1 : blocks rTable aTable 703 671 36 = (233 : Int) := by
  exact blocks_piece rTable aTable 703 671 36 19 704 (233) (0) (233)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 703 652 704 (by decide)) (by decide)
theorem ARow703part0 : blocks rTable aTable 703 703 2 = (84 : Int) := by
  exact blocks_piece rTable aTable 703 703 2 32 36 (-149) (233) (84)
    (by decide) (by decide) (by decide) (ARow703part1) (by decide)
theorem ARow703 : checkA 703 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (703 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow703part0]
  decide
theorem RLow21single0 : (List.range' 672 1).all checkR = true := by
  change (checkR 672 && true) = true
  simp only [RRow672, Bool.true_and]
theorem RLow21prefix0 : (List.range' 672 1).all checkR = true := by
  exact RLow21single0
theorem RLow21single1 : (List.range' 673 1).all checkR = true := by
  change (checkR 673 && true) = true
  simp only [RRow673, Bool.true_and]
theorem RLow21prefix1 : (List.range' 672 2).all checkR = true := by
  exact range_all_combine checkR 672 1 1 RLow21prefix0 RLow21single1
theorem RLow21single2 : (List.range' 674 1).all checkR = true := by
  change (checkR 674 && true) = true
  simp only [RRow674, Bool.true_and]
theorem RLow21prefix2 : (List.range' 672 3).all checkR = true := by
  exact range_all_combine checkR 672 2 1 RLow21prefix1 RLow21single2
theorem RLow21single3 : (List.range' 675 1).all checkR = true := by
  change (checkR 675 && true) = true
  simp only [RRow675, Bool.true_and]
theorem RLow21prefix3 : (List.range' 672 4).all checkR = true := by
  exact range_all_combine checkR 672 3 1 RLow21prefix2 RLow21single3
theorem RLow21single4 : (List.range' 676 1).all checkR = true := by
  change (checkR 676 && true) = true
  simp only [RRow676, Bool.true_and]
theorem RLow21prefix4 : (List.range' 672 5).all checkR = true := by
  exact range_all_combine checkR 672 4 1 RLow21prefix3 RLow21single4
theorem RLow21single5 : (List.range' 677 1).all checkR = true := by
  change (checkR 677 && true) = true
  simp only [RRow677, Bool.true_and]
theorem RLow21prefix5 : (List.range' 672 6).all checkR = true := by
  exact range_all_combine checkR 672 5 1 RLow21prefix4 RLow21single5
theorem RLow21single6 : (List.range' 678 1).all checkR = true := by
  change (checkR 678 && true) = true
  simp only [RRow678, Bool.true_and]
theorem RLow21prefix6 : (List.range' 672 7).all checkR = true := by
  exact range_all_combine checkR 672 6 1 RLow21prefix5 RLow21single6
theorem RLow21single7 : (List.range' 679 1).all checkR = true := by
  change (checkR 679 && true) = true
  simp only [RRow679, Bool.true_and]
theorem RLow21prefix7 : (List.range' 672 8).all checkR = true := by
  exact range_all_combine checkR 672 7 1 RLow21prefix6 RLow21single7
theorem RLow21single8 : (List.range' 680 1).all checkR = true := by
  change (checkR 680 && true) = true
  simp only [RRow680, Bool.true_and]
theorem RLow21prefix8 : (List.range' 672 9).all checkR = true := by
  exact range_all_combine checkR 672 8 1 RLow21prefix7 RLow21single8
theorem RLow21single9 : (List.range' 681 1).all checkR = true := by
  change (checkR 681 && true) = true
  simp only [RRow681, Bool.true_and]
theorem RLow21prefix9 : (List.range' 672 10).all checkR = true := by
  exact range_all_combine checkR 672 9 1 RLow21prefix8 RLow21single9
theorem RLow21single10 : (List.range' 682 1).all checkR = true := by
  change (checkR 682 && true) = true
  simp only [RRow682, Bool.true_and]
theorem RLow21prefix10 : (List.range' 672 11).all checkR = true := by
  exact range_all_combine checkR 672 10 1 RLow21prefix9 RLow21single10
theorem RLow21single11 : (List.range' 683 1).all checkR = true := by
  change (checkR 683 && true) = true
  simp only [RRow683, Bool.true_and]
theorem RLow21prefix11 : (List.range' 672 12).all checkR = true := by
  exact range_all_combine checkR 672 11 1 RLow21prefix10 RLow21single11
theorem RLow21single12 : (List.range' 684 1).all checkR = true := by
  change (checkR 684 && true) = true
  simp only [RRow684, Bool.true_and]
theorem RLow21prefix12 : (List.range' 672 13).all checkR = true := by
  exact range_all_combine checkR 672 12 1 RLow21prefix11 RLow21single12
theorem RLow21single13 : (List.range' 685 1).all checkR = true := by
  change (checkR 685 && true) = true
  simp only [RRow685, Bool.true_and]
theorem RLow21prefix13 : (List.range' 672 14).all checkR = true := by
  exact range_all_combine checkR 672 13 1 RLow21prefix12 RLow21single13
theorem RLow21single14 : (List.range' 686 1).all checkR = true := by
  change (checkR 686 && true) = true
  simp only [RRow686, Bool.true_and]
theorem RLow21prefix14 : (List.range' 672 15).all checkR = true := by
  exact range_all_combine checkR 672 14 1 RLow21prefix13 RLow21single14
theorem RLow21single15 : (List.range' 687 1).all checkR = true := by
  change (checkR 687 && true) = true
  simp only [RRow687, Bool.true_and]
theorem RLow21prefix15 : (List.range' 672 16).all checkR = true := by
  exact range_all_combine checkR 672 15 1 RLow21prefix14 RLow21single15
theorem RLow21single16 : (List.range' 688 1).all checkR = true := by
  change (checkR 688 && true) = true
  simp only [RRow688, Bool.true_and]
theorem RLow21prefix16 : (List.range' 672 17).all checkR = true := by
  exact range_all_combine checkR 672 16 1 RLow21prefix15 RLow21single16
theorem RLow21single17 : (List.range' 689 1).all checkR = true := by
  change (checkR 689 && true) = true
  simp only [RRow689, Bool.true_and]
theorem RLow21prefix17 : (List.range' 672 18).all checkR = true := by
  exact range_all_combine checkR 672 17 1 RLow21prefix16 RLow21single17
theorem RLow21single18 : (List.range' 690 1).all checkR = true := by
  change (checkR 690 && true) = true
  simp only [RRow690, Bool.true_and]
theorem RLow21prefix18 : (List.range' 672 19).all checkR = true := by
  exact range_all_combine checkR 672 18 1 RLow21prefix17 RLow21single18
theorem RLow21single19 : (List.range' 691 1).all checkR = true := by
  change (checkR 691 && true) = true
  simp only [RRow691, Bool.true_and]
theorem RLow21prefix19 : (List.range' 672 20).all checkR = true := by
  exact range_all_combine checkR 672 19 1 RLow21prefix18 RLow21single19
theorem RLow21single20 : (List.range' 692 1).all checkR = true := by
  change (checkR 692 && true) = true
  simp only [RRow692, Bool.true_and]
theorem RLow21prefix20 : (List.range' 672 21).all checkR = true := by
  exact range_all_combine checkR 672 20 1 RLow21prefix19 RLow21single20
theorem RLow21single21 : (List.range' 693 1).all checkR = true := by
  change (checkR 693 && true) = true
  simp only [RRow693, Bool.true_and]
theorem RLow21prefix21 : (List.range' 672 22).all checkR = true := by
  exact range_all_combine checkR 672 21 1 RLow21prefix20 RLow21single21
theorem RLow21single22 : (List.range' 694 1).all checkR = true := by
  change (checkR 694 && true) = true
  simp only [RRow694, Bool.true_and]
theorem RLow21prefix22 : (List.range' 672 23).all checkR = true := by
  exact range_all_combine checkR 672 22 1 RLow21prefix21 RLow21single22
theorem RLow21single23 : (List.range' 695 1).all checkR = true := by
  change (checkR 695 && true) = true
  simp only [RRow695, Bool.true_and]
theorem RLow21prefix23 : (List.range' 672 24).all checkR = true := by
  exact range_all_combine checkR 672 23 1 RLow21prefix22 RLow21single23
theorem RLow21single24 : (List.range' 696 1).all checkR = true := by
  change (checkR 696 && true) = true
  simp only [RRow696, Bool.true_and]
theorem RLow21prefix24 : (List.range' 672 25).all checkR = true := by
  exact range_all_combine checkR 672 24 1 RLow21prefix23 RLow21single24
theorem RLow21single25 : (List.range' 697 1).all checkR = true := by
  change (checkR 697 && true) = true
  simp only [RRow697, Bool.true_and]
theorem RLow21prefix25 : (List.range' 672 26).all checkR = true := by
  exact range_all_combine checkR 672 25 1 RLow21prefix24 RLow21single25
theorem RLow21single26 : (List.range' 698 1).all checkR = true := by
  change (checkR 698 && true) = true
  simp only [RRow698, Bool.true_and]
theorem RLow21prefix26 : (List.range' 672 27).all checkR = true := by
  exact range_all_combine checkR 672 26 1 RLow21prefix25 RLow21single26
theorem RLow21single27 : (List.range' 699 1).all checkR = true := by
  change (checkR 699 && true) = true
  simp only [RRow699, Bool.true_and]
theorem RLow21prefix27 : (List.range' 672 28).all checkR = true := by
  exact range_all_combine checkR 672 27 1 RLow21prefix26 RLow21single27
theorem RLow21single28 : (List.range' 700 1).all checkR = true := by
  change (checkR 700 && true) = true
  simp only [RRow700, Bool.true_and]
theorem RLow21prefix28 : (List.range' 672 29).all checkR = true := by
  exact range_all_combine checkR 672 28 1 RLow21prefix27 RLow21single28
theorem RLow21single29 : (List.range' 701 1).all checkR = true := by
  change (checkR 701 && true) = true
  simp only [RRow701, Bool.true_and]
theorem RLow21prefix29 : (List.range' 672 30).all checkR = true := by
  exact range_all_combine checkR 672 29 1 RLow21prefix28 RLow21single29
theorem RLow21single30 : (List.range' 702 1).all checkR = true := by
  change (checkR 702 && true) = true
  simp only [RRow702, Bool.true_and]
theorem RLow21prefix30 : (List.range' 672 31).all checkR = true := by
  exact range_all_combine checkR 672 30 1 RLow21prefix29 RLow21single30
theorem RLow21single31 : (List.range' 703 1).all checkR = true := by
  change (checkR 703 && true) = true
  simp only [RRow703, Bool.true_and]
theorem RLow21prefix31 : (List.range' 672 32).all checkR = true := by
  exact range_all_combine checkR 672 31 1 RLow21prefix30 RLow21single31
theorem RLow21 : (List.range' 672 32).all checkR = true := RLow21prefix31
theorem ALow21single0 : (List.range' 672 1).all checkA = true := by
  change (checkA 672 && true) = true
  simp only [ARow672, Bool.true_and]
theorem ALow21prefix0 : (List.range' 672 1).all checkA = true := by
  exact ALow21single0
theorem ALow21single1 : (List.range' 673 1).all checkA = true := by
  change (checkA 673 && true) = true
  simp only [ARow673, Bool.true_and]
theorem ALow21prefix1 : (List.range' 672 2).all checkA = true := by
  exact range_all_combine checkA 672 1 1 ALow21prefix0 ALow21single1
theorem ALow21single2 : (List.range' 674 1).all checkA = true := by
  change (checkA 674 && true) = true
  simp only [ARow674, Bool.true_and]
theorem ALow21prefix2 : (List.range' 672 3).all checkA = true := by
  exact range_all_combine checkA 672 2 1 ALow21prefix1 ALow21single2
theorem ALow21single3 : (List.range' 675 1).all checkA = true := by
  change (checkA 675 && true) = true
  simp only [ARow675, Bool.true_and]
theorem ALow21prefix3 : (List.range' 672 4).all checkA = true := by
  exact range_all_combine checkA 672 3 1 ALow21prefix2 ALow21single3
theorem ALow21single4 : (List.range' 676 1).all checkA = true := by
  change (checkA 676 && true) = true
  simp only [ARow676, Bool.true_and]
theorem ALow21prefix4 : (List.range' 672 5).all checkA = true := by
  exact range_all_combine checkA 672 4 1 ALow21prefix3 ALow21single4
theorem ALow21single5 : (List.range' 677 1).all checkA = true := by
  change (checkA 677 && true) = true
  simp only [ARow677, Bool.true_and]
theorem ALow21prefix5 : (List.range' 672 6).all checkA = true := by
  exact range_all_combine checkA 672 5 1 ALow21prefix4 ALow21single5
theorem ALow21single6 : (List.range' 678 1).all checkA = true := by
  change (checkA 678 && true) = true
  simp only [ARow678, Bool.true_and]
theorem ALow21prefix6 : (List.range' 672 7).all checkA = true := by
  exact range_all_combine checkA 672 6 1 ALow21prefix5 ALow21single6
theorem ALow21single7 : (List.range' 679 1).all checkA = true := by
  change (checkA 679 && true) = true
  simp only [ARow679, Bool.true_and]
theorem ALow21prefix7 : (List.range' 672 8).all checkA = true := by
  exact range_all_combine checkA 672 7 1 ALow21prefix6 ALow21single7
theorem ALow21single8 : (List.range' 680 1).all checkA = true := by
  change (checkA 680 && true) = true
  simp only [ARow680, Bool.true_and]
theorem ALow21prefix8 : (List.range' 672 9).all checkA = true := by
  exact range_all_combine checkA 672 8 1 ALow21prefix7 ALow21single8
theorem ALow21single9 : (List.range' 681 1).all checkA = true := by
  change (checkA 681 && true) = true
  simp only [ARow681, Bool.true_and]
theorem ALow21prefix9 : (List.range' 672 10).all checkA = true := by
  exact range_all_combine checkA 672 9 1 ALow21prefix8 ALow21single9
theorem ALow21single10 : (List.range' 682 1).all checkA = true := by
  change (checkA 682 && true) = true
  simp only [ARow682, Bool.true_and]
theorem ALow21prefix10 : (List.range' 672 11).all checkA = true := by
  exact range_all_combine checkA 672 10 1 ALow21prefix9 ALow21single10
theorem ALow21single11 : (List.range' 683 1).all checkA = true := by
  change (checkA 683 && true) = true
  simp only [ARow683, Bool.true_and]
theorem ALow21prefix11 : (List.range' 672 12).all checkA = true := by
  exact range_all_combine checkA 672 11 1 ALow21prefix10 ALow21single11
theorem ALow21single12 : (List.range' 684 1).all checkA = true := by
  change (checkA 684 && true) = true
  simp only [ARow684, Bool.true_and]
theorem ALow21prefix12 : (List.range' 672 13).all checkA = true := by
  exact range_all_combine checkA 672 12 1 ALow21prefix11 ALow21single12
theorem ALow21single13 : (List.range' 685 1).all checkA = true := by
  change (checkA 685 && true) = true
  simp only [ARow685, Bool.true_and]
theorem ALow21prefix13 : (List.range' 672 14).all checkA = true := by
  exact range_all_combine checkA 672 13 1 ALow21prefix12 ALow21single13
theorem ALow21single14 : (List.range' 686 1).all checkA = true := by
  change (checkA 686 && true) = true
  simp only [ARow686, Bool.true_and]
theorem ALow21prefix14 : (List.range' 672 15).all checkA = true := by
  exact range_all_combine checkA 672 14 1 ALow21prefix13 ALow21single14
theorem ALow21single15 : (List.range' 687 1).all checkA = true := by
  change (checkA 687 && true) = true
  simp only [ARow687, Bool.true_and]
theorem ALow21prefix15 : (List.range' 672 16).all checkA = true := by
  exact range_all_combine checkA 672 15 1 ALow21prefix14 ALow21single15
theorem ALow21single16 : (List.range' 688 1).all checkA = true := by
  change (checkA 688 && true) = true
  simp only [ARow688, Bool.true_and]
theorem ALow21prefix16 : (List.range' 672 17).all checkA = true := by
  exact range_all_combine checkA 672 16 1 ALow21prefix15 ALow21single16
theorem ALow21single17 : (List.range' 689 1).all checkA = true := by
  change (checkA 689 && true) = true
  simp only [ARow689, Bool.true_and]
theorem ALow21prefix17 : (List.range' 672 18).all checkA = true := by
  exact range_all_combine checkA 672 17 1 ALow21prefix16 ALow21single17
theorem ALow21single18 : (List.range' 690 1).all checkA = true := by
  change (checkA 690 && true) = true
  simp only [ARow690, Bool.true_and]
theorem ALow21prefix18 : (List.range' 672 19).all checkA = true := by
  exact range_all_combine checkA 672 18 1 ALow21prefix17 ALow21single18
theorem ALow21single19 : (List.range' 691 1).all checkA = true := by
  change (checkA 691 && true) = true
  simp only [ARow691, Bool.true_and]
theorem ALow21prefix19 : (List.range' 672 20).all checkA = true := by
  exact range_all_combine checkA 672 19 1 ALow21prefix18 ALow21single19
theorem ALow21single20 : (List.range' 692 1).all checkA = true := by
  change (checkA 692 && true) = true
  simp only [ARow692, Bool.true_and]
theorem ALow21prefix20 : (List.range' 672 21).all checkA = true := by
  exact range_all_combine checkA 672 20 1 ALow21prefix19 ALow21single20
theorem ALow21single21 : (List.range' 693 1).all checkA = true := by
  change (checkA 693 && true) = true
  simp only [ARow693, Bool.true_and]
theorem ALow21prefix21 : (List.range' 672 22).all checkA = true := by
  exact range_all_combine checkA 672 21 1 ALow21prefix20 ALow21single21
theorem ALow21single22 : (List.range' 694 1).all checkA = true := by
  change (checkA 694 && true) = true
  simp only [ARow694, Bool.true_and]
theorem ALow21prefix22 : (List.range' 672 23).all checkA = true := by
  exact range_all_combine checkA 672 22 1 ALow21prefix21 ALow21single22
theorem ALow21single23 : (List.range' 695 1).all checkA = true := by
  change (checkA 695 && true) = true
  simp only [ARow695, Bool.true_and]
theorem ALow21prefix23 : (List.range' 672 24).all checkA = true := by
  exact range_all_combine checkA 672 23 1 ALow21prefix22 ALow21single23
theorem ALow21single24 : (List.range' 696 1).all checkA = true := by
  change (checkA 696 && true) = true
  simp only [ARow696, Bool.true_and]
theorem ALow21prefix24 : (List.range' 672 25).all checkA = true := by
  exact range_all_combine checkA 672 24 1 ALow21prefix23 ALow21single24
theorem ALow21single25 : (List.range' 697 1).all checkA = true := by
  change (checkA 697 && true) = true
  simp only [ARow697, Bool.true_and]
theorem ALow21prefix25 : (List.range' 672 26).all checkA = true := by
  exact range_all_combine checkA 672 25 1 ALow21prefix24 ALow21single25
theorem ALow21single26 : (List.range' 698 1).all checkA = true := by
  change (checkA 698 && true) = true
  simp only [ARow698, Bool.true_and]
theorem ALow21prefix26 : (List.range' 672 27).all checkA = true := by
  exact range_all_combine checkA 672 26 1 ALow21prefix25 ALow21single26
theorem ALow21single27 : (List.range' 699 1).all checkA = true := by
  change (checkA 699 && true) = true
  simp only [ARow699, Bool.true_and]
theorem ALow21prefix27 : (List.range' 672 28).all checkA = true := by
  exact range_all_combine checkA 672 27 1 ALow21prefix26 ALow21single27
theorem ALow21single28 : (List.range' 700 1).all checkA = true := by
  change (checkA 700 && true) = true
  simp only [ARow700, Bool.true_and]
theorem ALow21prefix28 : (List.range' 672 29).all checkA = true := by
  exact range_all_combine checkA 672 28 1 ALow21prefix27 ALow21single28
theorem ALow21single29 : (List.range' 701 1).all checkA = true := by
  change (checkA 701 && true) = true
  simp only [ARow701, Bool.true_and]
theorem ALow21prefix29 : (List.range' 672 30).all checkA = true := by
  exact range_all_combine checkA 672 29 1 ALow21prefix28 ALow21single29
theorem ALow21single30 : (List.range' 702 1).all checkA = true := by
  change (checkA 702 && true) = true
  simp only [ARow702, Bool.true_and]
theorem ALow21prefix30 : (List.range' 672 31).all checkA = true := by
  exact range_all_combine checkA 672 30 1 ALow21prefix29 ALow21single30
theorem ALow21single31 : (List.range' 703 1).all checkA = true := by
  change (checkA 703 && true) = true
  simp only [ARow703, Bool.true_and]
theorem ALow21prefix31 : (List.range' 672 32).all checkA = true := by
  exact range_all_combine checkA 672 31 1 ALow21prefix30 ALow21single31
theorem ALow21 : (List.range' 672 32).all checkA = true := ALow21prefix31
end SunIdealNumeric

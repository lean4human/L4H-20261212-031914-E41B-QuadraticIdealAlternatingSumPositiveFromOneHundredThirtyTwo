import IdealNumericParts
namespace SunIdealNumeric
theorem RRow901part1 : blocks chiPrefix (fun q => (q : Int)) 901 869 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 901 869 33 27 902 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 901 842 902 (by decide)) (by decide)
theorem RRow901part0 : blocks chiPrefix (fun q => (q : Int)) 901 901 1 = (999 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 901 901 1 32 33 (973) (26) (999)
    (by decide) (by decide) (by decide) (RRow901part1) (by decide)
theorem RRow901 : checkR 901 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow901part0]
  decide
theorem ARow901part1 : blocks rTable aTable 901 869 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 901 869 34 26 902 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 901 843 902 (by decide)) (by decide)
theorem ARow901part0 : blocks rTable aTable 901 901 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 901 901 2 32 34 (-185) (238) (53)
    (by decide) (by decide) (by decide) (ARow901part1) (by decide)
theorem ARow901 : checkA 901 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (901 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow901part0]
  decide
theorem RRow900part1 : blocks chiPrefix (fun q => (q : Int)) 900 868 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 900 868 33 27 901 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 900 841 901 (by decide)) (by decide)
theorem RRow900part0 : blocks chiPrefix (fun q => (q : Int)) 900 900 1 = (999 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 900 900 1 32 33 (971) (28) (999)
    (by decide) (by decide) (by decide) (RRow900part1) (by decide)
theorem RRow900 : checkR 900 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow900part0]
  decide
theorem ARow900part1 : blocks rTable aTable 900 868 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 900 868 34 26 901 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 900 842 901 (by decide)) (by decide)
theorem ARow900part0 : blocks rTable aTable 900 900 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 900 900 2 32 34 (-185) (238) (53)
    (by decide) (by decide) (by decide) (ARow900part1) (by decide)
theorem ARow900 : checkA 900 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (900 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow900part0]
  decide
theorem RRow898part1 : blocks chiPrefix (fun q => (q : Int)) 898 866 34 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 898 866 34 26 899 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 898 840 899 (by decide)) (by decide)
theorem RRow898part0 : blocks chiPrefix (fun q => (q : Int)) 898 898 1 = (996 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 898 898 1 32 34 (997) (-1) (996)
    (by decide) (by decide) (by decide) (RRow898part1) (by decide)
theorem RRow898 : checkR 898 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow898part0]
  decide
theorem ARow898part1 : blocks rTable aTable 898 866 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 898 866 35 25 899 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 898 841 899 (by decide)) (by decide)
theorem ARow898part0 : blocks rTable aTable 898 898 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 898 898 2 32 35 (-200) (250) (50)
    (by decide) (by decide) (by decide) (ARow898part1) (by decide)
theorem ARow898 : checkA 898 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (898 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow898part0]
  decide
theorem RRow897part1 : blocks chiPrefix (fun q => (q : Int)) 897 865 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 897 865 34 26 898 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 897 839 898 (by decide)) (by decide)
theorem RRow897part0 : blocks chiPrefix (fun q => (q : Int)) 897 897 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 897 897 1 32 34 (996) (-2) (994)
    (by decide) (by decide) (by decide) (RRow897part1) (by decide)
theorem RRow897 : checkR 897 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow897part0]
  decide
theorem ARow897part1 : blocks rTable aTable 897 865 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 897 865 35 25 898 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 897 840 898 (by decide)) (by decide)
theorem ARow897part0 : blocks rTable aTable 897 897 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 897 897 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow897part1) (by decide)
theorem ARow897 : checkA 897 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (897 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow897part0]
  decide
theorem RRow896part1 : blocks chiPrefix (fun q => (q : Int)) 896 864 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 896 864 34 26 897 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 896 838 897 (by decide)) (by decide)
theorem RRow896part0 : blocks chiPrefix (fun q => (q : Int)) 896 896 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 896 896 1 32 34 (996) (-2) (994)
    (by decide) (by decide) (by decide) (RRow896part1) (by decide)
theorem RRow896 : checkR 896 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow896part0]
  decide
theorem ARow896part1 : blocks rTable aTable 896 864 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 896 864 35 25 897 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 896 839 897 (by decide)) (by decide)
theorem ARow896part0 : blocks rTable aTable 896 896 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 896 896 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow896part1) (by decide)
theorem ARow896 : checkA 896 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (896 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow896part0]
  decide
theorem RRow895part1 : blocks chiPrefix (fun q => (q : Int)) 895 863 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 895 863 34 26 896 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 895 837 896 (by decide)) (by decide)
theorem RRow895part0 : blocks chiPrefix (fun q => (q : Int)) 895 895 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 895 895 1 32 34 (996) (-2) (994)
    (by decide) (by decide) (by decide) (RRow895part1) (by decide)
theorem RRow895 : checkR 895 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow895part0]
  decide
theorem ARow895part1 : blocks rTable aTable 895 863 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 895 863 35 25 896 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 895 838 896 (by decide)) (by decide)
theorem ARow895part0 : blocks rTable aTable 895 895 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 895 895 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow895part1) (by decide)
theorem ARow895 : checkA 895 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (895 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow895part0]
  decide
theorem RRow894part1 : blocks chiPrefix (fun q => (q : Int)) 894 862 34 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 894 862 34 26 895 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 894 836 895 (by decide)) (by decide)
theorem RRow894part0 : blocks chiPrefix (fun q => (q : Int)) 894 894 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 894 894 1 32 34 (996) (-2) (994)
    (by decide) (by decide) (by decide) (RRow894part1) (by decide)
theorem RRow894 : checkR 894 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow894part0]
  decide
theorem ARow894part1 : blocks rTable aTable 894 862 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 894 862 35 25 895 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 894 837 895 (by decide)) (by decide)
theorem ARow894part0 : blocks rTable aTable 894 894 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 894 894 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow894part1) (by decide)
theorem ARow894 : checkA 894 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (894 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow894part0]
  decide
theorem RRow893part1 : blocks chiPrefix (fun q => (q : Int)) 893 861 34 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 893 861 34 26 894 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 893 835 894 (by decide)) (by decide)
theorem RRow893part0 : blocks chiPrefix (fun q => (q : Int)) 893 893 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 893 893 1 32 34 (994) (0) (994)
    (by decide) (by decide) (by decide) (RRow893part1) (by decide)
theorem RRow893 : checkR 893 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow893part0]
  decide
theorem ARow893part1 : blocks rTable aTable 893 861 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 893 861 35 25 894 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 893 836 894 (by decide)) (by decide)
theorem ARow893part0 : blocks rTable aTable 893 893 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 893 893 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow893part1) (by decide)
theorem ARow893 : checkA 893 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (893 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow893part0]
  decide
theorem RRow892part1 : blocks chiPrefix (fun q => (q : Int)) 892 860 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 892 860 34 26 893 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 892 834 893 (by decide)) (by decide)
theorem RRow892part0 : blocks chiPrefix (fun q => (q : Int)) 892 892 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 892 892 1 32 34 (992) (2) (994)
    (by decide) (by decide) (by decide) (RRow892part1) (by decide)
theorem RRow892 : checkR 892 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow892part0]
  decide
theorem ARow892part1 : blocks rTable aTable 892 860 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 892 860 35 25 893 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 892 835 893 (by decide)) (by decide)
theorem ARow892part0 : blocks rTable aTable 892 892 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 892 892 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow892part1) (by decide)
theorem ARow892 : checkA 892 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (892 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow892part0]
  decide
theorem RRow891part1 : blocks chiPrefix (fun q => (q : Int)) 891 859 34 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 891 859 34 26 892 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 891 833 892 (by decide)) (by decide)
theorem RRow891part0 : blocks chiPrefix (fun q => (q : Int)) 891 891 1 = (994 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 891 891 1 32 34 (991) (3) (994)
    (by decide) (by decide) (by decide) (RRow891part1) (by decide)
theorem RRow891 : checkR 891 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow891part0]
  decide
theorem ARow891part1 : blocks rTable aTable 891 859 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 891 859 35 25 892 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 891 834 892 (by decide)) (by decide)
theorem ARow891part0 : blocks rTable aTable 891 891 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 891 891 2 32 35 (-198) (250) (52)
    (by decide) (by decide) (by decide) (ARow891part1) (by decide)
theorem ARow891 : checkA 891 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (891 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow891part0]
  decide
theorem RRow890part1 : blocks chiPrefix (fun q => (q : Int)) 890 858 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 890 858 33 26 891 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 890 832 891 (by decide)) (by decide)
theorem RRow890part0 : blocks chiPrefix (fun q => (q : Int)) 890 890 1 = (984 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 890 890 1 32 33 (959) (25) (984)
    (by decide) (by decide) (by decide) (RRow890part1) (by decide)
theorem RRow890 : checkR 890 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow890part0]
  decide
theorem ARow890part1 : blocks rTable aTable 890 858 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 890 858 35 25 891 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 890 833 891 (by decide)) (by decide)
theorem ARow890part0 : blocks rTable aTable 890 890 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 890 890 2 32 35 (-206) (248) (42)
    (by decide) (by decide) (by decide) (ARow890part1) (by decide)
theorem ARow890 : checkA 890 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (890 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow890part0]
  decide
theorem RRow889part1 : blocks chiPrefix (fun q => (q : Int)) 889 857 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 889 857 33 26 890 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 889 831 890 (by decide)) (by decide)
theorem RRow889part0 : blocks chiPrefix (fun q => (q : Int)) 889 889 1 = (984 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 889 889 1 32 33 (959) (25) (984)
    (by decide) (by decide) (by decide) (RRow889part1) (by decide)
theorem RRow889 : checkR 889 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow889part0]
  decide
theorem ARow889part1 : blocks rTable aTable 889 857 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 889 857 35 25 890 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 889 832 890 (by decide)) (by decide)
theorem ARow889part0 : blocks rTable aTable 889 889 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 889 889 2 32 35 (-206) (248) (42)
    (by decide) (by decide) (by decide) (ARow889part1) (by decide)
theorem ARow889 : checkA 889 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (889 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow889part0]
  decide
theorem RRow888part1 : blocks chiPrefix (fun q => (q : Int)) 888 856 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 888 856 33 26 889 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 888 830 889 (by decide)) (by decide)
theorem RRow888part0 : blocks chiPrefix (fun q => (q : Int)) 888 888 1 = (984 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 888 888 1 32 33 (959) (25) (984)
    (by decide) (by decide) (by decide) (RRow888part1) (by decide)
theorem RRow888 : checkR 888 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow888part0]
  decide
theorem ARow888part1 : blocks rTable aTable 888 856 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 888 856 35 25 889 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 888 831 889 (by decide)) (by decide)
theorem ARow888part0 : blocks rTable aTable 888 888 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 888 888 2 32 35 (-206) (248) (42)
    (by decide) (by decide) (by decide) (ARow888part1) (by decide)
theorem ARow888 : checkA 888 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (888 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow888part0]
  decide
theorem RRow887part1 : blocks chiPrefix (fun q => (q : Int)) 887 855 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 887 855 33 26 888 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 887 829 888 (by decide)) (by decide)
theorem RRow887part0 : blocks chiPrefix (fun q => (q : Int)) 887 887 1 = (984 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 887 887 1 32 33 (957) (27) (984)
    (by decide) (by decide) (by decide) (RRow887part1) (by decide)
theorem RRow887 : checkR 887 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow887part0]
  decide
theorem ARow887part1 : blocks rTable aTable 887 855 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 887 855 35 25 888 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 887 830 888 (by decide)) (by decide)
theorem ARow887part0 : blocks rTable aTable 887 887 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 887 887 2 32 35 (-206) (248) (42)
    (by decide) (by decide) (by decide) (ARow887part1) (by decide)
theorem ARow887 : checkA 887 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (887 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow887part0]
  decide
theorem RRow886part1 : blocks chiPrefix (fun q => (q : Int)) 886 854 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 886 854 33 26 887 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 886 828 887 (by decide)) (by decide)
theorem RRow886part0 : blocks chiPrefix (fun q => (q : Int)) 886 886 1 = (984 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 886 886 1 32 33 (956) (28) (984)
    (by decide) (by decide) (by decide) (RRow886part1) (by decide)
theorem RRow886 : checkR 886 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow886part0]
  decide
theorem ARow886part1 : blocks rTable aTable 886 854 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 886 854 35 25 887 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 886 829 887 (by decide)) (by decide)
theorem ARow886part0 : blocks rTable aTable 886 886 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 886 886 2 32 35 (-206) (248) (42)
    (by decide) (by decide) (by decide) (ARow886part1) (by decide)
theorem ARow886 : checkA 886 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (886 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow886part0]
  decide
theorem RRow885part1 : blocks chiPrefix (fun q => (q : Int)) 885 853 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 885 853 33 26 886 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 885 827 886 (by decide)) (by decide)
theorem RRow885part0 : blocks chiPrefix (fun q => (q : Int)) 885 885 1 = (982 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 885 885 1 32 33 (955) (27) (982)
    (by decide) (by decide) (by decide) (RRow885part1) (by decide)
theorem RRow885 : checkR 885 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow885part0]
  decide
theorem ARow885part1 : blocks rTable aTable 885 853 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 885 853 35 25 886 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 885 828 886 (by decide)) (by decide)
theorem ARow885part0 : blocks rTable aTable 885 885 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 885 885 2 32 35 (-204) (248) (44)
    (by decide) (by decide) (by decide) (ARow885part1) (by decide)
theorem ARow885 : checkA 885 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (885 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow885part0]
  decide
theorem RHigh54single0 : (List.range' 865 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 901 && true) = true
  simp only [RRow901, Bool.true_and]
theorem RHigh54prefix0 : (List.range' 865 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh54single0
theorem RHigh54single1 : (List.range' 866 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 900 && true) = true
  simp only [RRow900, Bool.true_and]
theorem RHigh54prefix1 : (List.range' 865 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 1 1 RHigh54prefix0 RHigh54single1
theorem RHigh54single2 : (List.range' 867 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 898 && true) = true
  simp only [RRow898, Bool.true_and]
theorem RHigh54prefix2 : (List.range' 865 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 2 1 RHigh54prefix1 RHigh54single2
theorem RHigh54single3 : (List.range' 868 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 897 && true) = true
  simp only [RRow897, Bool.true_and]
theorem RHigh54prefix3 : (List.range' 865 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 3 1 RHigh54prefix2 RHigh54single3
theorem RHigh54single4 : (List.range' 869 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 896 && true) = true
  simp only [RRow896, Bool.true_and]
theorem RHigh54prefix4 : (List.range' 865 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 4 1 RHigh54prefix3 RHigh54single4
theorem RHigh54single5 : (List.range' 870 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 895 && true) = true
  simp only [RRow895, Bool.true_and]
theorem RHigh54prefix5 : (List.range' 865 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 5 1 RHigh54prefix4 RHigh54single5
theorem RHigh54single6 : (List.range' 871 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 894 && true) = true
  simp only [RRow894, Bool.true_and]
theorem RHigh54prefix6 : (List.range' 865 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 6 1 RHigh54prefix5 RHigh54single6
theorem RHigh54single7 : (List.range' 872 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 893 && true) = true
  simp only [RRow893, Bool.true_and]
theorem RHigh54prefix7 : (List.range' 865 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 7 1 RHigh54prefix6 RHigh54single7
theorem RHigh54single8 : (List.range' 873 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 892 && true) = true
  simp only [RRow892, Bool.true_and]
theorem RHigh54prefix8 : (List.range' 865 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 8 1 RHigh54prefix7 RHigh54single8
theorem RHigh54single9 : (List.range' 874 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 891 && true) = true
  simp only [RRow891, Bool.true_and]
theorem RHigh54prefix9 : (List.range' 865 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 9 1 RHigh54prefix8 RHigh54single9
theorem RHigh54single10 : (List.range' 875 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 890 && true) = true
  simp only [RRow890, Bool.true_and]
theorem RHigh54prefix10 : (List.range' 865 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 10 1 RHigh54prefix9 RHigh54single10
theorem RHigh54single11 : (List.range' 876 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 889 && true) = true
  simp only [RRow889, Bool.true_and]
theorem RHigh54prefix11 : (List.range' 865 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 11 1 RHigh54prefix10 RHigh54single11
theorem RHigh54single12 : (List.range' 877 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 888 && true) = true
  simp only [RRow888, Bool.true_and]
theorem RHigh54prefix12 : (List.range' 865 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 12 1 RHigh54prefix11 RHigh54single12
theorem RHigh54single13 : (List.range' 878 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 887 && true) = true
  simp only [RRow887, Bool.true_and]
theorem RHigh54prefix13 : (List.range' 865 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 13 1 RHigh54prefix12 RHigh54single13
theorem RHigh54single14 : (List.range' 879 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 886 && true) = true
  simp only [RRow886, Bool.true_and]
theorem RHigh54prefix14 : (List.range' 865 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 14 1 RHigh54prefix13 RHigh54single14
theorem RHigh54single15 : (List.range' 880 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 885 && true) = true
  simp only [RRow885, Bool.true_and]
theorem RHigh54prefix15 : (List.range' 865 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 865 15 1 RHigh54prefix14 RHigh54single15
theorem RHigh54 : (List.range' 865 16).all (fun k => checkR (limit/k)) = true := RHigh54prefix15
theorem AHigh54single0 : (List.range' 865 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 901 && true) = true
  simp only [ARow901, Bool.true_and]
theorem AHigh54prefix0 : (List.range' 865 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh54single0
theorem AHigh54single1 : (List.range' 866 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 900 && true) = true
  simp only [ARow900, Bool.true_and]
theorem AHigh54prefix1 : (List.range' 865 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 1 1 AHigh54prefix0 AHigh54single1
theorem AHigh54single2 : (List.range' 867 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 898 && true) = true
  simp only [ARow898, Bool.true_and]
theorem AHigh54prefix2 : (List.range' 865 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 2 1 AHigh54prefix1 AHigh54single2
theorem AHigh54single3 : (List.range' 868 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 897 && true) = true
  simp only [ARow897, Bool.true_and]
theorem AHigh54prefix3 : (List.range' 865 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 3 1 AHigh54prefix2 AHigh54single3
theorem AHigh54single4 : (List.range' 869 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 896 && true) = true
  simp only [ARow896, Bool.true_and]
theorem AHigh54prefix4 : (List.range' 865 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 4 1 AHigh54prefix3 AHigh54single4
theorem AHigh54single5 : (List.range' 870 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 895 && true) = true
  simp only [ARow895, Bool.true_and]
theorem AHigh54prefix5 : (List.range' 865 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 5 1 AHigh54prefix4 AHigh54single5
theorem AHigh54single6 : (List.range' 871 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 894 && true) = true
  simp only [ARow894, Bool.true_and]
theorem AHigh54prefix6 : (List.range' 865 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 6 1 AHigh54prefix5 AHigh54single6
theorem AHigh54single7 : (List.range' 872 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 893 && true) = true
  simp only [ARow893, Bool.true_and]
theorem AHigh54prefix7 : (List.range' 865 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 7 1 AHigh54prefix6 AHigh54single7
theorem AHigh54single8 : (List.range' 873 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 892 && true) = true
  simp only [ARow892, Bool.true_and]
theorem AHigh54prefix8 : (List.range' 865 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 8 1 AHigh54prefix7 AHigh54single8
theorem AHigh54single9 : (List.range' 874 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 891 && true) = true
  simp only [ARow891, Bool.true_and]
theorem AHigh54prefix9 : (List.range' 865 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 9 1 AHigh54prefix8 AHigh54single9
theorem AHigh54single10 : (List.range' 875 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 890 && true) = true
  simp only [ARow890, Bool.true_and]
theorem AHigh54prefix10 : (List.range' 865 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 10 1 AHigh54prefix9 AHigh54single10
theorem AHigh54single11 : (List.range' 876 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 889 && true) = true
  simp only [ARow889, Bool.true_and]
theorem AHigh54prefix11 : (List.range' 865 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 11 1 AHigh54prefix10 AHigh54single11
theorem AHigh54single12 : (List.range' 877 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 888 && true) = true
  simp only [ARow888, Bool.true_and]
theorem AHigh54prefix12 : (List.range' 865 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 12 1 AHigh54prefix11 AHigh54single12
theorem AHigh54single13 : (List.range' 878 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 887 && true) = true
  simp only [ARow887, Bool.true_and]
theorem AHigh54prefix13 : (List.range' 865 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 13 1 AHigh54prefix12 AHigh54single13
theorem AHigh54single14 : (List.range' 879 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 886 && true) = true
  simp only [ARow886, Bool.true_and]
theorem AHigh54prefix14 : (List.range' 865 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 14 1 AHigh54prefix13 AHigh54single14
theorem AHigh54single15 : (List.range' 880 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 885 && true) = true
  simp only [ARow885, Bool.true_and]
theorem AHigh54prefix15 : (List.range' 865 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 865 15 1 AHigh54prefix14 AHigh54single15
theorem AHigh54 : (List.range' 865 16).all (fun k => checkA (limit/k)) = true := AHigh54prefix15
end SunIdealNumeric

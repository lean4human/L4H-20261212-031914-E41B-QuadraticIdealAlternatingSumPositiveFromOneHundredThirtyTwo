import IdealNumericParts
namespace SunIdealNumeric
theorem RRow918part1 : blocks chiPrefix (fun q => (q : Int)) 918 886 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 918 886 33 27 919 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 918 859 919 (by decide)) (by decide)
theorem RRow918part0 : blocks chiPrefix (fun q => (q : Int)) 918 918 1 = (1027 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 918 918 1 32 33 (994) (33) (1027)
    (by decide) (by decide) (by decide) (RRow918part1) (by decide)
theorem RRow918 : checkR 918 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow918part0]
  decide
theorem ARow918part1 : blocks rTable aTable 918 886 35 = (242 : Int) := by
  exact blocks_piece rTable aTable 918 886 35 26 919 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 918 860 919 (by decide)) (by decide)
theorem ARow918part0 : blocks rTable aTable 918 918 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 918 918 2 32 35 (-185) (242) (57)
    (by decide) (by decide) (by decide) (ARow918part1) (by decide)
theorem ARow918 : checkA 918 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (918 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow918part0]
  decide
theorem RRow916part1 : blocks chiPrefix (fun q => (q : Int)) 916 884 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 916 884 33 27 917 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 916 857 917 (by decide)) (by decide)
theorem RRow916part0 : blocks chiPrefix (fun q => (q : Int)) 916 916 1 = (1019 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 916 916 1 32 33 (989) (30) (1019)
    (by decide) (by decide) (by decide) (RRow916part1) (by decide)
theorem RRow916 : checkR 916 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow916part0]
  decide
theorem ARow916part1 : blocks rTable aTable 916 884 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 916 884 34 26 917 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 916 858 917 (by decide)) (by decide)
theorem ARow916part0 : blocks rTable aTable 916 916 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 916 916 2 32 34 (-193) (242) (49)
    (by decide) (by decide) (by decide) (ARow916part1) (by decide)
theorem ARow916 : checkA 916 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (916 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow916part0]
  decide
theorem RRow915part1 : blocks chiPrefix (fun q => (q : Int)) 915 883 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 915 883 33 27 916 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 915 856 916 (by decide)) (by decide)
theorem RRow915part0 : blocks chiPrefix (fun q => (q : Int)) 915 915 1 = (1019 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 915 915 1 32 33 (988) (31) (1019)
    (by decide) (by decide) (by decide) (RRow915part1) (by decide)
theorem RRow915 : checkR 915 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow915part0]
  decide
theorem ARow915part1 : blocks rTable aTable 915 883 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 915 883 34 26 916 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 915 857 916 (by decide)) (by decide)
theorem ARow915part0 : blocks rTable aTable 915 915 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 915 915 2 32 34 (-193) (242) (49)
    (by decide) (by decide) (by decide) (ARow915part1) (by decide)
theorem ARow915 : checkA 915 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (915 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow915part0]
  decide
theorem RRow914part1 : blocks chiPrefix (fun q => (q : Int)) 914 882 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 914 882 33 27 915 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 914 855 915 (by decide)) (by decide)
theorem RRow914part0 : blocks chiPrefix (fun q => (q : Int)) 914 914 1 = (1019 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 914 914 1 32 33 (988) (31) (1019)
    (by decide) (by decide) (by decide) (RRow914part1) (by decide)
theorem RRow914 : checkR 914 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow914part0]
  decide
theorem ARow914part1 : blocks rTable aTable 914 882 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 914 882 34 26 915 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 914 856 915 (by decide)) (by decide)
theorem ARow914part0 : blocks rTable aTable 914 914 2 = (49 : Int) := by
  exact blocks_piece rTable aTable 914 914 2 32 34 (-193) (242) (49)
    (by decide) (by decide) (by decide) (ARow914part1) (by decide)
theorem ARow914 : checkA 914 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (914 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow914part0]
  decide
theorem RRow913part1 : blocks chiPrefix (fun q => (q : Int)) 913 881 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 913 881 33 27 914 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 913 854 914 (by decide)) (by decide)
theorem RRow913part0 : blocks chiPrefix (fun q => (q : Int)) 913 913 1 = (1017 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 913 913 1 32 33 (987) (30) (1017)
    (by decide) (by decide) (by decide) (RRow913part1) (by decide)
theorem RRow913 : checkR 913 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow913part0]
  decide
theorem ARow913part1 : blocks rTable aTable 913 881 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 913 881 34 26 914 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 913 855 914 (by decide)) (by decide)
theorem ARow913part0 : blocks rTable aTable 913 913 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 913 913 2 32 34 (-191) (242) (51)
    (by decide) (by decide) (by decide) (ARow913part1) (by decide)
theorem ARow913 : checkA 913 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (913 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow913part0]
  decide
theorem RRow912part1 : blocks chiPrefix (fun q => (q : Int)) 912 880 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 912 880 33 27 913 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 912 853 913 (by decide)) (by decide)
theorem RRow912part0 : blocks chiPrefix (fun q => (q : Int)) 912 912 1 = (1013 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 912 912 1 32 33 (985) (28) (1013)
    (by decide) (by decide) (by decide) (RRow912part1) (by decide)
theorem RRow912 : checkR 912 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow912part0]
  decide
theorem ARow912part1 : blocks rTable aTable 912 880 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 912 880 34 26 913 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 912 854 913 (by decide)) (by decide)
theorem ARow912part0 : blocks rTable aTable 912 912 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 912 912 2 32 34 (-187) (242) (55)
    (by decide) (by decide) (by decide) (ARow912part1) (by decide)
theorem ARow912 : checkA 912 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (912 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow912part0]
  decide
theorem RRow911part1 : blocks chiPrefix (fun q => (q : Int)) 911 879 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 911 879 33 27 912 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 911 852 912 (by decide)) (by decide)
theorem RRow911part0 : blocks chiPrefix (fun q => (q : Int)) 911 911 1 = (1009 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 911 911 1 32 33 (982) (27) (1009)
    (by decide) (by decide) (by decide) (RRow911part1) (by decide)
theorem RRow911 : checkR 911 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow911part0]
  decide
theorem ARow911part1 : blocks rTable aTable 911 879 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 911 879 34 26 912 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 911 853 912 (by decide)) (by decide)
theorem ARow911part0 : blocks rTable aTable 911 911 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 911 911 2 32 34 (-183) (242) (59)
    (by decide) (by decide) (by decide) (ARow911part1) (by decide)
theorem ARow911 : checkA 911 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (911 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow911part0]
  decide
theorem RRow910part1 : blocks chiPrefix (fun q => (q : Int)) 910 878 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 910 878 33 27 911 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 910 851 911 (by decide)) (by decide)
theorem RRow910part0 : blocks chiPrefix (fun q => (q : Int)) 910 910 1 = (1009 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 910 910 1 32 33 (981) (28) (1009)
    (by decide) (by decide) (by decide) (RRow910part1) (by decide)
theorem RRow910 : checkR 910 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow910part0]
  decide
theorem ARow910part1 : blocks rTable aTable 910 878 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 910 878 34 26 911 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 910 852 911 (by decide)) (by decide)
theorem ARow910part0 : blocks rTable aTable 910 910 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 910 910 2 32 34 (-183) (242) (59)
    (by decide) (by decide) (by decide) (ARow910part1) (by decide)
theorem ARow910 : checkA 910 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (910 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow910part0]
  decide
theorem RRow909part1 : blocks chiPrefix (fun q => (q : Int)) 909 877 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 909 877 33 27 910 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 909 850 910 (by decide)) (by decide)
theorem RRow909part0 : blocks chiPrefix (fun q => (q : Int)) 909 909 1 = (1009 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 909 909 1 32 33 (983) (26) (1009)
    (by decide) (by decide) (by decide) (RRow909part1) (by decide)
theorem RRow909 : checkR 909 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow909part0]
  decide
theorem ARow909part1 : blocks rTable aTable 909 877 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 909 877 34 26 910 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 909 851 910 (by decide)) (by decide)
theorem ARow909part0 : blocks rTable aTable 909 909 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 909 909 2 32 34 (-183) (242) (59)
    (by decide) (by decide) (by decide) (ARow909part1) (by decide)
theorem ARow909 : checkA 909 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (909 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow909part0]
  decide
theorem RRow908part1 : blocks chiPrefix (fun q => (q : Int)) 908 876 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 908 876 33 27 909 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 908 849 909 (by decide)) (by decide)
theorem RRow908part0 : blocks chiPrefix (fun q => (q : Int)) 908 908 1 = (1009 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 908 908 1 32 33 (980) (29) (1009)
    (by decide) (by decide) (by decide) (RRow908part1) (by decide)
theorem RRow908 : checkR 908 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow908part0]
  decide
theorem ARow908part1 : blocks rTable aTable 908 876 34 = (242 : Int) := by
  exact blocks_piece rTable aTable 908 876 34 26 909 (242) (0) (242)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 908 850 909 (by decide)) (by decide)
theorem ARow908part0 : blocks rTable aTable 908 908 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 908 908 2 32 34 (-183) (242) (59)
    (by decide) (by decide) (by decide) (ARow908part1) (by decide)
theorem ARow908 : checkA 908 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (908 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow908part0]
  decide
theorem RRow907part1 : blocks chiPrefix (fun q => (q : Int)) 907 875 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 907 875 33 27 908 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 907 848 908 (by decide)) (by decide)
theorem RRow907part0 : blocks chiPrefix (fun q => (q : Int)) 907 907 1 = (1007 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 907 907 1 32 33 (979) (28) (1007)
    (by decide) (by decide) (by decide) (RRow907part1) (by decide)
theorem RRow907 : checkR 907 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow907part0]
  decide
theorem ARow907part1 : blocks rTable aTable 907 875 34 = (240 : Int) := by
  exact blocks_piece rTable aTable 907 875 34 26 908 (240) (0) (240)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 907 849 908 (by decide)) (by decide)
theorem ARow907part0 : blocks rTable aTable 907 907 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 907 907 2 32 34 (-183) (240) (57)
    (by decide) (by decide) (by decide) (ARow907part1) (by decide)
theorem ARow907 : checkA 907 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (907 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow907part0]
  decide
theorem RRow906part1 : blocks chiPrefix (fun q => (q : Int)) 906 874 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 906 874 33 27 907 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 906 847 907 (by decide)) (by decide)
theorem RRow906part0 : blocks chiPrefix (fun q => (q : Int)) 906 906 1 = (1005 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 906 906 1 32 33 (978) (27) (1005)
    (by decide) (by decide) (by decide) (RRow906part1) (by decide)
theorem RRow906 : checkR 906 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow906part0]
  decide
theorem ARow906part1 : blocks rTable aTable 906 874 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 906 874 34 26 907 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 906 848 907 (by decide)) (by decide)
theorem ARow906part0 : blocks rTable aTable 906 906 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 906 906 2 32 34 (-183) (238) (55)
    (by decide) (by decide) (by decide) (ARow906part1) (by decide)
theorem ARow906 : checkA 906 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (906 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow906part0]
  decide
theorem RRow905part1 : blocks chiPrefix (fun q => (q : Int)) 905 873 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 905 873 33 27 906 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 905 846 906 (by decide)) (by decide)
theorem RRow905part0 : blocks chiPrefix (fun q => (q : Int)) 905 905 1 = (1005 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 905 905 1 32 33 (976) (29) (1005)
    (by decide) (by decide) (by decide) (RRow905part1) (by decide)
theorem RRow905 : checkR 905 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow905part0]
  decide
theorem ARow905part1 : blocks rTable aTable 905 873 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 905 873 34 26 906 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 905 847 906 (by decide)) (by decide)
theorem ARow905part0 : blocks rTable aTable 905 905 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 905 905 2 32 34 (-183) (238) (55)
    (by decide) (by decide) (by decide) (ARow905part1) (by decide)
theorem ARow905 : checkA 905 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (905 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow905part0]
  decide
theorem RRow904part1 : blocks chiPrefix (fun q => (q : Int)) 904 872 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 904 872 33 27 905 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 904 845 905 (by decide)) (by decide)
theorem RRow904part0 : blocks chiPrefix (fun q => (q : Int)) 904 904 1 = (1005 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 904 904 1 32 33 (976) (29) (1005)
    (by decide) (by decide) (by decide) (RRow904part1) (by decide)
theorem RRow904 : checkR 904 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow904part0]
  decide
theorem ARow904part1 : blocks rTable aTable 904 872 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 904 872 34 26 905 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 904 846 905 (by decide)) (by decide)
theorem ARow904part0 : blocks rTable aTable 904 904 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 904 904 2 32 34 (-183) (238) (55)
    (by decide) (by decide) (by decide) (ARow904part1) (by decide)
theorem ARow904 : checkA 904 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (904 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow904part0]
  decide
theorem RRow903part1 : blocks chiPrefix (fun q => (q : Int)) 903 871 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 903 871 33 27 904 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 903 844 904 (by decide)) (by decide)
theorem RRow903part0 : blocks chiPrefix (fun q => (q : Int)) 903 903 1 = (1003 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 903 903 1 32 33 (975) (28) (1003)
    (by decide) (by decide) (by decide) (RRow903part1) (by decide)
theorem RRow903 : checkR 903 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow903part0]
  decide
theorem ARow903part1 : blocks rTable aTable 903 871 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 903 871 34 26 904 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 903 845 904 (by decide)) (by decide)
theorem ARow903part0 : blocks rTable aTable 903 903 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 903 903 2 32 34 (-181) (238) (57)
    (by decide) (by decide) (by decide) (ARow903part1) (by decide)
theorem ARow903 : checkA 903 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (903 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow903part0]
  decide
theorem RRow902part1 : blocks chiPrefix (fun q => (q : Int)) 902 870 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 902 870 33 27 903 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 902 843 903 (by decide)) (by decide)
theorem RRow902part0 : blocks chiPrefix (fun q => (q : Int)) 902 902 1 = (1003 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 902 902 1 32 33 (975) (28) (1003)
    (by decide) (by decide) (by decide) (RRow902part1) (by decide)
theorem RRow902 : checkR 902 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow902part0]
  decide
theorem ARow902part1 : blocks rTable aTable 902 870 34 = (238 : Int) := by
  exact blocks_piece rTable aTable 902 870 34 26 903 (238) (0) (238)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 902 844 903 (by decide)) (by decide)
theorem ARow902part0 : blocks rTable aTable 902 902 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 902 902 2 32 34 (-181) (238) (57)
    (by decide) (by decide) (by decide) (ARow902part1) (by decide)
theorem ARow902 : checkA 902 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (902 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow902part0]
  decide
theorem RHigh53single0 : (List.range' 849 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 918 && true) = true
  simp only [RRow918, Bool.true_and]
theorem RHigh53prefix0 : (List.range' 849 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh53single0
theorem RHigh53single1 : (List.range' 850 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 916 && true) = true
  simp only [RRow916, Bool.true_and]
theorem RHigh53prefix1 : (List.range' 849 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 1 1 RHigh53prefix0 RHigh53single1
theorem RHigh53single2 : (List.range' 851 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 915 && true) = true
  simp only [RRow915, Bool.true_and]
theorem RHigh53prefix2 : (List.range' 849 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 2 1 RHigh53prefix1 RHigh53single2
theorem RHigh53single3 : (List.range' 852 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 914 && true) = true
  simp only [RRow914, Bool.true_and]
theorem RHigh53prefix3 : (List.range' 849 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 3 1 RHigh53prefix2 RHigh53single3
theorem RHigh53single4 : (List.range' 853 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 913 && true) = true
  simp only [RRow913, Bool.true_and]
theorem RHigh53prefix4 : (List.range' 849 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 4 1 RHigh53prefix3 RHigh53single4
theorem RHigh53single5 : (List.range' 854 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 912 && true) = true
  simp only [RRow912, Bool.true_and]
theorem RHigh53prefix5 : (List.range' 849 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 5 1 RHigh53prefix4 RHigh53single5
theorem RHigh53single6 : (List.range' 855 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 911 && true) = true
  simp only [RRow911, Bool.true_and]
theorem RHigh53prefix6 : (List.range' 849 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 6 1 RHigh53prefix5 RHigh53single6
theorem RHigh53single7 : (List.range' 856 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 910 && true) = true
  simp only [RRow910, Bool.true_and]
theorem RHigh53prefix7 : (List.range' 849 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 7 1 RHigh53prefix6 RHigh53single7
theorem RHigh53single8 : (List.range' 857 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 909 && true) = true
  simp only [RRow909, Bool.true_and]
theorem RHigh53prefix8 : (List.range' 849 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 8 1 RHigh53prefix7 RHigh53single8
theorem RHigh53single9 : (List.range' 858 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 908 && true) = true
  simp only [RRow908, Bool.true_and]
theorem RHigh53prefix9 : (List.range' 849 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 9 1 RHigh53prefix8 RHigh53single9
theorem RHigh53single10 : (List.range' 859 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 907 && true) = true
  simp only [RRow907, Bool.true_and]
theorem RHigh53prefix10 : (List.range' 849 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 10 1 RHigh53prefix9 RHigh53single10
theorem RHigh53single11 : (List.range' 860 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 906 && true) = true
  simp only [RRow906, Bool.true_and]
theorem RHigh53prefix11 : (List.range' 849 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 11 1 RHigh53prefix10 RHigh53single11
theorem RHigh53single12 : (List.range' 861 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 905 && true) = true
  simp only [RRow905, Bool.true_and]
theorem RHigh53prefix12 : (List.range' 849 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 12 1 RHigh53prefix11 RHigh53single12
theorem RHigh53single13 : (List.range' 862 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 904 && true) = true
  simp only [RRow904, Bool.true_and]
theorem RHigh53prefix13 : (List.range' 849 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 13 1 RHigh53prefix12 RHigh53single13
theorem RHigh53single14 : (List.range' 863 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 903 && true) = true
  simp only [RRow903, Bool.true_and]
theorem RHigh53prefix14 : (List.range' 849 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 14 1 RHigh53prefix13 RHigh53single14
theorem RHigh53single15 : (List.range' 864 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 902 && true) = true
  simp only [RRow902, Bool.true_and]
theorem RHigh53prefix15 : (List.range' 849 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 849 15 1 RHigh53prefix14 RHigh53single15
theorem RHigh53 : (List.range' 849 16).all (fun k => checkR (limit/k)) = true := RHigh53prefix15
theorem AHigh53single0 : (List.range' 849 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 918 && true) = true
  simp only [ARow918, Bool.true_and]
theorem AHigh53prefix0 : (List.range' 849 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh53single0
theorem AHigh53single1 : (List.range' 850 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 916 && true) = true
  simp only [ARow916, Bool.true_and]
theorem AHigh53prefix1 : (List.range' 849 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 1 1 AHigh53prefix0 AHigh53single1
theorem AHigh53single2 : (List.range' 851 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 915 && true) = true
  simp only [ARow915, Bool.true_and]
theorem AHigh53prefix2 : (List.range' 849 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 2 1 AHigh53prefix1 AHigh53single2
theorem AHigh53single3 : (List.range' 852 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 914 && true) = true
  simp only [ARow914, Bool.true_and]
theorem AHigh53prefix3 : (List.range' 849 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 3 1 AHigh53prefix2 AHigh53single3
theorem AHigh53single4 : (List.range' 853 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 913 && true) = true
  simp only [ARow913, Bool.true_and]
theorem AHigh53prefix4 : (List.range' 849 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 4 1 AHigh53prefix3 AHigh53single4
theorem AHigh53single5 : (List.range' 854 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 912 && true) = true
  simp only [ARow912, Bool.true_and]
theorem AHigh53prefix5 : (List.range' 849 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 5 1 AHigh53prefix4 AHigh53single5
theorem AHigh53single6 : (List.range' 855 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 911 && true) = true
  simp only [ARow911, Bool.true_and]
theorem AHigh53prefix6 : (List.range' 849 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 6 1 AHigh53prefix5 AHigh53single6
theorem AHigh53single7 : (List.range' 856 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 910 && true) = true
  simp only [ARow910, Bool.true_and]
theorem AHigh53prefix7 : (List.range' 849 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 7 1 AHigh53prefix6 AHigh53single7
theorem AHigh53single8 : (List.range' 857 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 909 && true) = true
  simp only [ARow909, Bool.true_and]
theorem AHigh53prefix8 : (List.range' 849 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 8 1 AHigh53prefix7 AHigh53single8
theorem AHigh53single9 : (List.range' 858 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 908 && true) = true
  simp only [ARow908, Bool.true_and]
theorem AHigh53prefix9 : (List.range' 849 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 9 1 AHigh53prefix8 AHigh53single9
theorem AHigh53single10 : (List.range' 859 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 907 && true) = true
  simp only [ARow907, Bool.true_and]
theorem AHigh53prefix10 : (List.range' 849 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 10 1 AHigh53prefix9 AHigh53single10
theorem AHigh53single11 : (List.range' 860 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 906 && true) = true
  simp only [ARow906, Bool.true_and]
theorem AHigh53prefix11 : (List.range' 849 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 11 1 AHigh53prefix10 AHigh53single11
theorem AHigh53single12 : (List.range' 861 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 905 && true) = true
  simp only [ARow905, Bool.true_and]
theorem AHigh53prefix12 : (List.range' 849 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 12 1 AHigh53prefix11 AHigh53single12
theorem AHigh53single13 : (List.range' 862 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 904 && true) = true
  simp only [ARow904, Bool.true_and]
theorem AHigh53prefix13 : (List.range' 849 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 13 1 AHigh53prefix12 AHigh53single13
theorem AHigh53single14 : (List.range' 863 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 903 && true) = true
  simp only [ARow903, Bool.true_and]
theorem AHigh53prefix14 : (List.range' 849 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 14 1 AHigh53prefix13 AHigh53single14
theorem AHigh53single15 : (List.range' 864 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 902 && true) = true
  simp only [ARow902, Bool.true_and]
theorem AHigh53prefix15 : (List.range' 849 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 849 15 1 AHigh53prefix14 AHigh53single15
theorem AHigh53 : (List.range' 849 16).all (fun k => checkA (limit/k)) = true := AHigh53prefix15
end SunIdealNumeric

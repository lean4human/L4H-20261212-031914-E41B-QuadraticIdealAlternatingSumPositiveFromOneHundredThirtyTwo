import IdealNumericParts
namespace SunIdealNumeric
theorem RRow953part1 : blocks chiPrefix (fun q => (q : Int)) 953 921 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 953 921 33 28 954 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 953 893 954 (by decide)) (by decide)
theorem RRow953part0 : blocks chiPrefix (fun q => (q : Int)) 953 953 1 = (1057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 953 953 1 32 33 (1030) (27) (1057)
    (by decide) (by decide) (by decide) (RRow953part1) (by decide)
theorem RRow953 : checkR 953 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow953part0]
  decide
theorem ARow953part1 : blocks rTable aTable 953 921 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 953 921 35 27 954 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 953 894 954 (by decide)) (by decide)
theorem ARow953part0 : blocks rTable aTable 953 953 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 953 953 2 32 35 (-187) (250) (63)
    (by decide) (by decide) (by decide) (ARow953part1) (by decide)
theorem ARow953 : checkA 953 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (953 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow953part0]
  decide
theorem RRow952part1 : blocks chiPrefix (fun q => (q : Int)) 952 920 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 952 920 33 28 953 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 952 892 953 (by decide)) (by decide)
theorem RRow952part0 : blocks chiPrefix (fun q => (q : Int)) 952 952 1 = (1055 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 952 952 1 32 33 (1029) (26) (1055)
    (by decide) (by decide) (by decide) (RRow952part1) (by decide)
theorem RRow952 : checkR 952 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow952part0]
  decide
theorem ARow952part1 : blocks rTable aTable 952 920 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 952 920 35 27 953 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 952 893 953 (by decide)) (by decide)
theorem ARow952part0 : blocks rTable aTable 952 952 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 952 952 2 32 35 (-187) (248) (61)
    (by decide) (by decide) (by decide) (ARow952part1) (by decide)
theorem ARow952 : checkA 952 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (952 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow952part0]
  decide
theorem RRow951part1 : blocks chiPrefix (fun q => (q : Int)) 951 919 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 951 919 33 28 952 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 951 891 952 (by decide)) (by decide)
theorem RRow951part0 : blocks chiPrefix (fun q => (q : Int)) 951 951 1 = (1055 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 951 951 1 32 33 (1028) (27) (1055)
    (by decide) (by decide) (by decide) (RRow951part1) (by decide)
theorem RRow951 : checkR 951 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow951part0]
  decide
theorem ARow951part1 : blocks rTable aTable 951 919 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 951 919 34 27 952 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 951 892 952 (by decide)) (by decide)
theorem ARow951part0 : blocks rTable aTable 951 951 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 951 951 2 32 34 (-171) (232) (61)
    (by decide) (by decide) (by decide) (ARow951part1) (by decide)
theorem ARow951 : checkA 951 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (951 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow951part0]
  decide
theorem RRow950part1 : blocks chiPrefix (fun q => (q : Int)) 950 918 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 950 918 33 28 951 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 950 890 951 (by decide)) (by decide)
theorem RRow950part0 : blocks chiPrefix (fun q => (q : Int)) 950 950 1 = (1055 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 950 950 1 32 33 (1026) (29) (1055)
    (by decide) (by decide) (by decide) (RRow950part1) (by decide)
theorem RRow950 : checkR 950 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow950part0]
  decide
theorem ARow950part1 : blocks rTable aTable 950 918 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 950 918 34 27 951 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 950 891 951 (by decide)) (by decide)
theorem ARow950part0 : blocks rTable aTable 950 950 2 = (61 : Int) := by
  exact blocks_piece rTable aTable 950 950 2 32 34 (-171) (232) (61)
    (by decide) (by decide) (by decide) (ARow950part1) (by decide)
theorem ARow950 : checkA 950 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (950 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow950part0]
  decide
theorem RRow949part1 : blocks chiPrefix (fun q => (q : Int)) 949 917 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 949 917 33 28 950 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 949 889 950 (by decide)) (by decide)
theorem RRow949part0 : blocks chiPrefix (fun q => (q : Int)) 949 949 1 = (1053 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 949 949 1 32 33 (1024) (29) (1053)
    (by decide) (by decide) (by decide) (RRow949part1) (by decide)
theorem RRow949 : checkR 949 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow949part0]
  decide
theorem ARow949part1 : blocks rTable aTable 949 917 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 949 917 34 27 950 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 949 890 950 (by decide)) (by decide)
theorem ARow949part0 : blocks rTable aTable 949 949 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 949 949 2 32 34 (-177) (236) (59)
    (by decide) (by decide) (by decide) (ARow949part1) (by decide)
theorem ARow949 : checkA 949 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (949 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow949part0]
  decide
theorem RRow948part1 : blocks chiPrefix (fun q => (q : Int)) 948 916 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 948 916 33 28 949 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 948 888 949 (by decide)) (by decide)
theorem RRow948part0 : blocks chiPrefix (fun q => (q : Int)) 948 948 1 = (1053 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 948 948 1 32 33 (1024) (29) (1053)
    (by decide) (by decide) (by decide) (RRow948part1) (by decide)
theorem RRow948 : checkR 948 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow948part0]
  decide
theorem ARow948part1 : blocks rTable aTable 948 916 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 948 916 34 27 949 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 948 889 949 (by decide)) (by decide)
theorem ARow948part0 : blocks rTable aTable 948 948 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 948 948 2 32 34 (-177) (236) (59)
    (by decide) (by decide) (by decide) (ARow948part1) (by decide)
theorem ARow948 : checkA 948 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (948 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow948part0]
  decide
theorem RRow947part1 : blocks chiPrefix (fun q => (q : Int)) 947 915 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 947 915 33 28 948 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 947 887 948 (by decide)) (by decide)
theorem RRow947part0 : blocks chiPrefix (fun q => (q : Int)) 947 947 1 = (1053 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 947 947 1 32 33 (1022) (31) (1053)
    (by decide) (by decide) (by decide) (RRow947part1) (by decide)
theorem RRow947 : checkR 947 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow947part0]
  decide
theorem ARow947part1 : blocks rTable aTable 947 915 34 = (236 : Int) := by
  exact blocks_piece rTable aTable 947 915 34 27 948 (236) (0) (236)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 947 888 948 (by decide)) (by decide)
theorem ARow947part0 : blocks rTable aTable 947 947 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 947 947 2 32 34 (-177) (236) (59)
    (by decide) (by decide) (by decide) (ARow947part1) (by decide)
theorem ARow947 : checkA 947 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (947 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow947part0]
  decide
theorem RRow945part1 : blocks chiPrefix (fun q => (q : Int)) 945 913 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 945 913 33 28 946 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 945 885 946 (by decide)) (by decide)
theorem RRow945part0 : blocks chiPrefix (fun q => (q : Int)) 945 945 1 = (1047 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 945 945 1 32 33 (1019) (28) (1047)
    (by decide) (by decide) (by decide) (RRow945part1) (by decide)
theorem RRow945 : checkR 945 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow945part0]
  decide
theorem ARow945part1 : blocks rTable aTable 945 913 34 = (234 : Int) := by
  exact blocks_piece rTable aTable 945 913 34 27 946 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 945 886 946 (by decide)) (by decide)
theorem ARow945part0 : blocks rTable aTable 945 945 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 945 945 2 32 34 (-181) (234) (53)
    (by decide) (by decide) (by decide) (ARow945part1) (by decide)
theorem ARow945 : checkA 945 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (945 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow945part0]
  decide
theorem RRow944part1 : blocks chiPrefix (fun q => (q : Int)) 944 912 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 944 912 33 28 945 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 944 884 945 (by decide)) (by decide)
theorem RRow944part0 : blocks chiPrefix (fun q => (q : Int)) 944 944 1 = (1047 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 944 944 1 32 33 (1019) (28) (1047)
    (by decide) (by decide) (by decide) (RRow944part1) (by decide)
theorem RRow944 : checkR 944 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow944part0]
  decide
theorem ARow944part1 : blocks rTable aTable 944 912 34 = (234 : Int) := by
  exact blocks_piece rTable aTable 944 912 34 27 945 (234) (0) (234)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 944 885 945 (by decide)) (by decide)
theorem ARow944part0 : blocks rTable aTable 944 944 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 944 944 2 32 34 (-181) (234) (53)
    (by decide) (by decide) (by decide) (ARow944part1) (by decide)
theorem ARow944 : checkA 944 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (944 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow944part0]
  decide
theorem RRow943part1 : blocks chiPrefix (fun q => (q : Int)) 943 911 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 943 911 33 28 944 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 943 883 944 (by decide)) (by decide)
theorem RRow943part0 : blocks chiPrefix (fun q => (q : Int)) 943 943 1 = (1045 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 943 943 1 32 33 (1018) (27) (1045)
    (by decide) (by decide) (by decide) (RRow943part1) (by decide)
theorem RRow943 : checkR 943 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow943part0]
  decide
theorem ARow943part1 : blocks rTable aTable 943 911 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 943 911 34 27 944 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 943 884 944 (by decide)) (by decide)
theorem ARow943part0 : blocks rTable aTable 943 943 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 943 943 2 32 34 (-181) (232) (51)
    (by decide) (by decide) (by decide) (ARow943part1) (by decide)
theorem ARow943 : checkA 943 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (943 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow943part0]
  decide
theorem RRow942part1 : blocks chiPrefix (fun q => (q : Int)) 942 910 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 942 910 33 28 943 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 942 882 943 (by decide)) (by decide)
theorem RRow942part0 : blocks chiPrefix (fun q => (q : Int)) 942 942 1 = (1045 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 942 942 1 32 33 (1018) (27) (1045)
    (by decide) (by decide) (by decide) (RRow942part1) (by decide)
theorem RRow942 : checkR 942 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow942part0]
  decide
theorem ARow942part1 : blocks rTable aTable 942 910 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 942 910 34 27 943 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 942 883 943 (by decide)) (by decide)
theorem ARow942part0 : blocks rTable aTable 942 942 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 942 942 2 32 34 (-181) (232) (51)
    (by decide) (by decide) (by decide) (ARow942part1) (by decide)
theorem ARow942 : checkA 942 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (942 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow942part0]
  decide
theorem RRow941part1 : blocks chiPrefix (fun q => (q : Int)) 941 909 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 941 909 33 28 942 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 941 881 942 (by decide)) (by decide)
theorem RRow941part0 : blocks chiPrefix (fun q => (q : Int)) 941 941 1 = (1045 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 941 941 1 32 33 (1016) (29) (1045)
    (by decide) (by decide) (by decide) (RRow941part1) (by decide)
theorem RRow941 : checkR 941 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow941part0]
  decide
theorem ARow941part1 : blocks rTable aTable 941 909 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 941 909 34 27 942 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 941 882 942 (by decide)) (by decide)
theorem ARow941part0 : blocks rTable aTable 941 941 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 941 941 2 32 34 (-181) (232) (51)
    (by decide) (by decide) (by decide) (ARow941part1) (by decide)
theorem ARow941 : checkA 941 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (941 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow941part0]
  decide
theorem RRow940part1 : blocks chiPrefix (fun q => (q : Int)) 940 908 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 940 908 33 28 941 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 940 880 941 (by decide)) (by decide)
theorem RRow940part0 : blocks chiPrefix (fun q => (q : Int)) 940 940 1 = (1045 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 940 940 1 32 33 (1015) (30) (1045)
    (by decide) (by decide) (by decide) (RRow940part1) (by decide)
theorem RRow940 : checkR 940 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow940part0]
  decide
theorem ARow940part1 : blocks rTable aTable 940 908 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 940 908 34 27 941 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 940 881 941 (by decide)) (by decide)
theorem ARow940part0 : blocks rTable aTable 940 940 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 940 940 2 32 34 (-181) (232) (51)
    (by decide) (by decide) (by decide) (ARow940part1) (by decide)
theorem ARow940 : checkA 940 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (940 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow940part0]
  decide
theorem RRow939part1 : blocks chiPrefix (fun q => (q : Int)) 939 907 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 939 907 33 28 940 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 939 879 940 (by decide)) (by decide)
theorem RRow939part0 : blocks chiPrefix (fun q => (q : Int)) 939 939 1 = (1045 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 939 939 1 32 33 (1015) (30) (1045)
    (by decide) (by decide) (by decide) (RRow939part1) (by decide)
theorem RRow939 : checkR 939 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow939part0]
  decide
theorem ARow939part1 : blocks rTable aTable 939 907 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 939 907 34 27 940 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 939 880 940 (by decide)) (by decide)
theorem ARow939part0 : blocks rTable aTable 939 939 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 939 939 2 32 34 (-181) (232) (51)
    (by decide) (by decide) (by decide) (ARow939part1) (by decide)
theorem ARow939 : checkA 939 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (939 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow939part0]
  decide
theorem RRow937part1 : blocks chiPrefix (fun q => (q : Int)) 937 905 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 937 905 33 28 938 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 937 877 938 (by decide)) (by decide)
theorem RRow937part0 : blocks chiPrefix (fun q => (q : Int)) 937 937 1 = (1041 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 937 937 1 32 33 (1013) (28) (1041)
    (by decide) (by decide) (by decide) (RRow937part1) (by decide)
theorem RRow937 : checkR 937 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow937part0]
  decide
theorem ARow937part1 : blocks rTable aTable 937 905 34 = (232 : Int) := by
  exact blocks_piece rTable aTable 937 905 34 27 938 (232) (0) (232)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 937 878 938 (by decide)) (by decide)
theorem ARow937part0 : blocks rTable aTable 937 937 2 = (55 : Int) := by
  exact blocks_piece rTable aTable 937 937 2 32 34 (-177) (232) (55)
    (by decide) (by decide) (by decide) (ARow937part1) (by decide)
theorem ARow937 : checkA 937 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (937 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow937part0]
  decide
theorem RRow936part1 : blocks chiPrefix (fun q => (q : Int)) 936 904 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 936 904 33 28 937 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 936 876 937 (by decide)) (by decide)
theorem RRow936part0 : blocks chiPrefix (fun q => (q : Int)) 936 936 1 = (1039 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 936 936 1 32 33 (1012) (27) (1039)
    (by decide) (by decide) (by decide) (RRow936part1) (by decide)
theorem RRow936 : checkR 936 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow936part0]
  decide
theorem ARow936part1 : blocks rTable aTable 936 904 34 = (230 : Int) := by
  exact blocks_piece rTable aTable 936 904 34 27 937 (230) (0) (230)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 936 877 937 (by decide)) (by decide)
theorem ARow936part0 : blocks rTable aTable 936 936 2 = (53 : Int) := by
  exact blocks_piece rTable aTable 936 936 2 32 34 (-177) (230) (53)
    (by decide) (by decide) (by decide) (ARow936part1) (by decide)
theorem ARow936 : checkA 936 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (936 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow936part0]
  decide
theorem RHigh51single0 : (List.range' 817 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 953 && true) = true
  simp only [RRow953, Bool.true_and]
theorem RHigh51prefix0 : (List.range' 817 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh51single0
theorem RHigh51single1 : (List.range' 818 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 952 && true) = true
  simp only [RRow952, Bool.true_and]
theorem RHigh51prefix1 : (List.range' 817 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 1 1 RHigh51prefix0 RHigh51single1
theorem RHigh51single2 : (List.range' 819 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 951 && true) = true
  simp only [RRow951, Bool.true_and]
theorem RHigh51prefix2 : (List.range' 817 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 2 1 RHigh51prefix1 RHigh51single2
theorem RHigh51single3 : (List.range' 820 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 950 && true) = true
  simp only [RRow950, Bool.true_and]
theorem RHigh51prefix3 : (List.range' 817 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 3 1 RHigh51prefix2 RHigh51single3
theorem RHigh51single4 : (List.range' 821 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 949 && true) = true
  simp only [RRow949, Bool.true_and]
theorem RHigh51prefix4 : (List.range' 817 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 4 1 RHigh51prefix3 RHigh51single4
theorem RHigh51single5 : (List.range' 822 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 948 && true) = true
  simp only [RRow948, Bool.true_and]
theorem RHigh51prefix5 : (List.range' 817 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 5 1 RHigh51prefix4 RHigh51single5
theorem RHigh51single6 : (List.range' 823 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 947 && true) = true
  simp only [RRow947, Bool.true_and]
theorem RHigh51prefix6 : (List.range' 817 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 6 1 RHigh51prefix5 RHigh51single6
theorem RHigh51single7 : (List.range' 824 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 945 && true) = true
  simp only [RRow945, Bool.true_and]
theorem RHigh51prefix7 : (List.range' 817 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 7 1 RHigh51prefix6 RHigh51single7
theorem RHigh51single8 : (List.range' 825 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 944 && true) = true
  simp only [RRow944, Bool.true_and]
theorem RHigh51prefix8 : (List.range' 817 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 8 1 RHigh51prefix7 RHigh51single8
theorem RHigh51single9 : (List.range' 826 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 943 && true) = true
  simp only [RRow943, Bool.true_and]
theorem RHigh51prefix9 : (List.range' 817 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 9 1 RHigh51prefix8 RHigh51single9
theorem RHigh51single10 : (List.range' 827 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 942 && true) = true
  simp only [RRow942, Bool.true_and]
theorem RHigh51prefix10 : (List.range' 817 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 10 1 RHigh51prefix9 RHigh51single10
theorem RHigh51single11 : (List.range' 828 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 941 && true) = true
  simp only [RRow941, Bool.true_and]
theorem RHigh51prefix11 : (List.range' 817 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 11 1 RHigh51prefix10 RHigh51single11
theorem RHigh51single12 : (List.range' 829 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 940 && true) = true
  simp only [RRow940, Bool.true_and]
theorem RHigh51prefix12 : (List.range' 817 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 12 1 RHigh51prefix11 RHigh51single12
theorem RHigh51single13 : (List.range' 830 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 939 && true) = true
  simp only [RRow939, Bool.true_and]
theorem RHigh51prefix13 : (List.range' 817 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 13 1 RHigh51prefix12 RHigh51single13
theorem RHigh51single14 : (List.range' 831 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 937 && true) = true
  simp only [RRow937, Bool.true_and]
theorem RHigh51prefix14 : (List.range' 817 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 14 1 RHigh51prefix13 RHigh51single14
theorem RHigh51single15 : (List.range' 832 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 936 && true) = true
  simp only [RRow936, Bool.true_and]
theorem RHigh51prefix15 : (List.range' 817 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 817 15 1 RHigh51prefix14 RHigh51single15
theorem RHigh51 : (List.range' 817 16).all (fun k => checkR (limit/k)) = true := RHigh51prefix15
theorem AHigh51single0 : (List.range' 817 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 953 && true) = true
  simp only [ARow953, Bool.true_and]
theorem AHigh51prefix0 : (List.range' 817 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh51single0
theorem AHigh51single1 : (List.range' 818 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 952 && true) = true
  simp only [ARow952, Bool.true_and]
theorem AHigh51prefix1 : (List.range' 817 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 1 1 AHigh51prefix0 AHigh51single1
theorem AHigh51single2 : (List.range' 819 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 951 && true) = true
  simp only [ARow951, Bool.true_and]
theorem AHigh51prefix2 : (List.range' 817 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 2 1 AHigh51prefix1 AHigh51single2
theorem AHigh51single3 : (List.range' 820 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 950 && true) = true
  simp only [ARow950, Bool.true_and]
theorem AHigh51prefix3 : (List.range' 817 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 3 1 AHigh51prefix2 AHigh51single3
theorem AHigh51single4 : (List.range' 821 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 949 && true) = true
  simp only [ARow949, Bool.true_and]
theorem AHigh51prefix4 : (List.range' 817 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 4 1 AHigh51prefix3 AHigh51single4
theorem AHigh51single5 : (List.range' 822 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 948 && true) = true
  simp only [ARow948, Bool.true_and]
theorem AHigh51prefix5 : (List.range' 817 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 5 1 AHigh51prefix4 AHigh51single5
theorem AHigh51single6 : (List.range' 823 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 947 && true) = true
  simp only [ARow947, Bool.true_and]
theorem AHigh51prefix6 : (List.range' 817 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 6 1 AHigh51prefix5 AHigh51single6
theorem AHigh51single7 : (List.range' 824 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 945 && true) = true
  simp only [ARow945, Bool.true_and]
theorem AHigh51prefix7 : (List.range' 817 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 7 1 AHigh51prefix6 AHigh51single7
theorem AHigh51single8 : (List.range' 825 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 944 && true) = true
  simp only [ARow944, Bool.true_and]
theorem AHigh51prefix8 : (List.range' 817 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 8 1 AHigh51prefix7 AHigh51single8
theorem AHigh51single9 : (List.range' 826 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 943 && true) = true
  simp only [ARow943, Bool.true_and]
theorem AHigh51prefix9 : (List.range' 817 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 9 1 AHigh51prefix8 AHigh51single9
theorem AHigh51single10 : (List.range' 827 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 942 && true) = true
  simp only [ARow942, Bool.true_and]
theorem AHigh51prefix10 : (List.range' 817 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 10 1 AHigh51prefix9 AHigh51single10
theorem AHigh51single11 : (List.range' 828 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 941 && true) = true
  simp only [ARow941, Bool.true_and]
theorem AHigh51prefix11 : (List.range' 817 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 11 1 AHigh51prefix10 AHigh51single11
theorem AHigh51single12 : (List.range' 829 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 940 && true) = true
  simp only [ARow940, Bool.true_and]
theorem AHigh51prefix12 : (List.range' 817 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 12 1 AHigh51prefix11 AHigh51single12
theorem AHigh51single13 : (List.range' 830 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 939 && true) = true
  simp only [ARow939, Bool.true_and]
theorem AHigh51prefix13 : (List.range' 817 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 13 1 AHigh51prefix12 AHigh51single13
theorem AHigh51single14 : (List.range' 831 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 937 && true) = true
  simp only [ARow937, Bool.true_and]
theorem AHigh51prefix14 : (List.range' 817 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 14 1 AHigh51prefix13 AHigh51single14
theorem AHigh51single15 : (List.range' 832 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 936 && true) = true
  simp only [ARow936, Bool.true_and]
theorem AHigh51prefix15 : (List.range' 817 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 817 15 1 AHigh51prefix14 AHigh51single15
theorem AHigh51 : (List.range' 817 16).all (fun k => checkA (limit/k)) = true := AHigh51prefix15
end SunIdealNumeric

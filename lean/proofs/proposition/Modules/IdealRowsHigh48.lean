import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1013part1 : blocks chiPrefix (fun q => (q : Int)) 1013 981 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1013 981 33 30 1014 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1013 951 1014 (by decide)) (by decide)
theorem RRow1013part0 : blocks chiPrefix (fun q => (q : Int)) 1013 1013 1 = (1123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1013 1013 1 32 33 (1095) (28) (1123)
    (by decide) (by decide) (by decide) (RRow1013part1) (by decide)
theorem RRow1013 : checkR 1013 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1013part0]
  decide
theorem ARow1013part1 : blocks rTable aTable 1013 981 34 = (217 : Int) := by
  exact blocks_piece rTable aTable 1013 981 34 29 1014 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1013 952 1014 (by decide)) (by decide)
theorem ARow1013part0 : blocks rTable aTable 1013 1013 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1013 1013 2 32 34 (-136) (217) (81)
    (by decide) (by decide) (by decide) (ARow1013part1) (by decide)
theorem ARow1013 : checkA 1013 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1013 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1013part0]
  decide
theorem RRow1012part1 : blocks chiPrefix (fun q => (q : Int)) 1012 980 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1012 980 33 30 1013 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1012 950 1013 (by decide)) (by decide)
theorem RRow1012part0 : blocks chiPrefix (fun q => (q : Int)) 1012 1012 1 = (1123 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1012 1012 1 32 33 (1094) (29) (1123)
    (by decide) (by decide) (by decide) (RRow1012part1) (by decide)
theorem RRow1012 : checkR 1012 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1012part0]
  decide
theorem ARow1012part1 : blocks rTable aTable 1012 980 34 = (217 : Int) := by
  exact blocks_piece rTable aTable 1012 980 34 29 1013 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1012 951 1013 (by decide)) (by decide)
theorem ARow1012part0 : blocks rTable aTable 1012 1012 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1012 1012 2 32 34 (-136) (217) (81)
    (by decide) (by decide) (by decide) (ARow1012part1) (by decide)
theorem ARow1012 : checkA 1012 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1012 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1012part0]
  decide
theorem RRow1010part1 : blocks chiPrefix (fun q => (q : Int)) 1010 978 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1010 978 33 30 1011 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1010 948 1011 (by decide)) (by decide)
theorem RRow1010part0 : blocks chiPrefix (fun q => (q : Int)) 1010 1010 1 = (1119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1010 1010 1 32 33 (1091) (28) (1119)
    (by decide) (by decide) (by decide) (RRow1010part1) (by decide)
theorem RRow1010 : checkR 1010 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1010part0]
  decide
theorem ARow1010part1 : blocks rTable aTable 1010 978 34 = (217 : Int) := by
  exact blocks_piece rTable aTable 1010 978 34 29 1011 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1010 949 1011 (by decide)) (by decide)
theorem ARow1010part0 : blocks rTable aTable 1010 1010 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1010 1010 2 32 34 (-132) (217) (85)
    (by decide) (by decide) (by decide) (ARow1010part1) (by decide)
theorem ARow1010 : checkA 1010 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1010 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1010part0]
  decide
theorem RRow1009part1 : blocks chiPrefix (fun q => (q : Int)) 1009 977 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1009 977 33 30 1010 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1009 947 1010 (by decide)) (by decide)
theorem RRow1009part0 : blocks chiPrefix (fun q => (q : Int)) 1009 1009 1 = (1119 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1009 1009 1 32 33 (1091) (28) (1119)
    (by decide) (by decide) (by decide) (RRow1009part1) (by decide)
theorem RRow1009 : checkR 1009 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1009part0]
  decide
theorem ARow1009part1 : blocks rTable aTable 1009 977 34 = (217 : Int) := by
  exact blocks_piece rTable aTable 1009 977 34 29 1010 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1009 948 1010 (by decide)) (by decide)
theorem ARow1009part0 : blocks rTable aTable 1009 1009 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1009 1009 2 32 34 (-132) (217) (85)
    (by decide) (by decide) (by decide) (ARow1009part1) (by decide)
theorem ARow1009 : checkA 1009 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1009 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1009part0]
  decide
theorem RRow1008part1 : blocks chiPrefix (fun q => (q : Int)) 1008 976 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1008 976 33 30 1009 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1008 946 1009 (by decide)) (by decide)
theorem RRow1008part0 : blocks chiPrefix (fun q => (q : Int)) 1008 1008 1 = (1117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1008 1008 1 32 33 (1090) (27) (1117)
    (by decide) (by decide) (by decide) (RRow1008part1) (by decide)
theorem RRow1008 : checkR 1008 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1008part0]
  decide
theorem ARow1008part1 : blocks rTable aTable 1008 976 34 = (215 : Int) := by
  exact blocks_piece rTable aTable 1008 976 34 29 1009 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1008 947 1009 (by decide)) (by decide)
theorem ARow1008part0 : blocks rTable aTable 1008 1008 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1008 1008 2 32 34 (-132) (215) (83)
    (by decide) (by decide) (by decide) (ARow1008part1) (by decide)
theorem ARow1008 : checkA 1008 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1008 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1008part0]
  decide
theorem RRow1006part1 : blocks chiPrefix (fun q => (q : Int)) 1006 974 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1006 974 33 30 1007 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1006 944 1007 (by decide)) (by decide)
theorem RRow1006part0 : blocks chiPrefix (fun q => (q : Int)) 1006 1006 1 = (1117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1006 1006 1 32 33 (1087) (30) (1117)
    (by decide) (by decide) (by decide) (RRow1006part1) (by decide)
theorem RRow1006 : checkR 1006 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1006part0]
  decide
theorem ARow1006part1 : blocks rTable aTable 1006 974 34 = (215 : Int) := by
  exact blocks_piece rTable aTable 1006 974 34 29 1007 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1006 945 1007 (by decide)) (by decide)
theorem ARow1006part0 : blocks rTable aTable 1006 1006 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1006 1006 2 32 34 (-132) (215) (83)
    (by decide) (by decide) (by decide) (ARow1006part1) (by decide)
theorem ARow1006 : checkA 1006 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1006 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1006part0]
  decide
theorem RRow1005part1 : blocks chiPrefix (fun q => (q : Int)) 1005 973 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1005 973 33 30 1006 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1005 943 1006 (by decide)) (by decide)
theorem RRow1005part0 : blocks chiPrefix (fun q => (q : Int)) 1005 1005 1 = (1117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1005 1005 1 32 33 (1086) (31) (1117)
    (by decide) (by decide) (by decide) (RRow1005part1) (by decide)
theorem RRow1005 : checkR 1005 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1005part0]
  decide
theorem ARow1005part1 : blocks rTable aTable 1005 973 34 = (215 : Int) := by
  exact blocks_piece rTable aTable 1005 973 34 29 1006 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1005 944 1006 (by decide)) (by decide)
theorem ARow1005part0 : blocks rTable aTable 1005 1005 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1005 1005 2 32 34 (-132) (215) (83)
    (by decide) (by decide) (by decide) (ARow1005part1) (by decide)
theorem ARow1005 : checkA 1005 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1005 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1005part0]
  decide
theorem RRow1004part1 : blocks chiPrefix (fun q => (q : Int)) 1004 972 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1004 972 33 30 1005 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1004 942 1005 (by decide)) (by decide)
theorem RRow1004part0 : blocks chiPrefix (fun q => (q : Int)) 1004 1004 1 = (1117 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1004 1004 1 32 33 (1086) (31) (1117)
    (by decide) (by decide) (by decide) (RRow1004part1) (by decide)
theorem RRow1004 : checkR 1004 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1004part0]
  decide
theorem ARow1004part1 : blocks rTable aTable 1004 972 34 = (215 : Int) := by
  exact blocks_piece rTable aTable 1004 972 34 29 1005 (215) (0) (215)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1004 943 1005 (by decide)) (by decide)
theorem ARow1004part0 : blocks rTable aTable 1004 1004 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1004 1004 2 32 34 (-132) (215) (83)
    (by decide) (by decide) (by decide) (ARow1004part1) (by decide)
theorem ARow1004 : checkA 1004 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1004 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1004part0]
  decide
theorem RRow1003part1 : blocks chiPrefix (fun q => (q : Int)) 1003 971 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1003 971 33 30 1004 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1003 941 1004 (by decide)) (by decide)
theorem RRow1003part0 : blocks chiPrefix (fun q => (q : Int)) 1003 1003 1 = (1115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1003 1003 1 32 33 (1085) (30) (1115)
    (by decide) (by decide) (by decide) (RRow1003part1) (by decide)
theorem RRow1003 : checkR 1003 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1003part0]
  decide
theorem ARow1003part1 : blocks rTable aTable 1003 971 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 1003 971 34 29 1004 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1003 942 1004 (by decide)) (by decide)
theorem ARow1003part0 : blocks rTable aTable 1003 1003 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1003 1003 2 32 34 (-132) (213) (81)
    (by decide) (by decide) (by decide) (ARow1003part1) (by decide)
theorem ARow1003 : checkA 1003 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1003 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1003part0]
  decide
theorem RRow1001part1 : blocks chiPrefix (fun q => (q : Int)) 1001 969 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1001 969 33 30 1002 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1001 939 1002 (by decide)) (by decide)
theorem RRow1001part0 : blocks chiPrefix (fun q => (q : Int)) 1001 1001 1 = (1111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1001 1001 1 32 33 (1081) (30) (1111)
    (by decide) (by decide) (by decide) (RRow1001part1) (by decide)
theorem RRow1001 : checkR 1001 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1001part0]
  decide
theorem ARow1001part1 : blocks rTable aTable 1001 969 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 1001 969 34 29 1002 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1001 940 1002 (by decide)) (by decide)
theorem ARow1001part0 : blocks rTable aTable 1001 1001 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1001 1001 2 32 34 (-128) (213) (85)
    (by decide) (by decide) (by decide) (ARow1001part1) (by decide)
theorem ARow1001 : checkA 1001 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1001 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1001part0]
  decide
theorem RRow1000part1 : blocks chiPrefix (fun q => (q : Int)) 1000 968 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1000 968 33 30 1001 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1000 938 1001 (by decide)) (by decide)
theorem RRow1000part0 : blocks chiPrefix (fun q => (q : Int)) 1000 1000 1 = (1111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1000 1000 1 32 33 (1081) (30) (1111)
    (by decide) (by decide) (by decide) (RRow1000part1) (by decide)
theorem RRow1000 : checkR 1000 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1000part0]
  decide
theorem ARow1000part1 : blocks rTable aTable 1000 968 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 1000 968 34 29 1001 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1000 939 1001 (by decide)) (by decide)
theorem ARow1000part0 : blocks rTable aTable 1000 1000 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 1000 1000 2 32 34 (-128) (213) (85)
    (by decide) (by decide) (by decide) (ARow1000part1) (by decide)
theorem ARow1000 : checkA 1000 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1000 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1000part0]
  decide
theorem RRow999part1 : blocks chiPrefix (fun q => (q : Int)) 999 967 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 999 967 33 30 1000 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 999 937 1000 (by decide)) (by decide)
theorem RRow999part0 : blocks chiPrefix (fun q => (q : Int)) 999 999 1 = (1111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 999 999 1 32 33 (1080) (31) (1111)
    (by decide) (by decide) (by decide) (RRow999part1) (by decide)
theorem RRow999 : checkR 999 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow999part0]
  decide
theorem ARow999part1 : blocks rTable aTable 999 967 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 999 967 34 29 1000 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 999 938 1000 (by decide)) (by decide)
theorem ARow999part0 : blocks rTable aTable 999 999 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 999 999 2 32 34 (-128) (213) (85)
    (by decide) (by decide) (by decide) (ARow999part1) (by decide)
theorem ARow999 : checkA 999 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (999 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow999part0]
  decide
theorem RRow997part1 : blocks chiPrefix (fun q => (q : Int)) 997 965 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 997 965 33 30 998 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 997 935 998 (by decide)) (by decide)
theorem RRow997part0 : blocks chiPrefix (fun q => (q : Int)) 997 997 1 = (1109 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 997 997 1 32 33 (1075) (34) (1109)
    (by decide) (by decide) (by decide) (RRow997part1) (by decide)
theorem RRow997 : checkR 997 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow997part0]
  decide
theorem ARow997part1 : blocks rTable aTable 997 965 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 997 965 34 29 998 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 997 936 998 (by decide)) (by decide)
theorem ARow997part0 : blocks rTable aTable 997 997 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 997 997 2 32 34 (-126) (213) (87)
    (by decide) (by decide) (by decide) (ARow997part1) (by decide)
theorem ARow997 : checkA 997 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (997 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow997part0]
  decide
theorem RRow996part1 : blocks chiPrefix (fun q => (q : Int)) 996 964 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 996 964 33 30 997 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 996 934 997 (by decide)) (by decide)
theorem RRow996part0 : blocks chiPrefix (fun q => (q : Int)) 996 996 1 = (1109 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 996 996 1 32 33 (1074) (35) (1109)
    (by decide) (by decide) (by decide) (RRow996part1) (by decide)
theorem RRow996 : checkR 996 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow996part0]
  decide
theorem ARow996part1 : blocks rTable aTable 996 964 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 996 964 34 29 997 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 996 935 997 (by decide)) (by decide)
theorem ARow996part0 : blocks rTable aTable 996 996 2 = (87 : Int) := by
  exact blocks_piece rTable aTable 996 996 2 32 34 (-126) (213) (87)
    (by decide) (by decide) (by decide) (ARow996part1) (by decide)
theorem ARow996 : checkA 996 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (996 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow996part0]
  decide
theorem RRow995part1 : blocks chiPrefix (fun q => (q : Int)) 995 963 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 995 963 33 30 996 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 995 933 996 (by decide)) (by decide)
theorem RRow995part0 : blocks chiPrefix (fun q => (q : Int)) 995 995 1 = (1105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 995 995 1 32 33 (1072) (33) (1105)
    (by decide) (by decide) (by decide) (RRow995part1) (by decide)
theorem RRow995 : checkR 995 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow995part0]
  decide
theorem ARow995part1 : blocks rTable aTable 995 963 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 995 963 34 29 996 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 995 934 996 (by decide)) (by decide)
theorem ARow995part0 : blocks rTable aTable 995 995 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 995 995 2 32 34 (-122) (213) (91)
    (by decide) (by decide) (by decide) (ARow995part1) (by decide)
theorem ARow995 : checkA 995 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (995 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow995part0]
  decide
theorem RRow994part1 : blocks chiPrefix (fun q => (q : Int)) 994 962 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 994 962 33 30 995 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 994 932 995 (by decide)) (by decide)
theorem RRow994part0 : blocks chiPrefix (fun q => (q : Int)) 994 994 1 = (1105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 994 994 1 32 33 (1072) (33) (1105)
    (by decide) (by decide) (by decide) (RRow994part1) (by decide)
theorem RRow994 : checkR 994 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow994part0]
  decide
theorem ARow994part1 : blocks rTable aTable 994 962 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 994 962 34 29 995 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 994 933 995 (by decide)) (by decide)
theorem ARow994part0 : blocks rTable aTable 994 994 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 994 994 2 32 34 (-122) (213) (91)
    (by decide) (by decide) (by decide) (ARow994part1) (by decide)
theorem ARow994 : checkA 994 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (994 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow994part0]
  decide
theorem RHigh48single0 : (List.range' 769 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1013 && true) = true
  simp only [RRow1013, Bool.true_and]
theorem RHigh48prefix0 : (List.range' 769 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh48single0
theorem RHigh48single1 : (List.range' 770 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1012 && true) = true
  simp only [RRow1012, Bool.true_and]
theorem RHigh48prefix1 : (List.range' 769 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 1 1 RHigh48prefix0 RHigh48single1
theorem RHigh48single2 : (List.range' 771 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1010 && true) = true
  simp only [RRow1010, Bool.true_and]
theorem RHigh48prefix2 : (List.range' 769 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 2 1 RHigh48prefix1 RHigh48single2
theorem RHigh48single3 : (List.range' 772 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1009 && true) = true
  simp only [RRow1009, Bool.true_and]
theorem RHigh48prefix3 : (List.range' 769 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 3 1 RHigh48prefix2 RHigh48single3
theorem RHigh48single4 : (List.range' 773 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1008 && true) = true
  simp only [RRow1008, Bool.true_and]
theorem RHigh48prefix4 : (List.range' 769 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 4 1 RHigh48prefix3 RHigh48single4
theorem RHigh48single5 : (List.range' 774 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1006 && true) = true
  simp only [RRow1006, Bool.true_and]
theorem RHigh48prefix5 : (List.range' 769 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 5 1 RHigh48prefix4 RHigh48single5
theorem RHigh48single6 : (List.range' 775 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1005 && true) = true
  simp only [RRow1005, Bool.true_and]
theorem RHigh48prefix6 : (List.range' 769 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 6 1 RHigh48prefix5 RHigh48single6
theorem RHigh48single7 : (List.range' 776 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1004 && true) = true
  simp only [RRow1004, Bool.true_and]
theorem RHigh48prefix7 : (List.range' 769 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 7 1 RHigh48prefix6 RHigh48single7
theorem RHigh48single8 : (List.range' 777 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1003 && true) = true
  simp only [RRow1003, Bool.true_and]
theorem RHigh48prefix8 : (List.range' 769 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 8 1 RHigh48prefix7 RHigh48single8
theorem RHigh48single9 : (List.range' 778 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1001 && true) = true
  simp only [RRow1001, Bool.true_and]
theorem RHigh48prefix9 : (List.range' 769 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 9 1 RHigh48prefix8 RHigh48single9
theorem RHigh48single10 : (List.range' 779 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1000 && true) = true
  simp only [RRow1000, Bool.true_and]
theorem RHigh48prefix10 : (List.range' 769 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 10 1 RHigh48prefix9 RHigh48single10
theorem RHigh48single11 : (List.range' 780 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 999 && true) = true
  simp only [RRow999, Bool.true_and]
theorem RHigh48prefix11 : (List.range' 769 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 11 1 RHigh48prefix10 RHigh48single11
theorem RHigh48single12 : (List.range' 781 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 997 && true) = true
  simp only [RRow997, Bool.true_and]
theorem RHigh48prefix12 : (List.range' 769 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 12 1 RHigh48prefix11 RHigh48single12
theorem RHigh48single13 : (List.range' 782 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 996 && true) = true
  simp only [RRow996, Bool.true_and]
theorem RHigh48prefix13 : (List.range' 769 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 13 1 RHigh48prefix12 RHigh48single13
theorem RHigh48single14 : (List.range' 783 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 995 && true) = true
  simp only [RRow995, Bool.true_and]
theorem RHigh48prefix14 : (List.range' 769 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 14 1 RHigh48prefix13 RHigh48single14
theorem RHigh48single15 : (List.range' 784 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 994 && true) = true
  simp only [RRow994, Bool.true_and]
theorem RHigh48prefix15 : (List.range' 769 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 769 15 1 RHigh48prefix14 RHigh48single15
theorem RHigh48 : (List.range' 769 16).all (fun k => checkR (limit/k)) = true := RHigh48prefix15
theorem AHigh48single0 : (List.range' 769 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1013 && true) = true
  simp only [ARow1013, Bool.true_and]
theorem AHigh48prefix0 : (List.range' 769 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh48single0
theorem AHigh48single1 : (List.range' 770 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1012 && true) = true
  simp only [ARow1012, Bool.true_and]
theorem AHigh48prefix1 : (List.range' 769 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 1 1 AHigh48prefix0 AHigh48single1
theorem AHigh48single2 : (List.range' 771 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1010 && true) = true
  simp only [ARow1010, Bool.true_and]
theorem AHigh48prefix2 : (List.range' 769 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 2 1 AHigh48prefix1 AHigh48single2
theorem AHigh48single3 : (List.range' 772 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1009 && true) = true
  simp only [ARow1009, Bool.true_and]
theorem AHigh48prefix3 : (List.range' 769 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 3 1 AHigh48prefix2 AHigh48single3
theorem AHigh48single4 : (List.range' 773 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1008 && true) = true
  simp only [ARow1008, Bool.true_and]
theorem AHigh48prefix4 : (List.range' 769 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 4 1 AHigh48prefix3 AHigh48single4
theorem AHigh48single5 : (List.range' 774 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1006 && true) = true
  simp only [ARow1006, Bool.true_and]
theorem AHigh48prefix5 : (List.range' 769 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 5 1 AHigh48prefix4 AHigh48single5
theorem AHigh48single6 : (List.range' 775 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1005 && true) = true
  simp only [ARow1005, Bool.true_and]
theorem AHigh48prefix6 : (List.range' 769 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 6 1 AHigh48prefix5 AHigh48single6
theorem AHigh48single7 : (List.range' 776 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1004 && true) = true
  simp only [ARow1004, Bool.true_and]
theorem AHigh48prefix7 : (List.range' 769 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 7 1 AHigh48prefix6 AHigh48single7
theorem AHigh48single8 : (List.range' 777 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1003 && true) = true
  simp only [ARow1003, Bool.true_and]
theorem AHigh48prefix8 : (List.range' 769 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 8 1 AHigh48prefix7 AHigh48single8
theorem AHigh48single9 : (List.range' 778 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1001 && true) = true
  simp only [ARow1001, Bool.true_and]
theorem AHigh48prefix9 : (List.range' 769 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 9 1 AHigh48prefix8 AHigh48single9
theorem AHigh48single10 : (List.range' 779 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1000 && true) = true
  simp only [ARow1000, Bool.true_and]
theorem AHigh48prefix10 : (List.range' 769 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 10 1 AHigh48prefix9 AHigh48single10
theorem AHigh48single11 : (List.range' 780 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 999 && true) = true
  simp only [ARow999, Bool.true_and]
theorem AHigh48prefix11 : (List.range' 769 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 11 1 AHigh48prefix10 AHigh48single11
theorem AHigh48single12 : (List.range' 781 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 997 && true) = true
  simp only [ARow997, Bool.true_and]
theorem AHigh48prefix12 : (List.range' 769 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 12 1 AHigh48prefix11 AHigh48single12
theorem AHigh48single13 : (List.range' 782 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 996 && true) = true
  simp only [ARow996, Bool.true_and]
theorem AHigh48prefix13 : (List.range' 769 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 13 1 AHigh48prefix12 AHigh48single13
theorem AHigh48single14 : (List.range' 783 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 995 && true) = true
  simp only [ARow995, Bool.true_and]
theorem AHigh48prefix14 : (List.range' 769 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 14 1 AHigh48prefix13 AHigh48single14
theorem AHigh48single15 : (List.range' 784 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 994 && true) = true
  simp only [ARow994, Bool.true_and]
theorem AHigh48prefix15 : (List.range' 769 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 769 15 1 AHigh48prefix14 AHigh48single15
theorem AHigh48 : (List.range' 769 16).all (fun k => checkA (limit/k)) = true := AHigh48prefix15
end SunIdealNumeric

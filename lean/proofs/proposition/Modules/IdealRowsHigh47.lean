import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1035part1 : blocks chiPrefix (fun q => (q : Int)) 1035 1003 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1035 1003 33 31 1036 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1035 972 1036 (by decide)) (by decide)
theorem RRow1035part0 : blocks chiPrefix (fun q => (q : Int)) 1035 1035 1 = (1152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1035 1035 1 32 33 (1118) (34) (1152)
    (by decide) (by decide) (by decide) (RRow1035part1) (by decide)
theorem RRow1035 : checkR 1035 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1035part0]
  decide
theorem ARow1035part1 : blocks rTable aTable 1035 1003 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1035 1003 34 30 1036 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1035 973 1036 (by decide)) (by decide)
theorem ARow1035part0 : blocks rTable aTable 1035 1035 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 1035 1035 2 32 34 (-107) (212) (105)
    (by decide) (by decide) (by decide) (ARow1035part1) (by decide)
theorem ARow1035 : checkA 1035 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1035 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1035part0]
  decide
theorem RRow1033part1 : blocks chiPrefix (fun q => (q : Int)) 1033 1001 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1033 1001 33 31 1034 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1033 970 1034 (by decide)) (by decide)
theorem RRow1033part0 : blocks chiPrefix (fun q => (q : Int)) 1033 1033 1 = (1152 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1033 1033 1 32 33 (1116) (36) (1152)
    (by decide) (by decide) (by decide) (RRow1033part1) (by decide)
theorem RRow1033 : checkR 1033 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1033part0]
  decide
theorem ARow1033part1 : blocks rTable aTable 1033 1001 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1033 1001 34 30 1034 (212) (0) (212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1033 971 1034 (by decide)) (by decide)
theorem ARow1033part0 : blocks rTable aTable 1033 1033 2 = (105 : Int) := by
  exact blocks_piece rTable aTable 1033 1033 2 32 34 (-107) (212) (105)
    (by decide) (by decide) (by decide) (ARow1033part1) (by decide)
theorem ARow1033 : checkA 1033 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1033 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1033part0]
  decide
theorem RRow1032part1 : blocks chiPrefix (fun q => (q : Int)) 1032 1000 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1032 1000 33 31 1033 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1032 969 1033 (by decide)) (by decide)
theorem RRow1032part0 : blocks chiPrefix (fun q => (q : Int)) 1032 1032 1 = (1150 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1032 1032 1 32 33 (1115) (35) (1150)
    (by decide) (by decide) (by decide) (RRow1032part1) (by decide)
theorem RRow1032 : checkR 1032 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1032part0]
  decide
theorem ARow1032part1 : blocks rTable aTable 1032 1000 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1032 1000 34 30 1033 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1032 970 1033 (by decide)) (by decide)
theorem ARow1032part0 : blocks rTable aTable 1032 1032 2 = (103 : Int) := by
  exact blocks_piece rTable aTable 1032 1032 2 32 34 (-107) (210) (103)
    (by decide) (by decide) (by decide) (ARow1032part1) (by decide)
theorem ARow1032 : checkA 1032 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1032 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1032part0]
  decide
theorem RRow1030part1 : blocks chiPrefix (fun q => (q : Int)) 1030 998 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1030 998 33 31 1031 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1030 967 1031 (by decide)) (by decide)
theorem RRow1030part0 : blocks chiPrefix (fun q => (q : Int)) 1030 1030 1 = (1146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1030 1030 1 32 33 (1112) (34) (1146)
    (by decide) (by decide) (by decide) (RRow1030part1) (by decide)
theorem RRow1030 : checkR 1030 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1030part0]
  decide
theorem ARow1030part1 : blocks rTable aTable 1030 998 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1030 998 34 30 1031 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1030 968 1031 (by decide)) (by decide)
theorem ARow1030part0 : blocks rTable aTable 1030 1030 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1030 1030 2 32 34 (-111) (210) (99)
    (by decide) (by decide) (by decide) (ARow1030part1) (by decide)
theorem ARow1030 : checkA 1030 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1030 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1030part0]
  decide
theorem RRow1029part1 : blocks chiPrefix (fun q => (q : Int)) 1029 997 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1029 997 33 31 1030 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1029 966 1030 (by decide)) (by decide)
theorem RRow1029part0 : blocks chiPrefix (fun q => (q : Int)) 1029 1029 1 = (1146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1029 1029 1 32 33 (1112) (34) (1146)
    (by decide) (by decide) (by decide) (RRow1029part1) (by decide)
theorem RRow1029 : checkR 1029 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1029part0]
  decide
theorem ARow1029part1 : blocks rTable aTable 1029 997 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1029 997 34 30 1030 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1029 967 1030 (by decide)) (by decide)
theorem ARow1029part0 : blocks rTable aTable 1029 1029 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1029 1029 2 32 34 (-111) (210) (99)
    (by decide) (by decide) (by decide) (ARow1029part1) (by decide)
theorem ARow1029 : checkA 1029 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1029 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1029part0]
  decide
theorem RRow1028part1 : blocks chiPrefix (fun q => (q : Int)) 1028 996 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1028 996 33 31 1029 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1028 965 1029 (by decide)) (by decide)
theorem RRow1028part0 : blocks chiPrefix (fun q => (q : Int)) 1028 1028 1 = (1146 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1028 1028 1 32 33 (1112) (34) (1146)
    (by decide) (by decide) (by decide) (RRow1028part1) (by decide)
theorem RRow1028 : checkR 1028 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1028part0]
  decide
theorem ARow1028part1 : blocks rTable aTable 1028 996 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1028 996 34 30 1029 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1028 966 1029 (by decide)) (by decide)
theorem ARow1028part0 : blocks rTable aTable 1028 1028 2 = (99 : Int) := by
  exact blocks_piece rTable aTable 1028 1028 2 32 34 (-111) (210) (99)
    (by decide) (by decide) (by decide) (ARow1028part1) (by decide)
theorem ARow1028 : checkA 1028 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1028 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1028part0]
  decide
theorem RRow1026part1 : blocks chiPrefix (fun q => (q : Int)) 1026 994 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1026 994 33 31 1027 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1026 963 1027 (by decide)) (by decide)
theorem RRow1026part0 : blocks chiPrefix (fun q => (q : Int)) 1026 1026 1 = (1144 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1026 1026 1 32 33 (1111) (33) (1144)
    (by decide) (by decide) (by decide) (RRow1026part1) (by decide)
theorem RRow1026 : checkR 1026 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1026part0]
  decide
theorem ARow1026part1 : blocks rTable aTable 1026 994 34 = (208 : Int) := by
  exact blocks_piece rTable aTable 1026 994 34 30 1027 (208) (0) (208)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1026 964 1027 (by decide)) (by decide)
theorem ARow1026part0 : blocks rTable aTable 1026 1026 2 = (97 : Int) := by
  exact blocks_piece rTable aTable 1026 1026 2 32 34 (-111) (208) (97)
    (by decide) (by decide) (by decide) (ARow1026part1) (by decide)
theorem ARow1026 : checkA 1026 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1026 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1026part0]
  decide
theorem RRow1025part1 : blocks chiPrefix (fun q => (q : Int)) 1025 993 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1025 993 33 31 1026 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1025 962 1026 (by decide)) (by decide)
theorem RRow1025part0 : blocks chiPrefix (fun q => (q : Int)) 1025 1025 1 = (1136 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1025 1025 1 32 33 (1106) (30) (1136)
    (by decide) (by decide) (by decide) (RRow1025part1) (by decide)
theorem RRow1025 : checkR 1025 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1025part0]
  decide
theorem ARow1025part1 : blocks rTable aTable 1025 993 34 = (224 : Int) := by
  exact blocks_piece rTable aTable 1025 993 34 30 1026 (224) (0) (224)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1025 963 1026 (by decide)) (by decide)
theorem ARow1025part0 : blocks rTable aTable 1025 1025 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 1025 1025 2 32 34 (-135) (224) (89)
    (by decide) (by decide) (by decide) (ARow1025part1) (by decide)
theorem ARow1025 : checkA 1025 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1025 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1025part0]
  decide
theorem RRow1024part1 : blocks chiPrefix (fun q => (q : Int)) 1024 992 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1024 992 33 31 1025 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1024 961 1025 (by decide)) (by decide)
theorem RRow1024part0 : blocks chiPrefix (fun q => (q : Int)) 1024 1024 1 = (1134 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1024 1024 1 32 33 (1105) (29) (1134)
    (by decide) (by decide) (by decide) (RRow1024part1) (by decide)
theorem RRow1024 : checkR 1024 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1024part0]
  decide
theorem ARow1024part1 : blocks rTable aTable 1024 992 34 = (224 : Int) := by
  exact blocks_piece rTable aTable 1024 992 34 30 1025 (224) (0) (224)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1024 962 1025 (by decide)) (by decide)
theorem ARow1024part0 : blocks rTable aTable 1024 1024 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1024 1024 2 32 34 (-133) (224) (91)
    (by decide) (by decide) (by decide) (ARow1024part1) (by decide)
theorem ARow1024 : checkA 1024 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1024 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1024part0]
  decide
theorem RRow1022part1 : blocks chiPrefix (fun q => (q : Int)) 1022 990 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1022 990 33 30 1023 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1022 960 1023 (by decide)) (by decide)
theorem RRow1022part0 : blocks chiPrefix (fun q => (q : Int)) 1022 1022 1 = (1133 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1022 1022 1 32 33 (1102) (31) (1133)
    (by decide) (by decide) (by decide) (RRow1022part1) (by decide)
theorem RRow1022 : checkR 1022 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1022part0]
  decide
theorem ARow1022part1 : blocks rTable aTable 1022 990 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 1022 990 35 29 1023 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1022 961 1023 (by decide)) (by decide)
theorem ARow1022part0 : blocks rTable aTable 1022 1022 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1022 1022 2 32 35 (-148) (239) (91)
    (by decide) (by decide) (by decide) (ARow1022part1) (by decide)
theorem ARow1022 : checkA 1022 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1022 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1022part0]
  decide
theorem RRow1021part1 : blocks chiPrefix (fun q => (q : Int)) 1021 989 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1021 989 33 30 1022 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1021 959 1022 (by decide)) (by decide)
theorem RRow1021part0 : blocks chiPrefix (fun q => (q : Int)) 1021 1021 1 = (1133 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1021 1021 1 32 33 (1102) (31) (1133)
    (by decide) (by decide) (by decide) (RRow1021part1) (by decide)
theorem RRow1021 : checkR 1021 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1021part0]
  decide
theorem ARow1021part1 : blocks rTable aTable 1021 989 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 1021 989 35 29 1022 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1021 960 1022 (by decide)) (by decide)
theorem ARow1021part0 : blocks rTable aTable 1021 1021 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1021 1021 2 32 35 (-148) (239) (91)
    (by decide) (by decide) (by decide) (ARow1021part1) (by decide)
theorem ARow1021 : checkA 1021 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1021 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1021part0]
  decide
theorem RRow1020part1 : blocks chiPrefix (fun q => (q : Int)) 1020 988 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1020 988 33 30 1021 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1020 958 1021 (by decide)) (by decide)
theorem RRow1020part0 : blocks chiPrefix (fun q => (q : Int)) 1020 1020 1 = (1133 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1020 1020 1 32 33 (1101) (32) (1133)
    (by decide) (by decide) (by decide) (RRow1020part1) (by decide)
theorem RRow1020 : checkR 1020 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1020part0]
  decide
theorem ARow1020part1 : blocks rTable aTable 1020 988 35 = (239 : Int) := by
  exact blocks_piece rTable aTable 1020 988 35 29 1021 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1020 959 1021 (by decide)) (by decide)
theorem ARow1020part0 : blocks rTable aTable 1020 1020 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 1020 1020 2 32 35 (-148) (239) (91)
    (by decide) (by decide) (by decide) (ARow1020part1) (by decide)
theorem ARow1020 : checkA 1020 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1020 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1020part0]
  decide
theorem RRow1018part1 : blocks chiPrefix (fun q => (q : Int)) 1018 986 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1018 986 33 30 1019 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1018 956 1019 (by decide)) (by decide)
theorem RRow1018part0 : blocks chiPrefix (fun q => (q : Int)) 1018 1018 1 = (1131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1018 1018 1 32 33 (1099) (32) (1131)
    (by decide) (by decide) (by decide) (RRow1018part1) (by decide)
theorem RRow1018 : checkR 1018 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1018part0]
  decide
theorem ARow1018part1 : blocks rTable aTable 1018 986 34 = (221 : Int) := by
  exact blocks_piece rTable aTable 1018 986 34 29 1019 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1018 957 1019 (by decide)) (by decide)
theorem ARow1018part0 : blocks rTable aTable 1018 1018 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 1018 1018 2 32 34 (-132) (221) (89)
    (by decide) (by decide) (by decide) (ARow1018part1) (by decide)
theorem ARow1018 : checkA 1018 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1018 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1018part0]
  decide
theorem RRow1017part1 : blocks chiPrefix (fun q => (q : Int)) 1017 985 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1017 985 33 30 1018 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1017 955 1018 (by decide)) (by decide)
theorem RRow1017part0 : blocks chiPrefix (fun q => (q : Int)) 1017 1017 1 = (1131 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1017 1017 1 32 33 (1098) (33) (1131)
    (by decide) (by decide) (by decide) (RRow1017part1) (by decide)
theorem RRow1017 : checkR 1017 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1017part0]
  decide
theorem ARow1017part1 : blocks rTable aTable 1017 985 34 = (221 : Int) := by
  exact blocks_piece rTable aTable 1017 985 34 29 1018 (221) (0) (221)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1017 956 1018 (by decide)) (by decide)
theorem ARow1017part0 : blocks rTable aTable 1017 1017 2 = (89 : Int) := by
  exact blocks_piece rTable aTable 1017 1017 2 32 34 (-132) (221) (89)
    (by decide) (by decide) (by decide) (ARow1017part1) (by decide)
theorem ARow1017 : checkA 1017 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1017 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1017part0]
  decide
theorem RRow1016part1 : blocks chiPrefix (fun q => (q : Int)) 1016 984 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1016 984 33 30 1017 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1016 954 1017 (by decide)) (by decide)
theorem RRow1016part0 : blocks chiPrefix (fun q => (q : Int)) 1016 1016 1 = (1125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1016 1016 1 32 33 (1095) (30) (1125)
    (by decide) (by decide) (by decide) (RRow1016part1) (by decide)
theorem RRow1016 : checkR 1016 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1016part0]
  decide
theorem ARow1016part1 : blocks rTable aTable 1016 984 34 = (217 : Int) := by
  exact blocks_piece rTable aTable 1016 984 34 29 1017 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1016 955 1017 (by decide)) (by decide)
theorem ARow1016part0 : blocks rTable aTable 1016 1016 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1016 1016 2 32 34 (-134) (217) (83)
    (by decide) (by decide) (by decide) (ARow1016part1) (by decide)
theorem ARow1016 : checkA 1016 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1016 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1016part0]
  decide
theorem RRow1014part1 : blocks chiPrefix (fun q => (q : Int)) 1014 982 33 = (29 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1014 982 33 30 1015 (29) (0) (29)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1014 952 1015 (by decide)) (by decide)
theorem RRow1014part0 : blocks chiPrefix (fun q => (q : Int)) 1014 1014 1 = (1125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1014 1014 1 32 33 (1096) (29) (1125)
    (by decide) (by decide) (by decide) (RRow1014part1) (by decide)
theorem RRow1014 : checkR 1014 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1014part0]
  decide
theorem ARow1014part1 : blocks rTable aTable 1014 982 34 = (217 : Int) := by
  exact blocks_piece rTable aTable 1014 982 34 29 1015 (217) (0) (217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1014 953 1015 (by decide)) (by decide)
theorem ARow1014part0 : blocks rTable aTable 1014 1014 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1014 1014 2 32 34 (-134) (217) (83)
    (by decide) (by decide) (by decide) (ARow1014part1) (by decide)
theorem ARow1014 : checkA 1014 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1014 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1014part0]
  decide
theorem RHigh47single0 : (List.range' 753 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1035 && true) = true
  simp only [RRow1035, Bool.true_and]
theorem RHigh47prefix0 : (List.range' 753 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh47single0
theorem RHigh47single1 : (List.range' 754 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1033 && true) = true
  simp only [RRow1033, Bool.true_and]
theorem RHigh47prefix1 : (List.range' 753 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 1 1 RHigh47prefix0 RHigh47single1
theorem RHigh47single2 : (List.range' 755 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1032 && true) = true
  simp only [RRow1032, Bool.true_and]
theorem RHigh47prefix2 : (List.range' 753 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 2 1 RHigh47prefix1 RHigh47single2
theorem RHigh47single3 : (List.range' 756 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1030 && true) = true
  simp only [RRow1030, Bool.true_and]
theorem RHigh47prefix3 : (List.range' 753 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 3 1 RHigh47prefix2 RHigh47single3
theorem RHigh47single4 : (List.range' 757 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1029 && true) = true
  simp only [RRow1029, Bool.true_and]
theorem RHigh47prefix4 : (List.range' 753 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 4 1 RHigh47prefix3 RHigh47single4
theorem RHigh47single5 : (List.range' 758 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1028 && true) = true
  simp only [RRow1028, Bool.true_and]
theorem RHigh47prefix5 : (List.range' 753 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 5 1 RHigh47prefix4 RHigh47single5
theorem RHigh47single6 : (List.range' 759 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1026 && true) = true
  simp only [RRow1026, Bool.true_and]
theorem RHigh47prefix6 : (List.range' 753 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 6 1 RHigh47prefix5 RHigh47single6
theorem RHigh47single7 : (List.range' 760 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1025 && true) = true
  simp only [RRow1025, Bool.true_and]
theorem RHigh47prefix7 : (List.range' 753 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 7 1 RHigh47prefix6 RHigh47single7
theorem RHigh47single8 : (List.range' 761 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1024 && true) = true
  simp only [RRow1024, Bool.true_and]
theorem RHigh47prefix8 : (List.range' 753 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 8 1 RHigh47prefix7 RHigh47single8
theorem RHigh47single9 : (List.range' 762 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1022 && true) = true
  simp only [RRow1022, Bool.true_and]
theorem RHigh47prefix9 : (List.range' 753 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 9 1 RHigh47prefix8 RHigh47single9
theorem RHigh47single10 : (List.range' 763 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1021 && true) = true
  simp only [RRow1021, Bool.true_and]
theorem RHigh47prefix10 : (List.range' 753 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 10 1 RHigh47prefix9 RHigh47single10
theorem RHigh47single11 : (List.range' 764 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1020 && true) = true
  simp only [RRow1020, Bool.true_and]
theorem RHigh47prefix11 : (List.range' 753 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 11 1 RHigh47prefix10 RHigh47single11
theorem RHigh47single12 : (List.range' 765 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1018 && true) = true
  simp only [RRow1018, Bool.true_and]
theorem RHigh47prefix12 : (List.range' 753 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 12 1 RHigh47prefix11 RHigh47single12
theorem RHigh47single13 : (List.range' 766 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1017 && true) = true
  simp only [RRow1017, Bool.true_and]
theorem RHigh47prefix13 : (List.range' 753 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 13 1 RHigh47prefix12 RHigh47single13
theorem RHigh47single14 : (List.range' 767 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1016 && true) = true
  simp only [RRow1016, Bool.true_and]
theorem RHigh47prefix14 : (List.range' 753 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 14 1 RHigh47prefix13 RHigh47single14
theorem RHigh47single15 : (List.range' 768 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1014 && true) = true
  simp only [RRow1014, Bool.true_and]
theorem RHigh47prefix15 : (List.range' 753 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 753 15 1 RHigh47prefix14 RHigh47single15
theorem RHigh47 : (List.range' 753 16).all (fun k => checkR (limit/k)) = true := RHigh47prefix15
theorem AHigh47single0 : (List.range' 753 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1035 && true) = true
  simp only [ARow1035, Bool.true_and]
theorem AHigh47prefix0 : (List.range' 753 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh47single0
theorem AHigh47single1 : (List.range' 754 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1033 && true) = true
  simp only [ARow1033, Bool.true_and]
theorem AHigh47prefix1 : (List.range' 753 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 1 1 AHigh47prefix0 AHigh47single1
theorem AHigh47single2 : (List.range' 755 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1032 && true) = true
  simp only [ARow1032, Bool.true_and]
theorem AHigh47prefix2 : (List.range' 753 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 2 1 AHigh47prefix1 AHigh47single2
theorem AHigh47single3 : (List.range' 756 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1030 && true) = true
  simp only [ARow1030, Bool.true_and]
theorem AHigh47prefix3 : (List.range' 753 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 3 1 AHigh47prefix2 AHigh47single3
theorem AHigh47single4 : (List.range' 757 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1029 && true) = true
  simp only [ARow1029, Bool.true_and]
theorem AHigh47prefix4 : (List.range' 753 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 4 1 AHigh47prefix3 AHigh47single4
theorem AHigh47single5 : (List.range' 758 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1028 && true) = true
  simp only [ARow1028, Bool.true_and]
theorem AHigh47prefix5 : (List.range' 753 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 5 1 AHigh47prefix4 AHigh47single5
theorem AHigh47single6 : (List.range' 759 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1026 && true) = true
  simp only [ARow1026, Bool.true_and]
theorem AHigh47prefix6 : (List.range' 753 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 6 1 AHigh47prefix5 AHigh47single6
theorem AHigh47single7 : (List.range' 760 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1025 && true) = true
  simp only [ARow1025, Bool.true_and]
theorem AHigh47prefix7 : (List.range' 753 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 7 1 AHigh47prefix6 AHigh47single7
theorem AHigh47single8 : (List.range' 761 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1024 && true) = true
  simp only [ARow1024, Bool.true_and]
theorem AHigh47prefix8 : (List.range' 753 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 8 1 AHigh47prefix7 AHigh47single8
theorem AHigh47single9 : (List.range' 762 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1022 && true) = true
  simp only [ARow1022, Bool.true_and]
theorem AHigh47prefix9 : (List.range' 753 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 9 1 AHigh47prefix8 AHigh47single9
theorem AHigh47single10 : (List.range' 763 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1021 && true) = true
  simp only [ARow1021, Bool.true_and]
theorem AHigh47prefix10 : (List.range' 753 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 10 1 AHigh47prefix9 AHigh47single10
theorem AHigh47single11 : (List.range' 764 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1020 && true) = true
  simp only [ARow1020, Bool.true_and]
theorem AHigh47prefix11 : (List.range' 753 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 11 1 AHigh47prefix10 AHigh47single11
theorem AHigh47single12 : (List.range' 765 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1018 && true) = true
  simp only [ARow1018, Bool.true_and]
theorem AHigh47prefix12 : (List.range' 753 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 12 1 AHigh47prefix11 AHigh47single12
theorem AHigh47single13 : (List.range' 766 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1017 && true) = true
  simp only [ARow1017, Bool.true_and]
theorem AHigh47prefix13 : (List.range' 753 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 13 1 AHigh47prefix12 AHigh47single13
theorem AHigh47single14 : (List.range' 767 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1016 && true) = true
  simp only [ARow1016, Bool.true_and]
theorem AHigh47prefix14 : (List.range' 753 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 14 1 AHigh47prefix13 AHigh47single14
theorem AHigh47single15 : (List.range' 768 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1014 && true) = true
  simp only [ARow1014, Bool.true_and]
theorem AHigh47prefix15 : (List.range' 753 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 753 15 1 AHigh47prefix14 AHigh47single15
theorem AHigh47 : (List.range' 753 16).all (fun k => checkA (limit/k)) = true := AHigh47prefix15
end SunIdealNumeric

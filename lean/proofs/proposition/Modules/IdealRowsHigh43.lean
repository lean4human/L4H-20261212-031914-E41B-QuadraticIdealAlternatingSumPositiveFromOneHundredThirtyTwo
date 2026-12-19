import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1131part2 : blocks chiPrefix (fun q => (q : Int)) 1131 1067 378 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1131 1067 378 2 1132 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1131 1065 1132 (by decide)) (by decide)
theorem RRow1131part1 : blocks chiPrefix (fun q => (q : Int)) 1131 1099 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1131 1099 33 32 378 (35) (1) (36)
    (by decide) (by decide) (by decide) (RRow1131part2) (by decide)
theorem RRow1131part0 : blocks chiPrefix (fun q => (q : Int)) 1131 1131 1 = (1256 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1131 1131 1 32 33 (1220) (36) (1256)
    (by decide) (by decide) (by decide) (RRow1131part1) (by decide)
theorem RRow1131 : checkR 1131 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1131part0]
  decide
theorem ARow1131part2 : blocks rTable aTable 1131 1067 566 = (629 : Int) := by
  exact blocks_piece rTable aTable 1131 1067 566 1 1132 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1131 1066 1132 (by decide)) (by decide)
theorem ARow1131part1 : blocks rTable aTable 1131 1099 34 = (216 : Int) := by
  exact blocks_piece rTable aTable 1131 1099 34 32 566 (-413) (629) (216)
    (by decide) (by decide) (by decide) (ARow1131part2) (by decide)
theorem ARow1131part0 : blocks rTable aTable 1131 1131 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 1131 1131 2 32 34 (-143) (216) (73)
    (by decide) (by decide) (by decide) (ARow1131part1) (by decide)
theorem ARow1131 : checkA 1131 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1131 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1131part0]
  decide
theorem RRow1129part2 : blocks chiPrefix (fun q => (q : Int)) 1129 1065 377 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1129 1065 377 2 1130 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1129 1063 1130 (by decide)) (by decide)
theorem RRow1129part1 : blocks chiPrefix (fun q => (q : Int)) 1129 1097 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1129 1097 33 32 377 (33) (3) (36)
    (by decide) (by decide) (by decide) (RRow1129part2) (by decide)
theorem RRow1129part0 : blocks chiPrefix (fun q => (q : Int)) 1129 1129 1 = (1256 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1129 1129 1 32 33 (1220) (36) (1256)
    (by decide) (by decide) (by decide) (RRow1129part1) (by decide)
theorem RRow1129 : checkR 1129 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1129part0]
  decide
theorem ARow1129part2 : blocks rTable aTable 1129 1065 565 = (629 : Int) := by
  exact blocks_piece rTable aTable 1129 1065 565 1 1130 (629) (0) (629)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1129 1064 1130 (by decide)) (by decide)
theorem ARow1129part1 : blocks rTable aTable 1129 1097 34 = (216 : Int) := by
  exact blocks_piece rTable aTable 1129 1097 34 32 565 (-413) (629) (216)
    (by decide) (by decide) (by decide) (ARow1129part2) (by decide)
theorem ARow1129part0 : blocks rTable aTable 1129 1129 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 1129 1129 2 32 34 (-143) (216) (73)
    (by decide) (by decide) (by decide) (ARow1129part1) (by decide)
theorem ARow1129 : checkA 1129 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1129 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1129part0]
  decide
theorem RRow1127part2 : blocks chiPrefix (fun q => (q : Int)) 1127 1063 376 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1127 1063 376 2 1128 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1127 1061 1128 (by decide)) (by decide)
theorem RRow1127part1 : blocks chiPrefix (fun q => (q : Int)) 1127 1095 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1127 1095 33 32 376 (35) (2) (37)
    (by decide) (by decide) (by decide) (RRow1127part2) (by decide)
theorem RRow1127part0 : blocks chiPrefix (fun q => (q : Int)) 1127 1127 1 = (1254 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1127 1127 1 32 33 (1217) (37) (1254)
    (by decide) (by decide) (by decide) (RRow1127part1) (by decide)
theorem RRow1127 : checkR 1127 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1127part0]
  decide
theorem ARow1127part2 : blocks rTable aTable 1127 1063 564 = (627 : Int) := by
  exact blocks_piece rTable aTable 1127 1063 564 1 1128 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1127 1062 1128 (by decide)) (by decide)
theorem ARow1127part1 : blocks rTable aTable 1127 1095 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1127 1095 34 32 564 (-413) (627) (214)
    (by decide) (by decide) (by decide) (ARow1127part2) (by decide)
theorem ARow1127part0 : blocks rTable aTable 1127 1127 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 1127 1127 2 32 34 (-143) (214) (71)
    (by decide) (by decide) (by decide) (ARow1127part1) (by decide)
theorem ARow1127 : checkA 1127 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1127 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1127part0]
  decide
theorem RRow1126part2 : blocks chiPrefix (fun q => (q : Int)) 1126 1062 376 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1126 1062 376 2 1127 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1126 1060 1127 (by decide)) (by decide)
theorem RRow1126part1 : blocks chiPrefix (fun q => (q : Int)) 1126 1094 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1126 1094 33 32 376 (33) (3) (36)
    (by decide) (by decide) (by decide) (RRow1126part2) (by decide)
theorem RRow1126part0 : blocks chiPrefix (fun q => (q : Int)) 1126 1126 1 = (1254 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1126 1126 1 32 33 (1218) (36) (1254)
    (by decide) (by decide) (by decide) (RRow1126part1) (by decide)
theorem RRow1126 : checkR 1126 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1126part0]
  decide
theorem ARow1126part2 : blocks rTable aTable 1126 1062 564 = (627 : Int) := by
  exact blocks_piece rTable aTable 1126 1062 564 1 1127 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1126 1061 1127 (by decide)) (by decide)
theorem ARow1126part1 : blocks rTable aTable 1126 1094 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1126 1094 34 32 564 (-413) (627) (214)
    (by decide) (by decide) (by decide) (ARow1126part2) (by decide)
theorem ARow1126part0 : blocks rTable aTable 1126 1126 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 1126 1126 2 32 34 (-143) (214) (71)
    (by decide) (by decide) (by decide) (ARow1126part1) (by decide)
theorem ARow1126 : checkA 1126 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1126 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1126part0]
  decide
theorem RRow1124part2 : blocks chiPrefix (fun q => (q : Int)) 1124 1060 375 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1124 1060 375 2 1125 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1124 1058 1125 (by decide)) (by decide)
theorem RRow1124part1 : blocks chiPrefix (fun q => (q : Int)) 1124 1092 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1124 1092 33 32 375 (36) (1) (37)
    (by decide) (by decide) (by decide) (RRow1124part2) (by decide)
theorem RRow1124part0 : blocks chiPrefix (fun q => (q : Int)) 1124 1124 1 = (1252 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1124 1124 1 32 33 (1215) (37) (1252)
    (by decide) (by decide) (by decide) (RRow1124part1) (by decide)
theorem RRow1124 : checkR 1124 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1124part0]
  decide
theorem ARow1124part2 : blocks rTable aTable 1124 1060 563 = (627 : Int) := by
  exact blocks_piece rTable aTable 1124 1060 563 1 1125 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1124 1059 1125 (by decide)) (by decide)
theorem ARow1124part1 : blocks rTable aTable 1124 1092 34 = (214 : Int) := by
  exact blocks_piece rTable aTable 1124 1092 34 32 563 (-413) (627) (214)
    (by decide) (by decide) (by decide) (ARow1124part2) (by decide)
theorem ARow1124part0 : blocks rTable aTable 1124 1124 2 = (73 : Int) := by
  exact blocks_piece rTable aTable 1124 1124 2 32 34 (-141) (214) (73)
    (by decide) (by decide) (by decide) (ARow1124part1) (by decide)
theorem ARow1124 : checkA 1124 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1124 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1124part0]
  decide
theorem RRow1123part2 : blocks chiPrefix (fun q => (q : Int)) 1123 1059 375 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1123 1059 375 2 1124 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1123 1057 1124 (by decide)) (by decide)
theorem RRow1123part1 : blocks chiPrefix (fun q => (q : Int)) 1123 1091 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1123 1091 33 32 375 (35) (1) (36)
    (by decide) (by decide) (by decide) (RRow1123part2) (by decide)
theorem RRow1123part0 : blocks chiPrefix (fun q => (q : Int)) 1123 1123 1 = (1250 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1123 1123 1 32 33 (1214) (36) (1250)
    (by decide) (by decide) (by decide) (RRow1123part1) (by decide)
theorem RRow1123 : checkR 1123 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1123part0]
  decide
theorem ARow1123part2 : blocks rTable aTable 1123 1059 562 = (627 : Int) := by
  exact blocks_piece rTable aTable 1123 1059 562 1 1124 (627) (0) (627)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1123 1058 1124 (by decide)) (by decide)
theorem ARow1123part1 : blocks rTable aTable 1123 1091 34 = (212 : Int) := by
  exact blocks_piece rTable aTable 1123 1091 34 32 562 (-415) (627) (212)
    (by decide) (by decide) (by decide) (ARow1123part2) (by decide)
theorem ARow1123part0 : blocks rTable aTable 1123 1123 2 = (71 : Int) := by
  exact blocks_piece rTable aTable 1123 1123 2 32 34 (-141) (212) (71)
    (by decide) (by decide) (by decide) (ARow1123part1) (by decide)
theorem ARow1123 : checkA 1123 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1123 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1123part0]
  decide
theorem RRow1121part2 : blocks chiPrefix (fun q => (q : Int)) 1121 1057 561 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1121 1057 561 1 1122 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1121 1056 1122 (by decide)) (by decide)
theorem RRow1121part1 : blocks chiPrefix (fun q => (q : Int)) 1121 1089 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1121 1089 33 32 561 (30) (1) (31)
    (by decide) (by decide) (by decide) (RRow1121part2) (by decide)
theorem RRow1121part0 : blocks chiPrefix (fun q => (q : Int)) 1121 1121 1 = (1240 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1121 1121 1 32 33 (1209) (31) (1240)
    (by decide) (by decide) (by decide) (RRow1121part1) (by decide)
theorem RRow1121 : checkR 1121 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1121part0]
  decide
theorem ARow1121part1 : blocks rTable aTable 1121 1089 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1121 1089 34 32 1122 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1121 1057 1122 (by decide)) (by decide)
theorem ARow1121part0 : blocks rTable aTable 1121 1121 2 = (77 : Int) := by
  exact blocks_piece rTable aTable 1121 1121 2 32 34 (-133) (210) (77)
    (by decide) (by decide) (by decide) (ARow1121part1) (by decide)
theorem ARow1121 : checkA 1121 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1121 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1121part0]
  decide
theorem RRow1119part2 : blocks chiPrefix (fun q => (q : Int)) 1119 1055 560 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1119 1055 560 1 1120 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1119 1054 1120 (by decide)) (by decide)
theorem RRow1119part1 : blocks chiPrefix (fun q => (q : Int)) 1119 1087 33 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1119 1087 33 32 560 (28) (0) (28)
    (by decide) (by decide) (by decide) (RRow1119part2) (by decide)
theorem RRow1119part0 : blocks chiPrefix (fun q => (q : Int)) 1119 1119 1 = (1236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1119 1119 1 32 33 (1208) (28) (1236)
    (by decide) (by decide) (by decide) (RRow1119part1) (by decide)
theorem RRow1119 : checkR 1119 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1119part0]
  decide
theorem ARow1119part1 : blocks rTable aTable 1119 1087 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1119 1087 34 32 1120 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1119 1055 1120 (by decide)) (by decide)
theorem ARow1119part0 : blocks rTable aTable 1119 1119 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1119 1119 2 32 34 (-129) (210) (81)
    (by decide) (by decide) (by decide) (ARow1119part1) (by decide)
theorem ARow1119 : checkA 1119 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1119 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1119part0]
  decide
theorem RRow1118part2 : blocks chiPrefix (fun q => (q : Int)) 1118 1054 560 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1118 1054 560 1 1119 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1118 1053 1119 (by decide)) (by decide)
theorem RRow1118part1 : blocks chiPrefix (fun q => (q : Int)) 1118 1086 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1118 1086 33 32 560 (29) (1) (30)
    (by decide) (by decide) (by decide) (RRow1118part2) (by decide)
theorem RRow1118part0 : blocks chiPrefix (fun q => (q : Int)) 1118 1118 1 = (1236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1118 1118 1 32 33 (1206) (30) (1236)
    (by decide) (by decide) (by decide) (RRow1118part1) (by decide)
theorem RRow1118 : checkR 1118 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1118part0]
  decide
theorem ARow1118part1 : blocks rTable aTable 1118 1086 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1118 1086 34 32 1119 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1118 1054 1119 (by decide)) (by decide)
theorem ARow1118part0 : blocks rTable aTable 1118 1118 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1118 1118 2 32 34 (-129) (210) (81)
    (by decide) (by decide) (by decide) (ARow1118part1) (by decide)
theorem ARow1118 : checkA 1118 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1118 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1118part0]
  decide
theorem RRow1116part2 : blocks chiPrefix (fun q => (q : Int)) 1116 1052 559 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1116 1052 559 1 1117 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1116 1051 1117 (by decide)) (by decide)
theorem RRow1116part1 : blocks chiPrefix (fun q => (q : Int)) 1116 1084 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1116 1084 33 32 559 (30) (1) (31)
    (by decide) (by decide) (by decide) (RRow1116part2) (by decide)
theorem RRow1116part0 : blocks chiPrefix (fun q => (q : Int)) 1116 1116 1 = (1236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1116 1116 1 32 33 (1205) (31) (1236)
    (by decide) (by decide) (by decide) (RRow1116part1) (by decide)
theorem RRow1116 : checkR 1116 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1116part0]
  decide
theorem ARow1116part1 : blocks rTable aTable 1116 1084 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1116 1084 34 32 1117 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1116 1052 1117 (by decide)) (by decide)
theorem ARow1116part0 : blocks rTable aTable 1116 1116 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1116 1116 2 32 34 (-129) (210) (81)
    (by decide) (by decide) (by decide) (ARow1116part1) (by decide)
theorem ARow1116 : checkA 1116 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1116 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1116part0]
  decide
theorem RRow1115part2 : blocks chiPrefix (fun q => (q : Int)) 1115 1051 558 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1115 1051 558 1 1116 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1115 1050 1116 (by decide)) (by decide)
theorem RRow1115part1 : blocks chiPrefix (fun q => (q : Int)) 1115 1083 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1115 1083 33 32 558 (32) (1) (33)
    (by decide) (by decide) (by decide) (RRow1115part2) (by decide)
theorem RRow1115part0 : blocks chiPrefix (fun q => (q : Int)) 1115 1115 1 = (1236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1115 1115 1 32 33 (1203) (33) (1236)
    (by decide) (by decide) (by decide) (RRow1115part1) (by decide)
theorem RRow1115 : checkR 1115 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1115part0]
  decide
theorem ARow1115part1 : blocks rTable aTable 1115 1083 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1115 1083 34 32 1116 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1115 1051 1116 (by decide)) (by decide)
theorem ARow1115part0 : blocks rTable aTable 1115 1115 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1115 1115 2 32 34 (-129) (210) (81)
    (by decide) (by decide) (by decide) (ARow1115part1) (by decide)
theorem ARow1115 : checkA 1115 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1115 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1115part0]
  decide
theorem RRow1113part2 : blocks chiPrefix (fun q => (q : Int)) 1113 1049 557 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1113 1049 557 1 1114 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1113 1048 1114 (by decide)) (by decide)
theorem RRow1113part1 : blocks chiPrefix (fun q => (q : Int)) 1113 1081 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1113 1081 33 32 557 (35) (-1) (34)
    (by decide) (by decide) (by decide) (RRow1113part2) (by decide)
theorem RRow1113part0 : blocks chiPrefix (fun q => (q : Int)) 1113 1113 1 = (1236 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1113 1113 1 32 33 (1202) (34) (1236)
    (by decide) (by decide) (by decide) (RRow1113part1) (by decide)
theorem RRow1113 : checkR 1113 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1113part0]
  decide
theorem ARow1113part1 : blocks rTable aTable 1113 1081 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1113 1081 34 32 1114 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1113 1049 1114 (by decide)) (by decide)
theorem ARow1113part0 : blocks rTable aTable 1113 1113 2 = (81 : Int) := by
  exact blocks_piece rTable aTable 1113 1113 2 32 34 (-129) (210) (81)
    (by decide) (by decide) (by decide) (ARow1113part1) (by decide)
theorem ARow1113 : checkA 1113 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1113 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1113part0]
  decide
theorem RRow1111part2 : blocks chiPrefix (fun q => (q : Int)) 1111 1047 556 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1111 1047 556 1 1112 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1111 1046 1112 (by decide)) (by decide)
theorem RRow1111part1 : blocks chiPrefix (fun q => (q : Int)) 1111 1079 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1111 1079 33 32 556 (35) (-2) (33)
    (by decide) (by decide) (by decide) (RRow1111part2) (by decide)
theorem RRow1111part0 : blocks chiPrefix (fun q => (q : Int)) 1111 1111 1 = (1234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1111 1111 1 32 33 (1201) (33) (1234)
    (by decide) (by decide) (by decide) (RRow1111part1) (by decide)
theorem RRow1111 : checkR 1111 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1111part0]
  decide
theorem ARow1111part1 : blocks rTable aTable 1111 1079 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1111 1079 34 32 1112 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1111 1047 1112 (by decide)) (by decide)
theorem ARow1111part0 : blocks rTable aTable 1111 1111 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1111 1111 2 32 34 (-127) (210) (83)
    (by decide) (by decide) (by decide) (ARow1111part1) (by decide)
theorem ARow1111 : checkA 1111 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1111 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1111part0]
  decide
theorem RRow1110part2 : blocks chiPrefix (fun q => (q : Int)) 1110 1046 556 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1110 1046 556 1 1111 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1110 1045 1111 (by decide)) (by decide)
theorem RRow1110part1 : blocks chiPrefix (fun q => (q : Int)) 1110 1078 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1110 1078 33 32 556 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow1110part2) (by decide)
theorem RRow1110part0 : blocks chiPrefix (fun q => (q : Int)) 1110 1110 1 = (1234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1110 1110 1 32 33 (1199) (35) (1234)
    (by decide) (by decide) (by decide) (RRow1110part1) (by decide)
theorem RRow1110 : checkR 1110 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1110part0]
  decide
theorem ARow1110part1 : blocks rTable aTable 1110 1078 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1110 1078 34 32 1111 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1110 1046 1111 (by decide)) (by decide)
theorem ARow1110part0 : blocks rTable aTable 1110 1110 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1110 1110 2 32 34 (-127) (210) (83)
    (by decide) (by decide) (by decide) (ARow1110part1) (by decide)
theorem ARow1110 : checkA 1110 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1110 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1110part0]
  decide
theorem RRow1108part2 : blocks chiPrefix (fun q => (q : Int)) 1108 1044 555 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1108 1044 555 1 1109 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1108 1043 1109 (by decide)) (by decide)
theorem RRow1108part1 : blocks chiPrefix (fun q => (q : Int)) 1108 1076 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1108 1076 33 32 555 (35) (1) (36)
    (by decide) (by decide) (by decide) (RRow1108part2) (by decide)
theorem RRow1108part0 : blocks chiPrefix (fun q => (q : Int)) 1108 1108 1 = (1234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1108 1108 1 32 33 (1198) (36) (1234)
    (by decide) (by decide) (by decide) (RRow1108part1) (by decide)
theorem RRow1108 : checkR 1108 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1108part0]
  decide
theorem ARow1108part1 : blocks rTable aTable 1108 1076 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1108 1076 34 32 1109 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1108 1044 1109 (by decide)) (by decide)
theorem ARow1108part0 : blocks rTable aTable 1108 1108 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1108 1108 2 32 34 (-127) (210) (83)
    (by decide) (by decide) (by decide) (ARow1108part1) (by decide)
theorem ARow1108 : checkA 1108 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1108 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1108part0]
  decide
theorem RRow1107part2 : blocks chiPrefix (fun q => (q : Int)) 1107 1043 554 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1107 1043 554 1 1108 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1107 1042 1108 (by decide)) (by decide)
theorem RRow1107part1 : blocks chiPrefix (fun q => (q : Int)) 1107 1075 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1107 1075 33 32 554 (36) (1) (37)
    (by decide) (by decide) (by decide) (RRow1107part2) (by decide)
theorem RRow1107part0 : blocks chiPrefix (fun q => (q : Int)) 1107 1107 1 = (1234 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1107 1107 1 32 33 (1197) (37) (1234)
    (by decide) (by decide) (by decide) (RRow1107part1) (by decide)
theorem RRow1107 : checkR 1107 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1107part0]
  decide
theorem ARow1107part1 : blocks rTable aTable 1107 1075 34 = (210 : Int) := by
  exact blocks_piece rTable aTable 1107 1075 34 32 1108 (210) (0) (210)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1107 1043 1108 (by decide)) (by decide)
theorem ARow1107part0 : blocks rTable aTable 1107 1107 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 1107 1107 2 32 34 (-127) (210) (83)
    (by decide) (by decide) (by decide) (ARow1107part1) (by decide)
theorem ARow1107 : checkA 1107 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1107 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1107part0]
  decide
theorem RHigh43single0 : (List.range' 689 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1131 && true) = true
  simp only [RRow1131, Bool.true_and]
theorem RHigh43prefix0 : (List.range' 689 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh43single0
theorem RHigh43single1 : (List.range' 690 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1129 && true) = true
  simp only [RRow1129, Bool.true_and]
theorem RHigh43prefix1 : (List.range' 689 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 1 1 RHigh43prefix0 RHigh43single1
theorem RHigh43single2 : (List.range' 691 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1127 && true) = true
  simp only [RRow1127, Bool.true_and]
theorem RHigh43prefix2 : (List.range' 689 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 2 1 RHigh43prefix1 RHigh43single2
theorem RHigh43single3 : (List.range' 692 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1126 && true) = true
  simp only [RRow1126, Bool.true_and]
theorem RHigh43prefix3 : (List.range' 689 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 3 1 RHigh43prefix2 RHigh43single3
theorem RHigh43single4 : (List.range' 693 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1124 && true) = true
  simp only [RRow1124, Bool.true_and]
theorem RHigh43prefix4 : (List.range' 689 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 4 1 RHigh43prefix3 RHigh43single4
theorem RHigh43single5 : (List.range' 694 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1123 && true) = true
  simp only [RRow1123, Bool.true_and]
theorem RHigh43prefix5 : (List.range' 689 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 5 1 RHigh43prefix4 RHigh43single5
theorem RHigh43single6 : (List.range' 695 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1121 && true) = true
  simp only [RRow1121, Bool.true_and]
theorem RHigh43prefix6 : (List.range' 689 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 6 1 RHigh43prefix5 RHigh43single6
theorem RHigh43single7 : (List.range' 696 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1119 && true) = true
  simp only [RRow1119, Bool.true_and]
theorem RHigh43prefix7 : (List.range' 689 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 7 1 RHigh43prefix6 RHigh43single7
theorem RHigh43single8 : (List.range' 697 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1118 && true) = true
  simp only [RRow1118, Bool.true_and]
theorem RHigh43prefix8 : (List.range' 689 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 8 1 RHigh43prefix7 RHigh43single8
theorem RHigh43single9 : (List.range' 698 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1116 && true) = true
  simp only [RRow1116, Bool.true_and]
theorem RHigh43prefix9 : (List.range' 689 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 9 1 RHigh43prefix8 RHigh43single9
theorem RHigh43single10 : (List.range' 699 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1115 && true) = true
  simp only [RRow1115, Bool.true_and]
theorem RHigh43prefix10 : (List.range' 689 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 10 1 RHigh43prefix9 RHigh43single10
theorem RHigh43single11 : (List.range' 700 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1113 && true) = true
  simp only [RRow1113, Bool.true_and]
theorem RHigh43prefix11 : (List.range' 689 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 11 1 RHigh43prefix10 RHigh43single11
theorem RHigh43single12 : (List.range' 701 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1111 && true) = true
  simp only [RRow1111, Bool.true_and]
theorem RHigh43prefix12 : (List.range' 689 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 12 1 RHigh43prefix11 RHigh43single12
theorem RHigh43single13 : (List.range' 702 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1110 && true) = true
  simp only [RRow1110, Bool.true_and]
theorem RHigh43prefix13 : (List.range' 689 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 13 1 RHigh43prefix12 RHigh43single13
theorem RHigh43single14 : (List.range' 703 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1108 && true) = true
  simp only [RRow1108, Bool.true_and]
theorem RHigh43prefix14 : (List.range' 689 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 14 1 RHigh43prefix13 RHigh43single14
theorem RHigh43single15 : (List.range' 704 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1107 && true) = true
  simp only [RRow1107, Bool.true_and]
theorem RHigh43prefix15 : (List.range' 689 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 689 15 1 RHigh43prefix14 RHigh43single15
theorem RHigh43 : (List.range' 689 16).all (fun k => checkR (limit/k)) = true := RHigh43prefix15
theorem AHigh43single0 : (List.range' 689 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1131 && true) = true
  simp only [ARow1131, Bool.true_and]
theorem AHigh43prefix0 : (List.range' 689 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh43single0
theorem AHigh43single1 : (List.range' 690 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1129 && true) = true
  simp only [ARow1129, Bool.true_and]
theorem AHigh43prefix1 : (List.range' 689 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 1 1 AHigh43prefix0 AHigh43single1
theorem AHigh43single2 : (List.range' 691 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1127 && true) = true
  simp only [ARow1127, Bool.true_and]
theorem AHigh43prefix2 : (List.range' 689 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 2 1 AHigh43prefix1 AHigh43single2
theorem AHigh43single3 : (List.range' 692 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1126 && true) = true
  simp only [ARow1126, Bool.true_and]
theorem AHigh43prefix3 : (List.range' 689 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 3 1 AHigh43prefix2 AHigh43single3
theorem AHigh43single4 : (List.range' 693 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1124 && true) = true
  simp only [ARow1124, Bool.true_and]
theorem AHigh43prefix4 : (List.range' 689 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 4 1 AHigh43prefix3 AHigh43single4
theorem AHigh43single5 : (List.range' 694 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1123 && true) = true
  simp only [ARow1123, Bool.true_and]
theorem AHigh43prefix5 : (List.range' 689 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 5 1 AHigh43prefix4 AHigh43single5
theorem AHigh43single6 : (List.range' 695 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1121 && true) = true
  simp only [ARow1121, Bool.true_and]
theorem AHigh43prefix6 : (List.range' 689 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 6 1 AHigh43prefix5 AHigh43single6
theorem AHigh43single7 : (List.range' 696 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1119 && true) = true
  simp only [ARow1119, Bool.true_and]
theorem AHigh43prefix7 : (List.range' 689 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 7 1 AHigh43prefix6 AHigh43single7
theorem AHigh43single8 : (List.range' 697 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1118 && true) = true
  simp only [ARow1118, Bool.true_and]
theorem AHigh43prefix8 : (List.range' 689 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 8 1 AHigh43prefix7 AHigh43single8
theorem AHigh43single9 : (List.range' 698 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1116 && true) = true
  simp only [ARow1116, Bool.true_and]
theorem AHigh43prefix9 : (List.range' 689 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 9 1 AHigh43prefix8 AHigh43single9
theorem AHigh43single10 : (List.range' 699 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1115 && true) = true
  simp only [ARow1115, Bool.true_and]
theorem AHigh43prefix10 : (List.range' 689 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 10 1 AHigh43prefix9 AHigh43single10
theorem AHigh43single11 : (List.range' 700 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1113 && true) = true
  simp only [ARow1113, Bool.true_and]
theorem AHigh43prefix11 : (List.range' 689 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 11 1 AHigh43prefix10 AHigh43single11
theorem AHigh43single12 : (List.range' 701 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1111 && true) = true
  simp only [ARow1111, Bool.true_and]
theorem AHigh43prefix12 : (List.range' 689 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 12 1 AHigh43prefix11 AHigh43single12
theorem AHigh43single13 : (List.range' 702 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1110 && true) = true
  simp only [ARow1110, Bool.true_and]
theorem AHigh43prefix13 : (List.range' 689 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 13 1 AHigh43prefix12 AHigh43single13
theorem AHigh43single14 : (List.range' 703 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1108 && true) = true
  simp only [ARow1108, Bool.true_and]
theorem AHigh43prefix14 : (List.range' 689 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 14 1 AHigh43prefix13 AHigh43single14
theorem AHigh43single15 : (List.range' 704 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1107 && true) = true
  simp only [ARow1107, Bool.true_and]
theorem AHigh43prefix15 : (List.range' 689 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 689 15 1 AHigh43prefix14 AHigh43single15
theorem AHigh43 : (List.range' 689 16).all (fun k => checkA (limit/k)) = true := AHigh43prefix15
end SunIdealNumeric

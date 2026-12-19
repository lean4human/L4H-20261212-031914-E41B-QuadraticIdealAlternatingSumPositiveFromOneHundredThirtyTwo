import IdealNumericParts
namespace SunIdealNumeric
theorem RRow1247part2 : blocks chiPrefix (fun q => (q : Int)) 1247 1183 208 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1247 1183 208 5 1248 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1247 1178 1248 (by decide)) (by decide)
theorem RRow1247part1 : blocks chiPrefix (fun q => (q : Int)) 1247 1215 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1247 1215 33 32 208 (35) (1) (36)
    (by decide) (by decide) (by decide) (RRow1247part2) (by decide)
theorem RRow1247part0 : blocks chiPrefix (fun q => (q : Int)) 1247 1247 1 = (1381 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1247 1247 1 32 33 (1345) (36) (1381)
    (by decide) (by decide) (by decide) (RRow1247part1) (by decide)
theorem RRow1247 : checkR 1247 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1247part0]
  decide
theorem ARow1247part2 : blocks rTable aTable 1247 1183 250 = (399 : Int) := by
  exact blocks_piece rTable aTable 1247 1183 250 4 1248 (399) (0) (399)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1247 1179 1248 (by decide)) (by decide)
theorem ARow1247part1 : blocks rTable aTable 1247 1215 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1247 1215 34 32 250 (-148) (399) (251)
    (by decide) (by decide) (by decide) (ARow1247part2) (by decide)
theorem ARow1247part0 : blocks rTable aTable 1247 1247 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 1247 1247 2 32 34 (-215) (251) (36)
    (by decide) (by decide) (by decide) (ARow1247part1) (by decide)
theorem ARow1247 : checkA 1247 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1247 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1247part0]
  decide
theorem RRow1245part2 : blocks chiPrefix (fun q => (q : Int)) 1245 1181 208 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1245 1181 208 5 1246 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1245 1176 1246 (by decide)) (by decide)
theorem RRow1245part1 : blocks chiPrefix (fun q => (q : Int)) 1245 1213 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1245 1213 33 32 208 (33) (3) (36)
    (by decide) (by decide) (by decide) (RRow1245part2) (by decide)
theorem RRow1245part0 : blocks chiPrefix (fun q => (q : Int)) 1245 1245 1 = (1381 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1245 1245 1 32 33 (1345) (36) (1381)
    (by decide) (by decide) (by decide) (RRow1245part1) (by decide)
theorem RRow1245 : checkR 1245 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1245part0]
  decide
theorem ARow1245part2 : blocks rTable aTable 1245 1181 250 = (399 : Int) := by
  exact blocks_piece rTable aTable 1245 1181 250 4 1246 (399) (0) (399)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1245 1177 1246 (by decide)) (by decide)
theorem ARow1245part1 : blocks rTable aTable 1245 1213 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1245 1213 34 32 250 (-148) (399) (251)
    (by decide) (by decide) (by decide) (ARow1245part2) (by decide)
theorem ARow1245part0 : blocks rTable aTable 1245 1245 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 1245 1245 2 32 34 (-215) (251) (36)
    (by decide) (by decide) (by decide) (ARow1245part1) (by decide)
theorem ARow1245 : checkA 1245 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1245 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1245part0]
  decide
theorem RRow1243part2 : blocks chiPrefix (fun q => (q : Int)) 1243 1179 208 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1243 1179 208 5 1244 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1243 1174 1244 (by decide)) (by decide)
theorem RRow1243part1 : blocks chiPrefix (fun q => (q : Int)) 1243 1211 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1243 1211 33 32 208 (32) (5) (37)
    (by decide) (by decide) (by decide) (RRow1243part2) (by decide)
theorem RRow1243part0 : blocks chiPrefix (fun q => (q : Int)) 1243 1243 1 = (1381 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1243 1243 1 32 33 (1344) (37) (1381)
    (by decide) (by decide) (by decide) (RRow1243part1) (by decide)
theorem RRow1243 : checkR 1243 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1243part0]
  decide
theorem ARow1243part2 : blocks rTable aTable 1243 1179 249 = (395 : Int) := by
  exact blocks_piece rTable aTable 1243 1179 249 4 1244 (395) (0) (395)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1243 1175 1244 (by decide)) (by decide)
theorem ARow1243part1 : blocks rTable aTable 1243 1211 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1243 1211 34 32 249 (-144) (395) (251)
    (by decide) (by decide) (by decide) (ARow1243part2) (by decide)
theorem ARow1243part0 : blocks rTable aTable 1243 1243 2 = (36 : Int) := by
  exact blocks_piece rTable aTable 1243 1243 2 32 34 (-215) (251) (36)
    (by decide) (by decide) (by decide) (ARow1243part1) (by decide)
theorem ARow1243 : checkA 1243 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1243 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1243part0]
  decide
theorem RRow1241part2 : blocks chiPrefix (fun q => (q : Int)) 1241 1177 207 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1241 1177 207 5 1242 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1241 1172 1242 (by decide)) (by decide)
theorem RRow1241part1 : blocks chiPrefix (fun q => (q : Int)) 1241 1209 33 = (38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1241 1209 33 32 207 (38) (0) (38)
    (by decide) (by decide) (by decide) (RRow1241part2) (by decide)
theorem RRow1241part0 : blocks chiPrefix (fun q => (q : Int)) 1241 1241 1 = (1377 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1241 1241 1 32 33 (1339) (38) (1377)
    (by decide) (by decide) (by decide) (RRow1241part1) (by decide)
theorem RRow1241 : checkR 1241 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1241part0]
  decide
theorem ARow1241part2 : blocks rTable aTable 1241 1177 249 = (391 : Int) := by
  exact blocks_piece rTable aTable 1241 1177 249 4 1242 (391) (0) (391)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1241 1173 1242 (by decide)) (by decide)
theorem ARow1241part1 : blocks rTable aTable 1241 1209 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1241 1209 34 32 249 (-140) (391) (251)
    (by decide) (by decide) (by decide) (ARow1241part2) (by decide)
theorem ARow1241part0 : blocks rTable aTable 1241 1241 2 = (40 : Int) := by
  exact blocks_piece rTable aTable 1241 1241 2 32 34 (-211) (251) (40)
    (by decide) (by decide) (by decide) (ARow1241part1) (by decide)
theorem ARow1241 : checkA 1241 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1241 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1241part0]
  decide
theorem RRow1239part2 : blocks chiPrefix (fun q => (q : Int)) 1239 1175 207 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1239 1175 207 5 1240 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1239 1170 1240 (by decide)) (by decide)
theorem RRow1239part1 : blocks chiPrefix (fun q => (q : Int)) 1239 1207 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1239 1207 33 32 207 (36) (-1) (35)
    (by decide) (by decide) (by decide) (RRow1239part2) (by decide)
theorem RRow1239part0 : blocks chiPrefix (fun q => (q : Int)) 1239 1239 1 = (1373 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1239 1239 1 32 33 (1338) (35) (1373)
    (by decide) (by decide) (by decide) (RRow1239part1) (by decide)
theorem RRow1239 : checkR 1239 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1239part0]
  decide
theorem ARow1239part2 : blocks rTable aTable 1239 1175 248 = (387 : Int) := by
  exact blocks_piece rTable aTable 1239 1175 248 4 1240 (387) (0) (387)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1239 1171 1240 (by decide)) (by decide)
theorem ARow1239part1 : blocks rTable aTable 1239 1207 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1239 1207 34 32 248 (-136) (387) (251)
    (by decide) (by decide) (by decide) (ARow1239part2) (by decide)
theorem ARow1239part0 : blocks rTable aTable 1239 1239 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 1239 1239 2 32 34 (-207) (251) (44)
    (by decide) (by decide) (by decide) (ARow1239part1) (by decide)
theorem ARow1239 : checkA 1239 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1239 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1239part0]
  decide
theorem RRow1237part2 : blocks chiPrefix (fun q => (q : Int)) 1237 1173 207 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1237 1173 207 5 1238 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1237 1168 1238 (by decide)) (by decide)
theorem RRow1237part1 : blocks chiPrefix (fun q => (q : Int)) 1237 1205 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1237 1205 33 32 207 (34) (0) (34)
    (by decide) (by decide) (by decide) (RRow1237part2) (by decide)
theorem RRow1237part0 : blocks chiPrefix (fun q => (q : Int)) 1237 1237 1 = (1371 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1237 1237 1 32 33 (1337) (34) (1371)
    (by decide) (by decide) (by decide) (RRow1237part1) (by decide)
theorem RRow1237 : checkR 1237 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1237part0]
  decide
theorem ARow1237part2 : blocks rTable aTable 1237 1173 248 = (387 : Int) := by
  exact blocks_piece rTable aTable 1237 1173 248 4 1238 (387) (0) (387)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1237 1169 1238 (by decide)) (by decide)
theorem ARow1237part1 : blocks rTable aTable 1237 1205 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1237 1205 34 32 248 (-136) (387) (251)
    (by decide) (by decide) (by decide) (ARow1237part2) (by decide)
theorem ARow1237part0 : blocks rTable aTable 1237 1237 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 1237 1237 2 32 34 (-205) (251) (46)
    (by decide) (by decide) (by decide) (ARow1237part1) (by decide)
theorem ARow1237 : checkA 1237 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1237 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1237part0]
  decide
theorem RRow1235part2 : blocks chiPrefix (fun q => (q : Int)) 1235 1171 206 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1235 1171 206 5 1236 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1235 1166 1236 (by decide)) (by decide)
theorem RRow1235part1 : blocks chiPrefix (fun q => (q : Int)) 1235 1203 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1235 1203 33 32 206 (35) (2) (37)
    (by decide) (by decide) (by decide) (RRow1235part2) (by decide)
theorem RRow1235part0 : blocks chiPrefix (fun q => (q : Int)) 1235 1235 1 = (1371 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1235 1235 1 32 33 (1334) (37) (1371)
    (by decide) (by decide) (by decide) (RRow1235part1) (by decide)
theorem RRow1235 : checkR 1235 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1235part0]
  decide
theorem ARow1235part2 : blocks rTable aTable 1235 1171 248 = (387 : Int) := by
  exact blocks_piece rTable aTable 1235 1171 248 4 1236 (387) (0) (387)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1235 1167 1236 (by decide)) (by decide)
theorem ARow1235part1 : blocks rTable aTable 1235 1203 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1235 1203 34 32 248 (-136) (387) (251)
    (by decide) (by decide) (by decide) (ARow1235part2) (by decide)
theorem ARow1235part0 : blocks rTable aTable 1235 1235 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 1235 1235 2 32 34 (-205) (251) (46)
    (by decide) (by decide) (by decide) (ARow1235part1) (by decide)
theorem ARow1235 : checkA 1235 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1235 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1235part0]
  decide
theorem RRow1233part2 : blocks chiPrefix (fun q => (q : Int)) 1233 1169 206 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1233 1169 206 5 1234 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1233 1164 1234 (by decide)) (by decide)
theorem RRow1233part1 : blocks chiPrefix (fun q => (q : Int)) 1233 1201 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1233 1201 33 32 206 (35) (1) (36)
    (by decide) (by decide) (by decide) (RRow1233part2) (by decide)
theorem RRow1233part0 : blocks chiPrefix (fun q => (q : Int)) 1233 1233 1 = (1369 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1233 1233 1 32 33 (1333) (36) (1369)
    (by decide) (by decide) (by decide) (RRow1233part1) (by decide)
theorem RRow1233 : checkR 1233 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1233part0]
  decide
theorem ARow1233part2 : blocks rTable aTable 1233 1169 247 = (387 : Int) := by
  exact blocks_piece rTable aTable 1233 1169 247 4 1234 (387) (0) (387)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1233 1165 1234 (by decide)) (by decide)
theorem ARow1233part1 : blocks rTable aTable 1233 1201 34 = (251 : Int) := by
  exact blocks_piece rTable aTable 1233 1201 34 32 247 (-136) (387) (251)
    (by decide) (by decide) (by decide) (ARow1233part2) (by decide)
theorem ARow1233part0 : blocks rTable aTable 1233 1233 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 1233 1233 2 32 34 (-203) (251) (48)
    (by decide) (by decide) (by decide) (ARow1233part1) (by decide)
theorem ARow1233 : checkA 1233 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1233 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1233part0]
  decide
theorem RRow1231part2 : blocks chiPrefix (fun q => (q : Int)) 1231 1167 206 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1231 1167 206 5 1232 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1231 1162 1232 (by decide)) (by decide)
theorem RRow1231part1 : blocks chiPrefix (fun q => (q : Int)) 1231 1199 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1231 1199 33 32 206 (35) (-1) (34)
    (by decide) (by decide) (by decide) (RRow1231part2) (by decide)
theorem RRow1231part0 : blocks chiPrefix (fun q => (q : Int)) 1231 1231 1 = (1363 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1231 1231 1 32 33 (1329) (34) (1363)
    (by decide) (by decide) (by decide) (RRow1231part1) (by decide)
theorem RRow1231 : checkR 1231 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1231part0]
  decide
theorem ARow1231part2 : blocks rTable aTable 1231 1167 247 = (389 : Int) := by
  exact blocks_piece rTable aTable 1231 1167 247 4 1232 (389) (0) (389)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1231 1163 1232 (by decide)) (by decide)
theorem ARow1231part1 : blocks rTable aTable 1231 1199 34 = (247 : Int) := by
  exact blocks_piece rTable aTable 1231 1199 34 32 247 (-142) (389) (247)
    (by decide) (by decide) (by decide) (ARow1231part2) (by decide)
theorem ARow1231part0 : blocks rTable aTable 1231 1231 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 1231 1231 2 32 34 (-205) (247) (42)
    (by decide) (by decide) (by decide) (ARow1231part1) (by decide)
theorem ARow1231 : checkA 1231 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1231 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1231part0]
  decide
theorem RRow1229part2 : blocks chiPrefix (fun q => (q : Int)) 1229 1165 205 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1229 1165 205 5 1230 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1229 1160 1230 (by decide)) (by decide)
theorem RRow1229part1 : blocks chiPrefix (fun q => (q : Int)) 1229 1197 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1229 1197 33 32 205 (39) (-4) (35)
    (by decide) (by decide) (by decide) (RRow1229part2) (by decide)
theorem RRow1229part0 : blocks chiPrefix (fun q => (q : Int)) 1229 1229 1 = (1363 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1229 1229 1 32 33 (1328) (35) (1363)
    (by decide) (by decide) (by decide) (RRow1229part1) (by decide)
theorem RRow1229 : checkR 1229 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1229part0]
  decide
theorem ARow1229part2 : blocks rTable aTable 1229 1165 246 = (385 : Int) := by
  exact blocks_piece rTable aTable 1229 1165 246 4 1230 (385) (0) (385)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1229 1161 1230 (by decide)) (by decide)
theorem ARow1229part1 : blocks rTable aTable 1229 1197 34 = (247 : Int) := by
  exact blocks_piece rTable aTable 1229 1197 34 32 246 (-138) (385) (247)
    (by decide) (by decide) (by decide) (ARow1229part2) (by decide)
theorem ARow1229part0 : blocks rTable aTable 1229 1229 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 1229 1229 2 32 34 (-205) (247) (42)
    (by decide) (by decide) (by decide) (ARow1229part1) (by decide)
theorem ARow1229 : checkA 1229 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1229 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1229part0]
  decide
theorem RRow1227part2 : blocks chiPrefix (fun q => (q : Int)) 1227 1163 205 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1227 1163 205 5 1228 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1227 1158 1228 (by decide)) (by decide)
theorem RRow1227part1 : blocks chiPrefix (fun q => (q : Int)) 1227 1195 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1227 1195 33 32 205 (39) (-4) (35)
    (by decide) (by decide) (by decide) (RRow1227part2) (by decide)
theorem RRow1227part0 : blocks chiPrefix (fun q => (q : Int)) 1227 1227 1 = (1361 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1227 1227 1 32 33 (1326) (35) (1361)
    (by decide) (by decide) (by decide) (RRow1227part1) (by decide)
theorem RRow1227 : checkR 1227 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1227part0]
  decide
theorem ARow1227part2 : blocks rTable aTable 1227 1163 246 = (383 : Int) := by
  exact blocks_piece rTable aTable 1227 1163 246 4 1228 (383) (0) (383)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1227 1159 1228 (by decide)) (by decide)
theorem ARow1227part1 : blocks rTable aTable 1227 1195 34 = (245 : Int) := by
  exact blocks_piece rTable aTable 1227 1195 34 32 246 (-138) (383) (245)
    (by decide) (by decide) (by decide) (ARow1227part2) (by decide)
theorem ARow1227part0 : blocks rTable aTable 1227 1227 2 = (40 : Int) := by
  exact blocks_piece rTable aTable 1227 1227 2 32 34 (-205) (245) (40)
    (by decide) (by decide) (by decide) (ARow1227part1) (by decide)
theorem ARow1227 : checkA 1227 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1227 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1227part0]
  decide
theorem RRow1225part2 : blocks chiPrefix (fun q => (q : Int)) 1225 1161 205 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1225 1161 205 5 1226 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1225 1156 1226 (by decide)) (by decide)
theorem RRow1225part1 : blocks chiPrefix (fun q => (q : Int)) 1225 1193 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1225 1193 33 32 205 (39) (-5) (34)
    (by decide) (by decide) (by decide) (RRow1225part2) (by decide)
theorem RRow1225part0 : blocks chiPrefix (fun q => (q : Int)) 1225 1225 1 = (1357 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1225 1225 1 32 33 (1323) (34) (1357)
    (by decide) (by decide) (by decide) (RRow1225part1) (by decide)
theorem RRow1225 : checkR 1225 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1225part0]
  decide
theorem ARow1225part2 : blocks rTable aTable 1225 1161 246 = (383 : Int) := by
  exact blocks_piece rTable aTable 1225 1161 246 4 1226 (383) (0) (383)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1225 1157 1226 (by decide)) (by decide)
theorem ARow1225part1 : blocks rTable aTable 1225 1193 34 = (245 : Int) := by
  exact blocks_piece rTable aTable 1225 1193 34 32 246 (-138) (383) (245)
    (by decide) (by decide) (by decide) (ARow1225part2) (by decide)
theorem ARow1225part0 : blocks rTable aTable 1225 1225 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 1225 1225 2 32 34 (-201) (245) (44)
    (by decide) (by decide) (by decide) (ARow1225part1) (by decide)
theorem ARow1225 : checkA 1225 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1225 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1225part0]
  decide
theorem RRow1223part2 : blocks chiPrefix (fun q => (q : Int)) 1223 1159 245 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1223 1159 245 4 1224 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1223 1155 1224 (by decide)) (by decide)
theorem RRow1223part1 : blocks chiPrefix (fun q => (q : Int)) 1223 1191 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1223 1191 33 32 245 (36) (-5) (31)
    (by decide) (by decide) (by decide) (RRow1223part2) (by decide)
theorem RRow1223part0 : blocks chiPrefix (fun q => (q : Int)) 1223 1223 1 = (1350 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1223 1223 1 32 33 (1319) (31) (1350)
    (by decide) (by decide) (by decide) (RRow1223part1) (by decide)
theorem RRow1223 : checkR 1223 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1223part0]
  decide
theorem ARow1223part2 : blocks rTable aTable 1223 1159 306 = (451 : Int) := by
  exact blocks_piece rTable aTable 1223 1159 306 3 1224 (451) (0) (451)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1223 1156 1224 (by decide)) (by decide)
theorem ARow1223part1 : blocks rTable aTable 1223 1191 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1223 1191 34 32 306 (-212) (451) (239)
    (by decide) (by decide) (by decide) (ARow1223part2) (by decide)
theorem ARow1223part0 : blocks rTable aTable 1223 1223 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1223 1223 2 32 34 (-188) (239) (51)
    (by decide) (by decide) (by decide) (ARow1223part1) (by decide)
theorem ARow1223 : checkA 1223 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1223 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1223part0]
  decide
theorem RRow1221part2 : blocks chiPrefix (fun q => (q : Int)) 1221 1157 245 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1221 1157 245 4 1222 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1221 1153 1222 (by decide)) (by decide)
theorem RRow1221part1 : blocks chiPrefix (fun q => (q : Int)) 1221 1189 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1221 1189 33 32 245 (37) (-5) (32)
    (by decide) (by decide) (by decide) (RRow1221part2) (by decide)
theorem RRow1221part0 : blocks chiPrefix (fun q => (q : Int)) 1221 1221 1 = (1350 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1221 1221 1 32 33 (1318) (32) (1350)
    (by decide) (by decide) (by decide) (RRow1221part1) (by decide)
theorem RRow1221 : checkR 1221 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1221part0]
  decide
theorem ARow1221part2 : blocks rTable aTable 1221 1157 306 = (451 : Int) := by
  exact blocks_piece rTable aTable 1221 1157 306 3 1222 (451) (0) (451)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1221 1154 1222 (by decide)) (by decide)
theorem ARow1221part1 : blocks rTable aTable 1221 1189 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1221 1189 34 32 306 (-212) (451) (239)
    (by decide) (by decide) (by decide) (ARow1221part2) (by decide)
theorem ARow1221part0 : blocks rTable aTable 1221 1221 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1221 1221 2 32 34 (-188) (239) (51)
    (by decide) (by decide) (by decide) (ARow1221part1) (by decide)
theorem ARow1221 : checkA 1221 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1221 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1221part0]
  decide
theorem RRow1219part2 : blocks chiPrefix (fun q => (q : Int)) 1219 1155 244 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1219 1155 244 4 1220 (-4) (0) (-4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1219 1151 1220 (by decide)) (by decide)
theorem RRow1219part1 : blocks chiPrefix (fun q => (q : Int)) 1219 1187 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1219 1187 33 32 244 (39) (-4) (35)
    (by decide) (by decide) (by decide) (RRow1219part2) (by decide)
theorem RRow1219part0 : blocks chiPrefix (fun q => (q : Int)) 1219 1219 1 = (1350 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1219 1219 1 32 33 (1315) (35) (1350)
    (by decide) (by decide) (by decide) (RRow1219part1) (by decide)
theorem RRow1219 : checkR 1219 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1219part0]
  decide
theorem ARow1219part2 : blocks rTable aTable 1219 1155 305 = (451 : Int) := by
  exact blocks_piece rTable aTable 1219 1155 305 3 1220 (451) (0) (451)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1219 1152 1220 (by decide)) (by decide)
theorem ARow1219part1 : blocks rTable aTable 1219 1187 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1219 1187 34 32 305 (-212) (451) (239)
    (by decide) (by decide) (by decide) (ARow1219part2) (by decide)
theorem ARow1219part0 : blocks rTable aTable 1219 1219 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1219 1219 2 32 34 (-188) (239) (51)
    (by decide) (by decide) (by decide) (ARow1219part1) (by decide)
theorem ARow1219 : checkA 1219 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1219 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1219part0]
  decide
theorem RRow1217part2 : blocks chiPrefix (fun q => (q : Int)) 1217 1153 244 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1217 1153 244 4 1218 (-6) (0) (-6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 1217 1149 1218 (by decide)) (by decide)
theorem RRow1217part1 : blocks chiPrefix (fun q => (q : Int)) 1217 1185 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1217 1185 33 32 244 (40) (-6) (34)
    (by decide) (by decide) (by decide) (RRow1217part2) (by decide)
theorem RRow1217part0 : blocks chiPrefix (fun q => (q : Int)) 1217 1217 1 = (1350 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 1217 1217 1 32 33 (1316) (34) (1350)
    (by decide) (by decide) (by decide) (RRow1217part1) (by decide)
theorem RRow1217 : checkR 1217 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow1217part0]
  decide
theorem ARow1217part2 : blocks rTable aTable 1217 1153 305 = (451 : Int) := by
  exact blocks_piece rTable aTable 1217 1153 305 3 1218 (451) (0) (451)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 1217 1150 1218 (by decide)) (by decide)
theorem ARow1217part1 : blocks rTable aTable 1217 1185 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 1217 1185 34 32 305 (-212) (451) (239)
    (by decide) (by decide) (by decide) (ARow1217part2) (by decide)
theorem ARow1217part0 : blocks rTable aTable 1217 1217 2 = (51 : Int) := by
  exact blocks_piece rTable aTable 1217 1217 2 32 34 (-188) (239) (51)
    (by decide) (by decide) (by decide) (ARow1217part1) (by decide)
theorem ARow1217 : checkA 1217 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (1217 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow1217part0]
  decide
theorem RHigh39single0 : (List.range' 625 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1247 && true) = true
  simp only [RRow1247, Bool.true_and]
theorem RHigh39prefix0 : (List.range' 625 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh39single0
theorem RHigh39single1 : (List.range' 626 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1245 && true) = true
  simp only [RRow1245, Bool.true_and]
theorem RHigh39prefix1 : (List.range' 625 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 1 1 RHigh39prefix0 RHigh39single1
theorem RHigh39single2 : (List.range' 627 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1243 && true) = true
  simp only [RRow1243, Bool.true_and]
theorem RHigh39prefix2 : (List.range' 625 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 2 1 RHigh39prefix1 RHigh39single2
theorem RHigh39single3 : (List.range' 628 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1241 && true) = true
  simp only [RRow1241, Bool.true_and]
theorem RHigh39prefix3 : (List.range' 625 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 3 1 RHigh39prefix2 RHigh39single3
theorem RHigh39single4 : (List.range' 629 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1239 && true) = true
  simp only [RRow1239, Bool.true_and]
theorem RHigh39prefix4 : (List.range' 625 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 4 1 RHigh39prefix3 RHigh39single4
theorem RHigh39single5 : (List.range' 630 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1237 && true) = true
  simp only [RRow1237, Bool.true_and]
theorem RHigh39prefix5 : (List.range' 625 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 5 1 RHigh39prefix4 RHigh39single5
theorem RHigh39single6 : (List.range' 631 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1235 && true) = true
  simp only [RRow1235, Bool.true_and]
theorem RHigh39prefix6 : (List.range' 625 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 6 1 RHigh39prefix5 RHigh39single6
theorem RHigh39single7 : (List.range' 632 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1233 && true) = true
  simp only [RRow1233, Bool.true_and]
theorem RHigh39prefix7 : (List.range' 625 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 7 1 RHigh39prefix6 RHigh39single7
theorem RHigh39single8 : (List.range' 633 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1231 && true) = true
  simp only [RRow1231, Bool.true_and]
theorem RHigh39prefix8 : (List.range' 625 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 8 1 RHigh39prefix7 RHigh39single8
theorem RHigh39single9 : (List.range' 634 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1229 && true) = true
  simp only [RRow1229, Bool.true_and]
theorem RHigh39prefix9 : (List.range' 625 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 9 1 RHigh39prefix8 RHigh39single9
theorem RHigh39single10 : (List.range' 635 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1227 && true) = true
  simp only [RRow1227, Bool.true_and]
theorem RHigh39prefix10 : (List.range' 625 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 10 1 RHigh39prefix9 RHigh39single10
theorem RHigh39single11 : (List.range' 636 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1225 && true) = true
  simp only [RRow1225, Bool.true_and]
theorem RHigh39prefix11 : (List.range' 625 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 11 1 RHigh39prefix10 RHigh39single11
theorem RHigh39single12 : (List.range' 637 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1223 && true) = true
  simp only [RRow1223, Bool.true_and]
theorem RHigh39prefix12 : (List.range' 625 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 12 1 RHigh39prefix11 RHigh39single12
theorem RHigh39single13 : (List.range' 638 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1221 && true) = true
  simp only [RRow1221, Bool.true_and]
theorem RHigh39prefix13 : (List.range' 625 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 13 1 RHigh39prefix12 RHigh39single13
theorem RHigh39single14 : (List.range' 639 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1219 && true) = true
  simp only [RRow1219, Bool.true_and]
theorem RHigh39prefix14 : (List.range' 625 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 14 1 RHigh39prefix13 RHigh39single14
theorem RHigh39single15 : (List.range' 640 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 1217 && true) = true
  simp only [RRow1217, Bool.true_and]
theorem RHigh39prefix15 : (List.range' 625 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 625 15 1 RHigh39prefix14 RHigh39single15
theorem RHigh39 : (List.range' 625 16).all (fun k => checkR (limit/k)) = true := RHigh39prefix15
theorem AHigh39single0 : (List.range' 625 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1247 && true) = true
  simp only [ARow1247, Bool.true_and]
theorem AHigh39prefix0 : (List.range' 625 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh39single0
theorem AHigh39single1 : (List.range' 626 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1245 && true) = true
  simp only [ARow1245, Bool.true_and]
theorem AHigh39prefix1 : (List.range' 625 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 1 1 AHigh39prefix0 AHigh39single1
theorem AHigh39single2 : (List.range' 627 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1243 && true) = true
  simp only [ARow1243, Bool.true_and]
theorem AHigh39prefix2 : (List.range' 625 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 2 1 AHigh39prefix1 AHigh39single2
theorem AHigh39single3 : (List.range' 628 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1241 && true) = true
  simp only [ARow1241, Bool.true_and]
theorem AHigh39prefix3 : (List.range' 625 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 3 1 AHigh39prefix2 AHigh39single3
theorem AHigh39single4 : (List.range' 629 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1239 && true) = true
  simp only [ARow1239, Bool.true_and]
theorem AHigh39prefix4 : (List.range' 625 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 4 1 AHigh39prefix3 AHigh39single4
theorem AHigh39single5 : (List.range' 630 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1237 && true) = true
  simp only [ARow1237, Bool.true_and]
theorem AHigh39prefix5 : (List.range' 625 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 5 1 AHigh39prefix4 AHigh39single5
theorem AHigh39single6 : (List.range' 631 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1235 && true) = true
  simp only [ARow1235, Bool.true_and]
theorem AHigh39prefix6 : (List.range' 625 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 6 1 AHigh39prefix5 AHigh39single6
theorem AHigh39single7 : (List.range' 632 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1233 && true) = true
  simp only [ARow1233, Bool.true_and]
theorem AHigh39prefix7 : (List.range' 625 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 7 1 AHigh39prefix6 AHigh39single7
theorem AHigh39single8 : (List.range' 633 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1231 && true) = true
  simp only [ARow1231, Bool.true_and]
theorem AHigh39prefix8 : (List.range' 625 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 8 1 AHigh39prefix7 AHigh39single8
theorem AHigh39single9 : (List.range' 634 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1229 && true) = true
  simp only [ARow1229, Bool.true_and]
theorem AHigh39prefix9 : (List.range' 625 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 9 1 AHigh39prefix8 AHigh39single9
theorem AHigh39single10 : (List.range' 635 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1227 && true) = true
  simp only [ARow1227, Bool.true_and]
theorem AHigh39prefix10 : (List.range' 625 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 10 1 AHigh39prefix9 AHigh39single10
theorem AHigh39single11 : (List.range' 636 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1225 && true) = true
  simp only [ARow1225, Bool.true_and]
theorem AHigh39prefix11 : (List.range' 625 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 11 1 AHigh39prefix10 AHigh39single11
theorem AHigh39single12 : (List.range' 637 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1223 && true) = true
  simp only [ARow1223, Bool.true_and]
theorem AHigh39prefix12 : (List.range' 625 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 12 1 AHigh39prefix11 AHigh39single12
theorem AHigh39single13 : (List.range' 638 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1221 && true) = true
  simp only [ARow1221, Bool.true_and]
theorem AHigh39prefix13 : (List.range' 625 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 13 1 AHigh39prefix12 AHigh39single13
theorem AHigh39single14 : (List.range' 639 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1219 && true) = true
  simp only [ARow1219, Bool.true_and]
theorem AHigh39prefix14 : (List.range' 625 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 14 1 AHigh39prefix13 AHigh39single14
theorem AHigh39single15 : (List.range' 640 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 1217 && true) = true
  simp only [ARow1217, Bool.true_and]
theorem AHigh39prefix15 : (List.range' 625 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 625 15 1 AHigh39prefix14 AHigh39single15
theorem AHigh39 : (List.range' 625 16).all (fun k => checkA (limit/k)) = true := AHigh39prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow3234part3 : blocks chiPrefix (fun q => (q : Int)) 3234 3138 191 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3234 3138 191 16 3235 (-2) (0) (-2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3234 3122 3235 (by decide)) (by decide)
theorem RRow3234part2 : blocks chiPrefix (fun q => (q : Int)) 3234 3170 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3234 3170 67 32 191 (3) (-2) (1)
    (by decide) (by decide) (by decide) (RRow3234part3) (by decide)
theorem RRow3234part1 : blocks chiPrefix (fun q => (q : Int)) 3234 3202 33 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3234 3202 33 32 67 (100) (1) (101)
    (by decide) (by decide) (by decide) (RRow3234part2) (by decide)
theorem RRow3234part0 : blocks chiPrefix (fun q => (q : Int)) 3234 3234 1 = (3594 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3234 3234 1 32 33 (3493) (101) (3594)
    (by decide) (by decide) (by decide) (RRow3234part1) (by decide)
theorem RRow3234 : checkR 3234 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3234part0]
  decide
theorem ARow3234part3 : blocks rTable aTable 3234 3138 203 = (1219 : Int) := by
  exact blocks_piece rTable aTable 3234 3138 203 15 3235 (1219) (0) (1219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3234 3123 3235 (by decide)) (by decide)
theorem ARow3234part2 : blocks rTable aTable 3234 3170 68 = (584 : Int) := by
  exact blocks_piece rTable aTable 3234 3170 68 32 203 (-635) (1219) (584)
    (by decide) (by decide) (by decide) (ARow3234part3) (by decide)
theorem ARow3234part1 : blocks rTable aTable 3234 3202 34 = (531 : Int) := by
  exact blocks_piece rTable aTable 3234 3202 34 32 68 (-53) (584) (531)
    (by decide) (by decide) (by decide) (ARow3234part2) (by decide)
theorem ARow3234part0 : blocks rTable aTable 3234 3234 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 3234 3234 2 32 34 (-467) (531) (64)
    (by decide) (by decide) (by decide) (ARow3234part1) (by decide)
theorem ARow3234 : checkA 3234 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3234 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3234part0]
  decide
theorem RRow3220part3 : blocks chiPrefix (fun q => (q : Int)) 3220 3124 190 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3220 3124 190 16 3221 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3220 3108 3221 (by decide)) (by decide)
theorem RRow3220part2 : blocks chiPrefix (fun q => (q : Int)) 3220 3156 66 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3220 3156 66 32 190 (3) (3) (6)
    (by decide) (by decide) (by decide) (RRow3220part3) (by decide)
theorem RRow3220part1 : blocks chiPrefix (fun q => (q : Int)) 3220 3188 33 = (105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3220 3188 33 32 66 (99) (6) (105)
    (by decide) (by decide) (by decide) (RRow3220part2) (by decide)
theorem RRow3220part0 : blocks chiPrefix (fun q => (q : Int)) 3220 3220 1 = (3580 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3220 3220 1 32 33 (3475) (105) (3580)
    (by decide) (by decide) (by decide) (RRow3220part1) (by decide)
theorem RRow3220 : checkR 3220 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3220part0]
  decide
theorem ARow3220part3 : blocks rTable aTable 3220 3124 202 = (1217 : Int) := by
  exact blocks_piece rTable aTable 3220 3124 202 15 3221 (1217) (0) (1217)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3220 3109 3221 (by decide)) (by decide)
theorem ARow3220part2 : blocks rTable aTable 3220 3156 68 = (588 : Int) := by
  exact blocks_piece rTable aTable 3220 3156 68 32 202 (-629) (1217) (588)
    (by decide) (by decide) (by decide) (ARow3220part3) (by decide)
theorem ARow3220part1 : blocks rTable aTable 3220 3188 34 = (539 : Int) := by
  exact blocks_piece rTable aTable 3220 3188 34 32 68 (-49) (588) (539)
    (by decide) (by decide) (by decide) (ARow3220part2) (by decide)
theorem ARow3220part0 : blocks rTable aTable 3220 3220 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 3220 3220 2 32 34 (-469) (539) (70)
    (by decide) (by decide) (by decide) (ARow3220part1) (by decide)
theorem ARow3220 : checkA 3220 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3220 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3220part0]
  decide
theorem RRow3207part3 : blocks chiPrefix (fun q => (q : Int)) 3207 3111 189 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3207 3111 189 16 3208 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3207 3095 3208 (by decide)) (by decide)
theorem RRow3207part2 : blocks chiPrefix (fun q => (q : Int)) 3207 3143 66 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3207 3143 66 32 189 (16) (-16) (0)
    (by decide) (by decide) (by decide) (RRow3207part3) (by decide)
theorem RRow3207part1 : blocks chiPrefix (fun q => (q : Int)) 3207 3175 33 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3207 3175 33 32 66 (99) (0) (99)
    (by decide) (by decide) (by decide) (RRow3207part2) (by decide)
theorem RRow3207part0 : blocks chiPrefix (fun q => (q : Int)) 3207 3207 1 = (3562 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3207 3207 1 32 33 (3463) (99) (3562)
    (by decide) (by decide) (by decide) (RRow3207part1) (by decide)
theorem RRow3207 : checkR 3207 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3207part0]
  decide
theorem ARow3207part3 : blocks rTable aTable 3207 3111 201 = (1211 : Int) := by
  exact blocks_piece rTable aTable 3207 3111 201 15 3208 (1211) (0) (1211)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3207 3096 3208 (by decide)) (by decide)
theorem ARow3207part2 : blocks rTable aTable 3207 3143 67 = (572 : Int) := by
  exact blocks_piece rTable aTable 3207 3143 67 32 201 (-639) (1211) (572)
    (by decide) (by decide) (by decide) (ARow3207part3) (by decide)
theorem ARow3207part1 : blocks rTable aTable 3207 3175 34 = (543 : Int) := by
  exact blocks_piece rTable aTable 3207 3175 34 32 67 (-29) (572) (543)
    (by decide) (by decide) (by decide) (ARow3207part2) (by decide)
theorem ARow3207part0 : blocks rTable aTable 3207 3207 2 = (80 : Int) := by
  exact blocks_piece rTable aTable 3207 3207 2 32 34 (-463) (543) (80)
    (by decide) (by decide) (by decide) (ARow3207part1) (by decide)
theorem ARow3207 : checkA 3207 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3207 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3207part0]
  decide
theorem RRow3194part3 : blocks chiPrefix (fun q => (q : Int)) 3194 3098 188 = (-18 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3194 3098 188 16 3195 (-18) (0) (-18)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3194 3082 3195 (by decide)) (by decide)
theorem RRow3194part2 : blocks chiPrefix (fun q => (q : Int)) 3194 3130 66 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3194 3130 66 32 188 (13) (-18) (-5)
    (by decide) (by decide) (by decide) (RRow3194part3) (by decide)
theorem RRow3194part1 : blocks chiPrefix (fun q => (q : Int)) 3194 3162 33 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3194 3162 33 32 66 (100) (-5) (95)
    (by decide) (by decide) (by decide) (RRow3194part2) (by decide)
theorem RRow3194part0 : blocks chiPrefix (fun q => (q : Int)) 3194 3194 1 = (3543 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3194 3194 1 32 33 (3448) (95) (3543)
    (by decide) (by decide) (by decide) (RRow3194part1) (by decide)
theorem RRow3194 : checkR 3194 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3194part0]
  decide
theorem ARow3194part3 : blocks rTable aTable 3194 3098 200 = (1212 : Int) := by
  exact blocks_piece rTable aTable 3194 3098 200 15 3195 (1212) (0) (1212)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3194 3083 3195 (by decide)) (by decide)
theorem ARow3194part2 : blocks rTable aTable 3194 3130 67 = (567 : Int) := by
  exact blocks_piece rTable aTable 3194 3130 67 32 200 (-645) (1212) (567)
    (by decide) (by decide) (by decide) (ARow3194part3) (by decide)
theorem ARow3194part1 : blocks rTable aTable 3194 3162 34 = (542 : Int) := by
  exact blocks_piece rTable aTable 3194 3162 34 32 67 (-25) (567) (542)
    (by decide) (by decide) (by decide) (ARow3194part2) (by decide)
theorem ARow3194part0 : blocks rTable aTable 3194 3194 2 = (67 : Int) := by
  exact blocks_piece rTable aTable 3194 3194 2 32 34 (-475) (542) (67)
    (by decide) (by decide) (by decide) (ARow3194part1) (by decide)
theorem ARow3194 : checkA 3194 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3194 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3194part0]
  decide
theorem RRow3181part3 : blocks chiPrefix (fun q => (q : Int)) 3181 3085 199 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3181 3085 199 15 3182 (6) (0) (6)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3181 3070 3182 (by decide)) (by decide)
theorem RRow3181part2 : blocks chiPrefix (fun q => (q : Int)) 3181 3117 67 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3181 3117 67 32 199 (-4) (6) (2)
    (by decide) (by decide) (by decide) (RRow3181part3) (by decide)
theorem RRow3181part1 : blocks chiPrefix (fun q => (q : Int)) 3181 3149 33 = (98 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3181 3149 33 32 67 (96) (2) (98)
    (by decide) (by decide) (by decide) (RRow3181part2) (by decide)
theorem RRow3181part0 : blocks chiPrefix (fun q => (q : Int)) 3181 3181 1 = (3533 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3181 3181 1 32 33 (3435) (98) (3533)
    (by decide) (by decide) (by decide) (RRow3181part1) (by decide)
theorem RRow3181 : checkR 3181 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3181part0]
  decide
theorem ARow3181part3 : blocks rTable aTable 3181 3085 213 = (1213 : Int) := by
  exact blocks_piece rTable aTable 3181 3085 213 14 3182 (1213) (0) (1213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3181 3071 3182 (by decide)) (by decide)
theorem ARow3181part2 : blocks rTable aTable 3181 3117 68 = (581 : Int) := by
  exact blocks_piece rTable aTable 3181 3117 68 32 213 (-632) (1213) (581)
    (by decide) (by decide) (by decide) (ARow3181part3) (by decide)
theorem ARow3181part1 : blocks rTable aTable 3181 3149 34 = (548 : Int) := by
  exact blocks_piece rTable aTable 3181 3149 34 32 68 (-33) (581) (548)
    (by decide) (by decide) (by decide) (ARow3181part2) (by decide)
theorem ARow3181part0 : blocks rTable aTable 3181 3181 2 = (57 : Int) := by
  exact blocks_piece rTable aTable 3181 3181 2 32 34 (-491) (548) (57)
    (by decide) (by decide) (by decide) (ARow3181part1) (by decide)
theorem ARow3181 : checkA 3181 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3181 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3181part0]
  decide
theorem RRow3168part3 : blocks chiPrefix (fun q => (q : Int)) 3168 3072 199 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3168 3072 199 15 3169 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3168 3057 3169 (by decide)) (by decide)
theorem RRow3168part2 : blocks chiPrefix (fun q => (q : Int)) 3168 3104 67 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3168 3104 67 32 199 (0) (-3) (-3)
    (by decide) (by decide) (by decide) (RRow3168part3) (by decide)
theorem RRow3168part1 : blocks chiPrefix (fun q => (q : Int)) 3168 3136 33 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3168 3136 33 32 67 (98) (-3) (95)
    (by decide) (by decide) (by decide) (RRow3168part2) (by decide)
theorem RRow3168part0 : blocks chiPrefix (fun q => (q : Int)) 3168 3168 1 = (3517 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3168 3168 1 32 33 (3422) (95) (3517)
    (by decide) (by decide) (by decide) (RRow3168part1) (by decide)
theorem RRow3168 : checkR 3168 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3168part0]
  decide
theorem ARow3168part3 : blocks rTable aTable 3168 3072 212 = (1207 : Int) := by
  exact blocks_piece rTable aTable 3168 3072 212 14 3169 (1207) (0) (1207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3168 3058 3169 (by decide)) (by decide)
theorem ARow3168part2 : blocks rTable aTable 3168 3104 68 = (583 : Int) := by
  exact blocks_piece rTable aTable 3168 3104 68 32 212 (-624) (1207) (583)
    (by decide) (by decide) (by decide) (ARow3168part3) (by decide)
theorem ARow3168part1 : blocks rTable aTable 3168 3136 34 = (550 : Int) := by
  exact blocks_piece rTable aTable 3168 3136 34 32 68 (-33) (583) (550)
    (by decide) (by decide) (by decide) (ARow3168part2) (by decide)
theorem ARow3168part0 : blocks rTable aTable 3168 3168 2 = (41 : Int) := by
  exact blocks_piece rTable aTable 3168 3168 2 32 34 (-509) (550) (41)
    (by decide) (by decide) (by decide) (ARow3168part1) (by decide)
theorem ARow3168 : checkA 3168 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3168 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3168part0]
  decide
theorem RRow3155part3 : blocks chiPrefix (fun q => (q : Int)) 3155 3059 198 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3155 3059 198 15 3156 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3155 3044 3156 (by decide)) (by decide)
theorem RRow3155part2 : blocks chiPrefix (fun q => (q : Int)) 3155 3091 66 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3155 3091 66 32 198 (2) (3) (5)
    (by decide) (by decide) (by decide) (RRow3155part3) (by decide)
theorem RRow3155part1 : blocks chiPrefix (fun q => (q : Int)) 3155 3123 33 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3155 3123 33 32 66 (96) (5) (101)
    (by decide) (by decide) (by decide) (RRow3155part2) (by decide)
theorem RRow3155part0 : blocks chiPrefix (fun q => (q : Int)) 3155 3155 1 = (3507 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3155 3155 1 32 33 (3406) (101) (3507)
    (by decide) (by decide) (by decide) (RRow3155part1) (by decide)
theorem RRow3155 : checkR 3155 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3155part0]
  decide
theorem ARow3155part3 : blocks rTable aTable 3155 3059 211 = (1211 : Int) := by
  exact blocks_piece rTable aTable 3155 3059 211 14 3156 (1211) (0) (1211)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3155 3045 3156 (by decide)) (by decide)
theorem ARow3155part2 : blocks rTable aTable 3155 3091 68 = (573 : Int) := by
  exact blocks_piece rTable aTable 3155 3091 68 32 211 (-638) (1211) (573)
    (by decide) (by decide) (by decide) (ARow3155part3) (by decide)
theorem ARow3155part1 : blocks rTable aTable 3155 3123 34 = (556 : Int) := by
  exact blocks_piece rTable aTable 3155 3123 34 32 68 (-17) (573) (556)
    (by decide) (by decide) (by decide) (ARow3155part2) (by decide)
theorem ARow3155part0 : blocks rTable aTable 3155 3155 2 = (47 : Int) := by
  exact blocks_piece rTable aTable 3155 3155 2 32 34 (-509) (556) (47)
    (by decide) (by decide) (by decide) (ARow3155part1) (by decide)
theorem ARow3155 : checkA 3155 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3155 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3155part0]
  decide
theorem RRow3142part3 : blocks chiPrefix (fun q => (q : Int)) 3142 3046 197 = (-16 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3142 3046 197 15 3143 (-16) (0) (-16)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3142 3031 3143 (by decide)) (by decide)
theorem RRow3142part2 : blocks chiPrefix (fun q => (q : Int)) 3142 3078 66 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3142 3078 66 32 197 (13) (-16) (-3)
    (by decide) (by decide) (by decide) (RRow3142part3) (by decide)
theorem RRow3142part1 : blocks chiPrefix (fun q => (q : Int)) 3142 3110 33 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3142 3110 33 32 66 (99) (-3) (96)
    (by decide) (by decide) (by decide) (RRow3142part2) (by decide)
theorem RRow3142part0 : blocks chiPrefix (fun q => (q : Int)) 3142 3142 1 = (3489 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3142 3142 1 32 33 (3393) (96) (3489)
    (by decide) (by decide) (by decide) (RRow3142part1) (by decide)
theorem RRow3142 : checkR 3142 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3142part0]
  decide
theorem ARow3142part3 : blocks rTable aTable 3142 3046 210 = (1213 : Int) := by
  exact blocks_piece rTable aTable 3142 3046 210 14 3143 (1213) (0) (1213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3142 3032 3143 (by decide)) (by decide)
theorem ARow3142part2 : blocks rTable aTable 3142 3078 67 = (563 : Int) := by
  exact blocks_piece rTable aTable 3142 3078 67 32 210 (-650) (1213) (563)
    (by decide) (by decide) (by decide) (ARow3142part3) (by decide)
theorem ARow3142part1 : blocks rTable aTable 3142 3110 34 = (558 : Int) := by
  exact blocks_piece rTable aTable 3142 3110 34 32 67 (-5) (563) (558)
    (by decide) (by decide) (by decide) (ARow3142part2) (by decide)
theorem ARow3142part0 : blocks rTable aTable 3142 3142 2 = (45 : Int) := by
  exact blocks_piece rTable aTable 3142 3142 2 32 34 (-513) (558) (45)
    (by decide) (by decide) (by decide) (ARow3142part1) (by decide)
theorem ARow3142 : checkA 3142 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3142 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3142part0]
  decide
theorem RRow3130part3 : blocks chiPrefix (fun q => (q : Int)) 3130 3034 209 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3130 3034 209 14 3131 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3130 3020 3131 (by decide)) (by decide)
theorem RRow3130part2 : blocks chiPrefix (fun q => (q : Int)) 3130 3066 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3130 3066 67 32 209 (-13) (14) (1)
    (by decide) (by decide) (by decide) (RRow3130part3) (by decide)
theorem RRow3130part1 : blocks chiPrefix (fun q => (q : Int)) 3130 3098 33 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3130 3098 33 32 67 (96) (1) (97)
    (by decide) (by decide) (by decide) (RRow3130part2) (by decide)
theorem RRow3130part0 : blocks chiPrefix (fun q => (q : Int)) 3130 3130 1 = (3476 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3130 3130 1 32 33 (3379) (97) (3476)
    (by decide) (by decide) (by decide) (RRow3130part1) (by decide)
theorem RRow3130 : checkR 3130 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3130part0]
  decide
theorem ARow3130part3 : blocks rTable aTable 3130 3034 224 = (1219 : Int) := by
  exact blocks_piece rTable aTable 3130 3034 224 13 3131 (1219) (0) (1219)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3130 3021 3131 (by decide)) (by decide)
theorem ARow3130part2 : blocks rTable aTable 3130 3066 69 = (577 : Int) := by
  exact blocks_piece rTable aTable 3130 3066 69 32 224 (-642) (1219) (577)
    (by decide) (by decide) (by decide) (ARow3130part3) (by decide)
theorem ARow3130part1 : blocks rTable aTable 3130 3098 34 = (560 : Int) := by
  exact blocks_piece rTable aTable 3130 3098 34 32 69 (-17) (577) (560)
    (by decide) (by decide) (by decide) (ARow3130part2) (by decide)
theorem ARow3130part0 : blocks rTable aTable 3130 3130 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 3130 3130 2 32 34 (-516) (560) (44)
    (by decide) (by decide) (by decide) (ARow3130part1) (by decide)
theorem ARow3130 : checkA 3130 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3130 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3130part0]
  decide
theorem RRow3117part3 : blocks chiPrefix (fun q => (q : Int)) 3117 3021 208 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3117 3021 208 14 3118 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3117 3007 3118 (by decide)) (by decide)
theorem RRow3117part2 : blocks chiPrefix (fun q => (q : Int)) 3117 3053 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3117 3053 67 32 208 (-11) (12) (1)
    (by decide) (by decide) (by decide) (RRow3117part3) (by decide)
theorem RRow3117part1 : blocks chiPrefix (fun q => (q : Int)) 3117 3085 33 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3117 3085 33 32 67 (96) (1) (97)
    (by decide) (by decide) (by decide) (RRow3117part2) (by decide)
theorem RRow3117part0 : blocks chiPrefix (fun q => (q : Int)) 3117 3117 1 = (3464 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3117 3117 1 32 33 (3367) (97) (3464)
    (by decide) (by decide) (by decide) (RRow3117part1) (by decide)
theorem RRow3117 : checkR 3117 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3117part0]
  decide
theorem ARow3117part3 : blocks rTable aTable 3117 3021 223 = (1213 : Int) := by
  exact blocks_piece rTable aTable 3117 3021 223 13 3118 (1213) (0) (1213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3117 3008 3118 (by decide)) (by decide)
theorem ARow3117part2 : blocks rTable aTable 3117 3053 68 = (563 : Int) := by
  exact blocks_piece rTable aTable 3117 3053 68 32 223 (-650) (1213) (563)
    (by decide) (by decide) (by decide) (ARow3117part3) (by decide)
theorem ARow3117part1 : blocks rTable aTable 3117 3085 34 = (554 : Int) := by
  exact blocks_piece rTable aTable 3117 3085 34 32 68 (-9) (563) (554)
    (by decide) (by decide) (by decide) (ARow3117part2) (by decide)
theorem ARow3117part0 : blocks rTable aTable 3117 3117 2 = (32 : Int) := by
  exact blocks_piece rTable aTable 3117 3117 2 32 34 (-522) (554) (32)
    (by decide) (by decide) (by decide) (ARow3117part1) (by decide)
theorem ARow3117 : checkA 3117 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3117 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3117part0]
  decide
theorem RRow3105part3 : blocks chiPrefix (fun q => (q : Int)) 3105 3009 208 = (15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3105 3009 208 14 3106 (15) (0) (15)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3105 2995 3106 (by decide)) (by decide)
theorem RRow3105part2 : blocks chiPrefix (fun q => (q : Int)) 3105 3041 67 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3105 3041 67 32 208 (-9) (15) (6)
    (by decide) (by decide) (by decide) (RRow3105part3) (by decide)
theorem RRow3105part1 : blocks chiPrefix (fun q => (q : Int)) 3105 3073 33 = (101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3105 3073 33 32 67 (95) (6) (101)
    (by decide) (by decide) (by decide) (RRow3105part2) (by decide)
theorem RRow3105part0 : blocks chiPrefix (fun q => (q : Int)) 3105 3105 1 = (3454 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3105 3105 1 32 33 (3353) (101) (3454)
    (by decide) (by decide) (by decide) (RRow3105part1) (by decide)
theorem RRow3105 : checkR 3105 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3105part0]
  decide
theorem ARow3105part3 : blocks rTable aTable 3105 3009 222 = (1209 : Int) := by
  exact blocks_piece rTable aTable 3105 3009 222 13 3106 (1209) (0) (1209)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3105 2996 3106 (by decide)) (by decide)
theorem ARow3105part2 : blocks rTable aTable 3105 3041 68 = (563 : Int) := by
  exact blocks_piece rTable aTable 3105 3041 68 32 222 (-646) (1209) (563)
    (by decide) (by decide) (by decide) (ARow3105part3) (by decide)
theorem ARow3105part1 : blocks rTable aTable 3105 3073 34 = (554 : Int) := by
  exact blocks_piece rTable aTable 3105 3073 34 32 68 (-9) (563) (554)
    (by decide) (by decide) (by decide) (ARow3105part2) (by decide)
theorem ARow3105part0 : blocks rTable aTable 3105 3105 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 3105 3105 2 32 34 (-512) (554) (42)
    (by decide) (by decide) (by decide) (ARow3105part1) (by decide)
theorem ARow3105 : checkA 3105 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3105 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3105part0]
  decide
theorem RRow3092part3 : blocks chiPrefix (fun q => (q : Int)) 3092 2996 207 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3092 2996 207 14 3093 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3092 2982 3093 (by decide)) (by decide)
theorem RRow3092part2 : blocks chiPrefix (fun q => (q : Int)) 3092 3028 66 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3092 3028 66 32 207 (3) (2) (5)
    (by decide) (by decide) (by decide) (RRow3092part3) (by decide)
theorem RRow3092part1 : blocks chiPrefix (fun q => (q : Int)) 3092 3060 33 = (100 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3092 3060 33 32 66 (95) (5) (100)
    (by decide) (by decide) (by decide) (RRow3092part2) (by decide)
theorem RRow3092part0 : blocks chiPrefix (fun q => (q : Int)) 3092 3092 1 = (3438 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3092 3092 1 32 33 (3338) (100) (3438)
    (by decide) (by decide) (by decide) (RRow3092part1) (by decide)
theorem RRow3092 : checkR 3092 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3092part0]
  decide
theorem ARow3092part3 : blocks rTable aTable 3092 2996 221 = (1207 : Int) := by
  exact blocks_piece rTable aTable 3092 2996 221 13 3093 (1207) (0) (1207)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3092 2983 3093 (by decide)) (by decide)
theorem ARow3092part2 : blocks rTable aTable 3092 3028 68 = (563 : Int) := by
  exact blocks_piece rTable aTable 3092 3028 68 32 221 (-644) (1207) (563)
    (by decide) (by decide) (by decide) (ARow3092part3) (by decide)
theorem ARow3092part1 : blocks rTable aTable 3092 3060 34 = (554 : Int) := by
  exact blocks_piece rTable aTable 3092 3060 34 32 68 (-9) (563) (554)
    (by decide) (by decide) (by decide) (ARow3092part2) (by decide)
theorem ARow3092part0 : blocks rTable aTable 3092 3092 2 = (58 : Int) := by
  exact blocks_piece rTable aTable 3092 3092 2 32 34 (-496) (554) (58)
    (by decide) (by decide) (by decide) (ARow3092part1) (by decide)
theorem ARow3092 : checkA 3092 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3092 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3092part0]
  decide
theorem RRow3080part3 : blocks chiPrefix (fun q => (q : Int)) 3080 2984 206 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3080 2984 206 14 3081 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3080 2970 3081 (by decide)) (by decide)
theorem RRow3080part2 : blocks chiPrefix (fun q => (q : Int)) 3080 3016 66 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3080 3016 66 32 206 (2) (-1) (1)
    (by decide) (by decide) (by decide) (RRow3080part3) (by decide)
theorem RRow3080part1 : blocks chiPrefix (fun q => (q : Int)) 3080 3048 33 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3080 3048 33 32 66 (96) (1) (97)
    (by decide) (by decide) (by decide) (RRow3080part2) (by decide)
theorem RRow3080part0 : blocks chiPrefix (fun q => (q : Int)) 3080 3080 1 = (3424 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3080 3080 1 32 33 (3327) (97) (3424)
    (by decide) (by decide) (by decide) (RRow3080part1) (by decide)
theorem RRow3080 : checkR 3080 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3080part0]
  decide
theorem ARow3080part3 : blocks rTable aTable 3080 2984 221 = (1203 : Int) := by
  exact blocks_piece rTable aTable 3080 2984 221 13 3081 (1203) (0) (1203)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3080 2971 3081 (by decide)) (by decide)
theorem ARow3080part2 : blocks rTable aTable 3080 3016 67 = (549 : Int) := by
  exact blocks_piece rTable aTable 3080 3016 67 32 221 (-654) (1203) (549)
    (by decide) (by decide) (by decide) (ARow3080part3) (by decide)
theorem ARow3080part1 : blocks rTable aTable 3080 3048 34 = (548 : Int) := by
  exact blocks_piece rTable aTable 3080 3048 34 32 67 (-1) (549) (548)
    (by decide) (by decide) (by decide) (ARow3080part2) (by decide)
theorem ARow3080part0 : blocks rTable aTable 3080 3080 2 = (60 : Int) := by
  exact blocks_piece rTable aTable 3080 3080 2 32 34 (-488) (548) (60)
    (by decide) (by decide) (by decide) (ARow3080part1) (by decide)
theorem ARow3080 : checkA 3080 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3080 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3080part0]
  decide
theorem RRow3068part3 : blocks chiPrefix (fun q => (q : Int)) 3068 2972 220 = (-14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3068 2972 220 13 3069 (-14) (0) (-14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3068 2959 3069 (by decide)) (by decide)
theorem RRow3068part2 : blocks chiPrefix (fun q => (q : Int)) 3068 3004 67 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3068 3004 67 32 220 (14) (-14) (0)
    (by decide) (by decide) (by decide) (RRow3068part3) (by decide)
theorem RRow3068part1 : blocks chiPrefix (fun q => (q : Int)) 3068 3036 33 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3068 3036 33 32 67 (95) (0) (95)
    (by decide) (by decide) (by decide) (RRow3068part2) (by decide)
theorem RRow3068part0 : blocks chiPrefix (fun q => (q : Int)) 3068 3068 1 = (3406 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3068 3068 1 32 33 (3311) (95) (3406)
    (by decide) (by decide) (by decide) (RRow3068part1) (by decide)
theorem RRow3068 : checkR 3068 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3068part0]
  decide
theorem ARow3068part3 : blocks rTable aTable 3068 2972 237 = (1200 : Int) := by
  exact blocks_piece rTable aTable 3068 2972 237 12 3069 (1200) (0) (1200)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3068 2960 3069 (by decide)) (by decide)
theorem ARow3068part2 : blocks rTable aTable 3068 3004 69 = (587 : Int) := by
  exact blocks_piece rTable aTable 3068 3004 69 32 237 (-613) (1200) (587)
    (by decide) (by decide) (by decide) (ARow3068part3) (by decide)
theorem ARow3068part1 : blocks rTable aTable 3068 3036 34 = (524 : Int) := by
  exact blocks_piece rTable aTable 3068 3036 34 32 69 (-63) (587) (524)
    (by decide) (by decide) (by decide) (ARow3068part2) (by decide)
theorem ARow3068part0 : blocks rTable aTable 3068 3068 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 3068 3068 2 32 34 (-462) (524) (62)
    (by decide) (by decide) (by decide) (ARow3068part1) (by decide)
theorem ARow3068 : checkA 3068 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3068 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3068part0]
  decide
theorem RRow3056part3 : blocks chiPrefix (fun q => (q : Int)) 3056 2960 219 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3056 2960 219 13 3057 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3056 2947 3057 (by decide)) (by decide)
theorem RRow3056part2 : blocks chiPrefix (fun q => (q : Int)) 3056 2992 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3056 2992 67 32 219 (-2) (3) (1)
    (by decide) (by decide) (by decide) (RRow3056part3) (by decide)
theorem RRow3056part1 : blocks chiPrefix (fun q => (q : Int)) 3056 3024 33 = (95 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3056 3024 33 32 67 (94) (1) (95)
    (by decide) (by decide) (by decide) (RRow3056part2) (by decide)
theorem RRow3056part0 : blocks chiPrefix (fun q => (q : Int)) 3056 3056 1 = (3394 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3056 3056 1 32 33 (3299) (95) (3394)
    (by decide) (by decide) (by decide) (RRow3056part1) (by decide)
theorem RRow3056 : checkR 3056 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3056part0]
  decide
theorem ARow3056part3 : blocks rTable aTable 3056 2960 236 = (1200 : Int) := by
  exact blocks_piece rTable aTable 3056 2960 236 12 3057 (1200) (0) (1200)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3056 2948 3057 (by decide)) (by decide)
theorem ARow3056part2 : blocks rTable aTable 3056 2992 68 = (577 : Int) := by
  exact blocks_piece rTable aTable 3056 2992 68 32 236 (-623) (1200) (577)
    (by decide) (by decide) (by decide) (ARow3056part3) (by decide)
theorem ARow3056part1 : blocks rTable aTable 3056 3024 34 = (522 : Int) := by
  exact blocks_piece rTable aTable 3056 3024 34 32 68 (-55) (577) (522)
    (by decide) (by decide) (by decide) (ARow3056part2) (by decide)
theorem ARow3056part0 : blocks rTable aTable 3056 3056 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 3056 3056 2 32 34 (-460) (522) (62)
    (by decide) (by decide) (by decide) (ARow3056part1) (by decide)
theorem ARow3056 : checkA 3056 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3056 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3056part0]
  decide
theorem RRow3044part3 : blocks chiPrefix (fun q => (q : Int)) 3044 2948 218 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3044 2948 218 13 3045 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3044 2935 3045 (by decide)) (by decide)
theorem RRow3044part2 : blocks chiPrefix (fun q => (q : Int)) 3044 2980 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3044 2980 67 32 218 (-1) (2) (1)
    (by decide) (by decide) (by decide) (RRow3044part3) (by decide)
theorem RRow3044part1 : blocks chiPrefix (fun q => (q : Int)) 3044 3012 33 = (94 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3044 3012 33 32 67 (93) (1) (94)
    (by decide) (by decide) (by decide) (RRow3044part2) (by decide)
theorem RRow3044part0 : blocks chiPrefix (fun q => (q : Int)) 3044 3044 1 = (3382 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3044 3044 1 32 33 (3288) (94) (3382)
    (by decide) (by decide) (by decide) (RRow3044part1) (by decide)
theorem RRow3044 : checkR 3044 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3044part0]
  decide
theorem ARow3044part3 : blocks rTable aTable 3044 2948 235 = (1190 : Int) := by
  exact blocks_piece rTable aTable 3044 2948 235 12 3045 (1190) (0) (1190)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3044 2936 3045 (by decide)) (by decide)
theorem ARow3044part2 : blocks rTable aTable 3044 2980 68 = (575 : Int) := by
  exact blocks_piece rTable aTable 3044 2980 68 32 235 (-615) (1190) (575)
    (by decide) (by decide) (by decide) (ARow3044part3) (by decide)
theorem ARow3044part1 : blocks rTable aTable 3044 3012 34 = (520 : Int) := by
  exact blocks_piece rTable aTable 3044 3012 34 32 68 (-55) (575) (520)
    (by decide) (by decide) (by decide) (ARow3044part2) (by decide)
theorem ARow3044part0 : blocks rTable aTable 3044 3044 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 3044 3044 2 32 34 (-450) (520) (70)
    (by decide) (by decide) (by decide) (ARow3044part1) (by decide)
theorem ARow3044 : checkA 3044 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3044 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3044part0]
  decide
theorem RHigh15single0 : (List.range' 241 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3234 && true) = true
  simp only [RRow3234, Bool.true_and]
theorem RHigh15prefix0 : (List.range' 241 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh15single0
theorem RHigh15single1 : (List.range' 242 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3220 && true) = true
  simp only [RRow3220, Bool.true_and]
theorem RHigh15prefix1 : (List.range' 241 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 1 1 RHigh15prefix0 RHigh15single1
theorem RHigh15single2 : (List.range' 243 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3207 && true) = true
  simp only [RRow3207, Bool.true_and]
theorem RHigh15prefix2 : (List.range' 241 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 2 1 RHigh15prefix1 RHigh15single2
theorem RHigh15single3 : (List.range' 244 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3194 && true) = true
  simp only [RRow3194, Bool.true_and]
theorem RHigh15prefix3 : (List.range' 241 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 3 1 RHigh15prefix2 RHigh15single3
theorem RHigh15single4 : (List.range' 245 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3181 && true) = true
  simp only [RRow3181, Bool.true_and]
theorem RHigh15prefix4 : (List.range' 241 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 4 1 RHigh15prefix3 RHigh15single4
theorem RHigh15single5 : (List.range' 246 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3168 && true) = true
  simp only [RRow3168, Bool.true_and]
theorem RHigh15prefix5 : (List.range' 241 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 5 1 RHigh15prefix4 RHigh15single5
theorem RHigh15single6 : (List.range' 247 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3155 && true) = true
  simp only [RRow3155, Bool.true_and]
theorem RHigh15prefix6 : (List.range' 241 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 6 1 RHigh15prefix5 RHigh15single6
theorem RHigh15single7 : (List.range' 248 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3142 && true) = true
  simp only [RRow3142, Bool.true_and]
theorem RHigh15prefix7 : (List.range' 241 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 7 1 RHigh15prefix6 RHigh15single7
theorem RHigh15single8 : (List.range' 249 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3130 && true) = true
  simp only [RRow3130, Bool.true_and]
theorem RHigh15prefix8 : (List.range' 241 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 8 1 RHigh15prefix7 RHigh15single8
theorem RHigh15single9 : (List.range' 250 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3117 && true) = true
  simp only [RRow3117, Bool.true_and]
theorem RHigh15prefix9 : (List.range' 241 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 9 1 RHigh15prefix8 RHigh15single9
theorem RHigh15single10 : (List.range' 251 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3105 && true) = true
  simp only [RRow3105, Bool.true_and]
theorem RHigh15prefix10 : (List.range' 241 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 10 1 RHigh15prefix9 RHigh15single10
theorem RHigh15single11 : (List.range' 252 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3092 && true) = true
  simp only [RRow3092, Bool.true_and]
theorem RHigh15prefix11 : (List.range' 241 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 11 1 RHigh15prefix10 RHigh15single11
theorem RHigh15single12 : (List.range' 253 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3080 && true) = true
  simp only [RRow3080, Bool.true_and]
theorem RHigh15prefix12 : (List.range' 241 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 12 1 RHigh15prefix11 RHigh15single12
theorem RHigh15single13 : (List.range' 254 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3068 && true) = true
  simp only [RRow3068, Bool.true_and]
theorem RHigh15prefix13 : (List.range' 241 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 13 1 RHigh15prefix12 RHigh15single13
theorem RHigh15single14 : (List.range' 255 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3056 && true) = true
  simp only [RRow3056, Bool.true_and]
theorem RHigh15prefix14 : (List.range' 241 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 14 1 RHigh15prefix13 RHigh15single14
theorem RHigh15single15 : (List.range' 256 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3044 && true) = true
  simp only [RRow3044, Bool.true_and]
theorem RHigh15prefix15 : (List.range' 241 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 241 15 1 RHigh15prefix14 RHigh15single15
theorem RHigh15 : (List.range' 241 16).all (fun k => checkR (limit/k)) = true := RHigh15prefix15
theorem AHigh15single0 : (List.range' 241 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3234 && true) = true
  simp only [ARow3234, Bool.true_and]
theorem AHigh15prefix0 : (List.range' 241 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh15single0
theorem AHigh15single1 : (List.range' 242 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3220 && true) = true
  simp only [ARow3220, Bool.true_and]
theorem AHigh15prefix1 : (List.range' 241 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 1 1 AHigh15prefix0 AHigh15single1
theorem AHigh15single2 : (List.range' 243 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3207 && true) = true
  simp only [ARow3207, Bool.true_and]
theorem AHigh15prefix2 : (List.range' 241 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 2 1 AHigh15prefix1 AHigh15single2
theorem AHigh15single3 : (List.range' 244 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3194 && true) = true
  simp only [ARow3194, Bool.true_and]
theorem AHigh15prefix3 : (List.range' 241 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 3 1 AHigh15prefix2 AHigh15single3
theorem AHigh15single4 : (List.range' 245 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3181 && true) = true
  simp only [ARow3181, Bool.true_and]
theorem AHigh15prefix4 : (List.range' 241 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 4 1 AHigh15prefix3 AHigh15single4
theorem AHigh15single5 : (List.range' 246 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3168 && true) = true
  simp only [ARow3168, Bool.true_and]
theorem AHigh15prefix5 : (List.range' 241 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 5 1 AHigh15prefix4 AHigh15single5
theorem AHigh15single6 : (List.range' 247 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3155 && true) = true
  simp only [ARow3155, Bool.true_and]
theorem AHigh15prefix6 : (List.range' 241 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 6 1 AHigh15prefix5 AHigh15single6
theorem AHigh15single7 : (List.range' 248 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3142 && true) = true
  simp only [ARow3142, Bool.true_and]
theorem AHigh15prefix7 : (List.range' 241 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 7 1 AHigh15prefix6 AHigh15single7
theorem AHigh15single8 : (List.range' 249 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3130 && true) = true
  simp only [ARow3130, Bool.true_and]
theorem AHigh15prefix8 : (List.range' 241 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 8 1 AHigh15prefix7 AHigh15single8
theorem AHigh15single9 : (List.range' 250 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3117 && true) = true
  simp only [ARow3117, Bool.true_and]
theorem AHigh15prefix9 : (List.range' 241 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 9 1 AHigh15prefix8 AHigh15single9
theorem AHigh15single10 : (List.range' 251 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3105 && true) = true
  simp only [ARow3105, Bool.true_and]
theorem AHigh15prefix10 : (List.range' 241 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 10 1 AHigh15prefix9 AHigh15single10
theorem AHigh15single11 : (List.range' 252 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3092 && true) = true
  simp only [ARow3092, Bool.true_and]
theorem AHigh15prefix11 : (List.range' 241 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 11 1 AHigh15prefix10 AHigh15single11
theorem AHigh15single12 : (List.range' 253 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3080 && true) = true
  simp only [ARow3080, Bool.true_and]
theorem AHigh15prefix12 : (List.range' 241 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 12 1 AHigh15prefix11 AHigh15single12
theorem AHigh15single13 : (List.range' 254 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3068 && true) = true
  simp only [ARow3068, Bool.true_and]
theorem AHigh15prefix13 : (List.range' 241 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 13 1 AHigh15prefix12 AHigh15single13
theorem AHigh15single14 : (List.range' 255 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3056 && true) = true
  simp only [ARow3056, Bool.true_and]
theorem AHigh15prefix14 : (List.range' 241 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 14 1 AHigh15prefix13 AHigh15single14
theorem AHigh15single15 : (List.range' 256 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3044 && true) = true
  simp only [ARow3044, Bool.true_and]
theorem AHigh15prefix15 : (List.range' 241 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 241 15 1 AHigh15prefix14 AHigh15single15
theorem AHigh15 : (List.range' 241 16).all (fun k => checkA (limit/k)) = true := AHigh15prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow3032part3 : blocks chiPrefix (fun q => (q : Int)) 3032 2936 217 = (14 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3032 2936 217 13 3033 (14) (0) (14)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3032 2923 3033 (by decide)) (by decide)
theorem RRow3032part2 : blocks chiPrefix (fun q => (q : Int)) 3032 2968 66 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3032 2968 66 32 217 (-14) (14) (0)
    (by decide) (by decide) (by decide) (RRow3032part3) (by decide)
theorem RRow3032part1 : blocks chiPrefix (fun q => (q : Int)) 3032 3000 33 = (92 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3032 3000 33 32 66 (92) (0) (92)
    (by decide) (by decide) (by decide) (RRow3032part2) (by decide)
theorem RRow3032part0 : blocks chiPrefix (fun q => (q : Int)) 3032 3032 1 = (3365 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3032 3032 1 32 33 (3273) (92) (3365)
    (by decide) (by decide) (by decide) (RRow3032part1) (by decide)
theorem RRow3032 : checkR 3032 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3032part0]
  decide
theorem ARow3032part3 : blocks rTable aTable 3032 2936 234 = (1175 : Int) := by
  exact blocks_piece rTable aTable 3032 2936 234 12 3033 (1175) (0) (1175)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3032 2924 3033 (by decide)) (by decide)
theorem ARow3032part2 : blocks rTable aTable 3032 2968 68 = (567 : Int) := by
  exact blocks_piece rTable aTable 3032 2968 68 32 234 (-608) (1175) (567)
    (by decide) (by decide) (by decide) (ARow3032part3) (by decide)
theorem ARow3032part1 : blocks rTable aTable 3032 3000 34 = (512 : Int) := by
  exact blocks_piece rTable aTable 3032 3000 34 32 68 (-55) (567) (512)
    (by decide) (by decide) (by decide) (ARow3032part2) (by decide)
theorem ARow3032part0 : blocks rTable aTable 3032 3032 2 = (67 : Int) := by
  exact blocks_piece rTable aTable 3032 3032 2 32 34 (-445) (512) (67)
    (by decide) (by decide) (by decide) (ARow3032part1) (by decide)
theorem ARow3032 : checkA 3032 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3032 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3032part0]
  decide
theorem RRow3020part3 : blocks chiPrefix (fun q => (q : Int)) 3020 2924 233 = (13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3020 2924 233 12 3021 (13) (0) (13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3020 2912 3021 (by decide)) (by decide)
theorem RRow3020part2 : blocks chiPrefix (fun q => (q : Int)) 3020 2956 68 = (-45 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3020 2956 68 32 233 (-58) (13) (-45)
    (by decide) (by decide) (by decide) (RRow3020part3) (by decide)
theorem RRow3020part1 : blocks chiPrefix (fun q => (q : Int)) 3020 2988 33 = (94 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3020 2988 33 32 68 (139) (-45) (94)
    (by decide) (by decide) (by decide) (RRow3020part2) (by decide)
theorem RRow3020part0 : blocks chiPrefix (fun q => (q : Int)) 3020 3020 1 = (3352 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3020 3020 1 32 33 (3258) (94) (3352)
    (by decide) (by decide) (by decide) (RRow3020part1) (by decide)
theorem RRow3020 : checkR 3020 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3020part0]
  decide
theorem ARow3020part3 : blocks rTable aTable 3020 2924 252 = (1199 : Int) := by
  exact blocks_piece rTable aTable 3020 2924 252 11 3021 (1199) (0) (1199)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3020 2913 3021 (by decide)) (by decide)
theorem ARow3020part2 : blocks rTable aTable 3020 2956 69 = (579 : Int) := by
  exact blocks_piece rTable aTable 3020 2956 69 32 252 (-620) (1199) (579)
    (by decide) (by decide) (by decide) (ARow3020part3) (by decide)
theorem ARow3020part1 : blocks rTable aTable 3020 2988 34 = (520 : Int) := by
  exact blocks_piece rTable aTable 3020 2988 34 32 69 (-59) (579) (520)
    (by decide) (by decide) (by decide) (ARow3020part2) (by decide)
theorem ARow3020part0 : blocks rTable aTable 3020 3020 2 = (66 : Int) := by
  exact blocks_piece rTable aTable 3020 3020 2 32 34 (-454) (520) (66)
    (by decide) (by decide) (by decide) (ARow3020part1) (by decide)
theorem ARow3020 : checkA 3020 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3020 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3020part0]
  decide
theorem RRow3009part3 : blocks chiPrefix (fun q => (q : Int)) 3009 2913 232 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3009 2913 232 12 3010 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 3009 2901 3010 (by decide)) (by decide)
theorem RRow3009part2 : blocks chiPrefix (fun q => (q : Int)) 3009 2945 67 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3009 2945 67 32 232 (-15) (11) (-4)
    (by decide) (by decide) (by decide) (RRow3009part3) (by decide)
theorem RRow3009part1 : blocks chiPrefix (fun q => (q : Int)) 3009 2977 33 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3009 2977 33 32 67 (93) (-4) (89)
    (by decide) (by decide) (by decide) (RRow3009part2) (by decide)
theorem RRow3009part0 : blocks chiPrefix (fun q => (q : Int)) 3009 3009 1 = (3340 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 3009 3009 1 32 33 (3251) (89) (3340)
    (by decide) (by decide) (by decide) (RRow3009part1) (by decide)
theorem RRow3009 : checkR 3009 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow3009part0]
  decide
theorem ARow3009part3 : blocks rTable aTable 3009 2913 251 = (1197 : Int) := by
  exact blocks_piece rTable aTable 3009 2913 251 11 3010 (1197) (0) (1197)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 3009 2902 3010 (by decide)) (by decide)
theorem ARow3009part2 : blocks rTable aTable 3009 2945 69 = (575 : Int) := by
  exact blocks_piece rTable aTable 3009 2945 69 32 251 (-622) (1197) (575)
    (by decide) (by decide) (by decide) (ARow3009part3) (by decide)
theorem ARow3009part1 : blocks rTable aTable 3009 2977 34 = (516 : Int) := by
  exact blocks_piece rTable aTable 3009 2977 34 32 69 (-59) (575) (516)
    (by decide) (by decide) (by decide) (ARow3009part2) (by decide)
theorem ARow3009part0 : blocks rTable aTable 3009 3009 2 = (62 : Int) := by
  exact blocks_piece rTable aTable 3009 3009 2 32 34 (-454) (516) (62)
    (by decide) (by decide) (by decide) (ARow3009part1) (by decide)
theorem ARow3009 : checkA 3009 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (3009 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow3009part0]
  decide
theorem RRow2997part3 : blocks chiPrefix (fun q => (q : Int)) 2997 2901 231 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2997 2901 231 12 2998 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2997 2889 2998 (by decide)) (by decide)
theorem RRow2997part2 : blocks chiPrefix (fun q => (q : Int)) 2997 2933 67 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2997 2933 67 32 231 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (RRow2997part3) (by decide)
theorem RRow2997part1 : blocks chiPrefix (fun q => (q : Int)) 2997 2965 33 = (91 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2997 2965 33 32 67 (92) (-1) (91)
    (by decide) (by decide) (by decide) (RRow2997part2) (by decide)
theorem RRow2997part0 : blocks chiPrefix (fun q => (q : Int)) 2997 2997 1 = (3328 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2997 2997 1 32 33 (3237) (91) (3328)
    (by decide) (by decide) (by decide) (RRow2997part1) (by decide)
theorem RRow2997 : checkR 2997 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2997part0]
  decide
theorem ARow2997part3 : blocks rTable aTable 2997 2901 250 = (1195 : Int) := by
  exact blocks_piece rTable aTable 2997 2901 250 11 2998 (1195) (0) (1195)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2997 2890 2998 (by decide)) (by decide)
theorem ARow2997part2 : blocks rTable aTable 2997 2933 69 = (581 : Int) := by
  exact blocks_piece rTable aTable 2997 2933 69 32 250 (-614) (1195) (581)
    (by decide) (by decide) (by decide) (ARow2997part3) (by decide)
theorem ARow2997part1 : blocks rTable aTable 2997 2965 34 = (522 : Int) := by
  exact blocks_piece rTable aTable 2997 2965 34 32 69 (-59) (581) (522)
    (by decide) (by decide) (by decide) (ARow2997part2) (by decide)
theorem ARow2997part0 : blocks rTable aTable 2997 2997 2 = (54 : Int) := by
  exact blocks_piece rTable aTable 2997 2997 2 32 34 (-468) (522) (54)
    (by decide) (by decide) (by decide) (ARow2997part1) (by decide)
theorem ARow2997 : checkA 2997 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2997 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2997part0]
  decide
theorem RRow2986part3 : blocks chiPrefix (fun q => (q : Int)) 2986 2890 230 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2986 2890 230 12 2987 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2986 2878 2987 (by decide)) (by decide)
theorem RRow2986part2 : blocks chiPrefix (fun q => (q : Int)) 2986 2922 67 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2986 2922 67 32 230 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (RRow2986part3) (by decide)
theorem RRow2986part1 : blocks chiPrefix (fun q => (q : Int)) 2986 2954 33 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2986 2954 33 32 67 (91) (-5) (86)
    (by decide) (by decide) (by decide) (RRow2986part2) (by decide)
theorem RRow2986part0 : blocks chiPrefix (fun q => (q : Int)) 2986 2986 1 = (3310 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2986 2986 1 32 33 (3224) (86) (3310)
    (by decide) (by decide) (by decide) (RRow2986part1) (by decide)
theorem RRow2986 : checkR 2986 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2986part0]
  decide
theorem ARow2986part3 : blocks rTable aTable 2986 2890 249 = (1187 : Int) := by
  exact blocks_piece rTable aTable 2986 2890 249 11 2987 (1187) (0) (1187)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2986 2879 2987 (by decide)) (by decide)
theorem ARow2986part2 : blocks rTable aTable 2986 2922 68 = (569 : Int) := by
  exact blocks_piece rTable aTable 2986 2922 68 32 249 (-618) (1187) (569)
    (by decide) (by decide) (by decide) (ARow2986part3) (by decide)
theorem ARow2986part1 : blocks rTable aTable 2986 2954 34 = (528 : Int) := by
  exact blocks_piece rTable aTable 2986 2954 34 32 68 (-41) (569) (528)
    (by decide) (by decide) (by decide) (ARow2986part2) (by decide)
theorem ARow2986part0 : blocks rTable aTable 2986 2986 2 = (52 : Int) := by
  exact blocks_piece rTable aTable 2986 2986 2 32 34 (-476) (528) (52)
    (by decide) (by decide) (by decide) (ARow2986part1) (by decide)
theorem ARow2986 : checkA 2986 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2986 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2986part0]
  decide
theorem RRow2974part3 : blocks chiPrefix (fun q => (q : Int)) 2974 2878 229 = (-17 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2974 2878 229 12 2975 (-17) (0) (-17)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2974 2866 2975 (by decide)) (by decide)
theorem RRow2974part2 : blocks chiPrefix (fun q => (q : Int)) 2974 2910 67 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2974 2910 67 32 229 (17) (-17) (0)
    (by decide) (by decide) (by decide) (RRow2974part3) (by decide)
theorem RRow2974part1 : blocks chiPrefix (fun q => (q : Int)) 2974 2942 33 = (90 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2974 2942 33 32 67 (90) (0) (90)
    (by decide) (by decide) (by decide) (RRow2974part2) (by decide)
theorem RRow2974part0 : blocks chiPrefix (fun q => (q : Int)) 2974 2974 1 = (3302 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2974 2974 1 32 33 (3212) (90) (3302)
    (by decide) (by decide) (by decide) (RRow2974part1) (by decide)
theorem RRow2974 : checkR 2974 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2974part0]
  decide
theorem ARow2974part3 : blocks rTable aTable 2974 2878 248 = (1183 : Int) := by
  exact blocks_piece rTable aTable 2974 2878 248 11 2975 (1183) (0) (1183)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2974 2867 2975 (by decide)) (by decide)
theorem ARow2974part2 : blocks rTable aTable 2974 2910 68 = (565 : Int) := by
  exact blocks_piece rTable aTable 2974 2910 68 32 248 (-618) (1183) (565)
    (by decide) (by decide) (by decide) (ARow2974part3) (by decide)
theorem ARow2974part1 : blocks rTable aTable 2974 2942 34 = (524 : Int) := by
  exact blocks_piece rTable aTable 2974 2942 34 32 68 (-41) (565) (524)
    (by decide) (by decide) (by decide) (ARow2974part2) (by decide)
theorem ARow2974part0 : blocks rTable aTable 2974 2974 2 = (48 : Int) := by
  exact blocks_piece rTable aTable 2974 2974 2 32 34 (-476) (524) (48)
    (by decide) (by decide) (by decide) (ARow2974part1) (by decide)
theorem ARow2974 : checkA 2974 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2974 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2974part0]
  decide
theorem RRow2963part3 : blocks chiPrefix (fun q => (q : Int)) 2963 2867 247 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2963 2867 247 11 2964 (0) (0) (0)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2963 2856 2964 (by decide)) (by decide)
theorem RRow2963part2 : blocks chiPrefix (fun q => (q : Int)) 2963 2899 68 = (-38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2963 2899 68 32 247 (-38) (0) (-38)
    (by decide) (by decide) (by decide) (RRow2963part3) (by decide)
theorem RRow2963part1 : blocks chiPrefix (fun q => (q : Int)) 2963 2931 33 = (97 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2963 2931 33 32 68 (135) (-38) (97)
    (by decide) (by decide) (by decide) (RRow2963part2) (by decide)
theorem RRow2963part0 : blocks chiPrefix (fun q => (q : Int)) 2963 2963 1 = (3296 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2963 2963 1 32 33 (3199) (97) (3296)
    (by decide) (by decide) (by decide) (RRow2963part1) (by decide)
theorem RRow2963 : checkR 2963 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2963part0]
  decide
theorem ARow2963part3 : blocks rTable aTable 2963 2867 270 = (1154 : Int) := by
  exact blocks_piece rTable aTable 2963 2867 270 10 2964 (1154) (0) (1154)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2963 2857 2964 (by decide)) (by decide)
theorem ARow2963part2 : blocks rTable aTable 2963 2899 69 = (565 : Int) := by
  exact blocks_piece rTable aTable 2963 2899 69 32 270 (-589) (1154) (565)
    (by decide) (by decide) (by decide) (ARow2963part3) (by decide)
theorem ARow2963part1 : blocks rTable aTable 2963 2931 34 = (520 : Int) := by
  exact blocks_piece rTable aTable 2963 2931 34 32 69 (-45) (565) (520)
    (by decide) (by decide) (by decide) (ARow2963part2) (by decide)
theorem ARow2963part0 : blocks rTable aTable 2963 2963 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 2963 2963 2 32 34 (-474) (520) (46)
    (by decide) (by decide) (by decide) (ARow2963part1) (by decide)
theorem ARow2963 : checkA 2963 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2963 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2963part0]
  decide
theorem RRow2952part3 : blocks chiPrefix (fun q => (q : Int)) 2952 2856 247 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2952 2856 247 11 2953 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2952 2845 2953 (by decide)) (by decide)
theorem RRow2952part2 : blocks chiPrefix (fun q => (q : Int)) 2952 2888 68 = (-38 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2952 2888 68 32 247 (-37) (-1) (-38)
    (by decide) (by decide) (by decide) (RRow2952part3) (by decide)
theorem RRow2952part1 : blocks chiPrefix (fun q => (q : Int)) 2952 2920 33 = (99 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2952 2920 33 32 68 (137) (-38) (99)
    (by decide) (by decide) (by decide) (RRow2952part2) (by decide)
theorem RRow2952part0 : blocks chiPrefix (fun q => (q : Int)) 2952 2952 1 = (3288 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2952 2952 1 32 33 (3189) (99) (3288)
    (by decide) (by decide) (by decide) (RRow2952part1) (by decide)
theorem RRow2952 : checkR 2952 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2952part0]
  decide
theorem ARow2952part3 : blocks rTable aTable 2952 2856 269 = (1148 : Int) := by
  exact blocks_piece rTable aTable 2952 2856 269 10 2953 (1148) (0) (1148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2952 2846 2953 (by decide)) (by decide)
theorem ARow2952part2 : blocks rTable aTable 2952 2888 69 = (559 : Int) := by
  exact blocks_piece rTable aTable 2952 2888 69 32 269 (-589) (1148) (559)
    (by decide) (by decide) (by decide) (ARow2952part3) (by decide)
theorem ARow2952part1 : blocks rTable aTable 2952 2920 34 = (514 : Int) := by
  exact blocks_piece rTable aTable 2952 2920 34 32 69 (-45) (559) (514)
    (by decide) (by decide) (by decide) (ARow2952part2) (by decide)
theorem ARow2952part0 : blocks rTable aTable 2952 2952 2 = (42 : Int) := by
  exact blocks_piece rTable aTable 2952 2952 2 32 34 (-472) (514) (42)
    (by decide) (by decide) (by decide) (ARow2952part1) (by decide)
theorem ARow2952 : checkA 2952 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2952 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2952part0]
  decide
theorem RRow2941part3 : blocks chiPrefix (fun q => (q : Int)) 2941 2845 246 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2941 2845 246 11 2942 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2941 2834 2942 (by decide)) (by decide)
theorem RRow2941part2 : blocks chiPrefix (fun q => (q : Int)) 2941 2877 67 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2941 2877 67 32 246 (5) (2) (7)
    (by decide) (by decide) (by decide) (RRow2941part3) (by decide)
theorem RRow2941part1 : blocks chiPrefix (fun q => (q : Int)) 2941 2909 33 = (98 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2941 2909 33 32 67 (91) (7) (98)
    (by decide) (by decide) (by decide) (RRow2941part2) (by decide)
theorem RRow2941part0 : blocks chiPrefix (fun q => (q : Int)) 2941 2941 1 = (3272 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2941 2941 1 32 33 (3174) (98) (3272)
    (by decide) (by decide) (by decide) (RRow2941part1) (by decide)
theorem RRow2941 : checkR 2941 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2941part0]
  decide
theorem ARow2941part3 : blocks rTable aTable 2941 2845 268 = (1144 : Int) := by
  exact blocks_piece rTable aTable 2941 2845 268 10 2942 (1144) (0) (1144)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2941 2835 2942 (by decide)) (by decide)
theorem ARow2941part2 : blocks rTable aTable 2941 2877 69 = (557 : Int) := by
  exact blocks_piece rTable aTable 2941 2877 69 32 268 (-587) (1144) (557)
    (by decide) (by decide) (by decide) (ARow2941part3) (by decide)
theorem ARow2941part1 : blocks rTable aTable 2941 2909 34 = (520 : Int) := by
  exact blocks_piece rTable aTable 2941 2909 34 32 69 (-37) (557) (520)
    (by decide) (by decide) (by decide) (ARow2941part2) (by decide)
theorem ARow2941part0 : blocks rTable aTable 2941 2941 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 2941 2941 2 32 34 (-474) (520) (46)
    (by decide) (by decide) (by decide) (ARow2941part1) (by decide)
theorem ARow2941 : checkA 2941 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2941 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2941part0]
  decide
theorem RRow2930part3 : blocks chiPrefix (fun q => (q : Int)) 2930 2834 245 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2930 2834 245 11 2931 (-12) (0) (-12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2930 2823 2931 (by decide)) (by decide)
theorem RRow2930part2 : blocks chiPrefix (fun q => (q : Int)) 2930 2866 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2930 2866 67 32 245 (13) (-12) (1)
    (by decide) (by decide) (by decide) (RRow2930part3) (by decide)
theorem RRow2930part1 : blocks chiPrefix (fun q => (q : Int)) 2930 2898 33 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2930 2898 33 32 67 (88) (1) (89)
    (by decide) (by decide) (by decide) (RRow2930part2) (by decide)
theorem RRow2930part0 : blocks chiPrefix (fun q => (q : Int)) 2930 2930 1 = (3252 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2930 2930 1 32 33 (3163) (89) (3252)
    (by decide) (by decide) (by decide) (RRow2930part1) (by decide)
theorem RRow2930 : checkR 2930 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2930part0]
  decide
theorem ARow2930part3 : blocks rTable aTable 2930 2834 267 = (1148 : Int) := by
  exact blocks_piece rTable aTable 2930 2834 267 10 2931 (1148) (0) (1148)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2930 2824 2931 (by decide)) (by decide)
theorem ARow2930part2 : blocks rTable aTable 2930 2866 69 = (555 : Int) := by
  exact blocks_piece rTable aTable 2930 2866 69 32 267 (-593) (1148) (555)
    (by decide) (by decide) (by decide) (ARow2930part3) (by decide)
theorem ARow2930part1 : blocks rTable aTable 2930 2898 34 = (518 : Int) := by
  exact blocks_piece rTable aTable 2930 2898 34 32 69 (-37) (555) (518)
    (by decide) (by decide) (by decide) (ARow2930part2) (by decide)
theorem ARow2930part0 : blocks rTable aTable 2930 2930 2 = (46 : Int) := by
  exact blocks_piece rTable aTable 2930 2930 2 32 34 (-472) (518) (46)
    (by decide) (by decide) (by decide) (ARow2930part1) (by decide)
theorem ARow2930 : checkA 2930 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2930 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2930part0]
  decide
theorem RRow2919part3 : blocks chiPrefix (fun q => (q : Int)) 2919 2823 244 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2919 2823 244 11 2920 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2919 2812 2920 (by decide)) (by decide)
theorem RRow2919part2 : blocks chiPrefix (fun q => (q : Int)) 2919 2855 67 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2919 2855 67 32 244 (15) (-9) (6)
    (by decide) (by decide) (by decide) (RRow2919part3) (by decide)
theorem RRow2919part1 : blocks chiPrefix (fun q => (q : Int)) 2919 2887 33 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2919 2887 33 32 67 (90) (6) (96)
    (by decide) (by decide) (by decide) (RRow2919part2) (by decide)
theorem RRow2919part0 : blocks chiPrefix (fun q => (q : Int)) 2919 2919 1 = (3248 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2919 2919 1 32 33 (3152) (96) (3248)
    (by decide) (by decide) (by decide) (RRow2919part1) (by decide)
theorem RRow2919 : checkR 2919 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2919part0]
  decide
theorem ARow2919part3 : blocks rTable aTable 2919 2823 266 = (1144 : Int) := by
  exact blocks_piece rTable aTable 2919 2823 266 10 2920 (1144) (0) (1144)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2919 2813 2920 (by decide)) (by decide)
theorem ARow2919part2 : blocks rTable aTable 2919 2855 68 = (551 : Int) := by
  exact blocks_piece rTable aTable 2919 2855 68 32 266 (-593) (1144) (551)
    (by decide) (by decide) (by decide) (ARow2919part3) (by decide)
theorem ARow2919part1 : blocks rTable aTable 2919 2887 34 = (518 : Int) := by
  exact blocks_piece rTable aTable 2919 2887 34 32 68 (-33) (551) (518)
    (by decide) (by decide) (by decide) (ARow2919part2) (by decide)
theorem ARow2919part0 : blocks rTable aTable 2919 2919 2 = (50 : Int) := by
  exact blocks_piece rTable aTable 2919 2919 2 32 34 (-468) (518) (50)
    (by decide) (by decide) (by decide) (ARow2919part1) (by decide)
theorem ARow2919 : checkA 2919 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2919 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2919part0]
  decide
theorem RRow2908part3 : blocks chiPrefix (fun q => (q : Int)) 2908 2812 265 = (12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2908 2812 265 10 2909 (12) (0) (12)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2908 2802 2909 (by decide)) (by decide)
theorem RRow2908part2 : blocks chiPrefix (fun q => (q : Int)) 2908 2844 68 = (-42 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2908 2844 68 32 265 (-54) (12) (-42)
    (by decide) (by decide) (by decide) (RRow2908part3) (by decide)
theorem RRow2908part1 : blocks chiPrefix (fun q => (q : Int)) 2908 2876 33 = (93 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2908 2876 33 32 68 (135) (-42) (93)
    (by decide) (by decide) (by decide) (RRow2908part2) (by decide)
theorem RRow2908part0 : blocks chiPrefix (fun q => (q : Int)) 2908 2908 1 = (3235 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2908 2908 1 32 33 (3142) (93) (3235)
    (by decide) (by decide) (by decide) (RRow2908part1) (by decide)
theorem RRow2908 : checkR 2908 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2908part0]
  decide
theorem ARow2908part3 : blocks rTable aTable 2908 2812 291 = (1050 : Int) := by
  exact blocks_piece rTable aTable 2908 2812 291 9 2909 (1050) (0) (1050)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2908 2803 2909 (by decide)) (by decide)
theorem ARow2908part2 : blocks rTable aTable 2908 2844 70 = (557 : Int) := by
  exact blocks_piece rTable aTable 2908 2844 70 32 291 (-493) (1050) (557)
    (by decide) (by decide) (by decide) (ARow2908part3) (by decide)
theorem ARow2908part1 : blocks rTable aTable 2908 2876 34 = (493 : Int) := by
  exact blocks_piece rTable aTable 2908 2876 34 32 70 (-64) (557) (493)
    (by decide) (by decide) (by decide) (ARow2908part2) (by decide)
theorem ARow2908part0 : blocks rTable aTable 2908 2908 2 = (59 : Int) := by
  exact blocks_piece rTable aTable 2908 2908 2 32 34 (-434) (493) (59)
    (by decide) (by decide) (by decide) (ARow2908part1) (by decide)
theorem ARow2908 : checkA 2908 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2908 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2908part0]
  decide
theorem RRow2897part3 : blocks chiPrefix (fun q => (q : Int)) 2897 2801 264 = (11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2897 2801 264 10 2898 (11) (0) (11)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2897 2791 2898 (by decide)) (by decide)
theorem RRow2897part2 : blocks chiPrefix (fun q => (q : Int)) 2897 2833 68 = (-46 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2897 2833 68 32 264 (-57) (11) (-46)
    (by decide) (by decide) (by decide) (RRow2897part3) (by decide)
theorem RRow2897part1 : blocks chiPrefix (fun q => (q : Int)) 2897 2865 33 = (86 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2897 2865 33 32 68 (132) (-46) (86)
    (by decide) (by decide) (by decide) (RRow2897part2) (by decide)
theorem RRow2897part0 : blocks chiPrefix (fun q => (q : Int)) 2897 2897 1 = (3215 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2897 2897 1 32 33 (3129) (86) (3215)
    (by decide) (by decide) (by decide) (RRow2897part1) (by decide)
theorem RRow2897 : checkR 2897 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2897part0]
  decide
theorem ARow2897part3 : blocks rTable aTable 2897 2801 290 = (1042 : Int) := by
  exact blocks_piece rTable aTable 2897 2801 290 9 2898 (1042) (0) (1042)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2897 2792 2898 (by decide)) (by decide)
theorem ARow2897part2 : blocks rTable aTable 2897 2833 69 = (565 : Int) := by
  exact blocks_piece rTable aTable 2897 2833 69 32 290 (-477) (1042) (565)
    (by decide) (by decide) (by decide) (ARow2897part3) (by decide)
theorem ARow2897part1 : blocks rTable aTable 2897 2865 34 = (485 : Int) := by
  exact blocks_piece rTable aTable 2897 2865 34 32 69 (-80) (565) (485)
    (by decide) (by decide) (by decide) (ARow2897part2) (by decide)
theorem ARow2897part0 : blocks rTable aTable 2897 2897 2 = (79 : Int) := by
  exact blocks_piece rTable aTable 2897 2897 2 32 34 (-406) (485) (79)
    (by decide) (by decide) (by decide) (ARow2897part1) (by decide)
theorem ARow2897 : checkA 2897 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2897 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2897part0]
  decide
theorem RRow2886part3 : blocks chiPrefix (fun q => (q : Int)) 2886 2790 263 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2886 2790 263 10 2887 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2886 2780 2887 (by decide)) (by decide)
theorem RRow2886part2 : blocks chiPrefix (fun q => (q : Int)) 2886 2822 68 = (-48 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2886 2822 68 32 263 (-47) (-1) (-48)
    (by decide) (by decide) (by decide) (RRow2886part3) (by decide)
theorem RRow2886part1 : blocks chiPrefix (fun q => (q : Int)) 2886 2854 33 = (82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2886 2854 33 32 68 (130) (-48) (82)
    (by decide) (by decide) (by decide) (RRow2886part2) (by decide)
theorem RRow2886part0 : blocks chiPrefix (fun q => (q : Int)) 2886 2886 1 = (3196 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2886 2886 1 32 33 (3114) (82) (3196)
    (by decide) (by decide) (by decide) (RRow2886part1) (by decide)
theorem RRow2886 : checkR 2886 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2886part0]
  decide
theorem ARow2886part3 : blocks rTable aTable 2886 2790 289 = (1035 : Int) := by
  exact blocks_piece rTable aTable 2886 2790 289 9 2887 (1035) (0) (1035)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2886 2781 2887 (by decide)) (by decide)
theorem ARow2886part2 : blocks rTable aTable 2886 2822 69 = (561 : Int) := by
  exact blocks_piece rTable aTable 2886 2822 69 32 289 (-474) (1035) (561)
    (by decide) (by decide) (by decide) (ARow2886part3) (by decide)
theorem ARow2886part1 : blocks rTable aTable 2886 2854 34 = (489 : Int) := by
  exact blocks_piece rTable aTable 2886 2854 34 32 69 (-72) (561) (489)
    (by decide) (by decide) (by decide) (ARow2886part2) (by decide)
theorem ARow2886part0 : blocks rTable aTable 2886 2886 2 = (88 : Int) := by
  exact blocks_piece rTable aTable 2886 2886 2 32 34 (-401) (489) (88)
    (by decide) (by decide) (by decide) (ARow2886part1) (by decide)
theorem ARow2886 : checkA 2886 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2886 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2886part0]
  decide
theorem RRow2876part3 : blocks chiPrefix (fun q => (q : Int)) 2876 2780 262 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2876 2780 262 10 2877 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2876 2770 2877 (by decide)) (by decide)
theorem RRow2876part2 : blocks chiPrefix (fun q => (q : Int)) 2876 2812 67 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2876 2812 67 32 262 (-4) (-5) (-9)
    (by decide) (by decide) (by decide) (RRow2876part3) (by decide)
theorem RRow2876part1 : blocks chiPrefix (fun q => (q : Int)) 2876 2844 33 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2876 2844 33 32 67 (89) (-9) (80)
    (by decide) (by decide) (by decide) (RRow2876part2) (by decide)
theorem RRow2876part0 : blocks chiPrefix (fun q => (q : Int)) 2876 2876 1 = (3186 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2876 2876 1 32 33 (3106) (80) (3186)
    (by decide) (by decide) (by decide) (RRow2876part1) (by decide)
theorem RRow2876 : checkR 2876 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2876part0]
  decide
theorem ARow2876part3 : blocks rTable aTable 2876 2780 288 = (1040 : Int) := by
  exact blocks_piece rTable aTable 2876 2780 288 9 2877 (1040) (0) (1040)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2876 2771 2877 (by decide)) (by decide)
theorem ARow2876part2 : blocks rTable aTable 2876 2812 69 = (557 : Int) := by
  exact blocks_piece rTable aTable 2876 2812 69 32 288 (-483) (1040) (557)
    (by decide) (by decide) (by decide) (ARow2876part3) (by decide)
theorem ARow2876part1 : blocks rTable aTable 2876 2844 34 = (493 : Int) := by
  exact blocks_piece rTable aTable 2876 2844 34 32 69 (-64) (557) (493)
    (by decide) (by decide) (by decide) (ARow2876part2) (by decide)
theorem ARow2876part0 : blocks rTable aTable 2876 2876 2 = (90 : Int) := by
  exact blocks_piece rTable aTable 2876 2876 2 32 34 (-403) (493) (90)
    (by decide) (by decide) (by decide) (ARow2876part1) (by decide)
theorem ARow2876 : checkA 2876 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2876 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2876part0]
  decide
theorem RRow2865part3 : blocks chiPrefix (fun q => (q : Int)) 2865 2769 261 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2865 2769 261 10 2866 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 2865 2759 2866 (by decide)) (by decide)
theorem RRow2865part2 : blocks chiPrefix (fun q => (q : Int)) 2865 2801 67 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2865 2801 67 32 261 (10) (-9) (1)
    (by decide) (by decide) (by decide) (RRow2865part3) (by decide)
theorem RRow2865part1 : blocks chiPrefix (fun q => (q : Int)) 2865 2833 33 = (89 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2865 2833 33 32 67 (88) (1) (89)
    (by decide) (by decide) (by decide) (RRow2865part2) (by decide)
theorem RRow2865part0 : blocks chiPrefix (fun q => (q : Int)) 2865 2865 1 = (3182 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 2865 2865 1 32 33 (3093) (89) (3182)
    (by decide) (by decide) (by decide) (RRow2865part1) (by decide)
theorem RRow2865 : checkR 2865 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow2865part0]
  decide
theorem ARow2865part3 : blocks rTable aTable 2865 2769 287 = (1038 : Int) := by
  exact blocks_piece rTable aTable 2865 2769 287 9 2866 (1038) (0) (1038)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 2865 2760 2866 (by decide)) (by decide)
theorem ARow2865part2 : blocks rTable aTable 2865 2801 69 = (557 : Int) := by
  exact blocks_piece rTable aTable 2865 2801 69 32 287 (-481) (1038) (557)
    (by decide) (by decide) (by decide) (ARow2865part3) (by decide)
theorem ARow2865part1 : blocks rTable aTable 2865 2833 34 = (493 : Int) := by
  exact blocks_piece rTable aTable 2865 2833 34 32 69 (-64) (557) (493)
    (by decide) (by decide) (by decide) (ARow2865part2) (by decide)
theorem ARow2865part0 : blocks rTable aTable 2865 2865 2 = (94 : Int) := by
  exact blocks_piece rTable aTable 2865 2865 2 32 34 (-399) (493) (94)
    (by decide) (by decide) (by decide) (ARow2865part1) (by decide)
theorem ARow2865 : checkA 2865 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (2865 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow2865part0]
  decide
theorem RHigh16single0 : (List.range' 257 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3032 && true) = true
  simp only [RRow3032, Bool.true_and]
theorem RHigh16prefix0 : (List.range' 257 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh16single0
theorem RHigh16single1 : (List.range' 258 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3020 && true) = true
  simp only [RRow3020, Bool.true_and]
theorem RHigh16prefix1 : (List.range' 257 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 1 1 RHigh16prefix0 RHigh16single1
theorem RHigh16single2 : (List.range' 259 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 3009 && true) = true
  simp only [RRow3009, Bool.true_and]
theorem RHigh16prefix2 : (List.range' 257 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 2 1 RHigh16prefix1 RHigh16single2
theorem RHigh16single3 : (List.range' 260 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2997 && true) = true
  simp only [RRow2997, Bool.true_and]
theorem RHigh16prefix3 : (List.range' 257 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 3 1 RHigh16prefix2 RHigh16single3
theorem RHigh16single4 : (List.range' 261 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2986 && true) = true
  simp only [RRow2986, Bool.true_and]
theorem RHigh16prefix4 : (List.range' 257 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 4 1 RHigh16prefix3 RHigh16single4
theorem RHigh16single5 : (List.range' 262 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2974 && true) = true
  simp only [RRow2974, Bool.true_and]
theorem RHigh16prefix5 : (List.range' 257 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 5 1 RHigh16prefix4 RHigh16single5
theorem RHigh16single6 : (List.range' 263 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2963 && true) = true
  simp only [RRow2963, Bool.true_and]
theorem RHigh16prefix6 : (List.range' 257 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 6 1 RHigh16prefix5 RHigh16single6
theorem RHigh16single7 : (List.range' 264 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2952 && true) = true
  simp only [RRow2952, Bool.true_and]
theorem RHigh16prefix7 : (List.range' 257 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 7 1 RHigh16prefix6 RHigh16single7
theorem RHigh16single8 : (List.range' 265 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2941 && true) = true
  simp only [RRow2941, Bool.true_and]
theorem RHigh16prefix8 : (List.range' 257 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 8 1 RHigh16prefix7 RHigh16single8
theorem RHigh16single9 : (List.range' 266 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2930 && true) = true
  simp only [RRow2930, Bool.true_and]
theorem RHigh16prefix9 : (List.range' 257 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 9 1 RHigh16prefix8 RHigh16single9
theorem RHigh16single10 : (List.range' 267 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2919 && true) = true
  simp only [RRow2919, Bool.true_and]
theorem RHigh16prefix10 : (List.range' 257 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 10 1 RHigh16prefix9 RHigh16single10
theorem RHigh16single11 : (List.range' 268 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2908 && true) = true
  simp only [RRow2908, Bool.true_and]
theorem RHigh16prefix11 : (List.range' 257 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 11 1 RHigh16prefix10 RHigh16single11
theorem RHigh16single12 : (List.range' 269 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2897 && true) = true
  simp only [RRow2897, Bool.true_and]
theorem RHigh16prefix12 : (List.range' 257 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 12 1 RHigh16prefix11 RHigh16single12
theorem RHigh16single13 : (List.range' 270 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2886 && true) = true
  simp only [RRow2886, Bool.true_and]
theorem RHigh16prefix13 : (List.range' 257 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 13 1 RHigh16prefix12 RHigh16single13
theorem RHigh16single14 : (List.range' 271 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2876 && true) = true
  simp only [RRow2876, Bool.true_and]
theorem RHigh16prefix14 : (List.range' 257 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 14 1 RHigh16prefix13 RHigh16single14
theorem RHigh16single15 : (List.range' 272 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 2865 && true) = true
  simp only [RRow2865, Bool.true_and]
theorem RHigh16prefix15 : (List.range' 257 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 257 15 1 RHigh16prefix14 RHigh16single15
theorem RHigh16 : (List.range' 257 16).all (fun k => checkR (limit/k)) = true := RHigh16prefix15
theorem AHigh16single0 : (List.range' 257 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3032 && true) = true
  simp only [ARow3032, Bool.true_and]
theorem AHigh16prefix0 : (List.range' 257 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh16single0
theorem AHigh16single1 : (List.range' 258 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3020 && true) = true
  simp only [ARow3020, Bool.true_and]
theorem AHigh16prefix1 : (List.range' 257 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 1 1 AHigh16prefix0 AHigh16single1
theorem AHigh16single2 : (List.range' 259 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 3009 && true) = true
  simp only [ARow3009, Bool.true_and]
theorem AHigh16prefix2 : (List.range' 257 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 2 1 AHigh16prefix1 AHigh16single2
theorem AHigh16single3 : (List.range' 260 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2997 && true) = true
  simp only [ARow2997, Bool.true_and]
theorem AHigh16prefix3 : (List.range' 257 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 3 1 AHigh16prefix2 AHigh16single3
theorem AHigh16single4 : (List.range' 261 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2986 && true) = true
  simp only [ARow2986, Bool.true_and]
theorem AHigh16prefix4 : (List.range' 257 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 4 1 AHigh16prefix3 AHigh16single4
theorem AHigh16single5 : (List.range' 262 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2974 && true) = true
  simp only [ARow2974, Bool.true_and]
theorem AHigh16prefix5 : (List.range' 257 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 5 1 AHigh16prefix4 AHigh16single5
theorem AHigh16single6 : (List.range' 263 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2963 && true) = true
  simp only [ARow2963, Bool.true_and]
theorem AHigh16prefix6 : (List.range' 257 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 6 1 AHigh16prefix5 AHigh16single6
theorem AHigh16single7 : (List.range' 264 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2952 && true) = true
  simp only [ARow2952, Bool.true_and]
theorem AHigh16prefix7 : (List.range' 257 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 7 1 AHigh16prefix6 AHigh16single7
theorem AHigh16single8 : (List.range' 265 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2941 && true) = true
  simp only [ARow2941, Bool.true_and]
theorem AHigh16prefix8 : (List.range' 257 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 8 1 AHigh16prefix7 AHigh16single8
theorem AHigh16single9 : (List.range' 266 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2930 && true) = true
  simp only [ARow2930, Bool.true_and]
theorem AHigh16prefix9 : (List.range' 257 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 9 1 AHigh16prefix8 AHigh16single9
theorem AHigh16single10 : (List.range' 267 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2919 && true) = true
  simp only [ARow2919, Bool.true_and]
theorem AHigh16prefix10 : (List.range' 257 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 10 1 AHigh16prefix9 AHigh16single10
theorem AHigh16single11 : (List.range' 268 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2908 && true) = true
  simp only [ARow2908, Bool.true_and]
theorem AHigh16prefix11 : (List.range' 257 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 11 1 AHigh16prefix10 AHigh16single11
theorem AHigh16single12 : (List.range' 269 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2897 && true) = true
  simp only [ARow2897, Bool.true_and]
theorem AHigh16prefix12 : (List.range' 257 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 12 1 AHigh16prefix11 AHigh16single12
theorem AHigh16single13 : (List.range' 270 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2886 && true) = true
  simp only [ARow2886, Bool.true_and]
theorem AHigh16prefix13 : (List.range' 257 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 13 1 AHigh16prefix12 AHigh16single13
theorem AHigh16single14 : (List.range' 271 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2876 && true) = true
  simp only [ARow2876, Bool.true_and]
theorem AHigh16prefix14 : (List.range' 257 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 14 1 AHigh16prefix13 AHigh16single14
theorem AHigh16single15 : (List.range' 272 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 2865 && true) = true
  simp only [ARow2865, Bool.true_and]
theorem AHigh16prefix15 : (List.range' 257 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 257 15 1 AHigh16prefix14 AHigh16single15
theorem AHigh16 : (List.range' 257 16).all (fun k => checkA (limit/k)) = true := AHigh16prefix15
end SunIdealNumeric

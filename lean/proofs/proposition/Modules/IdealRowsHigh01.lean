import IdealNumericParts
namespace SunIdealNumeric
theorem RRow45847part13 : blocks chiPrefix (fun q => (q : Int)) 45847 45431 3821 = (-13 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45431 3821 11 45848 (-13) (0) (-13)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 45847 45420 45848 (by decide)) (by decide)
theorem RRow45847part12 : blocks chiPrefix (fun q => (q : Int)) 45847 45463 1042 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45463 1042 32 3821 (12) (-13) (-1)
    (by decide) (by decide) (by decide) (RRow45847part13) (by decide)
theorem RRow45847part11 : blocks chiPrefix (fun q => (q : Int)) 45847 45495 604 = (-69 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45495 604 32 1042 (-68) (-1) (-69)
    (by decide) (by decide) (by decide) (RRow45847part12) (by decide)
theorem RRow45847part10 : blocks chiPrefix (fun q => (q : Int)) 45847 45527 425 = (114 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45527 425 32 604 (183) (-69) (114)
    (by decide) (by decide) (by decide) (RRow45847part11) (by decide)
theorem RRow45847part9 : blocks chiPrefix (fun q => (q : Int)) 45847 45559 328 = (149 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45559 328 32 425 (35) (114) (149)
    (by decide) (by decide) (by decide) (RRow45847part10) (by decide)
theorem RRow45847part8 : blocks chiPrefix (fun q => (q : Int)) 45847 45591 267 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45591 267 32 328 (-140) (149) (9)
    (by decide) (by decide) (by decide) (RRow45847part9) (by decide)
theorem RRow45847part7 : blocks chiPrefix (fun q => (q : Int)) 45847 45623 225 = (213 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45623 225 32 267 (204) (9) (213)
    (by decide) (by decide) (by decide) (RRow45847part8) (by decide)
theorem RRow45847part6 : blocks chiPrefix (fun q => (q : Int)) 45847 45655 193 = (248 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45655 193 32 225 (35) (213) (248)
    (by decide) (by decide) (by decide) (RRow45847part7) (by decide)
theorem RRow45847part5 : blocks chiPrefix (fun q => (q : Int)) 45847 45687 161 = (297 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45687 161 32 193 (49) (248) (297)
    (by decide) (by decide) (by decide) (RRow45847part6) (by decide)
theorem RRow45847part4 : blocks chiPrefix (fun q => (q : Int)) 45847 45719 129 = (367 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45719 129 32 161 (70) (297) (367)
    (by decide) (by decide) (by decide) (RRow45847part5) (by decide)
theorem RRow45847part3 : blocks chiPrefix (fun q => (q : Int)) 45847 45751 97 = (485 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45751 97 32 129 (118) (367) (485)
    (by decide) (by decide) (by decide) (RRow45847part4) (by decide)
theorem RRow45847part2 : blocks chiPrefix (fun q => (q : Int)) 45847 45783 65 = (726 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45783 65 32 97 (241) (485) (726)
    (by decide) (by decide) (by decide) (RRow45847part3) (by decide)
theorem RRow45847part1 : blocks chiPrefix (fun q => (q : Int)) 45847 45815 33 = (1439 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45815 33 32 65 (713) (726) (1439)
    (by decide) (by decide) (by decide) (RRow45847part2) (by decide)
theorem RRow45847part0 : blocks chiPrefix (fun q => (q : Int)) 45847 45847 1 = (50935 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 45847 45847 1 32 33 (49496) (1439) (50935)
    (by decide) (by decide) (by decide) (RRow45847part1) (by decide)
theorem RRow45847 : checkR 45847 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow45847part0]
  decide
theorem ARow45847part13 : blocks rTable aTable 45847 45431 4168 = (17963 : Int) := by
  exact blocks_piece rTable aTable 45847 45431 4168 10 45848 (17963) (0) (17963)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 45847 45421 45848 (by decide)) (by decide)
theorem ARow45847part12 : blocks rTable aTable 45847 45463 1067 = (8734 : Int) := by
  exact blocks_piece rTable aTable 45847 45463 1067 32 4168 (-9229) (17963) (8734)
    (by decide) (by decide) (by decide) (ARow45847part13) (by decide)
theorem ARow45847part11 : blocks rTable aTable 45847 45495 612 = (8140 : Int) := by
  exact blocks_piece rTable aTable 45847 45495 612 32 1067 (-594) (8734) (8140)
    (by decide) (by decide) (by decide) (ARow45847part12) (by decide)
theorem ARow45847part10 : blocks rTable aTable 45847 45527 429 = (7251 : Int) := by
  exact blocks_piece rTable aTable 45847 45527 429 32 612 (-889) (8140) (7251)
    (by decide) (by decide) (by decide) (ARow45847part11) (by decide)
theorem ARow45847part9 : blocks rTable aTable 45847 45559 330 = (5536 : Int) := by
  exact blocks_piece rTable aTable 45847 45559 330 32 429 (-1715) (7251) (5536)
    (by decide) (by decide) (by decide) (ARow45847part10) (by decide)
theorem ARow45847part8 : blocks rTable aTable 45847 45591 269 = (4991 : Int) := by
  exact blocks_piece rTable aTable 45847 45591 269 32 330 (-545) (5536) (4991)
    (by decide) (by decide) (by decide) (ARow45847part9) (by decide)
theorem ARow45847part7 : blocks rTable aTable 45847 45623 226 = (3985 : Int) := by
  exact blocks_piece rTable aTable 45847 45623 226 32 269 (-1006) (4991) (3985)
    (by decide) (by decide) (by decide) (ARow45847part8) (by decide)
theorem ARow45847part6 : blocks rTable aTable 45847 45655 194 = (4067 : Int) := by
  exact blocks_piece rTable aTable 45847 45655 194 32 226 (82) (3985) (4067)
    (by decide) (by decide) (by decide) (ARow45847part7) (by decide)
theorem ARow45847part5 : blocks rTable aTable 45847 45687 162 = (3629 : Int) := by
  exact blocks_piece rTable aTable 45847 45687 162 32 194 (-438) (4067) (3629)
    (by decide) (by decide) (by decide) (ARow45847part6) (by decide)
theorem ARow45847part4 : blocks rTable aTable 45847 45719 130 = (3720 : Int) := by
  exact blocks_piece rTable aTable 45847 45719 130 32 162 (91) (3629) (3720)
    (by decide) (by decide) (by decide) (ARow45847part5) (by decide)
theorem ARow45847part3 : blocks rTable aTable 45847 45751 98 = (3277 : Int) := by
  exact blocks_piece rTable aTable 45847 45751 98 32 130 (-443) (3720) (3277)
    (by decide) (by decide) (by decide) (ARow45847part4) (by decide)
theorem ARow45847part2 : blocks rTable aTable 45847 45783 66 = (2436 : Int) := by
  exact blocks_piece rTable aTable 45847 45783 66 32 98 (-841) (3277) (2436)
    (by decide) (by decide) (by decide) (ARow45847part3) (by decide)
theorem ARow45847part1 : blocks rTable aTable 45847 45815 34 = (1802 : Int) := by
  exact blocks_piece rTable aTable 45847 45815 34 32 66 (-634) (2436) (1802)
    (by decide) (by decide) (by decide) (ARow45847part2) (by decide)
theorem ARow45847part0 : blocks rTable aTable 45847 45847 2 = (171 : Int) := by
  exact blocks_piece rTable aTable 45847 45847 2 32 34 (-1631) (1802) (171)
    (by decide) (by decide) (by decide) (ARow45847part1) (by decide)
theorem ARow45847 : checkA 45847 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (45847 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow45847part0]
  decide
theorem RRow43300part12 : blocks chiPrefix (fun q => (q : Int)) 43300 42916 1354 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 42916 1354 31 43301 (7) (0) (7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 43300 42885 43301 (by decide)) (by decide)
theorem RRow43300part11 : blocks chiPrefix (fun q => (q : Int)) 43300 42948 677 = (-60 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 42948 677 32 1354 (-67) (7) (-60)
    (by decide) (by decide) (by decide) (RRow43300part12) (by decide)
theorem RRow43300part10 : blocks chiPrefix (fun q => (q : Int)) 43300 42980 452 = (-87 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 42980 452 32 677 (-27) (-60) (-87)
    (by decide) (by decide) (by decide) (RRow43300part11) (by decide)
theorem RRow43300part9 : blocks chiPrefix (fun q => (q : Int)) 43300 43012 339 = (7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43012 339 32 452 (94) (-87) (7)
    (by decide) (by decide) (by decide) (RRow43300part10) (by decide)
theorem RRow43300part8 : blocks chiPrefix (fun q => (q : Int)) 43300 43044 271 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43044 271 32 339 (-1) (7) (6)
    (by decide) (by decide) (by decide) (RRow43300part9) (by decide)
theorem RRow43300part7 : blocks chiPrefix (fun q => (q : Int)) 43300 43076 226 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43076 226 32 271 (2) (6) (8)
    (by decide) (by decide) (by decide) (RRow43300part8) (by decide)
theorem RRow43300part6 : blocks chiPrefix (fun q => (q : Int)) 43300 43108 193 = (233 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43108 193 32 226 (225) (8) (233)
    (by decide) (by decide) (by decide) (RRow43300part7) (by decide)
theorem RRow43300part5 : blocks chiPrefix (fun q => (q : Int)) 43300 43140 161 = (277 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43140 161 32 193 (44) (233) (277)
    (by decide) (by decide) (by decide) (RRow43300part6) (by decide)
theorem RRow43300part4 : blocks chiPrefix (fun q => (q : Int)) 43300 43172 129 = (346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43172 129 32 161 (69) (277) (346)
    (by decide) (by decide) (by decide) (RRow43300part5) (by decide)
theorem RRow43300part3 : blocks chiPrefix (fun q => (q : Int)) 43300 43204 97 = (459 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43204 97 32 129 (113) (346) (459)
    (by decide) (by decide) (by decide) (RRow43300part4) (by decide)
theorem RRow43300part2 : blocks chiPrefix (fun q => (q : Int)) 43300 43236 65 = (685 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43236 65 32 97 (226) (459) (685)
    (by decide) (by decide) (by decide) (RRow43300part3) (by decide)
theorem RRow43300part1 : blocks chiPrefix (fun q => (q : Int)) 43300 43268 33 = (1358 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43268 33 32 65 (673) (685) (1358)
    (by decide) (by decide) (by decide) (RRow43300part2) (by decide)
theorem RRow43300part0 : blocks chiPrefix (fun q => (q : Int)) 43300 43300 1 = (48105 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 43300 43300 1 32 33 (46747) (1358) (48105)
    (by decide) (by decide) (by decide) (RRow43300part1) (by decide)
theorem RRow43300 : checkR 43300 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow43300part0]
  decide
theorem ARow43300part12 : blocks rTable aTable 43300 42916 1397 = (9317 : Int) := by
  exact blocks_piece rTable aTable 43300 42916 1397 30 43301 (9317) (0) (9317)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 43300 42886 43301 (by decide)) (by decide)
theorem ARow43300part11 : blocks rTable aTable 43300 42948 688 = (7812 : Int) := by
  exact blocks_piece rTable aTable 43300 42948 688 32 1397 (-1505) (9317) (7812)
    (by decide) (by decide) (by decide) (ARow43300part12) (by decide)
theorem ARow43300part10 : blocks rTable aTable 43300 42980 456 = (7206 : Int) := by
  exact blocks_piece rTable aTable 43300 42980 456 32 688 (-606) (7812) (7206)
    (by decide) (by decide) (by decide) (ARow43300part11) (by decide)
theorem ARow43300part9 : blocks rTable aTable 43300 43012 341 = (5592 : Int) := by
  exact blocks_piece rTable aTable 43300 43012 341 32 456 (-1614) (7206) (5592)
    (by decide) (by decide) (by decide) (ARow43300part10) (by decide)
theorem ARow43300part8 : blocks rTable aTable 43300 43044 273 = (5032 : Int) := by
  exact blocks_piece rTable aTable 43300 43044 273 32 341 (-560) (5592) (5032)
    (by decide) (by decide) (by decide) (ARow43300part9) (by decide)
theorem ARow43300part7 : blocks rTable aTable 43300 43076 227 = (4072 : Int) := by
  exact blocks_piece rTable aTable 43300 43076 227 32 273 (-960) (5032) (4072)
    (by decide) (by decide) (by decide) (ARow43300part8) (by decide)
theorem ARow43300part6 : blocks rTable aTable 43300 43108 194 = (3788 : Int) := by
  exact blocks_piece rTable aTable 43300 43108 194 32 227 (-284) (4072) (3788)
    (by decide) (by decide) (by decide) (ARow43300part7) (by decide)
theorem ARow43300part5 : blocks rTable aTable 43300 43140 162 = (3512 : Int) := by
  exact blocks_piece rTable aTable 43300 43140 162 32 194 (-276) (3788) (3512)
    (by decide) (by decide) (by decide) (ARow43300part6) (by decide)
theorem ARow43300part4 : blocks rTable aTable 43300 43172 130 = (3333 : Int) := by
  exact blocks_piece rTable aTable 43300 43172 130 32 162 (-179) (3512) (3333)
    (by decide) (by decide) (by decide) (ARow43300part5) (by decide)
theorem ARow43300part3 : blocks rTable aTable 43300 43204 98 = (3182 : Int) := by
  exact blocks_piece rTable aTable 43300 43204 98 32 130 (-151) (3333) (3182)
    (by decide) (by decide) (by decide) (ARow43300part4) (by decide)
theorem ARow43300part2 : blocks rTable aTable 43300 43236 66 = (2588 : Int) := by
  exact blocks_piece rTable aTable 43300 43236 66 32 98 (-594) (3182) (2588)
    (by decide) (by decide) (by decide) (ARow43300part3) (by decide)
theorem ARow43300part1 : blocks rTable aTable 43300 43268 34 = (1739 : Int) := by
  exact blocks_piece rTable aTable 43300 43268 34 32 66 (-849) (2588) (1739)
    (by decide) (by decide) (by decide) (ARow43300part2) (by decide)
theorem ARow43300part0 : blocks rTable aTable 43300 43300 2 = (159 : Int) := by
  exact blocks_piece rTable aTable 43300 43300 2 32 34 (-1580) (1739) (159)
    (by decide) (by decide) (by decide) (ARow43300part1) (by decide)
theorem ARow43300 : checkA 43300 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (43300 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow43300part0]
  decide
theorem RRow41021part12 : blocks chiPrefix (fun q => (q : Int)) 41021 40637 1954 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40637 1954 20 41022 (3) (0) (3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 41021 40617 41022 (by decide)) (by decide)
theorem RRow41021part11 : blocks chiPrefix (fun q => (q : Int)) 41021 40669 774 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40669 774 32 1954 (1) (3) (4)
    (by decide) (by decide) (by decide) (RRow41021part12) (by decide)
theorem RRow41021part10 : blocks chiPrefix (fun q => (q : Int)) 41021 40701 483 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40701 483 32 774 (0) (4) (4)
    (by decide) (by decide) (by decide) (RRow41021part11) (by decide)
theorem RRow41021part9 : blocks chiPrefix (fun q => (q : Int)) 41021 40733 351 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40733 351 32 483 (2) (4) (6)
    (by decide) (by decide) (by decide) (RRow41021part10) (by decide)
theorem RRow41021part8 : blocks chiPrefix (fun q => (q : Int)) 41021 40765 276 = (-144 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40765 276 32 351 (-150) (6) (-144)
    (by decide) (by decide) (by decide) (RRow41021part9) (by decide)
theorem RRow41021part7 : blocks chiPrefix (fun q => (q : Int)) 41021 40797 227 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40797 227 32 276 (148) (-144) (4)
    (by decide) (by decide) (by decide) (RRow41021part8) (by decide)
theorem RRow41021part6 : blocks chiPrefix (fun q => (q : Int)) 41021 40829 193 = (218 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40829 193 32 227 (214) (4) (218)
    (by decide) (by decide) (by decide) (RRow41021part7) (by decide)
theorem RRow41021part5 : blocks chiPrefix (fun q => (q : Int)) 41021 40861 161 = (259 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40861 161 32 193 (41) (218) (259)
    (by decide) (by decide) (by decide) (RRow41021part6) (by decide)
theorem RRow41021part4 : blocks chiPrefix (fun q => (q : Int)) 41021 40893 129 = (325 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40893 129 32 161 (66) (259) (325)
    (by decide) (by decide) (by decide) (RRow41021part5) (by decide)
theorem RRow41021part3 : blocks chiPrefix (fun q => (q : Int)) 41021 40925 97 = (431 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40925 97 32 129 (106) (325) (431)
    (by decide) (by decide) (by decide) (RRow41021part4) (by decide)
theorem RRow41021part2 : blocks chiPrefix (fun q => (q : Int)) 41021 40957 65 = (644 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40957 65 32 97 (213) (431) (644)
    (by decide) (by decide) (by decide) (RRow41021part3) (by decide)
theorem RRow41021part1 : blocks chiPrefix (fun q => (q : Int)) 41021 40989 33 = (1284 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 40989 33 32 65 (640) (644) (1284)
    (by decide) (by decide) (by decide) (RRow41021part2) (by decide)
theorem RRow41021part0 : blocks chiPrefix (fun q => (q : Int)) 41021 41021 1 = (45569 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 41021 41021 1 32 33 (44285) (1284) (45569)
    (by decide) (by decide) (by decide) (RRow41021part1) (by decide)
theorem RRow41021 : checkR 41021 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow41021part0]
  decide
theorem ARow41021part12 : blocks rTable aTable 41021 40637 2052 = (13606 : Int) := by
  exact blocks_piece rTable aTable 41021 40637 2052 19 41022 (13606) (0) (13606)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 41021 40618 41022 (by decide)) (by decide)
theorem ARow41021part11 : blocks rTable aTable 41021 40669 789 = (7067 : Int) := by
  exact blocks_piece rTable aTable 41021 40669 789 32 2052 (-6539) (13606) (7067)
    (by decide) (by decide) (by decide) (ARow41021part12) (by decide)
theorem ARow41021part10 : blocks rTable aTable 41021 40701 489 = (6844 : Int) := by
  exact blocks_piece rTable aTable 41021 40701 489 32 789 (-223) (7067) (6844)
    (by decide) (by decide) (by decide) (ARow41021part11) (by decide)
theorem ARow41021part9 : blocks rTable aTable 41021 40733 354 = (5802 : Int) := by
  exact blocks_piece rTable aTable 41021 40733 354 32 489 (-1042) (6844) (5802)
    (by decide) (by decide) (by decide) (ARow41021part10) (by decide)
theorem ARow41021part8 : blocks rTable aTable 41021 40765 278 = (4760 : Int) := by
  exact blocks_piece rTable aTable 41021 40765 278 32 354 (-1042) (5802) (4760)
    (by decide) (by decide) (by decide) (ARow41021part9) (by decide)
theorem ARow41021part7 : blocks rTable aTable 41021 40797 228 = (4076 : Int) := by
  exact blocks_piece rTable aTable 41021 40797 228 32 278 (-684) (4760) (4076)
    (by decide) (by decide) (by decide) (ARow41021part8) (by decide)
theorem ARow41021part6 : blocks rTable aTable 41021 40829 194 = (3502 : Int) := by
  exact blocks_piece rTable aTable 41021 40829 194 32 228 (-574) (4076) (3502)
    (by decide) (by decide) (by decide) (ARow41021part7) (by decide)
theorem ARow41021part5 : blocks rTable aTable 41021 40861 162 = (3488 : Int) := by
  exact blocks_piece rTable aTable 41021 40861 162 32 194 (-14) (3502) (3488)
    (by decide) (by decide) (by decide) (ARow41021part6) (by decide)
theorem ARow41021part4 : blocks rTable aTable 41021 40893 130 = (3167 : Int) := by
  exact blocks_piece rTable aTable 41021 40893 130 32 162 (-321) (3488) (3167)
    (by decide) (by decide) (by decide) (ARow41021part5) (by decide)
theorem ARow41021part3 : blocks rTable aTable 41021 40925 98 = (3113 : Int) := by
  exact blocks_piece rTable aTable 41021 40925 98 32 130 (-54) (3167) (3113)
    (by decide) (by decide) (by decide) (ARow41021part4) (by decide)
theorem ARow41021part2 : blocks rTable aTable 41021 40957 66 = (2639 : Int) := by
  exact blocks_piece rTable aTable 41021 40957 66 32 98 (-474) (3113) (2639)
    (by decide) (by decide) (by decide) (ARow41021part3) (by decide)
theorem ARow41021part1 : blocks rTable aTable 41021 40989 34 = (1681 : Int) := by
  exact blocks_piece rTable aTable 41021 40989 34 32 66 (-958) (2639) (1681)
    (by decide) (by decide) (by decide) (ARow41021part2) (by decide)
theorem ARow41021part0 : blocks rTable aTable 41021 41021 2 = (195 : Int) := by
  exact blocks_piece rTable aTable 41021 41021 2 32 34 (-1486) (1681) (195)
    (by decide) (by decide) (by decide) (ARow41021part1) (by decide)
theorem ARow41021 : checkA 41021 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (41021 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow41021part0]
  decide
theorem RRow38970part12 : blocks chiPrefix (fun q => (q : Int)) 38970 38586 3898 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38586 3898 9 38971 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 38970 38577 38971 (by decide)) (by decide)
theorem RRow38970part11 : blocks chiPrefix (fun q => (q : Int)) 38970 38618 928 = (39 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38618 928 32 3898 (42) (-3) (39)
    (by decide) (by decide) (by decide) (RRow38970part12) (by decide)
theorem RRow38970part10 : blocks chiPrefix (fun q => (q : Int)) 38970 38650 527 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38650 527 32 928 (-37) (39) (2)
    (by decide) (by decide) (by decide) (RRow38970part11) (by decide)
theorem RRow38970part9 : blocks chiPrefix (fun q => (q : Int)) 38970 38682 368 = (106 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38682 368 32 527 (104) (2) (106)
    (by decide) (by decide) (by decide) (RRow38970part10) (by decide)
theorem RRow38970part8 : blocks chiPrefix (fun q => (q : Int)) 38970 38714 283 = (-4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38714 283 32 368 (-110) (106) (-4)
    (by decide) (by decide) (by decide) (RRow38970part9) (by decide)
theorem RRow38970part7 : blocks chiPrefix (fun q => (q : Int)) 38970 38746 230 = (-6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38746 230 32 283 (-2) (-4) (-6)
    (by decide) (by decide) (by decide) (RRow38970part8) (by decide)
theorem RRow38970part6 : blocks chiPrefix (fun q => (q : Int)) 38970 38778 193 = (195 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38778 193 32 230 (201) (-6) (195)
    (by decide) (by decide) (by decide) (RRow38970part7) (by decide)
theorem RRow38970part5 : blocks chiPrefix (fun q => (q : Int)) 38970 38810 161 = (235 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38810 161 32 193 (40) (195) (235)
    (by decide) (by decide) (by decide) (RRow38970part6) (by decide)
theorem RRow38970part4 : blocks chiPrefix (fun q => (q : Int)) 38970 38842 129 = (295 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38842 129 32 161 (60) (235) (295)
    (by decide) (by decide) (by decide) (RRow38970part5) (by decide)
theorem RRow38970part3 : blocks chiPrefix (fun q => (q : Int)) 38970 38874 97 = (396 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38874 97 32 129 (101) (295) (396)
    (by decide) (by decide) (by decide) (RRow38970part4) (by decide)
theorem RRow38970part2 : blocks chiPrefix (fun q => (q : Int)) 38970 38906 65 = (598 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38906 65 32 97 (202) (396) (598)
    (by decide) (by decide) (by decide) (RRow38970part3) (by decide)
theorem RRow38970part1 : blocks chiPrefix (fun q => (q : Int)) 38970 38938 33 = (1203 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38938 33 32 65 (605) (598) (1203)
    (by decide) (by decide) (by decide) (RRow38970part2) (by decide)
theorem RRow38970part0 : blocks chiPrefix (fun q => (q : Int)) 38970 38970 1 = (43274 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 38970 38970 1 32 33 (42071) (1203) (43274)
    (by decide) (by decide) (by decide) (RRow38970part1) (by decide)
theorem RRow38970 : checkR 38970 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow38970part0]
  decide
theorem ARow38970part12 : blocks rTable aTable 38970 38586 4331 = (12600 : Int) := by
  exact blocks_piece rTable aTable 38970 38586 4331 8 38971 (12600) (0) (12600)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 38970 38578 38971 (by decide)) (by decide)
theorem ARow38970part11 : blocks rTable aTable 38970 38618 951 = (7475 : Int) := by
  exact blocks_piece rTable aTable 38970 38618 951 32 4331 (-5125) (12600) (7475)
    (by decide) (by decide) (by decide) (ARow38970part12) (by decide)
theorem ARow38970part10 : blocks rTable aTable 38970 38650 534 = (7046 : Int) := by
  exact blocks_piece rTable aTable 38970 38650 534 32 951 (-429) (7475) (7046)
    (by decide) (by decide) (by decide) (ARow38970part11) (by decide)
theorem ARow38970part9 : blocks rTable aTable 38970 38682 372 = (6285 : Int) := by
  exact blocks_piece rTable aTable 38970 38682 372 32 534 (-761) (7046) (6285)
    (by decide) (by decide) (by decide) (ARow38970part10) (by decide)
theorem ARow38970part8 : blocks rTable aTable 38970 38714 285 = (4704 : Int) := by
  exact blocks_piece rTable aTable 38970 38714 285 32 372 (-1581) (6285) (4704)
    (by decide) (by decide) (by decide) (ARow38970part9) (by decide)
theorem ARow38970part7 : blocks rTable aTable 38970 38746 231 = (4298 : Int) := by
  exact blocks_piece rTable aTable 38970 38746 231 32 285 (-406) (4704) (4298)
    (by decide) (by decide) (by decide) (ARow38970part8) (by decide)
theorem ARow38970part6 : blocks rTable aTable 38970 38778 194 = (3369 : Int) := by
  exact blocks_piece rTable aTable 38970 38778 194 32 231 (-929) (4298) (3369)
    (by decide) (by decide) (by decide) (ARow38970part7) (by decide)
theorem ARow38970part5 : blocks rTable aTable 38970 38810 162 = (3421 : Int) := by
  exact blocks_piece rTable aTable 38970 38810 162 32 194 (52) (3369) (3421)
    (by decide) (by decide) (by decide) (ARow38970part6) (by decide)
theorem ARow38970part4 : blocks rTable aTable 38970 38842 130 = (3014 : Int) := by
  exact blocks_piece rTable aTable 38970 38842 130 32 162 (-407) (3421) (3014)
    (by decide) (by decide) (by decide) (ARow38970part5) (by decide)
theorem ARow38970part3 : blocks rTable aTable 38970 38874 98 = (3115 : Int) := by
  exact blocks_piece rTable aTable 38970 38874 98 32 130 (101) (3014) (3115)
    (by decide) (by decide) (by decide) (ARow38970part4) (by decide)
theorem ARow38970part2 : blocks rTable aTable 38970 38906 66 = (2728 : Int) := by
  exact blocks_piece rTable aTable 38970 38906 66 32 98 (-387) (3115) (2728)
    (by decide) (by decide) (by decide) (ARow38970part3) (by decide)
theorem ARow38970part1 : blocks rTable aTable 38970 38938 34 = (1531 : Int) := by
  exact blocks_piece rTable aTable 38970 38938 34 32 66 (-1197) (2728) (1531)
    (by decide) (by decide) (by decide) (ARow38970part2) (by decide)
theorem ARow38970part0 : blocks rTable aTable 38970 38970 2 = (465 : Int) := by
  exact blocks_piece rTable aTable 38970 38970 2 32 34 (-1066) (1531) (465)
    (by decide) (by decide) (by decide) (ARow38970part1) (by decide)
theorem ARow38970 : checkA 38970 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (38970 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow38970part0]
  decide
theorem RRow37114part11 : blocks chiPrefix (fun q => (q : Int)) 37114 36762 1125 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36762 1125 32 37115 (-35) (0) (-35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 37114 36730 37115 (by decide)) (by decide)
theorem RRow37114part10 : blocks chiPrefix (fun q => (q : Int)) 37114 36794 571 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36794 571 32 1125 (32) (-35) (-3)
    (by decide) (by decide) (by decide) (RRow37114part11) (by decide)
theorem RRow37114part9 : blocks chiPrefix (fun q => (q : Int)) 37114 36826 383 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36826 383 32 571 (1) (-3) (-2)
    (by decide) (by decide) (by decide) (RRow37114part10) (by decide)
theorem RRow37114part8 : blocks chiPrefix (fun q => (q : Int)) 37114 36858 288 = (125 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36858 288 32 383 (127) (-2) (125)
    (by decide) (by decide) (by decide) (RRow37114part9) (by decide)
theorem RRow37114part7 : blocks chiPrefix (fun q => (q : Int)) 37114 36890 231 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36890 231 32 288 (-128) (125) (-3)
    (by decide) (by decide) (by decide) (RRow37114part8) (by decide)
theorem RRow37114part6 : blocks chiPrefix (fun q => (q : Int)) 37114 36922 193 = (189 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36922 193 32 231 (192) (-3) (189)
    (by decide) (by decide) (by decide) (RRow37114part7) (by decide)
theorem RRow37114part5 : blocks chiPrefix (fun q => (q : Int)) 37114 36954 161 = (227 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36954 161 32 193 (38) (189) (227)
    (by decide) (by decide) (by decide) (RRow37114part6) (by decide)
theorem RRow37114part4 : blocks chiPrefix (fun q => (q : Int)) 37114 36986 129 = (284 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 36986 129 32 161 (57) (227) (284)
    (by decide) (by decide) (by decide) (RRow37114part5) (by decide)
theorem RRow37114part3 : blocks chiPrefix (fun q => (q : Int)) 37114 37018 97 = (379 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 37018 97 32 129 (95) (284) (379)
    (by decide) (by decide) (by decide) (RRow37114part4) (by decide)
theorem RRow37114part2 : blocks chiPrefix (fun q => (q : Int)) 37114 37050 65 = (572 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 37050 65 32 97 (193) (379) (572)
    (by decide) (by decide) (by decide) (RRow37114part3) (by decide)
theorem RRow37114part1 : blocks chiPrefix (fun q => (q : Int)) 37114 37082 33 = (1150 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 37082 33 32 65 (578) (572) (1150)
    (by decide) (by decide) (by decide) (RRow37114part2) (by decide)
theorem RRow37114part0 : blocks chiPrefix (fun q => (q : Int)) 37114 37114 1 = (41218 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 37114 37114 1 32 33 (40068) (1150) (41218)
    (by decide) (by decide) (by decide) (RRow37114part1) (by decide)
theorem RRow37114 : checkR 37114 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow37114part0]
  decide
theorem ARow37114part11 : blocks rTable aTable 37114 36762 1160 = (7591 : Int) := by
  exact blocks_piece rTable aTable 37114 36762 1160 31 37115 (7591) (0) (7591)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 37114 36731 37115 (by decide)) (by decide)
theorem ARow37114part10 : blocks rTable aTable 37114 36794 580 = (6771 : Int) := by
  exact blocks_piece rTable aTable 37114 36794 580 32 1160 (-820) (7591) (6771)
    (by decide) (by decide) (by decide) (ARow37114part11) (by decide)
theorem ARow37114part9 : blocks rTable aTable 37114 36826 387 = (6198 : Int) := by
  exact blocks_piece rTable aTable 37114 36826 387 32 580 (-573) (6771) (6198)
    (by decide) (by decide) (by decide) (ARow37114part10) (by decide)
theorem ARow37114part8 : blocks rTable aTable 37114 36858 290 = (4711 : Int) := by
  exact blocks_piece rTable aTable 37114 36858 290 32 387 (-1487) (6198) (4711)
    (by decide) (by decide) (by decide) (ARow37114part9) (by decide)
theorem ARow37114part7 : blocks rTable aTable 37114 36890 232 = (4251 : Int) := by
  exact blocks_piece rTable aTable 37114 36890 232 32 290 (-460) (4711) (4251)
    (by decide) (by decide) (by decide) (ARow37114part8) (by decide)
theorem ARow37114part6 : blocks rTable aTable 37114 36922 194 = (3388 : Int) := by
  exact blocks_piece rTable aTable 37114 36922 194 32 232 (-863) (4251) (3388)
    (by decide) (by decide) (by decide) (ARow37114part7) (by decide)
theorem ARow37114part5 : blocks rTable aTable 37114 36954 162 = (3285 : Int) := by
  exact blocks_piece rTable aTable 37114 36954 162 32 194 (-103) (3388) (3285)
    (by decide) (by decide) (by decide) (ARow37114part6) (by decide)
theorem ARow37114part4 : blocks rTable aTable 37114 36986 130 = (2962 : Int) := by
  exact blocks_piece rTable aTable 37114 36986 130 32 162 (-323) (3285) (2962)
    (by decide) (by decide) (by decide) (ARow37114part5) (by decide)
theorem ARow37114part3 : blocks rTable aTable 37114 37018 98 = (3060 : Int) := by
  exact blocks_piece rTable aTable 37114 37018 98 32 130 (98) (2962) (3060)
    (by decide) (by decide) (by decide) (ARow37114part4) (by decide)
theorem ARow37114part2 : blocks rTable aTable 37114 37050 66 = (2708 : Int) := by
  exact blocks_piece rTable aTable 37114 37050 66 32 98 (-352) (3060) (2708)
    (by decide) (by decide) (by decide) (ARow37114part3) (by decide)
theorem ARow37114part1 : blocks rTable aTable 37114 37082 34 = (1385 : Int) := by
  exact blocks_piece rTable aTable 37114 37082 34 32 66 (-1323) (2708) (1385)
    (by decide) (by decide) (by decide) (ARow37114part2) (by decide)
theorem ARow37114part0 : blocks rTable aTable 37114 37114 2 = (590 : Int) := by
  exact blocks_piece rTable aTable 37114 37114 2 32 34 (-795) (1385) (590)
    (by decide) (by decide) (by decide) (ARow37114part1) (by decide)
theorem ARow37114 : checkA 37114 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (37114 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow37114part0]
  decide
theorem RRow35427part11 : blocks chiPrefix (fun q => (q : Int)) 35427 35075 1477 = (-24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35075 1477 23 35428 (-24) (0) (-24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 35427 35052 35428 (by decide)) (by decide)
theorem RRow35427part10 : blocks chiPrefix (fun q => (q : Int)) 35427 35107 633 = (61 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35107 633 32 1477 (85) (-24) (61)
    (by decide) (by decide) (by decide) (RRow35427part11) (by decide)
theorem RRow35427part9 : blocks chiPrefix (fun q => (q : Int)) 35427 35139 403 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35139 403 32 633 (-60) (61) (1)
    (by decide) (by decide) (by decide) (RRow35427part10) (by decide)
theorem RRow35427part8 : blocks chiPrefix (fun q => (q : Int)) 35427 35171 296 = (124 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35171 296 32 403 (123) (1) (124)
    (by decide) (by decide) (by decide) (RRow35427part9) (by decide)
theorem RRow35427part7 : blocks chiPrefix (fun q => (q : Int)) 35427 35203 234 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35203 234 32 296 (-118) (124) (6)
    (by decide) (by decide) (by decide) (RRow35427part8) (by decide)
theorem RRow35427part6 : blocks chiPrefix (fun q => (q : Int)) 35427 35235 193 = (190 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35235 193 32 234 (184) (6) (190)
    (by decide) (by decide) (by decide) (RRow35427part7) (by decide)
theorem RRow35427part5 : blocks chiPrefix (fun q => (q : Int)) 35427 35267 161 = (228 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35267 161 32 193 (38) (190) (228)
    (by decide) (by decide) (by decide) (RRow35427part6) (by decide)
theorem RRow35427part4 : blocks chiPrefix (fun q => (q : Int)) 35427 35299 129 = (284 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35299 129 32 161 (56) (228) (284)
    (by decide) (by decide) (by decide) (RRow35427part5) (by decide)
theorem RRow35427part3 : blocks chiPrefix (fun q => (q : Int)) 35427 35331 97 = (378 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35331 97 32 129 (94) (284) (378)
    (by decide) (by decide) (by decide) (RRow35427part4) (by decide)
theorem RRow35427part2 : blocks chiPrefix (fun q => (q : Int)) 35427 35363 65 = (564 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35363 65 32 97 (186) (378) (564)
    (by decide) (by decide) (by decide) (RRow35427part3) (by decide)
theorem RRow35427part1 : blocks chiPrefix (fun q => (q : Int)) 35427 35395 33 = (1115 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35395 33 32 65 (551) (564) (1115)
    (by decide) (by decide) (by decide) (RRow35427part2) (by decide)
theorem RRow35427part0 : blocks chiPrefix (fun q => (q : Int)) 35427 35427 1 = (39361 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 35427 35427 1 32 33 (38246) (1115) (39361)
    (by decide) (by decide) (by decide) (RRow35427part1) (by decide)
theorem RRow35427 : checkR 35427 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow35427part0]
  decide
theorem ARow35427part11 : blocks rTable aTable 35427 35075 1541 = (10142 : Int) := by
  exact blocks_piece rTable aTable 35427 35075 1541 22 35428 (10142) (0) (10142)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 35427 35053 35428 (by decide)) (by decide)
theorem ARow35427part10 : blocks rTable aTable 35427 35107 645 = (6069 : Int) := by
  exact blocks_piece rTable aTable 35427 35107 645 32 1541 (-4073) (10142) (6069)
    (by decide) (by decide) (by decide) (ARow35427part11) (by decide)
theorem ARow35427part9 : blocks rTable aTable 35427 35139 408 = (5885 : Int) := by
  exact blocks_piece rTable aTable 35427 35139 408 32 645 (-184) (6069) (5885)
    (by decide) (by decide) (by decide) (ARow35427part10) (by decide)
theorem ARow35427part8 : blocks rTable aTable 35427 35171 298 = (4961 : Int) := by
  exact blocks_piece rTable aTable 35427 35171 298 32 408 (-924) (5885) (4961)
    (by decide) (by decide) (by decide) (ARow35427part9) (by decide)
theorem ARow35427part7 : blocks rTable aTable 35427 35203 235 = (4106 : Int) := by
  exact blocks_piece rTable aTable 35427 35203 235 32 298 (-855) (4961) (4106)
    (by decide) (by decide) (by decide) (ARow35427part8) (by decide)
theorem ARow35427part6 : blocks rTable aTable 35427 35235 194 = (3378 : Int) := by
  exact blocks_piece rTable aTable 35427 35235 194 32 235 (-728) (4106) (3378)
    (by decide) (by decide) (by decide) (ARow35427part7) (by decide)
theorem ARow35427part5 : blocks rTable aTable 35427 35267 162 = (3030 : Int) := by
  exact blocks_piece rTable aTable 35427 35267 162 32 194 (-348) (3378) (3030)
    (by decide) (by decide) (by decide) (ARow35427part6) (by decide)
theorem ARow35427part4 : blocks rTable aTable 35427 35299 130 = (2846 : Int) := by
  exact blocks_piece rTable aTable 35427 35299 130 32 162 (-184) (3030) (2846)
    (by decide) (by decide) (by decide) (ARow35427part5) (by decide)
theorem ARow35427part3 : blocks rTable aTable 35427 35331 98 = (2861 : Int) := by
  exact blocks_piece rTable aTable 35427 35331 98 32 130 (15) (2846) (2861)
    (by decide) (by decide) (by decide) (ARow35427part4) (by decide)
theorem ARow35427part2 : blocks rTable aTable 35427 35363 66 = (2578 : Int) := by
  exact blocks_piece rTable aTable 35427 35363 66 32 98 (-283) (2861) (2578)
    (by decide) (by decide) (by decide) (ARow35427part3) (by decide)
theorem ARow35427part1 : blocks rTable aTable 35427 35395 34 = (1363 : Int) := by
  exact blocks_piece rTable aTable 35427 35395 34 32 66 (-1215) (2578) (1363)
    (by decide) (by decide) (by decide) (ARow35427part2) (by decide)
theorem ARow35427part0 : blocks rTable aTable 35427 35427 2 = (671 : Int) := by
  exact blocks_piece rTable aTable 35427 35427 2 32 34 (-692) (1363) (671)
    (by decide) (by decide) (by decide) (ARow35427part1) (by decide)
theorem ARow35427 : checkA 35427 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (35427 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow35427part0]
  decide
theorem RRow33887part11 : blocks chiPrefix (fun q => (q : Int)) 33887 33535 2118 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33535 2118 15 33888 (-3) (0) (-3)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 33887 33520 33888 (by decide)) (by decide)
theorem RRow33887part10 : blocks chiPrefix (fun q => (q : Int)) 33887 33567 706 = (-2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33567 706 32 2118 (1) (-3) (-2)
    (by decide) (by decide) (by decide) (RRow33887part11) (by decide)
theorem RRow33887part9 : blocks chiPrefix (fun q => (q : Int)) 33887 33599 424 = (80 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33599 424 32 706 (82) (-2) (80)
    (by decide) (by decide) (by decide) (RRow33887part10) (by decide)
theorem RRow33887part8 : blocks chiPrefix (fun q => (q : Int)) 33887 33631 303 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33631 303 32 424 (-79) (80) (1)
    (by decide) (by decide) (by decide) (RRow33887part9) (by decide)
theorem RRow33887part7 : blocks chiPrefix (fun q => (q : Int)) 33887 33663 236 = (-139 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33663 236 32 303 (-140) (1) (-139)
    (by decide) (by decide) (by decide) (RRow33887part8) (by decide)
theorem RRow33887part6 : blocks chiPrefix (fun q => (q : Int)) 33887 33695 193 = (180 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33695 193 32 236 (319) (-139) (180)
    (by decide) (by decide) (by decide) (RRow33887part7) (by decide)
theorem RRow33887part5 : blocks chiPrefix (fun q => (q : Int)) 33887 33727 161 = (216 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33727 161 32 193 (36) (180) (216)
    (by decide) (by decide) (by decide) (RRow33887part6) (by decide)
theorem RRow33887part4 : blocks chiPrefix (fun q => (q : Int)) 33887 33759 129 = (268 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33759 129 32 161 (52) (216) (268)
    (by decide) (by decide) (by decide) (RRow33887part5) (by decide)
theorem RRow33887part3 : blocks chiPrefix (fun q => (q : Int)) 33887 33791 97 = (356 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33791 97 32 129 (88) (268) (356)
    (by decide) (by decide) (by decide) (RRow33887part4) (by decide)
theorem RRow33887part2 : blocks chiPrefix (fun q => (q : Int)) 33887 33823 65 = (532 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33823 65 32 97 (176) (356) (532)
    (by decide) (by decide) (by decide) (RRow33887part3) (by decide)
theorem RRow33887part1 : blocks chiPrefix (fun q => (q : Int)) 33887 33855 33 = (1059 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33855 33 32 65 (527) (532) (1059)
    (by decide) (by decide) (by decide) (RRow33887part2) (by decide)
theorem RRow33887part0 : blocks chiPrefix (fun q => (q : Int)) 33887 33887 1 = (37642 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 33887 33887 1 32 33 (36583) (1059) (37642)
    (by decide) (by decide) (by decide) (RRow33887part1) (by decide)
theorem RRow33887 : checkR 33887 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow33887part0]
  decide
theorem ARow33887part11 : blocks rTable aTable 33887 33535 2260 = (12942 : Int) := by
  exact blocks_piece rTable aTable 33887 33535 2260 14 33888 (12942) (0) (12942)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 33887 33521 33888 (by decide)) (by decide)
theorem ARow33887part10 : blocks rTable aTable 33887 33567 722 = (6163 : Int) := by
  exact blocks_piece rTable aTable 33887 33567 722 32 2260 (-6779) (12942) (6163)
    (by decide) (by decide) (by decide) (ARow33887part11) (by decide)
theorem ARow33887part9 : blocks rTable aTable 33887 33599 429 = (5872 : Int) := by
  exact blocks_piece rTable aTable 33887 33599 429 32 722 (-291) (6163) (5872)
    (by decide) (by decide) (by decide) (ARow33887part10) (by decide)
theorem ARow33887part8 : blocks rTable aTable 33887 33631 306 = (5201 : Int) := by
  exact blocks_piece rTable aTable 33887 33631 306 32 429 (-671) (5872) (5201)
    (by decide) (by decide) (by decide) (ARow33887part9) (by decide)
theorem ARow33887part7 : blocks rTable aTable 33887 33663 237 = (4009 : Int) := by
  exact blocks_piece rTable aTable 33887 33663 237 32 306 (-1192) (5201) (4009)
    (by decide) (by decide) (by decide) (ARow33887part8) (by decide)
theorem ARow33887part6 : blocks rTable aTable 33887 33695 194 = (3463 : Int) := by
  exact blocks_piece rTable aTable 33887 33695 194 32 237 (-546) (4009) (3463)
    (by decide) (by decide) (by decide) (ARow33887part7) (by decide)
theorem ARow33887part5 : blocks rTable aTable 33887 33727 162 = (2899 : Int) := by
  exact blocks_piece rTable aTable 33887 33727 162 32 194 (-564) (3463) (2899)
    (by decide) (by decide) (by decide) (ARow33887part6) (by decide)
theorem ARow33887part4 : blocks rTable aTable 33887 33759 130 = (2854 : Int) := by
  exact blocks_piece rTable aTable 33887 33759 130 32 162 (-45) (2899) (2854)
    (by decide) (by decide) (by decide) (ARow33887part5) (by decide)
theorem ARow33887part3 : blocks rTable aTable 33887 33791 98 = (2758 : Int) := by
  exact blocks_piece rTable aTable 33887 33791 98 32 130 (-96) (2854) (2758)
    (by decide) (by decide) (by decide) (ARow33887part4) (by decide)
theorem ARow33887part2 : blocks rTable aTable 33887 33823 66 = (2454 : Int) := by
  exact blocks_piece rTable aTable 33887 33823 66 32 98 (-304) (2758) (2454)
    (by decide) (by decide) (by decide) (ARow33887part3) (by decide)
theorem ARow33887part1 : blocks rTable aTable 33887 33855 34 = (1416 : Int) := by
  exact blocks_piece rTable aTable 33887 33855 34 32 66 (-1038) (2454) (1416)
    (by decide) (by decide) (by decide) (ARow33887part2) (by decide)
theorem ARow33887part0 : blocks rTable aTable 33887 33887 2 = (490 : Int) := by
  exact blocks_piece rTable aTable 33887 33887 2 32 34 (-926) (1416) (490)
    (by decide) (by decide) (by decide) (ARow33887part1) (by decide)
theorem ARow33887 : checkA 33887 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (33887 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow33887part0]
  decide
theorem RRow32475part11 : blocks chiPrefix (fun q => (q : Int)) 32475 32123 4060 = (-7 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32123 4060 7 32476 (-7) (0) (-7)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 32475 32116 32476 (by decide)) (by decide)
theorem RRow32475part10 : blocks chiPrefix (fun q => (q : Int)) 32475 32155 812 = (-44 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32155 812 32 4060 (-37) (-7) (-44)
    (by decide) (by decide) (by decide) (RRow32475part11) (by decide)
theorem RRow32475part9 : blocks chiPrefix (fun q => (q : Int)) 32475 32187 452 = (-67 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32187 452 32 812 (-23) (-44) (-67)
    (by decide) (by decide) (by decide) (RRow32475part10) (by decide)
theorem RRow32475part8 : blocks chiPrefix (fun q => (q : Int)) 32475 32219 313 = (111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32219 313 32 452 (178) (-67) (111)
    (by decide) (by decide) (by decide) (RRow32475part9) (by decide)
theorem RRow32475part7 : blocks chiPrefix (fun q => (q : Int)) 32475 32251 239 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32251 239 32 313 (-105) (111) (6)
    (by decide) (by decide) (by decide) (RRow32475part8) (by decide)
theorem RRow32475part6 : blocks chiPrefix (fun q => (q : Int)) 32475 32283 194 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32283 194 32 239 (2) (6) (8)
    (by decide) (by decide) (by decide) (RRow32475part7) (by decide)
theorem RRow32475part5 : blocks chiPrefix (fun q => (q : Int)) 32475 32315 161 = (210 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32315 161 32 194 (202) (8) (210)
    (by decide) (by decide) (by decide) (RRow32475part6) (by decide)
theorem RRow32475part4 : blocks chiPrefix (fun q => (q : Int)) 32475 32347 129 = (259 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32347 129 32 161 (49) (210) (259)
    (by decide) (by decide) (by decide) (RRow32475part5) (by decide)
theorem RRow32475part3 : blocks chiPrefix (fun q => (q : Int)) 32475 32379 97 = (346 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32379 97 32 129 (87) (259) (346)
    (by decide) (by decide) (by decide) (RRow32475part4) (by decide)
theorem RRow32475part2 : blocks chiPrefix (fun q => (q : Int)) 32475 32411 65 = (513 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32411 65 32 97 (167) (346) (513)
    (by decide) (by decide) (by decide) (RRow32475part3) (by decide)
theorem RRow32475part1 : blocks chiPrefix (fun q => (q : Int)) 32475 32443 33 = (1019 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32443 33 32 65 (506) (513) (1019)
    (by decide) (by decide) (by decide) (RRow32475part2) (by decide)
theorem RRow32475part0 : blocks chiPrefix (fun q => (q : Int)) 32475 32475 1 = (36079 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 32475 32475 1 32 33 (35060) (1019) (36079)
    (by decide) (by decide) (by decide) (RRow32475part1) (by decide)
theorem RRow32475 : checkR 32475 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow32475part0]
  decide
theorem ARow32475part11 : blocks rTable aTable 32475 32123 4640 = (9879 : Int) := by
  exact blocks_piece rTable aTable 32475 32123 4640 6 32476 (9879) (0) (9879)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 32475 32117 32476 (by decide)) (by decide)
theorem ARow32475part10 : blocks rTable aTable 32475 32155 833 = (6120 : Int) := by
  exact blocks_piece rTable aTable 32475 32155 833 32 4640 (-3759) (9879) (6120)
    (by decide) (by decide) (by decide) (ARow32475part11) (by decide)
theorem ARow32475part9 : blocks rTable aTable 32475 32187 458 = (5899 : Int) := by
  exact blocks_piece rTable aTable 32475 32187 458 32 833 (-221) (6120) (5899)
    (by decide) (by decide) (by decide) (ARow32475part10) (by decide)
theorem ARow32475part8 : blocks rTable aTable 32475 32219 316 = (5252 : Int) := by
  exact blocks_piece rTable aTable 32475 32219 316 32 458 (-647) (5899) (5252)
    (by decide) (by decide) (by decide) (ARow32475part9) (by decide)
theorem ARow32475part7 : blocks rTable aTable 32475 32251 241 = (3967 : Int) := by
  exact blocks_piece rTable aTable 32475 32251 241 32 316 (-1285) (5252) (3967)
    (by decide) (by decide) (by decide) (ARow32475part8) (by decide)
theorem ARow32475part6 : blocks rTable aTable 32475 32283 195 = (3569 : Int) := by
  exact blocks_piece rTable aTable 32475 32283 195 32 241 (-398) (3967) (3569)
    (by decide) (by decide) (by decide) (ARow32475part7) (by decide)
theorem ARow32475part5 : blocks rTable aTable 32475 32315 162 = (2827 : Int) := by
  exact blocks_piece rTable aTable 32475 32315 162 32 195 (-742) (3569) (2827)
    (by decide) (by decide) (by decide) (ARow32475part6) (by decide)
theorem ARow32475part4 : blocks rTable aTable 32475 32347 130 = (2778 : Int) := by
  exact blocks_piece rTable aTable 32475 32347 130 32 162 (-49) (2827) (2778)
    (by decide) (by decide) (by decide) (ARow32475part5) (by decide)
theorem ARow32475part3 : blocks rTable aTable 32475 32379 98 = (2539 : Int) := by
  exact blocks_piece rTable aTable 32475 32379 98 32 130 (-239) (2778) (2539)
    (by decide) (by decide) (by decide) (ARow32475part4) (by decide)
theorem ARow32475part2 : blocks rTable aTable 32475 32411 66 = (2269 : Int) := by
  exact blocks_piece rTable aTable 32475 32411 66 32 98 (-270) (2539) (2269)
    (by decide) (by decide) (by decide) (ARow32475part3) (by decide)
theorem ARow32475part1 : blocks rTable aTable 32475 32443 34 = (1517 : Int) := by
  exact blocks_piece rTable aTable 32475 32443 34 32 66 (-752) (2269) (1517)
    (by decide) (by decide) (by decide) (ARow32475part2) (by decide)
theorem ARow32475part0 : blocks rTable aTable 32475 32475 2 = (453 : Int) := by
  exact blocks_piece rTable aTable 32475 32475 2 32 34 (-1064) (1517) (453)
    (by decide) (by decide) (by decide) (ARow32475part1) (by decide)
theorem ARow32475 : checkA 32475 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (32475 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow32475part0]
  decide
theorem RRow31176part10 : blocks chiPrefix (fun q => (q : Int)) 31176 30856 945 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 30856 945 32 31177 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 31176 30824 31177 (by decide)) (by decide)
theorem RRow31176part9 : blocks chiPrefix (fun q => (q : Int)) 31176 30888 480 = (65 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 30888 480 32 945 (31) (34) (65)
    (by decide) (by decide) (by decide) (RRow31176part10) (by decide)
theorem RRow31176part8 : blocks chiPrefix (fun q => (q : Int)) 31176 30920 322 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 30920 322 32 480 (-66) (65) (-1)
    (by decide) (by decide) (by decide) (RRow31176part9) (by decide)
theorem RRow31176part7 : blocks chiPrefix (fun q => (q : Int)) 31176 30952 242 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 30952 242 32 322 (1) (-1) (0)
    (by decide) (by decide) (by decide) (RRow31176part8) (by decide)
theorem RRow31176part6 : blocks chiPrefix (fun q => (q : Int)) 31176 30984 194 = (-1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 30984 194 32 242 (-1) (0) (-1)
    (by decide) (by decide) (by decide) (RRow31176part7) (by decide)
theorem RRow31176part5 : blocks chiPrefix (fun q => (q : Int)) 31176 31016 161 = (193 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 31016 161 32 194 (194) (-1) (193)
    (by decide) (by decide) (by decide) (RRow31176part6) (by decide)
theorem RRow31176part4 : blocks chiPrefix (fun q => (q : Int)) 31176 31048 129 = (241 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 31048 129 32 161 (48) (193) (241)
    (by decide) (by decide) (by decide) (RRow31176part5) (by decide)
theorem RRow31176part3 : blocks chiPrefix (fun q => (q : Int)) 31176 31080 97 = (322 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 31080 97 32 129 (81) (241) (322)
    (by decide) (by decide) (by decide) (RRow31176part4) (by decide)
theorem RRow31176part2 : blocks chiPrefix (fun q => (q : Int)) 31176 31112 65 = (484 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 31112 65 32 97 (162) (322) (484)
    (by decide) (by decide) (by decide) (RRow31176part3) (by decide)
theorem RRow31176part1 : blocks chiPrefix (fun q => (q : Int)) 31176 31144 33 = (969 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 31144 33 32 65 (485) (484) (969)
    (by decide) (by decide) (by decide) (RRow31176part2) (by decide)
theorem RRow31176part0 : blocks chiPrefix (fun q => (q : Int)) 31176 31176 1 = (34626 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 31176 31176 1 32 33 (33657) (969) (34626)
    (by decide) (by decide) (by decide) (RRow31176part1) (by decide)
theorem RRow31176 : checkR 31176 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow31176part0]
  decide
theorem ARow31176part10 : blocks rTable aTable 31176 30856 975 = (6481 : Int) := by
  exact blocks_piece rTable aTable 31176 30856 975 31 31177 (6481) (0) (6481)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 31176 30825 31177 (by decide)) (by decide)
theorem ARow31176part9 : blocks rTable aTable 31176 30888 488 = (5668 : Int) := by
  exact blocks_piece rTable aTable 31176 30888 488 32 975 (-813) (6481) (5668)
    (by decide) (by decide) (by decide) (ARow31176part10) (by decide)
theorem ARow31176part8 : blocks rTable aTable 31176 30920 325 = (5131 : Int) := by
  exact blocks_piece rTable aTable 31176 30920 325 32 488 (-537) (5668) (5131)
    (by decide) (by decide) (by decide) (ARow31176part9) (by decide)
theorem ARow31176part7 : blocks rTable aTable 31176 30952 244 = (3984 : Int) := by
  exact blocks_piece rTable aTable 31176 30952 244 32 325 (-1147) (5131) (3984)
    (by decide) (by decide) (by decide) (ARow31176part8) (by decide)
theorem ARow31176part6 : blocks rTable aTable 31176 30984 195 = (3534 : Int) := by
  exact blocks_piece rTable aTable 31176 30984 195 32 244 (-450) (3984) (3534)
    (by decide) (by decide) (by decide) (ARow31176part7) (by decide)
theorem ARow31176part5 : blocks rTable aTable 31176 31016 162 = (2766 : Int) := by
  exact blocks_piece rTable aTable 31176 31016 162 32 195 (-768) (3534) (2766)
    (by decide) (by decide) (by decide) (ARow31176part6) (by decide)
theorem ARow31176part4 : blocks rTable aTable 31176 31048 130 = (2736 : Int) := by
  exact blocks_piece rTable aTable 31176 31048 130 32 162 (-30) (2766) (2736)
    (by decide) (by decide) (by decide) (ARow31176part5) (by decide)
theorem ARow31176part3 : blocks rTable aTable 31176 31080 98 = (2371 : Int) := by
  exact blocks_piece rTable aTable 31176 31080 98 32 130 (-365) (2736) (2371)
    (by decide) (by decide) (by decide) (ARow31176part4) (by decide)
theorem ARow31176part2 : blocks rTable aTable 31176 31112 66 = (2107 : Int) := by
  exact blocks_piece rTable aTable 31176 31112 66 32 98 (-264) (2371) (2107)
    (by decide) (by decide) (by decide) (ARow31176part3) (by decide)
theorem ARow31176part1 : blocks rTable aTable 31176 31144 34 = (1548 : Int) := by
  exact blocks_piece rTable aTable 31176 31144 34 32 66 (-559) (2107) (1548)
    (by decide) (by decide) (by decide) (ARow31176part2) (by decide)
theorem ARow31176part0 : blocks rTable aTable 31176 31176 2 = (352 : Int) := by
  exact blocks_piece rTable aTable 31176 31176 2 32 34 (-1196) (1548) (352)
    (by decide) (by decide) (by decide) (ARow31176part1) (by decide)
theorem ARow31176 : checkA 31176 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (31176 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow31176part0]
  decide
theorem RRow29977part10 : blocks chiPrefix (fun q => (q : Int)) 29977 29657 1153 = (28 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29657 1153 25 29978 (28) (0) (28)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 29977 29632 29978 (by decide)) (by decide)
theorem RRow29977part9 : blocks chiPrefix (fun q => (q : Int)) 29977 29689 517 = (-58 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29689 517 32 1153 (-86) (28) (-58)
    (by decide) (by decide) (by decide) (RRow29977part10) (by decide)
theorem RRow29977part8 : blocks chiPrefix (fun q => (q : Int)) 29977 29721 334 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29721 334 32 517 (61) (-58) (3)
    (by decide) (by decide) (by decide) (RRow29977part9) (by decide)
theorem RRow29977part7 : blocks chiPrefix (fun q => (q : Int)) 29977 29753 246 = (3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29753 246 32 334 (0) (3) (3)
    (by decide) (by decide) (by decide) (RRow29977part8) (by decide)
theorem RRow29977part6 : blocks chiPrefix (fun q => (q : Int)) 29977 29785 195 = (6 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29785 195 32 246 (3) (3) (6)
    (by decide) (by decide) (by decide) (RRow29977part7) (by decide)
theorem RRow29977part5 : blocks chiPrefix (fun q => (q : Int)) 29977 29817 161 = (194 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29817 161 32 195 (188) (6) (194)
    (by decide) (by decide) (by decide) (RRow29977part6) (by decide)
theorem RRow29977part4 : blocks chiPrefix (fun q => (q : Int)) 29977 29849 129 = (239 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29849 129 32 161 (45) (194) (239)
    (by decide) (by decide) (by decide) (RRow29977part5) (by decide)
theorem RRow29977part3 : blocks chiPrefix (fun q => (q : Int)) 29977 29881 97 = (316 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29881 97 32 129 (77) (239) (316)
    (by decide) (by decide) (by decide) (RRow29977part4) (by decide)
theorem RRow29977part2 : blocks chiPrefix (fun q => (q : Int)) 29977 29913 65 = (472 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29913 65 32 97 (156) (316) (472)
    (by decide) (by decide) (by decide) (RRow29977part3) (by decide)
theorem RRow29977part1 : blocks chiPrefix (fun q => (q : Int)) 29977 29945 33 = (938 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29945 33 32 65 (466) (472) (938)
    (by decide) (by decide) (by decide) (RRow29977part2) (by decide)
theorem RRow29977part0 : blocks chiPrefix (fun q => (q : Int)) 29977 29977 1 = (33301 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 29977 29977 1 32 33 (32363) (938) (33301)
    (by decide) (by decide) (by decide) (RRow29977part1) (by decide)
theorem RRow29977 : checkR 29977 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow29977part0]
  decide
theorem ARow29977part10 : blocks rTable aTable 29977 29657 1200 = (8112 : Int) := by
  exact blocks_piece rTable aTable 29977 29657 1200 24 29978 (8112) (0) (8112)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 29977 29633 29978 (by decide)) (by decide)
theorem ARow29977part9 : blocks rTable aTable 29977 29689 526 = (5133 : Int) := by
  exact blocks_piece rTable aTable 29977 29689 526 32 1200 (-2979) (8112) (5133)
    (by decide) (by decide) (by decide) (ARow29977part10) (by decide)
theorem ARow29977part8 : blocks rTable aTable 29977 29721 337 = (5015 : Int) := by
  exact blocks_piece rTable aTable 29977 29721 337 32 526 (-118) (5133) (5015)
    (by decide) (by decide) (by decide) (ARow29977part9) (by decide)
theorem ARow29977part7 : blocks rTable aTable 29977 29753 248 = (4087 : Int) := by
  exact blocks_piece rTable aTable 29977 29753 248 32 337 (-928) (5015) (4087)
    (by decide) (by decide) (by decide) (ARow29977part8) (by decide)
theorem ARow29977part6 : blocks rTable aTable 29977 29785 196 = (3516 : Int) := by
  exact blocks_piece rTable aTable 29977 29785 196 32 248 (-571) (4087) (3516)
    (by decide) (by decide) (by decide) (ARow29977part7) (by decide)
theorem ARow29977part5 : blocks rTable aTable 29977 29817 162 = (2824 : Int) := by
  exact blocks_piece rTable aTable 29977 29817 162 32 196 (-692) (3516) (2824)
    (by decide) (by decide) (by decide) (ARow29977part6) (by decide)
theorem ARow29977part4 : blocks rTable aTable 29977 29849 130 = (2632 : Int) := by
  exact blocks_piece rTable aTable 29977 29849 130 32 162 (-192) (2824) (2632)
    (by decide) (by decide) (by decide) (ARow29977part5) (by decide)
theorem ARow29977part3 : blocks rTable aTable 29977 29881 98 = (2321 : Int) := by
  exact blocks_piece rTable aTable 29977 29881 98 32 130 (-311) (2632) (2321)
    (by decide) (by decide) (by decide) (ARow29977part4) (by decide)
theorem ARow29977part2 : blocks rTable aTable 29977 29913 66 = (2131 : Int) := by
  exact blocks_piece rTable aTable 29977 29913 66 32 98 (-190) (2321) (2131)
    (by decide) (by decide) (by decide) (ARow29977part3) (by decide)
theorem ARow29977part1 : blocks rTable aTable 29977 29945 34 = (1575 : Int) := by
  exact blocks_piece rTable aTable 29977 29945 34 32 66 (-556) (2131) (1575)
    (by decide) (by decide) (by decide) (ARow29977part2) (by decide)
theorem ARow29977part0 : blocks rTable aTable 29977 29977 2 = (293 : Int) := by
  exact blocks_piece rTable aTable 29977 29977 2 32 34 (-1282) (1575) (293)
    (by decide) (by decide) (by decide) (ARow29977part1) (by decide)
theorem ARow29977 : checkA 29977 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (29977 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow29977part0]
  decide
theorem RRow28867part10 : blocks chiPrefix (fun q => (q : Int)) 28867 28547 1520 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28547 1520 18 28868 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 28867 28529 28868 (by decide)) (by decide)
theorem RRow28867part9 : blocks chiPrefix (fun q => (q : Int)) 28867 28579 567 = (0 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28579 567 32 1520 (-21) (21) (0)
    (by decide) (by decide) (by decide) (RRow28867part10) (by decide)
theorem RRow28867part8 : blocks chiPrefix (fun q => (q : Int)) 28867 28611 348 = (-79 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28611 348 32 567 (-79) (0) (-79)
    (by decide) (by decide) (by decide) (RRow28867part9) (by decide)
theorem RRow28867part7 : blocks chiPrefix (fun q => (q : Int)) 28867 28643 252 = (-111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28643 252 32 348 (-32) (-79) (-111)
    (by decide) (by decide) (by decide) (RRow28867part8) (by decide)
theorem RRow28867part6 : blocks chiPrefix (fun q => (q : Int)) 28867 28675 197 = (-143 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28675 197 32 252 (-32) (-111) (-143)
    (by decide) (by decide) (by decide) (RRow28867part7) (by decide)
theorem RRow28867part5 : blocks chiPrefix (fun q => (q : Int)) 28867 28707 161 = (187 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28707 161 32 197 (330) (-143) (187)
    (by decide) (by decide) (by decide) (RRow28867part6) (by decide)
theorem RRow28867part4 : blocks chiPrefix (fun q => (q : Int)) 28867 28739 129 = (233 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28739 129 32 161 (46) (187) (233)
    (by decide) (by decide) (by decide) (RRow28867part5) (by decide)
theorem RRow28867part3 : blocks chiPrefix (fun q => (q : Int)) 28867 28771 97 = (308 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28771 97 32 129 (75) (233) (308)
    (by decide) (by decide) (by decide) (RRow28867part4) (by decide)
theorem RRow28867part2 : blocks chiPrefix (fun q => (q : Int)) 28867 28803 65 = (459 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28803 65 32 97 (151) (308) (459)
    (by decide) (by decide) (by decide) (RRow28867part3) (by decide)
theorem RRow28867part1 : blocks chiPrefix (fun q => (q : Int)) 28867 28835 33 = (908 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28835 33 32 65 (449) (459) (908)
    (by decide) (by decide) (by decide) (RRow28867part2) (by decide)
theorem RRow28867part0 : blocks chiPrefix (fun q => (q : Int)) 28867 28867 1 = (32073 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 28867 28867 1 32 33 (31165) (908) (32073)
    (by decide) (by decide) (by decide) (RRow28867part1) (by decide)
theorem RRow28867 : checkR 28867 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow28867part0]
  decide
theorem ARow28867part10 : blocks rTable aTable 28867 28547 1604 = (10639 : Int) := by
  exact blocks_piece rTable aTable 28867 28547 1604 17 28868 (10639) (0) (10639)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 28867 28530 28868 (by decide)) (by decide)
theorem ARow28867part9 : blocks rTable aTable 28867 28579 578 = (5014 : Int) := by
  exact blocks_piece rTable aTable 28867 28579 578 32 1604 (-5625) (10639) (5014)
    (by decide) (by decide) (by decide) (ARow28867part10) (by decide)
theorem ARow28867part8 : blocks rTable aTable 28867 28611 353 = (4862 : Int) := by
  exact blocks_piece rTable aTable 28867 28611 353 32 578 (-152) (5014) (4862)
    (by decide) (by decide) (by decide) (ARow28867part9) (by decide)
theorem ARow28867part7 : blocks rTable aTable 28867 28643 254 = (4268 : Int) := by
  exact blocks_piece rTable aTable 28867 28643 254 32 353 (-594) (4862) (4268)
    (by decide) (by decide) (by decide) (ARow28867part8) (by decide)
theorem ARow28867part6 : blocks rTable aTable 28867 28675 198 = (3332 : Int) := by
  exact blocks_piece rTable aTable 28867 28675 198 32 254 (-936) (4268) (3332)
    (by decide) (by decide) (by decide) (ARow28867part7) (by decide)
theorem ARow28867part5 : blocks rTable aTable 28867 28707 162 = (2766 : Int) := by
  exact blocks_piece rTable aTable 28867 28707 162 32 198 (-566) (3332) (2766)
    (by decide) (by decide) (by decide) (ARow28867part6) (by decide)
theorem ARow28867part4 : blocks rTable aTable 28867 28739 130 = (2448 : Int) := by
  exact blocks_piece rTable aTable 28867 28739 130 32 162 (-318) (2766) (2448)
    (by decide) (by decide) (by decide) (ARow28867part5) (by decide)
theorem ARow28867part3 : blocks rTable aTable 28867 28771 98 = (2187 : Int) := by
  exact blocks_piece rTable aTable 28867 28771 98 32 130 (-261) (2448) (2187)
    (by decide) (by decide) (by decide) (ARow28867part4) (by decide)
theorem ARow28867part2 : blocks rTable aTable 28867 28803 66 = (2164 : Int) := by
  exact blocks_piece rTable aTable 28867 28803 66 32 98 (-23) (2187) (2164)
    (by decide) (by decide) (by decide) (ARow28867part3) (by decide)
theorem ARow28867part1 : blocks rTable aTable 28867 28835 34 = (1587 : Int) := by
  exact blocks_piece rTable aTable 28867 28835 34 32 66 (-577) (2164) (1587)
    (by decide) (by decide) (by decide) (ARow28867part2) (by decide)
theorem ARow28867part0 : blocks rTable aTable 28867 28867 2 = (279 : Int) := by
  exact blocks_piece rTable aTable 28867 28867 2 32 34 (-1308) (1587) (279)
    (by decide) (by decide) (by decide) (ARow28867part1) (by decide)
theorem ARow28867 : checkA 28867 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (28867 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow28867part0]
  decide
theorem RRow27836part10 : blocks chiPrefix (fun q => (q : Int)) 27836 27516 2142 = (-5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27516 2142 12 27837 (-5) (0) (-5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 27836 27504 27837 (by decide)) (by decide)
theorem RRow27836part9 : blocks chiPrefix (fun q => (q : Int)) 27836 27548 619 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27548 619 32 2142 (-4) (-5) (-9)
    (by decide) (by decide) (by decide) (RRow27836part10) (by decide)
theorem RRow27836part8 : blocks chiPrefix (fun q => (q : Int)) 27836 27580 362 = (-15 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27580 362 32 619 (-6) (-9) (-15)
    (by decide) (by decide) (by decide) (RRow27836part9) (by decide)
theorem RRow27836part7 : blocks chiPrefix (fun q => (q : Int)) 27836 27612 256 = (96 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27612 256 32 362 (111) (-15) (96)
    (by decide) (by decide) (by decide) (RRow27836part8) (by decide)
theorem RRow27836part6 : blocks chiPrefix (fun q => (q : Int)) 27836 27644 198 = (-12 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27644 198 32 256 (-108) (96) (-12)
    (by decide) (by decide) (by decide) (RRow27836part7) (by decide)
theorem RRow27836part5 : blocks chiPrefix (fun q => (q : Int)) 27836 27676 161 = (161 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27676 161 32 198 (173) (-12) (161)
    (by decide) (by decide) (by decide) (RRow27836part6) (by decide)
theorem RRow27836part4 : blocks chiPrefix (fun q => (q : Int)) 27836 27708 129 = (203 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27708 129 32 161 (42) (161) (203)
    (by decide) (by decide) (by decide) (RRow27836part5) (by decide)
theorem RRow27836part3 : blocks chiPrefix (fun q => (q : Int)) 27836 27740 97 = (278 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27740 97 32 129 (75) (203) (278)
    (by decide) (by decide) (by decide) (RRow27836part4) (by decide)
theorem RRow27836part2 : blocks chiPrefix (fun q => (q : Int)) 27836 27772 65 = (422 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27772 65 32 97 (144) (278) (422)
    (by decide) (by decide) (by decide) (RRow27836part3) (by decide)
theorem RRow27836part1 : blocks chiPrefix (fun q => (q : Int)) 27836 27804 33 = (854 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27804 33 32 65 (432) (422) (854)
    (by decide) (by decide) (by decide) (RRow27836part2) (by decide)
theorem RRow27836part0 : blocks chiPrefix (fun q => (q : Int)) 27836 27836 1 = (30905 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 27836 27836 1 32 33 (30051) (854) (30905)
    (by decide) (by decide) (by decide) (RRow27836part1) (by decide)
theorem RRow27836 : checkR 27836 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow27836part0]
  decide
theorem ARow27836part10 : blocks rTable aTable 27836 27516 2320 = (11133 : Int) := by
  exact blocks_piece rTable aTable 27836 27516 2320 11 27837 (11133) (0) (11133)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 27836 27505 27837 (by decide)) (by decide)
theorem ARow27836part9 : blocks rTable aTable 27836 27548 633 = (5288 : Int) := by
  exact blocks_piece rTable aTable 27836 27548 633 32 2320 (-5845) (11133) (5288)
    (by decide) (by decide) (by decide) (ARow27836part10) (by decide)
theorem ARow27836part8 : blocks rTable aTable 27836 27580 367 = (4954 : Int) := by
  exact blocks_piece rTable aTable 27836 27580 367 32 633 (-334) (5288) (4954)
    (by decide) (by decide) (by decide) (ARow27836part9) (by decide)
theorem ARow27836part7 : blocks rTable aTable 27836 27612 258 = (4402 : Int) := by
  exact blocks_piece rTable aTable 27836 27612 258 32 367 (-552) (4954) (4402)
    (by decide) (by decide) (by decide) (ARow27836part8) (by decide)
theorem ARow27836part6 : blocks rTable aTable 27836 27644 199 = (3397 : Int) := by
  exact blocks_piece rTable aTable 27836 27644 199 32 258 (-1005) (4402) (3397)
    (by decide) (by decide) (by decide) (ARow27836part7) (by decide)
theorem ARow27836part5 : blocks rTable aTable 27836 27676 162 = (2889 : Int) := by
  exact blocks_piece rTable aTable 27836 27676 162 32 199 (-508) (3397) (2889)
    (by decide) (by decide) (by decide) (ARow27836part6) (by decide)
theorem ARow27836part4 : blocks rTable aTable 27836 27708 130 = (2443 : Int) := by
  exact blocks_piece rTable aTable 27836 27708 130 32 162 (-446) (2889) (2443)
    (by decide) (by decide) (by decide) (ARow27836part5) (by decide)
theorem ARow27836part3 : blocks rTable aTable 27836 27740 98 = (2186 : Int) := by
  exact blocks_piece rTable aTable 27836 27740 98 32 130 (-257) (2443) (2186)
    (by decide) (by decide) (by decide) (ARow27836part4) (by decide)
theorem ARow27836part2 : blocks rTable aTable 27836 27772 66 = (2125 : Int) := by
  exact blocks_piece rTable aTable 27836 27772 66 32 98 (-61) (2186) (2125)
    (by decide) (by decide) (by decide) (ARow27836part3) (by decide)
theorem ARow27836part1 : blocks rTable aTable 27836 27804 34 = (1639 : Int) := by
  exact blocks_piece rTable aTable 27836 27804 34 32 66 (-486) (2125) (1639)
    (by decide) (by decide) (by decide) (ARow27836part2) (by decide)
theorem ARow27836part0 : blocks rTable aTable 27836 27836 2 = (124 : Int) := by
  exact blocks_piece rTable aTable 27836 27836 2 32 34 (-1515) (1639) (124)
    (by decide) (by decide) (by decide) (ARow27836part1) (by decide)
theorem ARow27836 : checkA 27836 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (27836 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow27836part0]
  decide
theorem RRow26876part10 : blocks chiPrefix (fun q => (q : Int)) 26876 26556 3840 = (4 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26556 3840 6 26877 (4) (0) (4)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 26876 26550 26877 (by decide)) (by decide)
theorem RRow26876part9 : blocks chiPrefix (fun q => (q : Int)) 26876 26588 690 = (-11 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26588 690 32 3840 (-15) (4) (-11)
    (by decide) (by decide) (by decide) (RRow26876part10) (by decide)
theorem RRow26876part8 : blocks chiPrefix (fun q => (q : Int)) 26876 26620 379 = (-19 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26620 379 32 690 (-8) (-11) (-19)
    (by decide) (by decide) (by decide) (RRow26876part9) (by decide)
theorem RRow26876part7 : blocks chiPrefix (fun q => (q : Int)) 26876 26652 261 = (-124 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26652 261 32 379 (-105) (-19) (-124)
    (by decide) (by decide) (by decide) (RRow26876part8) (by decide)
theorem RRow26876part6 : blocks chiPrefix (fun q => (q : Int)) 26876 26684 200 = (111 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26684 200 32 261 (235) (-124) (111)
    (by decide) (by decide) (by decide) (RRow26876part7) (by decide)
theorem RRow26876part5 : blocks chiPrefix (fun q => (q : Int)) 26876 26716 161 = (145 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26716 161 32 200 (34) (111) (145)
    (by decide) (by decide) (by decide) (RRow26876part6) (by decide)
theorem RRow26876part4 : blocks chiPrefix (fun q => (q : Int)) 26876 26748 129 = (187 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26748 129 32 161 (42) (145) (187)
    (by decide) (by decide) (by decide) (RRow26876part5) (by decide)
theorem RRow26876part3 : blocks chiPrefix (fun q => (q : Int)) 26876 26780 97 = (257 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26780 97 32 129 (70) (187) (257)
    (by decide) (by decide) (by decide) (RRow26876part4) (by decide)
theorem RRow26876part2 : blocks chiPrefix (fun q => (q : Int)) 26876 26812 65 = (397 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26812 65 32 97 (140) (257) (397)
    (by decide) (by decide) (by decide) (RRow26876part3) (by decide)
theorem RRow26876part1 : blocks chiPrefix (fun q => (q : Int)) 26876 26844 33 = (814 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26844 33 32 65 (417) (397) (814)
    (by decide) (by decide) (by decide) (RRow26876part2) (by decide)
theorem RRow26876part0 : blocks chiPrefix (fun q => (q : Int)) 26876 26876 1 = (29830 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 26876 26876 1 32 33 (29016) (814) (29830)
    (by decide) (by decide) (by decide) (RRow26876part1) (by decide)
theorem RRow26876 : checkR 26876 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow26876part0]
  decide
theorem ARow26876part10 : blocks rTable aTable 26876 26556 4480 = (7477 : Int) := by
  exact blocks_piece rTable aTable 26876 26556 4480 5 26877 (7477) (0) (7477)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 26876 26551 26877 (by decide)) (by decide)
theorem ARow26876part9 : blocks rTable aTable 26876 26588 708 = (4985 : Int) := by
  exact blocks_piece rTable aTable 26876 26588 708 32 4480 (-2492) (7477) (4985)
    (by decide) (by decide) (by decide) (ARow26876part10) (by decide)
theorem ARow26876part8 : blocks rTable aTable 26876 26620 384 = (4903 : Int) := by
  exact blocks_piece rTable aTable 26876 26620 384 32 708 (-82) (4985) (4903)
    (by decide) (by decide) (by decide) (ARow26876part9) (by decide)
theorem ARow26876part7 : blocks rTable aTable 26876 26652 264 = (4392 : Int) := by
  exact blocks_piece rTable aTable 26876 26652 264 32 384 (-511) (4903) (4392)
    (by decide) (by decide) (by decide) (ARow26876part8) (by decide)
theorem ARow26876part6 : blocks rTable aTable 26876 26684 201 = (3305 : Int) := by
  exact blocks_piece rTable aTable 26876 26684 201 32 264 (-1087) (4392) (3305)
    (by decide) (by decide) (by decide) (ARow26876part7) (by decide)
theorem ARow26876part5 : blocks rTable aTable 26876 26716 162 = (2890 : Int) := by
  exact blocks_piece rTable aTable 26876 26716 162 32 201 (-415) (3305) (2890)
    (by decide) (by decide) (by decide) (ARow26876part6) (by decide)
theorem ARow26876part4 : blocks rTable aTable 26876 26748 130 = (2288 : Int) := by
  exact blocks_piece rTable aTable 26876 26748 130 32 162 (-602) (2890) (2288)
    (by decide) (by decide) (by decide) (ARow26876part5) (by decide)
theorem ARow26876part3 : blocks rTable aTable 26876 26780 98 = (2080 : Int) := by
  exact blocks_piece rTable aTable 26876 26780 98 32 130 (-208) (2288) (2080)
    (by decide) (by decide) (by decide) (ARow26876part4) (by decide)
theorem ARow26876part2 : blocks rTable aTable 26876 26812 66 = (2092 : Int) := by
  exact blocks_piece rTable aTable 26876 26812 66 32 98 (12) (2080) (2092)
    (by decide) (by decide) (by decide) (ARow26876part3) (by decide)
theorem ARow26876part1 : blocks rTable aTable 26876 26844 34 = (1510 : Int) := by
  exact blocks_piece rTable aTable 26876 26844 34 32 66 (-582) (2092) (1510)
    (by decide) (by decide) (by decide) (ARow26876part2) (by decide)
theorem ARow26876part0 : blocks rTable aTable 26876 26876 2 = (253 : Int) := by
  exact blocks_piece rTable aTable 26876 26876 2 32 34 (-1257) (1510) (253)
    (by decide) (by decide) (by decide) (ARow26876part1) (by decide)
theorem ARow26876 : checkA 26876 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (26876 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow26876part0]
  decide
theorem RRow25980part10 : blocks chiPrefix (fun q => (q : Int)) 25980 25660 12991 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25660 12991 1 25981 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 25980 25659 25981 (by decide)) (by decide)
theorem RRow25980part9 : blocks chiPrefix (fun q => (q : Int)) 25980 25692 765 = (-35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25692 765 32 12991 (-36) (1) (-35)
    (by decide) (by decide) (by decide) (RRow25980part10) (by decide)
theorem RRow25980part8 : blocks chiPrefix (fun q => (q : Int)) 25980 25724 394 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25724 394 32 765 (32) (-35) (-3)
    (by decide) (by decide) (by decide) (RRow25980part9) (by decide)
theorem RRow25980part7 : blocks chiPrefix (fun q => (q : Int)) 25980 25756 266 = (-3 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25756 266 32 394 (0) (-3) (-3)
    (by decide) (by decide) (by decide) (RRow25980part8) (by decide)
theorem RRow25980part6 : blocks chiPrefix (fun q => (q : Int)) 25980 25788 200 = (128 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25788 200 32 266 (131) (-3) (128)
    (by decide) (by decide) (by decide) (RRow25980part7) (by decide)
theorem RRow25980part5 : blocks chiPrefix (fun q => (q : Int)) 25980 25820 161 = (160 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25820 161 32 200 (32) (128) (160)
    (by decide) (by decide) (by decide) (RRow25980part6) (by decide)
theorem RRow25980part4 : blocks chiPrefix (fun q => (q : Int)) 25980 25852 129 = (199 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25852 129 32 161 (39) (160) (199)
    (by decide) (by decide) (by decide) (RRow25980part5) (by decide)
theorem RRow25980part3 : blocks chiPrefix (fun q => (q : Int)) 25980 25884 97 = (264 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25884 97 32 129 (65) (199) (264)
    (by decide) (by decide) (by decide) (RRow25980part4) (by decide)
theorem RRow25980part2 : blocks chiPrefix (fun q => (q : Int)) 25980 25916 65 = (399 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25916 65 32 97 (135) (264) (399)
    (by decide) (by decide) (by decide) (RRow25980part3) (by decide)
theorem RRow25980part1 : blocks chiPrefix (fun q => (q : Int)) 25980 25948 33 = (803 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25948 33 32 65 (404) (399) (803)
    (by decide) (by decide) (by decide) (RRow25980part2) (by decide)
theorem RRow25980part0 : blocks chiPrefix (fun q => (q : Int)) 25980 25980 1 = (28850 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25980 25980 1 32 33 (28047) (803) (28850)
    (by decide) (by decide) (by decide) (RRow25980part1) (by decide)
theorem RRow25980 : checkR 25980 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow25980part0]
  decide
theorem ARow25980part9 : blocks rTable aTable 25980 25692 788 = (5179 : Int) := by
  exact blocks_piece rTable aTable 25980 25692 788 32 25981 (5179) (0) (5179)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 25980 25660 25981 (by decide)) (by decide)
theorem ARow25980part8 : blocks rTable aTable 25980 25724 400 = (4746 : Int) := by
  exact blocks_piece rTable aTable 25980 25724 400 32 788 (-433) (5179) (4746)
    (by decide) (by decide) (by decide) (ARow25980part9) (by decide)
theorem ARow25980part7 : blocks rTable aTable 25980 25756 268 = (4272 : Int) := by
  exact blocks_piece rTable aTable 25980 25756 268 32 400 (-474) (4746) (4272)
    (by decide) (by decide) (by decide) (ARow25980part8) (by decide)
theorem ARow25980part6 : blocks rTable aTable 25980 25788 202 = (3317 : Int) := by
  exact blocks_piece rTable aTable 25980 25788 202 32 268 (-955) (4272) (3317)
    (by decide) (by decide) (by decide) (ARow25980part7) (by decide)
theorem ARow25980part5 : blocks rTable aTable 25980 25820 162 = (2929 : Int) := by
  exact blocks_piece rTable aTable 25980 25820 162 32 202 (-388) (3317) (2929)
    (by decide) (by decide) (by decide) (ARow25980part6) (by decide)
theorem ARow25980part4 : blocks rTable aTable 25980 25852 130 = (2317 : Int) := by
  exact blocks_piece rTable aTable 25980 25852 130 32 162 (-612) (2929) (2317)
    (by decide) (by decide) (by decide) (ARow25980part5) (by decide)
theorem ARow25980part3 : blocks rTable aTable 25980 25884 98 = (2141 : Int) := by
  exact blocks_piece rTable aTable 25980 25884 98 32 130 (-176) (2317) (2141)
    (by decide) (by decide) (by decide) (ARow25980part4) (by decide)
theorem ARow25980part2 : blocks rTable aTable 25980 25916 66 = (2087 : Int) := by
  exact blocks_piece rTable aTable 25980 25916 66 32 98 (-54) (2141) (2087)
    (by decide) (by decide) (by decide) (ARow25980part3) (by decide)
theorem ARow25980part1 : blocks rTable aTable 25980 25948 34 = (1420 : Int) := by
  exact blocks_piece rTable aTable 25980 25948 34 32 66 (-667) (2087) (1420)
    (by decide) (by decide) (by decide) (ARow25980part2) (by decide)
theorem ARow25980part0 : blocks rTable aTable 25980 25980 2 = (318 : Int) := by
  exact blocks_piece rTable aTable 25980 25980 2 32 34 (-1102) (1420) (318)
    (by decide) (by decide) (by decide) (ARow25980part1) (by decide)
theorem ARow25980 : checkA 25980 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (25980 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow25980part0]
  decide
theorem RRow25142part9 : blocks chiPrefix (fun q => (q : Int)) 25142 24854 867 = (5 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 24854 867 28 25143 (5) (0) (5)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 25142 24826 25143 (by decide)) (by decide)
theorem RRow25142part8 : blocks chiPrefix (fun q => (q : Int)) 25142 24886 413 = (-49 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 24886 413 32 867 (-54) (5) (-49)
    (by decide) (by decide) (by decide) (RRow25142part9) (by decide)
theorem RRow25142part7 : blocks chiPrefix (fun q => (q : Int)) 25142 24918 271 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 24918 271 32 413 (58) (-49) (9)
    (by decide) (by decide) (by decide) (RRow25142part8) (by decide)
theorem RRow25142part6 : blocks chiPrefix (fun q => (q : Int)) 25142 24950 202 = (9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 24950 202 32 271 (0) (9) (9)
    (by decide) (by decide) (by decide) (RRow25142part7) (by decide)
theorem RRow25142part5 : blocks chiPrefix (fun q => (q : Int)) 25142 24982 161 = (166 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 24982 161 32 202 (157) (9) (166)
    (by decide) (by decide) (by decide) (RRow25142part6) (by decide)
theorem RRow25142part4 : blocks chiPrefix (fun q => (q : Int)) 25142 25014 129 = (204 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 25014 129 32 161 (38) (166) (204)
    (by decide) (by decide) (by decide) (RRow25142part5) (by decide)
theorem RRow25142part3 : blocks chiPrefix (fun q => (q : Int)) 25142 25046 97 = (269 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 25046 97 32 129 (65) (204) (269)
    (by decide) (by decide) (by decide) (RRow25142part4) (by decide)
theorem RRow25142part2 : blocks chiPrefix (fun q => (q : Int)) 25142 25078 65 = (400 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 25078 65 32 97 (131) (269) (400)
    (by decide) (by decide) (by decide) (RRow25142part3) (by decide)
theorem RRow25142part1 : blocks chiPrefix (fun q => (q : Int)) 25142 25110 33 = (791 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 25110 33 32 65 (391) (400) (791)
    (by decide) (by decide) (by decide) (RRow25142part2) (by decide)
theorem RRow25142part0 : blocks chiPrefix (fun q => (q : Int)) 25142 25142 1 = (27932 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 25142 25142 1 32 33 (27141) (791) (27932)
    (by decide) (by decide) (by decide) (RRow25142part1) (by decide)
theorem RRow25142 : checkR 25142 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow25142part0]
  decide
theorem ARow25142part9 : blocks rTable aTable 25142 24854 898 = (6117 : Int) := by
  exact blocks_piece rTable aTable 25142 24854 898 27 25143 (6117) (0) (6117)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 25142 24827 25143 (by decide)) (by decide)
theorem ARow25142part8 : blocks rTable aTable 25142 24886 420 = (4437 : Int) := by
  exact blocks_piece rTable aTable 25142 24886 420 32 898 (-1680) (6117) (4437)
    (by decide) (by decide) (by decide) (ARow25142part9) (by decide)
theorem ARow25142part7 : blocks rTable aTable 25142 24918 274 = (4191 : Int) := by
  exact blocks_piece rTable aTable 25142 24918 274 32 420 (-246) (4437) (4191)
    (by decide) (by decide) (by decide) (ARow25142part8) (by decide)
theorem ARow25142part6 : blocks rTable aTable 25142 24950 203 = (3317 : Int) := by
  exact blocks_piece rTable aTable 25142 24950 203 32 274 (-874) (4191) (3317)
    (by decide) (by decide) (by decide) (ARow25142part7) (by decide)
theorem ARow25142part5 : blocks rTable aTable 25142 24982 162 = (2862 : Int) := by
  exact blocks_piece rTable aTable 25142 24982 162 32 203 (-455) (3317) (2862)
    (by decide) (by decide) (by decide) (ARow25142part6) (by decide)
theorem ARow25142part4 : blocks rTable aTable 25142 25014 130 = (2256 : Int) := by
  exact blocks_piece rTable aTable 25142 25014 130 32 162 (-606) (2862) (2256)
    (by decide) (by decide) (by decide) (ARow25142part5) (by decide)
theorem ARow25142part3 : blocks rTable aTable 25142 25046 98 = (2052 : Int) := by
  exact blocks_piece rTable aTable 25142 25046 98 32 130 (-204) (2256) (2052)
    (by decide) (by decide) (by decide) (ARow25142part4) (by decide)
theorem ARow25142part2 : blocks rTable aTable 25142 25078 66 = (2012 : Int) := by
  exact blocks_piece rTable aTable 25142 25078 66 32 98 (-40) (2052) (2012)
    (by decide) (by decide) (by decide) (ARow25142part3) (by decide)
theorem ARow25142part1 : blocks rTable aTable 25142 25110 34 = (1334 : Int) := by
  exact blocks_piece rTable aTable 25142 25110 34 32 66 (-678) (2012) (1334)
    (by decide) (by decide) (by decide) (ARow25142part2) (by decide)
theorem ARow25142part0 : blocks rTable aTable 25142 25142 2 = (374 : Int) := by
  exact blocks_piece rTable aTable 25142 25142 2 32 34 (-960) (1334) (374)
    (by decide) (by decide) (by decide) (ARow25142part1) (by decide)
theorem ARow25142 : checkA 25142 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (25142 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow25142part0]
  decide
theorem RRow24356part9 : blocks chiPrefix (fun q => (q : Int)) 24356 24068 1015 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24068 1015 23 24357 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 24356 24045 24357 (by decide)) (by decide)
theorem RRow24356part8 : blocks chiPrefix (fun q => (q : Int)) 24356 24100 435 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24100 435 32 1015 (1) (1) (2)
    (by decide) (by decide) (by decide) (RRow24356part9) (by decide)
theorem RRow24356part7 : blocks chiPrefix (fun q => (q : Int)) 24356 24132 277 = (-82 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24132 277 32 435 (-84) (2) (-82)
    (by decide) (by decide) (by decide) (RRow24356part8) (by decide)
theorem RRow24356part6 : blocks chiPrefix (fun q => (q : Int)) 24356 24164 203 = (8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24164 203 32 277 (90) (-82) (8)
    (by decide) (by decide) (by decide) (RRow24356part7) (by decide)
theorem RRow24356part5 : blocks chiPrefix (fun q => (q : Int)) 24356 24196 161 = (161 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24196 161 32 203 (153) (8) (161)
    (by decide) (by decide) (by decide) (RRow24356part6) (by decide)
theorem RRow24356part4 : blocks chiPrefix (fun q => (q : Int)) 24356 24228 129 = (197 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24228 129 32 161 (36) (161) (197)
    (by decide) (by decide) (by decide) (RRow24356part5) (by decide)
theorem RRow24356part3 : blocks chiPrefix (fun q => (q : Int)) 24356 24260 97 = (261 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24260 97 32 129 (64) (197) (261)
    (by decide) (by decide) (by decide) (RRow24356part4) (by decide)
theorem RRow24356part2 : blocks chiPrefix (fun q => (q : Int)) 24356 24292 65 = (387 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24292 65 32 97 (126) (261) (387)
    (by decide) (by decide) (by decide) (RRow24356part3) (by decide)
theorem RRow24356part1 : blocks chiPrefix (fun q => (q : Int)) 24356 24324 33 = (766 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24324 33 32 65 (379) (387) (766)
    (by decide) (by decide) (by decide) (RRow24356part2) (by decide)
theorem RRow24356part0 : blocks chiPrefix (fun q => (q : Int)) 24356 24356 1 = (27062 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 24356 24356 1 32 33 (26296) (766) (27062)
    (by decide) (by decide) (by decide) (RRow24356part1) (by decide)
theorem RRow24356 : checkR 24356 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow24356part0]
  decide
theorem ARow24356part9 : blocks rTable aTable 24356 24068 1059 = (6958 : Int) := by
  exact blocks_piece rTable aTable 24356 24068 1059 22 24357 (6958) (0) (6958)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 24356 24046 24357 (by decide)) (by decide)
theorem ARow24356part8 : blocks rTable aTable 24356 24100 443 = (4152 : Int) := by
  exact blocks_piece rTable aTable 24356 24100 443 32 1059 (-2806) (6958) (4152)
    (by decide) (by decide) (by decide) (ARow24356part9) (by decide)
theorem ARow24356part7 : blocks rTable aTable 24356 24132 280 = (4063 : Int) := by
  exact blocks_piece rTable aTable 24356 24132 280 32 443 (-89) (4152) (4063)
    (by decide) (by decide) (by decide) (ARow24356part8) (by decide)
theorem ARow24356part6 : blocks rTable aTable 24356 24164 205 = (3434 : Int) := by
  exact blocks_piece rTable aTable 24356 24164 205 32 280 (-629) (4063) (3434)
    (by decide) (by decide) (by decide) (ARow24356part7) (by decide)
theorem ARow24356part5 : blocks rTable aTable 24356 24196 162 = (2858 : Int) := by
  exact blocks_piece rTable aTable 24356 24196 162 32 205 (-576) (3434) (2858)
    (by decide) (by decide) (by decide) (ARow24356part6) (by decide)
theorem ARow24356part4 : blocks rTable aTable 24356 24228 130 = (2344 : Int) := by
  exact blocks_piece rTable aTable 24356 24228 130 32 162 (-514) (2858) (2344)
    (by decide) (by decide) (by decide) (ARow24356part5) (by decide)
theorem ARow24356part3 : blocks rTable aTable 24356 24260 98 = (2070 : Int) := by
  exact blocks_piece rTable aTable 24356 24260 98 32 130 (-274) (2344) (2070)
    (by decide) (by decide) (by decide) (ARow24356part4) (by decide)
theorem ARow24356part2 : blocks rTable aTable 24356 24292 66 = (1980 : Int) := by
  exact blocks_piece rTable aTable 24356 24292 66 32 98 (-90) (2070) (1980)
    (by decide) (by decide) (by decide) (ARow24356part3) (by decide)
theorem ARow24356part1 : blocks rTable aTable 24356 24324 34 = (1336 : Int) := by
  exact blocks_piece rTable aTable 24356 24324 34 32 66 (-644) (1980) (1336)
    (by decide) (by decide) (by decide) (ARow24356part2) (by decide)
theorem ARow24356part0 : blocks rTable aTable 24356 24356 2 = (400 : Int) := by
  exact blocks_piece rTable aTable 24356 24356 2 32 34 (-936) (1336) (400)
    (by decide) (by decide) (by decide) (ARow24356part1) (by decide)
theorem ARow24356 : checkA 24356 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (24356 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow24356part0]
  decide
theorem RHigh01single0 : (List.range' 17 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 45847 && true) = true
  simp only [RRow45847, Bool.true_and]
theorem RHigh01prefix0 : (List.range' 17 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh01single0
theorem RHigh01single1 : (List.range' 18 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 43300 && true) = true
  simp only [RRow43300, Bool.true_and]
theorem RHigh01prefix1 : (List.range' 17 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 1 1 RHigh01prefix0 RHigh01single1
theorem RHigh01single2 : (List.range' 19 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 41021 && true) = true
  simp only [RRow41021, Bool.true_and]
theorem RHigh01prefix2 : (List.range' 17 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 2 1 RHigh01prefix1 RHigh01single2
theorem RHigh01single3 : (List.range' 20 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 38970 && true) = true
  simp only [RRow38970, Bool.true_and]
theorem RHigh01prefix3 : (List.range' 17 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 3 1 RHigh01prefix2 RHigh01single3
theorem RHigh01single4 : (List.range' 21 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 37114 && true) = true
  simp only [RRow37114, Bool.true_and]
theorem RHigh01prefix4 : (List.range' 17 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 4 1 RHigh01prefix3 RHigh01single4
theorem RHigh01single5 : (List.range' 22 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 35427 && true) = true
  simp only [RRow35427, Bool.true_and]
theorem RHigh01prefix5 : (List.range' 17 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 5 1 RHigh01prefix4 RHigh01single5
theorem RHigh01single6 : (List.range' 23 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 33887 && true) = true
  simp only [RRow33887, Bool.true_and]
theorem RHigh01prefix6 : (List.range' 17 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 6 1 RHigh01prefix5 RHigh01single6
theorem RHigh01single7 : (List.range' 24 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 32475 && true) = true
  simp only [RRow32475, Bool.true_and]
theorem RHigh01prefix7 : (List.range' 17 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 7 1 RHigh01prefix6 RHigh01single7
theorem RHigh01single8 : (List.range' 25 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 31176 && true) = true
  simp only [RRow31176, Bool.true_and]
theorem RHigh01prefix8 : (List.range' 17 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 8 1 RHigh01prefix7 RHigh01single8
theorem RHigh01single9 : (List.range' 26 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 29977 && true) = true
  simp only [RRow29977, Bool.true_and]
theorem RHigh01prefix9 : (List.range' 17 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 9 1 RHigh01prefix8 RHigh01single9
theorem RHigh01single10 : (List.range' 27 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 28867 && true) = true
  simp only [RRow28867, Bool.true_and]
theorem RHigh01prefix10 : (List.range' 17 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 10 1 RHigh01prefix9 RHigh01single10
theorem RHigh01single11 : (List.range' 28 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 27836 && true) = true
  simp only [RRow27836, Bool.true_and]
theorem RHigh01prefix11 : (List.range' 17 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 11 1 RHigh01prefix10 RHigh01single11
theorem RHigh01single12 : (List.range' 29 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 26876 && true) = true
  simp only [RRow26876, Bool.true_and]
theorem RHigh01prefix12 : (List.range' 17 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 12 1 RHigh01prefix11 RHigh01single12
theorem RHigh01single13 : (List.range' 30 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 25980 && true) = true
  simp only [RRow25980, Bool.true_and]
theorem RHigh01prefix13 : (List.range' 17 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 13 1 RHigh01prefix12 RHigh01single13
theorem RHigh01single14 : (List.range' 31 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 25142 && true) = true
  simp only [RRow25142, Bool.true_and]
theorem RHigh01prefix14 : (List.range' 17 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 14 1 RHigh01prefix13 RHigh01single14
theorem RHigh01single15 : (List.range' 32 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 24356 && true) = true
  simp only [RRow24356, Bool.true_and]
theorem RHigh01prefix15 : (List.range' 17 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 17 15 1 RHigh01prefix14 RHigh01single15
theorem RHigh01 : (List.range' 17 16).all (fun k => checkR (limit/k)) = true := RHigh01prefix15
theorem AHigh01single0 : (List.range' 17 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 45847 && true) = true
  simp only [ARow45847, Bool.true_and]
theorem AHigh01prefix0 : (List.range' 17 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh01single0
theorem AHigh01single1 : (List.range' 18 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 43300 && true) = true
  simp only [ARow43300, Bool.true_and]
theorem AHigh01prefix1 : (List.range' 17 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 1 1 AHigh01prefix0 AHigh01single1
theorem AHigh01single2 : (List.range' 19 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 41021 && true) = true
  simp only [ARow41021, Bool.true_and]
theorem AHigh01prefix2 : (List.range' 17 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 2 1 AHigh01prefix1 AHigh01single2
theorem AHigh01single3 : (List.range' 20 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 38970 && true) = true
  simp only [ARow38970, Bool.true_and]
theorem AHigh01prefix3 : (List.range' 17 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 3 1 AHigh01prefix2 AHigh01single3
theorem AHigh01single4 : (List.range' 21 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 37114 && true) = true
  simp only [ARow37114, Bool.true_and]
theorem AHigh01prefix4 : (List.range' 17 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 4 1 AHigh01prefix3 AHigh01single4
theorem AHigh01single5 : (List.range' 22 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 35427 && true) = true
  simp only [ARow35427, Bool.true_and]
theorem AHigh01prefix5 : (List.range' 17 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 5 1 AHigh01prefix4 AHigh01single5
theorem AHigh01single6 : (List.range' 23 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 33887 && true) = true
  simp only [ARow33887, Bool.true_and]
theorem AHigh01prefix6 : (List.range' 17 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 6 1 AHigh01prefix5 AHigh01single6
theorem AHigh01single7 : (List.range' 24 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 32475 && true) = true
  simp only [ARow32475, Bool.true_and]
theorem AHigh01prefix7 : (List.range' 17 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 7 1 AHigh01prefix6 AHigh01single7
theorem AHigh01single8 : (List.range' 25 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 31176 && true) = true
  simp only [ARow31176, Bool.true_and]
theorem AHigh01prefix8 : (List.range' 17 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 8 1 AHigh01prefix7 AHigh01single8
theorem AHigh01single9 : (List.range' 26 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 29977 && true) = true
  simp only [ARow29977, Bool.true_and]
theorem AHigh01prefix9 : (List.range' 17 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 9 1 AHigh01prefix8 AHigh01single9
theorem AHigh01single10 : (List.range' 27 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 28867 && true) = true
  simp only [ARow28867, Bool.true_and]
theorem AHigh01prefix10 : (List.range' 17 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 10 1 AHigh01prefix9 AHigh01single10
theorem AHigh01single11 : (List.range' 28 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 27836 && true) = true
  simp only [ARow27836, Bool.true_and]
theorem AHigh01prefix11 : (List.range' 17 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 11 1 AHigh01prefix10 AHigh01single11
theorem AHigh01single12 : (List.range' 29 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 26876 && true) = true
  simp only [ARow26876, Bool.true_and]
theorem AHigh01prefix12 : (List.range' 17 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 12 1 AHigh01prefix11 AHigh01single12
theorem AHigh01single13 : (List.range' 30 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 25980 && true) = true
  simp only [ARow25980, Bool.true_and]
theorem AHigh01prefix13 : (List.range' 17 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 13 1 AHigh01prefix12 AHigh01single13
theorem AHigh01single14 : (List.range' 31 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 25142 && true) = true
  simp only [ARow25142, Bool.true_and]
theorem AHigh01prefix14 : (List.range' 17 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 14 1 AHigh01prefix13 AHigh01single14
theorem AHigh01single15 : (List.range' 32 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 24356 && true) = true
  simp only [ARow24356, Bool.true_and]
theorem AHigh01prefix15 : (List.range' 17 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 17 15 1 AHigh01prefix14 AHigh01single15
theorem AHigh01 : (List.range' 17 16).all (fun k => checkA (limit/k)) = true := AHigh01prefix15
end SunIdealNumeric

import IdealNumericParts
namespace SunIdealNumeric
theorem RRow992part1 : blocks chiPrefix (fun q => (q : Int)) 992 960 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 992 960 33 30 993 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 992 930 993 (by decide)) (by decide)
theorem RRow992part0 : blocks chiPrefix (fun q => (q : Int)) 992 992 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 992 992 1 32 33 (1070) (31) (1101)
    (by decide) (by decide) (by decide) (RRow992part1) (by decide)
theorem RRow992 : checkR 992 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow992part0]
  decide
theorem ARow992part1 : blocks rTable aTable 992 960 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 992 960 34 29 993 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 992 931 993 (by decide)) (by decide)
theorem ARow992part0 : blocks rTable aTable 992 992 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 992 992 2 32 34 (-118) (213) (95)
    (by decide) (by decide) (by decide) (ARow992part1) (by decide)
theorem ARow992 : checkA 992 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (992 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow992part0]
  decide
theorem RRow991part1 : blocks chiPrefix (fun q => (q : Int)) 991 959 34 = (1 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 991 959 34 29 992 (1) (0) (1)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 991 930 992 (by decide)) (by decide)
theorem RRow991part0 : blocks chiPrefix (fun q => (q : Int)) 991 991 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 991 991 1 32 34 (1100) (1) (1101)
    (by decide) (by decide) (by decide) (RRow991part1) (by decide)
theorem RRow991 : checkR 991 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow991part0]
  decide
theorem ARow991part1 : blocks rTable aTable 991 959 35 = (229 : Int) := by
  exact blocks_piece rTable aTable 991 959 35 28 992 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 991 931 992 (by decide)) (by decide)
theorem ARow991part0 : blocks rTable aTable 991 991 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 991 991 2 32 35 (-134) (229) (95)
    (by decide) (by decide) (by decide) (ARow991part1) (by decide)
theorem ARow991 : checkA 991 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (991 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow991part0]
  decide
theorem RRow990part1 : blocks chiPrefix (fun q => (q : Int)) 990 958 34 = (2 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 990 958 34 29 991 (2) (0) (2)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 990 929 991 (by decide)) (by decide)
theorem RRow990part0 : blocks chiPrefix (fun q => (q : Int)) 990 990 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 990 990 1 32 34 (1099) (2) (1101)
    (by decide) (by decide) (by decide) (RRow990part1) (by decide)
theorem RRow990 : checkR 990 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow990part0]
  decide
theorem ARow990part1 : blocks rTable aTable 990 958 35 = (229 : Int) := by
  exact blocks_piece rTable aTable 990 958 35 28 991 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 990 930 991 (by decide)) (by decide)
theorem ARow990part0 : blocks rTable aTable 990 990 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 990 990 2 32 35 (-134) (229) (95)
    (by decide) (by decide) (by decide) (ARow990part1) (by decide)
theorem ARow990 : checkA 990 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (990 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow990part0]
  decide
theorem RRow989part1 : blocks chiPrefix (fun q => (q : Int)) 989 957 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 989 957 33 29 990 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 989 928 990 (by decide)) (by decide)
theorem RRow989part0 : blocks chiPrefix (fun q => (q : Int)) 989 989 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 989 989 1 32 33 (1067) (34) (1101)
    (by decide) (by decide) (by decide) (RRow989part1) (by decide)
theorem RRow989 : checkR 989 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow989part0]
  decide
theorem ARow989part1 : blocks rTable aTable 989 957 35 = (229 : Int) := by
  exact blocks_piece rTable aTable 989 957 35 28 990 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 989 929 990 (by decide)) (by decide)
theorem ARow989part0 : blocks rTable aTable 989 989 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 989 989 2 32 35 (-134) (229) (95)
    (by decide) (by decide) (by decide) (ARow989part1) (by decide)
theorem ARow989 : checkA 989 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (989 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow989part0]
  decide
theorem RRow987part1 : blocks chiPrefix (fun q => (q : Int)) 987 955 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 987 955 33 29 988 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 987 926 988 (by decide)) (by decide)
theorem RRow987part0 : blocks chiPrefix (fun q => (q : Int)) 987 987 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 987 987 1 32 33 (1066) (35) (1101)
    (by decide) (by decide) (by decide) (RRow987part1) (by decide)
theorem RRow987 : checkR 987 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow987part0]
  decide
theorem ARow987part1 : blocks rTable aTable 987 955 35 = (229 : Int) := by
  exact blocks_piece rTable aTable 987 955 35 28 988 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 987 927 988 (by decide)) (by decide)
theorem ARow987part0 : blocks rTable aTable 987 987 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 987 987 2 32 35 (-134) (229) (95)
    (by decide) (by decide) (by decide) (ARow987part1) (by decide)
theorem ARow987 : checkA 987 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (987 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow987part0]
  decide
theorem RRow986part1 : blocks chiPrefix (fun q => (q : Int)) 986 954 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 986 954 33 29 987 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 986 925 987 (by decide)) (by decide)
theorem RRow986part0 : blocks chiPrefix (fun q => (q : Int)) 986 986 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 986 986 1 32 33 (1066) (35) (1101)
    (by decide) (by decide) (by decide) (RRow986part1) (by decide)
theorem RRow986 : checkR 986 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow986part0]
  decide
theorem ARow986part1 : blocks rTable aTable 986 954 35 = (229 : Int) := by
  exact blocks_piece rTable aTable 986 954 35 28 987 (229) (0) (229)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 986 926 987 (by decide)) (by decide)
theorem ARow986part0 : blocks rTable aTable 986 986 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 986 986 2 32 35 (-134) (229) (95)
    (by decide) (by decide) (by decide) (ARow986part1) (by decide)
theorem ARow986 : checkA 986 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (986 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow986part0]
  decide
theorem RRow985part1 : blocks chiPrefix (fun q => (q : Int)) 985 953 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 985 953 33 29 986 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 985 924 986 (by decide)) (by decide)
theorem RRow985part0 : blocks chiPrefix (fun q => (q : Int)) 985 985 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 985 985 1 32 33 (1065) (36) (1101)
    (by decide) (by decide) (by decide) (RRow985part1) (by decide)
theorem RRow985 : checkR 985 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow985part0]
  decide
theorem ARow985part1 : blocks rTable aTable 985 953 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 985 953 34 28 986 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 985 925 986 (by decide)) (by decide)
theorem ARow985part0 : blocks rTable aTable 985 985 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 985 985 2 32 34 (-118) (213) (95)
    (by decide) (by decide) (by decide) (ARow985part1) (by decide)
theorem ARow985 : checkA 985 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (985 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow985part0]
  decide
theorem RRow984part1 : blocks chiPrefix (fun q => (q : Int)) 984 952 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 984 952 33 29 985 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 984 923 985 (by decide)) (by decide)
theorem RRow984part0 : blocks chiPrefix (fun q => (q : Int)) 984 984 1 = (1101 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 984 984 1 32 33 (1065) (36) (1101)
    (by decide) (by decide) (by decide) (RRow984part1) (by decide)
theorem RRow984 : checkR 984 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow984part0]
  decide
theorem ARow984part1 : blocks rTable aTable 984 952 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 984 952 34 28 985 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 984 924 985 (by decide)) (by decide)
theorem ARow984part0 : blocks rTable aTable 984 984 2 = (95 : Int) := by
  exact blocks_piece rTable aTable 984 984 2 32 34 (-118) (213) (95)
    (by decide) (by decide) (by decide) (ARow984part1) (by decide)
theorem ARow984 : checkA 984 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (984 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow984part0]
  decide
theorem RRow982part1 : blocks chiPrefix (fun q => (q : Int)) 982 950 33 = (35 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 982 950 33 29 983 (35) (0) (35)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 982 921 983 (by decide)) (by decide)
theorem RRow982part0 : blocks chiPrefix (fun q => (q : Int)) 982 982 1 = (1097 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 982 982 1 32 33 (1062) (35) (1097)
    (by decide) (by decide) (by decide) (RRow982part1) (by decide)
theorem RRow982 : checkR 982 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow982part0]
  decide
theorem ARow982part1 : blocks rTable aTable 982 950 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 982 950 34 28 983 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 982 922 983 (by decide)) (by decide)
theorem ARow982part0 : blocks rTable aTable 982 982 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 982 982 2 32 34 (-122) (213) (91)
    (by decide) (by decide) (by decide) (ARow982part1) (by decide)
theorem ARow982 : checkA 982 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (982 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow982part0]
  decide
theorem RRow981part1 : blocks chiPrefix (fun q => (q : Int)) 981 949 33 = (34 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 981 949 33 29 982 (34) (0) (34)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 981 920 982 (by decide)) (by decide)
theorem RRow981part0 : blocks chiPrefix (fun q => (q : Int)) 981 981 1 = (1095 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 981 981 1 32 33 (1061) (34) (1095)
    (by decide) (by decide) (by decide) (RRow981part1) (by decide)
theorem RRow981 : checkR 981 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow981part0]
  decide
theorem ARow981part1 : blocks rTable aTable 981 949 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 981 949 34 28 982 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 981 921 982 (by decide)) (by decide)
theorem ARow981part0 : blocks rTable aTable 981 981 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 981 981 2 32 34 (-120) (213) (93)
    (by decide) (by decide) (by decide) (ARow981part1) (by decide)
theorem ARow981 : checkA 981 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (981 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow981part0]
  decide
theorem RRow980part1 : blocks chiPrefix (fun q => (q : Int)) 980 948 33 = (37 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 980 948 33 29 981 (37) (0) (37)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 980 919 981 (by decide)) (by decide)
theorem RRow980part0 : blocks chiPrefix (fun q => (q : Int)) 980 980 1 = (1095 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 980 980 1 32 33 (1058) (37) (1095)
    (by decide) (by decide) (by decide) (RRow980part1) (by decide)
theorem RRow980 : checkR 980 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow980part0]
  decide
theorem ARow980part1 : blocks rTable aTable 980 948 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 980 948 34 28 981 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 980 920 981 (by decide)) (by decide)
theorem ARow980part0 : blocks rTable aTable 980 980 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 980 980 2 32 34 (-120) (213) (93)
    (by decide) (by decide) (by decide) (ARow980part1) (by decide)
theorem ARow980 : checkA 980 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (980 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow980part0]
  decide
theorem RRow979part1 : blocks chiPrefix (fun q => (q : Int)) 979 947 33 = (36 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 979 947 33 29 980 (36) (0) (36)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 979 918 980 (by decide)) (by decide)
theorem RRow979part0 : blocks chiPrefix (fun q => (q : Int)) 979 979 1 = (1095 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 979 979 1 32 33 (1059) (36) (1095)
    (by decide) (by decide) (by decide) (RRow979part1) (by decide)
theorem RRow979 : checkR 979 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow979part0]
  decide
theorem ARow979part1 : blocks rTable aTable 979 947 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 979 947 34 28 980 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 979 919 980 (by decide)) (by decide)
theorem ARow979part0 : blocks rTable aTable 979 979 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 979 979 2 32 34 (-120) (213) (93)
    (by decide) (by decide) (by decide) (ARow979part1) (by decide)
theorem ARow979 : checkA 979 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (979 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow979part0]
  decide
theorem RRow977part1 : blocks chiPrefix (fun q => (q : Int)) 977 945 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 977 945 33 29 978 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 977 916 978 (by decide)) (by decide)
theorem RRow977part0 : blocks chiPrefix (fun q => (q : Int)) 977 977 1 = (1087 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 977 977 1 32 33 (1055) (32) (1087)
    (by decide) (by decide) (by decide) (RRow977part1) (by decide)
theorem RRow977 : checkR 977 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow977part0]
  decide
theorem ARow977part1 : blocks rTable aTable 977 945 34 = (213 : Int) := by
  exact blocks_piece rTable aTable 977 945 34 28 978 (213) (0) (213)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 977 917 978 (by decide)) (by decide)
theorem ARow977part0 : blocks rTable aTable 977 977 2 = (93 : Int) := by
  exact blocks_piece rTable aTable 977 977 2 32 34 (-120) (213) (93)
    (by decide) (by decide) (by decide) (ARow977part1) (by decide)
theorem ARow977 : checkA 977 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (977 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow977part0]
  decide
theorem RRow976part1 : blocks chiPrefix (fun q => (q : Int)) 976 944 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 976 944 33 29 977 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 976 915 977 (by decide)) (by decide)
theorem RRow976part0 : blocks chiPrefix (fun q => (q : Int)) 976 976 1 = (1085 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 976 976 1 32 33 (1054) (31) (1085)
    (by decide) (by decide) (by decide) (RRow976part1) (by decide)
theorem RRow976 : checkR 976 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow976part0]
  decide
theorem ARow976part1 : blocks rTable aTable 976 944 34 = (211 : Int) := by
  exact blocks_piece rTable aTable 976 944 34 28 977 (211) (0) (211)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 976 916 977 (by decide)) (by decide)
theorem ARow976part0 : blocks rTable aTable 976 976 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 976 976 2 32 34 (-120) (211) (91)
    (by decide) (by decide) (by decide) (ARow976part1) (by decide)
theorem ARow976 : checkA 976 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (976 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow976part0]
  decide
theorem RRow975part1 : blocks chiPrefix (fun q => (q : Int)) 975 943 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 975 943 33 29 976 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 975 914 976 (by decide)) (by decide)
theorem RRow975part0 : blocks chiPrefix (fun q => (q : Int)) 975 975 1 = (1085 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 975 975 1 32 33 (1053) (32) (1085)
    (by decide) (by decide) (by decide) (RRow975part1) (by decide)
theorem RRow975 : checkR 975 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow975part0]
  decide
theorem ARow975part1 : blocks rTable aTable 975 943 34 = (211 : Int) := by
  exact blocks_piece rTable aTable 975 943 34 28 976 (211) (0) (211)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 975 915 976 (by decide)) (by decide)
theorem ARow975part0 : blocks rTable aTable 975 975 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 975 975 2 32 34 (-120) (211) (91)
    (by decide) (by decide) (by decide) (ARow975part1) (by decide)
theorem ARow975 : checkA 975 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (975 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow975part0]
  decide
theorem RRow974part1 : blocks chiPrefix (fun q => (q : Int)) 974 942 33 = (32 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 974 942 33 29 975 (32) (0) (32)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 974 913 975 (by decide)) (by decide)
theorem RRow974part0 : blocks chiPrefix (fun q => (q : Int)) 974 974 1 = (1085 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 974 974 1 32 33 (1053) (32) (1085)
    (by decide) (by decide) (by decide) (RRow974part1) (by decide)
theorem RRow974 : checkR 974 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow974part0]
  decide
theorem ARow974part1 : blocks rTable aTable 974 942 34 = (211 : Int) := by
  exact blocks_piece rTable aTable 974 942 34 28 975 (211) (0) (211)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 974 914 975 (by decide)) (by decide)
theorem ARow974part0 : blocks rTable aTable 974 974 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 974 974 2 32 34 (-120) (211) (91)
    (by decide) (by decide) (by decide) (ARow974part1) (by decide)
theorem ARow974 : checkA 974 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (974 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow974part0]
  decide
theorem RHigh49single0 : (List.range' 785 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 992 && true) = true
  simp only [RRow992, Bool.true_and]
theorem RHigh49prefix0 : (List.range' 785 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh49single0
theorem RHigh49single1 : (List.range' 786 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 991 && true) = true
  simp only [RRow991, Bool.true_and]
theorem RHigh49prefix1 : (List.range' 785 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 1 1 RHigh49prefix0 RHigh49single1
theorem RHigh49single2 : (List.range' 787 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 990 && true) = true
  simp only [RRow990, Bool.true_and]
theorem RHigh49prefix2 : (List.range' 785 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 2 1 RHigh49prefix1 RHigh49single2
theorem RHigh49single3 : (List.range' 788 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 989 && true) = true
  simp only [RRow989, Bool.true_and]
theorem RHigh49prefix3 : (List.range' 785 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 3 1 RHigh49prefix2 RHigh49single3
theorem RHigh49single4 : (List.range' 789 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 987 && true) = true
  simp only [RRow987, Bool.true_and]
theorem RHigh49prefix4 : (List.range' 785 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 4 1 RHigh49prefix3 RHigh49single4
theorem RHigh49single5 : (List.range' 790 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 986 && true) = true
  simp only [RRow986, Bool.true_and]
theorem RHigh49prefix5 : (List.range' 785 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 5 1 RHigh49prefix4 RHigh49single5
theorem RHigh49single6 : (List.range' 791 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 985 && true) = true
  simp only [RRow985, Bool.true_and]
theorem RHigh49prefix6 : (List.range' 785 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 6 1 RHigh49prefix5 RHigh49single6
theorem RHigh49single7 : (List.range' 792 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 984 && true) = true
  simp only [RRow984, Bool.true_and]
theorem RHigh49prefix7 : (List.range' 785 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 7 1 RHigh49prefix6 RHigh49single7
theorem RHigh49single8 : (List.range' 793 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 982 && true) = true
  simp only [RRow982, Bool.true_and]
theorem RHigh49prefix8 : (List.range' 785 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 8 1 RHigh49prefix7 RHigh49single8
theorem RHigh49single9 : (List.range' 794 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 981 && true) = true
  simp only [RRow981, Bool.true_and]
theorem RHigh49prefix9 : (List.range' 785 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 9 1 RHigh49prefix8 RHigh49single9
theorem RHigh49single10 : (List.range' 795 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 980 && true) = true
  simp only [RRow980, Bool.true_and]
theorem RHigh49prefix10 : (List.range' 785 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 10 1 RHigh49prefix9 RHigh49single10
theorem RHigh49single11 : (List.range' 796 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 979 && true) = true
  simp only [RRow979, Bool.true_and]
theorem RHigh49prefix11 : (List.range' 785 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 11 1 RHigh49prefix10 RHigh49single11
theorem RHigh49single12 : (List.range' 797 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 977 && true) = true
  simp only [RRow977, Bool.true_and]
theorem RHigh49prefix12 : (List.range' 785 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 12 1 RHigh49prefix11 RHigh49single12
theorem RHigh49single13 : (List.range' 798 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 976 && true) = true
  simp only [RRow976, Bool.true_and]
theorem RHigh49prefix13 : (List.range' 785 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 13 1 RHigh49prefix12 RHigh49single13
theorem RHigh49single14 : (List.range' 799 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 975 && true) = true
  simp only [RRow975, Bool.true_and]
theorem RHigh49prefix14 : (List.range' 785 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 14 1 RHigh49prefix13 RHigh49single14
theorem RHigh49single15 : (List.range' 800 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 974 && true) = true
  simp only [RRow974, Bool.true_and]
theorem RHigh49prefix15 : (List.range' 785 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 785 15 1 RHigh49prefix14 RHigh49single15
theorem RHigh49 : (List.range' 785 16).all (fun k => checkR (limit/k)) = true := RHigh49prefix15
theorem AHigh49single0 : (List.range' 785 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 992 && true) = true
  simp only [ARow992, Bool.true_and]
theorem AHigh49prefix0 : (List.range' 785 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh49single0
theorem AHigh49single1 : (List.range' 786 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 991 && true) = true
  simp only [ARow991, Bool.true_and]
theorem AHigh49prefix1 : (List.range' 785 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 1 1 AHigh49prefix0 AHigh49single1
theorem AHigh49single2 : (List.range' 787 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 990 && true) = true
  simp only [ARow990, Bool.true_and]
theorem AHigh49prefix2 : (List.range' 785 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 2 1 AHigh49prefix1 AHigh49single2
theorem AHigh49single3 : (List.range' 788 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 989 && true) = true
  simp only [ARow989, Bool.true_and]
theorem AHigh49prefix3 : (List.range' 785 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 3 1 AHigh49prefix2 AHigh49single3
theorem AHigh49single4 : (List.range' 789 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 987 && true) = true
  simp only [ARow987, Bool.true_and]
theorem AHigh49prefix4 : (List.range' 785 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 4 1 AHigh49prefix3 AHigh49single4
theorem AHigh49single5 : (List.range' 790 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 986 && true) = true
  simp only [ARow986, Bool.true_and]
theorem AHigh49prefix5 : (List.range' 785 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 5 1 AHigh49prefix4 AHigh49single5
theorem AHigh49single6 : (List.range' 791 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 985 && true) = true
  simp only [ARow985, Bool.true_and]
theorem AHigh49prefix6 : (List.range' 785 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 6 1 AHigh49prefix5 AHigh49single6
theorem AHigh49single7 : (List.range' 792 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 984 && true) = true
  simp only [ARow984, Bool.true_and]
theorem AHigh49prefix7 : (List.range' 785 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 7 1 AHigh49prefix6 AHigh49single7
theorem AHigh49single8 : (List.range' 793 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 982 && true) = true
  simp only [ARow982, Bool.true_and]
theorem AHigh49prefix8 : (List.range' 785 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 8 1 AHigh49prefix7 AHigh49single8
theorem AHigh49single9 : (List.range' 794 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 981 && true) = true
  simp only [ARow981, Bool.true_and]
theorem AHigh49prefix9 : (List.range' 785 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 9 1 AHigh49prefix8 AHigh49single9
theorem AHigh49single10 : (List.range' 795 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 980 && true) = true
  simp only [ARow980, Bool.true_and]
theorem AHigh49prefix10 : (List.range' 785 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 10 1 AHigh49prefix9 AHigh49single10
theorem AHigh49single11 : (List.range' 796 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 979 && true) = true
  simp only [ARow979, Bool.true_and]
theorem AHigh49prefix11 : (List.range' 785 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 11 1 AHigh49prefix10 AHigh49single11
theorem AHigh49single12 : (List.range' 797 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 977 && true) = true
  simp only [ARow977, Bool.true_and]
theorem AHigh49prefix12 : (List.range' 785 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 12 1 AHigh49prefix11 AHigh49single12
theorem AHigh49single13 : (List.range' 798 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 976 && true) = true
  simp only [ARow976, Bool.true_and]
theorem AHigh49prefix13 : (List.range' 785 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 13 1 AHigh49prefix12 AHigh49single13
theorem AHigh49single14 : (List.range' 799 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 975 && true) = true
  simp only [ARow975, Bool.true_and]
theorem AHigh49prefix14 : (List.range' 785 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 14 1 AHigh49prefix13 AHigh49single14
theorem AHigh49single15 : (List.range' 800 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 974 && true) = true
  simp only [ARow974, Bool.true_and]
theorem AHigh49prefix15 : (List.range' 785 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 785 15 1 AHigh49prefix14 AHigh49single15
theorem AHigh49 : (List.range' 785 16).all (fun k => checkA (limit/k)) = true := AHigh49prefix15
end SunIdealNumeric

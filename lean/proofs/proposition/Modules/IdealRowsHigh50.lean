import IdealNumericParts
namespace SunIdealNumeric
theorem RRow973part1 : blocks chiPrefix (fun q => (q : Int)) 973 941 33 = (33 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 973 941 33 29 974 (33) (0) (33)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 973 912 974 (by decide)) (by decide)
theorem RRow973part0 : blocks chiPrefix (fun q => (q : Int)) 973 973 1 = (1085 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 973 973 1 32 33 (1052) (33) (1085)
    (by decide) (by decide) (by decide) (RRow973part1) (by decide)
theorem RRow973 : checkR 973 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow973part0]
  decide
theorem ARow973part1 : blocks rTable aTable 973 941 34 = (211 : Int) := by
  exact blocks_piece rTable aTable 973 941 34 28 974 (211) (0) (211)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 973 913 974 (by decide)) (by decide)
theorem ARow973part0 : blocks rTable aTable 973 973 2 = (91 : Int) := by
  exact blocks_piece rTable aTable 973 973 2 32 34 (-120) (211) (91)
    (by decide) (by decide) (by decide) (ARow973part1) (by decide)
theorem ARow973 : checkA 973 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (973 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow973part0]
  decide
theorem RRow971part1 : blocks chiPrefix (fun q => (q : Int)) 971 939 33 = (31 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 971 939 33 29 972 (31) (0) (31)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 971 910 972 (by decide)) (by decide)
theorem RRow971part0 : blocks chiPrefix (fun q => (q : Int)) 971 971 1 = (1079 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 971 971 1 32 33 (1048) (31) (1079)
    (by decide) (by decide) (by decide) (RRow971part1) (by decide)
theorem RRow971 : checkR 971 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow971part0]
  decide
theorem ARow971part1 : blocks rTable aTable 971 939 34 = (227 : Int) := by
  exact blocks_piece rTable aTable 971 939 34 28 972 (227) (0) (227)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 971 911 972 (by decide)) (by decide)
theorem ARow971part0 : blocks rTable aTable 971 971 2 = (85 : Int) := by
  exact blocks_piece rTable aTable 971 971 2 32 34 (-142) (227) (85)
    (by decide) (by decide) (by decide) (ARow971part1) (by decide)
theorem ARow971 : checkA 971 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (971 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow971part0]
  decide
theorem RRow970part1 : blocks chiPrefix (fun q => (q : Int)) 970 938 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 970 938 33 29 971 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 970 909 971 (by decide)) (by decide)
theorem RRow970part0 : blocks chiPrefix (fun q => (q : Int)) 970 970 1 = (1077 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 970 970 1 32 33 (1047) (30) (1077)
    (by decide) (by decide) (by decide) (RRow970part1) (by decide)
theorem RRow970 : checkR 970 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow970part0]
  decide
theorem ARow970part1 : blocks rTable aTable 970 938 34 = (225 : Int) := by
  exact blocks_piece rTable aTable 970 938 34 28 971 (225) (0) (225)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 970 910 971 (by decide)) (by decide)
theorem ARow970part0 : blocks rTable aTable 970 970 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 970 970 2 32 34 (-142) (225) (83)
    (by decide) (by decide) (by decide) (ARow970part1) (by decide)
theorem ARow970 : checkA 970 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (970 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow970part0]
  decide
theorem RRow969part1 : blocks chiPrefix (fun q => (q : Int)) 969 937 33 = (30 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 969 937 33 29 970 (30) (0) (30)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 969 908 970 (by decide)) (by decide)
theorem RRow969part0 : blocks chiPrefix (fun q => (q : Int)) 969 969 1 = (1077 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 969 969 1 32 33 (1047) (30) (1077)
    (by decide) (by decide) (by decide) (RRow969part1) (by decide)
theorem RRow969 : checkR 969 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow969part0]
  decide
theorem ARow969part1 : blocks rTable aTable 969 937 34 = (225 : Int) := by
  exact blocks_piece rTable aTable 969 937 34 28 970 (225) (0) (225)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 969 909 970 (by decide)) (by decide)
theorem ARow969part0 : blocks rTable aTable 969 969 2 = (83 : Int) := by
  exact blocks_piece rTable aTable 969 969 2 32 34 (-142) (225) (83)
    (by decide) (by decide) (by decide) (ARow969part1) (by decide)
theorem ARow969 : checkA 969 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (969 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow969part0]
  decide
theorem RRow968part1 : blocks chiPrefix (fun q => (q : Int)) 968 936 33 = (26 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 968 936 33 29 969 (26) (0) (26)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 968 907 969 (by decide)) (by decide)
theorem RRow968part0 : blocks chiPrefix (fun q => (q : Int)) 968 968 1 = (1069 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 968 968 1 32 33 (1043) (26) (1069)
    (by decide) (by decide) (by decide) (RRow968part1) (by decide)
theorem RRow968 : checkR 968 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow968part0]
  decide
theorem ARow968part1 : blocks rTable aTable 968 936 34 = (241 : Int) := by
  exact blocks_piece rTable aTable 968 936 34 28 969 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 968 908 969 (by decide)) (by decide)
theorem ARow968part0 : blocks rTable aTable 968 968 2 = (75 : Int) := by
  exact blocks_piece rTable aTable 968 968 2 32 34 (-166) (241) (75)
    (by decide) (by decide) (by decide) (ARow968part1) (by decide)
theorem ARow968 : checkA 968 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (968 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow968part0]
  decide
theorem RRow967part1 : blocks chiPrefix (fun q => (q : Int)) 967 935 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 967 935 33 29 968 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 967 906 968 (by decide)) (by decide)
theorem RRow967part0 : blocks chiPrefix (fun q => (q : Int)) 967 967 1 = (1066 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 967 967 1 32 33 (1041) (25) (1066)
    (by decide) (by decide) (by decide) (RRow967part1) (by decide)
theorem RRow967 : checkR 967 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow967part0]
  decide
theorem ARow967part1 : blocks rTable aTable 967 935 34 = (241 : Int) := by
  exact blocks_piece rTable aTable 967 935 34 28 968 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 967 907 968 (by decide)) (by decide)
theorem ARow967part0 : blocks rTable aTable 967 967 2 = (72 : Int) := by
  exact blocks_piece rTable aTable 967 967 2 32 34 (-169) (241) (72)
    (by decide) (by decide) (by decide) (ARow967part1) (by decide)
theorem ARow967 : checkA 967 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (967 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow967part0]
  decide
theorem RRow965part1 : blocks chiPrefix (fun q => (q : Int)) 965 933 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 965 933 33 29 966 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 965 904 966 (by decide)) (by decide)
theorem RRow965part0 : blocks chiPrefix (fun q => (q : Int)) 965 965 1 = (1066 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 965 965 1 32 33 (1041) (25) (1066)
    (by decide) (by decide) (by decide) (RRow965part1) (by decide)
theorem RRow965 : checkR 965 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow965part0]
  decide
theorem ARow965part1 : blocks rTable aTable 965 933 34 = (241 : Int) := by
  exact blocks_piece rTable aTable 965 933 34 28 966 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 965 905 966 (by decide)) (by decide)
theorem ARow965part0 : blocks rTable aTable 965 965 2 = (72 : Int) := by
  exact blocks_piece rTable aTable 965 965 2 32 34 (-169) (241) (72)
    (by decide) (by decide) (by decide) (ARow965part1) (by decide)
theorem ARow965 : checkA 965 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (965 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow965part0]
  decide
theorem RRow964part1 : blocks chiPrefix (fun q => (q : Int)) 964 932 33 = (25 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 964 932 33 29 965 (25) (0) (25)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 964 903 965 (by decide)) (by decide)
theorem RRow964part0 : blocks chiPrefix (fun q => (q : Int)) 964 964 1 = (1066 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 964 964 1 32 33 (1041) (25) (1066)
    (by decide) (by decide) (by decide) (RRow964part1) (by decide)
theorem RRow964 : checkR 964 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow964part0]
  decide
theorem ARow964part1 : blocks rTable aTable 964 932 34 = (241 : Int) := by
  exact blocks_piece rTable aTable 964 932 34 28 965 (241) (0) (241)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 964 904 965 (by decide)) (by decide)
theorem ARow964part0 : blocks rTable aTable 964 964 2 = (72 : Int) := by
  exact blocks_piece rTable aTable 964 964 2 32 34 (-169) (241) (72)
    (by decide) (by decide) (by decide) (ARow964part1) (by decide)
theorem ARow964 : checkA 964 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (964 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow964part0]
  decide
theorem RRow963part1 : blocks chiPrefix (fun q => (q : Int)) 963 931 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 963 931 33 29 964 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 963 902 964 (by decide)) (by decide)
theorem RRow963part0 : blocks chiPrefix (fun q => (q : Int)) 963 963 1 = (1064 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 963 963 1 32 33 (1040) (24) (1064)
    (by decide) (by decide) (by decide) (RRow963part1) (by decide)
theorem RRow963 : checkR 963 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow963part0]
  decide
theorem ARow963part1 : blocks rTable aTable 963 931 34 = (239 : Int) := by
  exact blocks_piece rTable aTable 963 931 34 28 964 (239) (0) (239)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 963 903 964 (by decide)) (by decide)
theorem ARow963part0 : blocks rTable aTable 963 963 2 = (70 : Int) := by
  exact blocks_piece rTable aTable 963 963 2 32 34 (-169) (239) (70)
    (by decide) (by decide) (by decide) (ARow963part1) (by decide)
theorem ARow963 : checkA 963 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (963 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow963part0]
  decide
theorem RRow962part1 : blocks chiPrefix (fun q => (q : Int)) 962 930 33 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 962 930 33 29 963 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 962 901 963 (by decide)) (by decide)
theorem RRow962part0 : blocks chiPrefix (fun q => (q : Int)) 962 962 1 = (1058 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 962 962 1 32 33 (1037) (21) (1058)
    (by decide) (by decide) (by decide) (RRow962part1) (by decide)
theorem RRow962 : checkR 962 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow962part0]
  decide
theorem ARow962part1 : blocks rTable aTable 962 930 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 962 930 34 28 963 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 962 902 963 (by decide)) (by decide)
theorem ARow962part0 : blocks rTable aTable 962 962 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 962 962 2 32 34 (-171) (235) (64)
    (by decide) (by decide) (by decide) (ARow962part1) (by decide)
theorem ARow962 : checkA 962 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (962 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow962part0]
  decide
theorem RRow961part1 : blocks chiPrefix (fun q => (q : Int)) 961 929 33 = (21 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 961 929 33 29 962 (21) (0) (21)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 961 900 962 (by decide)) (by decide)
theorem RRow961part0 : blocks chiPrefix (fun q => (q : Int)) 961 961 1 = (1058 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 961 961 1 32 33 (1037) (21) (1058)
    (by decide) (by decide) (by decide) (RRow961part1) (by decide)
theorem RRow961 : checkR 961 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow961part0]
  decide
theorem ARow961part1 : blocks rTable aTable 961 929 34 = (235 : Int) := by
  exact blocks_piece rTable aTable 961 929 34 28 962 (235) (0) (235)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 961 901 962 (by decide)) (by decide)
theorem ARow961part0 : blocks rTable aTable 961 961 2 = (64 : Int) := by
  exact blocks_piece rTable aTable 961 961 2 32 34 (-171) (235) (64)
    (by decide) (by decide) (by decide) (ARow961part1) (by decide)
theorem ARow961 : checkA 961 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (961 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow961part0]
  decide
theorem RRow959part1 : blocks chiPrefix (fun q => (q : Int)) 959 927 34 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 959 927 34 28 960 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 959 899 960 (by decide)) (by decide)
theorem RRow959part0 : blocks chiPrefix (fun q => (q : Int)) 959 959 1 = (1057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 959 959 1 32 34 (1066) (-9) (1057)
    (by decide) (by decide) (by decide) (RRow959part1) (by decide)
theorem RRow959 : checkR 959 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow959part0]
  decide
theorem ARow959part1 : blocks rTable aTable 959 927 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 959 927 35 27 960 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 959 900 960 (by decide)) (by decide)
theorem ARow959part0 : blocks rTable aTable 959 959 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 959 959 2 32 35 (-187) (250) (63)
    (by decide) (by decide) (by decide) (ARow959part1) (by decide)
theorem ARow959 : checkA 959 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (959 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow959part0]
  decide
theorem RRow958part1 : blocks chiPrefix (fun q => (q : Int)) 958 926 34 = (-9 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 958 926 34 28 959 (-9) (0) (-9)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 958 898 959 (by decide)) (by decide)
theorem RRow958part0 : blocks chiPrefix (fun q => (q : Int)) 958 958 1 = (1057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 958 958 1 32 34 (1066) (-9) (1057)
    (by decide) (by decide) (by decide) (RRow958part1) (by decide)
theorem RRow958 : checkR 958 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow958part0]
  decide
theorem ARow958part1 : blocks rTable aTable 958 926 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 958 926 35 27 959 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 958 899 959 (by decide)) (by decide)
theorem ARow958part0 : blocks rTable aTable 958 958 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 958 958 2 32 35 (-187) (250) (63)
    (by decide) (by decide) (by decide) (ARow958part1) (by decide)
theorem ARow958 : checkA 958 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (958 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow958part0]
  decide
theorem RRow957part1 : blocks chiPrefix (fun q => (q : Int)) 957 925 34 = (-8 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 957 925 34 28 958 (-8) (0) (-8)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 957 897 958 (by decide)) (by decide)
theorem RRow957part0 : blocks chiPrefix (fun q => (q : Int)) 957 957 1 = (1057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 957 957 1 32 34 (1065) (-8) (1057)
    (by decide) (by decide) (by decide) (RRow957part1) (by decide)
theorem RRow957 : checkR 957 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow957part0]
  decide
theorem ARow957part1 : blocks rTable aTable 957 925 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 957 925 35 27 958 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 957 898 958 (by decide)) (by decide)
theorem ARow957part0 : blocks rTable aTable 957 957 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 957 957 2 32 35 (-187) (250) (63)
    (by decide) (by decide) (by decide) (ARow957part1) (by decide)
theorem ARow957 : checkA 957 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (957 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow957part0]
  decide
theorem RRow956part1 : blocks chiPrefix (fun q => (q : Int)) 956 924 33 = (23 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 956 924 33 28 957 (23) (0) (23)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 956 896 957 (by decide)) (by decide)
theorem RRow956part0 : blocks chiPrefix (fun q => (q : Int)) 956 956 1 = (1057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 956 956 1 32 33 (1034) (23) (1057)
    (by decide) (by decide) (by decide) (RRow956part1) (by decide)
theorem RRow956 : checkR 956 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow956part0]
  decide
theorem ARow956part1 : blocks rTable aTable 956 924 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 956 924 35 27 957 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 956 897 957 (by decide)) (by decide)
theorem ARow956part0 : blocks rTable aTable 956 956 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 956 956 2 32 35 (-187) (250) (63)
    (by decide) (by decide) (by decide) (ARow956part1) (by decide)
theorem ARow956 : checkA 956 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (956 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow956part0]
  decide
theorem RRow955part1 : blocks chiPrefix (fun q => (q : Int)) 955 923 33 = (24 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 955 923 33 28 956 (24) (0) (24)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 955 895 956 (by decide)) (by decide)
theorem RRow955part0 : blocks chiPrefix (fun q => (q : Int)) 955 955 1 = (1057 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 955 955 1 32 33 (1033) (24) (1057)
    (by decide) (by decide) (by decide) (RRow955part1) (by decide)
theorem RRow955 : checkR 955 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow955part0]
  decide
theorem ARow955part1 : blocks rTable aTable 955 923 35 = (250 : Int) := by
  exact blocks_piece rTable aTable 955 923 35 27 956 (250) (0) (250)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 955 896 956 (by decide)) (by decide)
theorem ARow955part0 : blocks rTable aTable 955 955 2 = (63 : Int) := by
  exact blocks_piece rTable aTable 955 955 2 32 35 (-187) (250) (63)
    (by decide) (by decide) (by decide) (ARow955part1) (by decide)
theorem ARow955 : checkA 955 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (955 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow955part0]
  decide
theorem RHigh50single0 : (List.range' 801 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 973 && true) = true
  simp only [RRow973, Bool.true_and]
theorem RHigh50prefix0 : (List.range' 801 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh50single0
theorem RHigh50single1 : (List.range' 802 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 971 && true) = true
  simp only [RRow971, Bool.true_and]
theorem RHigh50prefix1 : (List.range' 801 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 1 1 RHigh50prefix0 RHigh50single1
theorem RHigh50single2 : (List.range' 803 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 970 && true) = true
  simp only [RRow970, Bool.true_and]
theorem RHigh50prefix2 : (List.range' 801 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 2 1 RHigh50prefix1 RHigh50single2
theorem RHigh50single3 : (List.range' 804 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 969 && true) = true
  simp only [RRow969, Bool.true_and]
theorem RHigh50prefix3 : (List.range' 801 4).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 3 1 RHigh50prefix2 RHigh50single3
theorem RHigh50single4 : (List.range' 805 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 968 && true) = true
  simp only [RRow968, Bool.true_and]
theorem RHigh50prefix4 : (List.range' 801 5).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 4 1 RHigh50prefix3 RHigh50single4
theorem RHigh50single5 : (List.range' 806 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 967 && true) = true
  simp only [RRow967, Bool.true_and]
theorem RHigh50prefix5 : (List.range' 801 6).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 5 1 RHigh50prefix4 RHigh50single5
theorem RHigh50single6 : (List.range' 807 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 965 && true) = true
  simp only [RRow965, Bool.true_and]
theorem RHigh50prefix6 : (List.range' 801 7).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 6 1 RHigh50prefix5 RHigh50single6
theorem RHigh50single7 : (List.range' 808 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 964 && true) = true
  simp only [RRow964, Bool.true_and]
theorem RHigh50prefix7 : (List.range' 801 8).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 7 1 RHigh50prefix6 RHigh50single7
theorem RHigh50single8 : (List.range' 809 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 963 && true) = true
  simp only [RRow963, Bool.true_and]
theorem RHigh50prefix8 : (List.range' 801 9).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 8 1 RHigh50prefix7 RHigh50single8
theorem RHigh50single9 : (List.range' 810 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 962 && true) = true
  simp only [RRow962, Bool.true_and]
theorem RHigh50prefix9 : (List.range' 801 10).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 9 1 RHigh50prefix8 RHigh50single9
theorem RHigh50single10 : (List.range' 811 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 961 && true) = true
  simp only [RRow961, Bool.true_and]
theorem RHigh50prefix10 : (List.range' 801 11).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 10 1 RHigh50prefix9 RHigh50single10
theorem RHigh50single11 : (List.range' 812 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 959 && true) = true
  simp only [RRow959, Bool.true_and]
theorem RHigh50prefix11 : (List.range' 801 12).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 11 1 RHigh50prefix10 RHigh50single11
theorem RHigh50single12 : (List.range' 813 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 958 && true) = true
  simp only [RRow958, Bool.true_and]
theorem RHigh50prefix12 : (List.range' 801 13).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 12 1 RHigh50prefix11 RHigh50single12
theorem RHigh50single13 : (List.range' 814 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 957 && true) = true
  simp only [RRow957, Bool.true_and]
theorem RHigh50prefix13 : (List.range' 801 14).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 13 1 RHigh50prefix12 RHigh50single13
theorem RHigh50single14 : (List.range' 815 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 956 && true) = true
  simp only [RRow956, Bool.true_and]
theorem RHigh50prefix14 : (List.range' 801 15).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 14 1 RHigh50prefix13 RHigh50single14
theorem RHigh50single15 : (List.range' 816 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 955 && true) = true
  simp only [RRow955, Bool.true_and]
theorem RHigh50prefix15 : (List.range' 801 16).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 801 15 1 RHigh50prefix14 RHigh50single15
theorem RHigh50 : (List.range' 801 16).all (fun k => checkR (limit/k)) = true := RHigh50prefix15
theorem AHigh50single0 : (List.range' 801 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 973 && true) = true
  simp only [ARow973, Bool.true_and]
theorem AHigh50prefix0 : (List.range' 801 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh50single0
theorem AHigh50single1 : (List.range' 802 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 971 && true) = true
  simp only [ARow971, Bool.true_and]
theorem AHigh50prefix1 : (List.range' 801 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 1 1 AHigh50prefix0 AHigh50single1
theorem AHigh50single2 : (List.range' 803 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 970 && true) = true
  simp only [ARow970, Bool.true_and]
theorem AHigh50prefix2 : (List.range' 801 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 2 1 AHigh50prefix1 AHigh50single2
theorem AHigh50single3 : (List.range' 804 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 969 && true) = true
  simp only [ARow969, Bool.true_and]
theorem AHigh50prefix3 : (List.range' 801 4).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 3 1 AHigh50prefix2 AHigh50single3
theorem AHigh50single4 : (List.range' 805 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 968 && true) = true
  simp only [ARow968, Bool.true_and]
theorem AHigh50prefix4 : (List.range' 801 5).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 4 1 AHigh50prefix3 AHigh50single4
theorem AHigh50single5 : (List.range' 806 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 967 && true) = true
  simp only [ARow967, Bool.true_and]
theorem AHigh50prefix5 : (List.range' 801 6).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 5 1 AHigh50prefix4 AHigh50single5
theorem AHigh50single6 : (List.range' 807 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 965 && true) = true
  simp only [ARow965, Bool.true_and]
theorem AHigh50prefix6 : (List.range' 801 7).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 6 1 AHigh50prefix5 AHigh50single6
theorem AHigh50single7 : (List.range' 808 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 964 && true) = true
  simp only [ARow964, Bool.true_and]
theorem AHigh50prefix7 : (List.range' 801 8).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 7 1 AHigh50prefix6 AHigh50single7
theorem AHigh50single8 : (List.range' 809 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 963 && true) = true
  simp only [ARow963, Bool.true_and]
theorem AHigh50prefix8 : (List.range' 801 9).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 8 1 AHigh50prefix7 AHigh50single8
theorem AHigh50single9 : (List.range' 810 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 962 && true) = true
  simp only [ARow962, Bool.true_and]
theorem AHigh50prefix9 : (List.range' 801 10).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 9 1 AHigh50prefix8 AHigh50single9
theorem AHigh50single10 : (List.range' 811 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 961 && true) = true
  simp only [ARow961, Bool.true_and]
theorem AHigh50prefix10 : (List.range' 801 11).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 10 1 AHigh50prefix9 AHigh50single10
theorem AHigh50single11 : (List.range' 812 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 959 && true) = true
  simp only [ARow959, Bool.true_and]
theorem AHigh50prefix11 : (List.range' 801 12).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 11 1 AHigh50prefix10 AHigh50single11
theorem AHigh50single12 : (List.range' 813 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 958 && true) = true
  simp only [ARow958, Bool.true_and]
theorem AHigh50prefix12 : (List.range' 801 13).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 12 1 AHigh50prefix11 AHigh50single12
theorem AHigh50single13 : (List.range' 814 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 957 && true) = true
  simp only [ARow957, Bool.true_and]
theorem AHigh50prefix13 : (List.range' 801 14).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 13 1 AHigh50prefix12 AHigh50single13
theorem AHigh50single14 : (List.range' 815 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 956 && true) = true
  simp only [ARow956, Bool.true_and]
theorem AHigh50prefix14 : (List.range' 801 15).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 14 1 AHigh50prefix13 AHigh50single14
theorem AHigh50single15 : (List.range' 816 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 955 && true) = true
  simp only [ARow955, Bool.true_and]
theorem AHigh50prefix15 : (List.range' 801 16).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 801 15 1 AHigh50prefix14 AHigh50single15
theorem AHigh50 : (List.range' 801 16).all (fun k => checkA (limit/k)) = true := AHigh50prefix15
end SunIdealNumeric

import IdealNumericParts
import IdealRowsLow27
namespace SunIdealNumeric
theorem RRow884part1 : blocks chiPrefix (fun q => (q : Int)) 884 852 33 = (27 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 884 852 33 26 885 (27) (0) (27)
    (by decide) (by decide) (by decide) (blocks_stop chiPrefix (fun q => (q : Int)) 884 826 885 (by decide)) (by decide)
theorem RRow884part0 : blocks chiPrefix (fun q => (q : Int)) 884 884 1 = (982 : Int) := by
  exact blocks_piece chiPrefix (fun q => (q : Int)) 884 884 1 32 33 (955) (27) (982)
    (by decide) (by decide) (by decide) (RRow884part1) (by decide)
theorem RRow884 : checkR 884 = true := by
  unfold checkR
  apply decide_eq_true
  unfold Rcalc
  rw [RRow884part0]
  decide
theorem ARow884part1 : blocks rTable aTable 884 852 35 = (248 : Int) := by
  exact blocks_piece rTable aTable 884 852 35 25 885 (248) (0) (248)
    (by decide) (by decide) (by decide) (blocks_stop rTable aTable 884 827 885 (by decide)) (by decide)
theorem ARow884part0 : blocks rTable aTable 884 884 2 = (44 : Int) := by
  exact blocks_piece rTable aTable 884 884 2 32 35 (-204) (248) (44)
    (by decide) (by decide) (by decide) (ARow884part1) (by decide)
theorem ARow884 : checkA 884 = true := by
  unfold checkA
  rw [ite_eq_right (by decide : (884 : Nat) ≠ 0)]
  apply decide_eq_true
  rw [ARow884part0]
  decide
theorem RHigh55single0 : (List.range' 881 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 884 && true) = true
  simp only [RRow884, Bool.true_and]
theorem RHigh55prefix0 : (List.range' 881 1).all (fun k => checkR (limit/k)) = true := by
  exact RHigh55single0
theorem RHigh55single1 : (List.range' 882 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 883 && true) = true
  simp only [RRow883, Bool.true_and]
theorem RHigh55prefix1 : (List.range' 881 2).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 881 1 1 RHigh55prefix0 RHigh55single1
theorem RHigh55single2 : (List.range' 883 1).all (fun k => checkR (limit/k)) = true := by
  change (checkR 882 && true) = true
  simp only [RRow882, Bool.true_and]
theorem RHigh55prefix2 : (List.range' 881 3).all (fun k => checkR (limit/k)) = true := by
  exact range_all_combine (fun k => checkR (limit/k)) 881 2 1 RHigh55prefix1 RHigh55single2
theorem RHigh55 : (List.range' 881 3).all (fun k => checkR (limit/k)) = true := RHigh55prefix2
theorem AHigh55single0 : (List.range' 881 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 884 && true) = true
  simp only [ARow884, Bool.true_and]
theorem AHigh55prefix0 : (List.range' 881 1).all (fun k => checkA (limit/k)) = true := by
  exact AHigh55single0
theorem AHigh55single1 : (List.range' 882 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 883 && true) = true
  simp only [ARow883, Bool.true_and]
theorem AHigh55prefix1 : (List.range' 881 2).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 881 1 1 AHigh55prefix0 AHigh55single1
theorem AHigh55single2 : (List.range' 883 1).all (fun k => checkA (limit/k)) = true := by
  change (checkA 882 && true) = true
  simp only [ARow882, Bool.true_and]
theorem AHigh55prefix2 : (List.range' 881 3).all (fun k => checkA (limit/k)) = true := by
  exact range_all_combine (fun k => checkA (limit/k)) 881 2 1 AHigh55prefix1 AHigh55single2
theorem AHigh55 : (List.range' 881 3).all (fun k => checkA (limit/k)) = true := AHigh55prefix2
end SunIdealNumeric

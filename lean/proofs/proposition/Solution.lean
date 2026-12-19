import Target
import IdealStructuralSmall

theorem SunIdeal.counterexample_value : (∑ n ∈ Finset.Icc 1 779411, SunIdeal.coeff n) = 0 := by
  rw [SunIdeal.weighted_sum]
  have hN : SunIdeal.Domain 779411 := Or.inr ⟨1, by decide, by decide⟩
  have hhalf : SunIdeal.Domain (779411/2) := Or.inr ⟨2, by decide, by decide⟩
  rw [← SunIdeal.numeric_a_correct _ hN, ← SunIdeal.numeric_a_correct _ hhalf]
  decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hh := h (779411 : ℝ) (by norm_num)
  have hfloor : ⌊(779411 : ℝ)⌋₊ = 779411 := by norm_num
  rw [hfloor] at hh
  change 0 < (∑ n ∈ Finset.Icc 1 779411, SunIdeal.coeff n) at hh
  rw [SunIdeal.counterexample_value] at hh
  exact (lt_irrefl 0) hh

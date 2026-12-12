import Mathlib

def wishpool_target_prop : Prop :=
  ∀ x : ℝ, (132 : ℝ) ≤ x →
    (0 : ℤ) <
      Finset.sum (Finset.Icc (1 : ℕ) ⌊x⌋₊) (fun n =>
        (-1 : ℤ) ^ n * Finset.prod n.primeFactors (fun p =>
          let e := n.factorization p
          if p = 2 then
            (-1 : ℤ) ^ e
          else if p % 8 = 1 ∨ p % 8 = 3 then
            (-1 : ℤ) ^ e * ((e : ℤ) + 1)
          else if e % 2 = 0 then
            (-1 : ℤ) ^ (e / 2)
          else
            0))

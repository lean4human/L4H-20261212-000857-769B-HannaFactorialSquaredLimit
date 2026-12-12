import Mathlib

def wishpool_target_prop : Prop :=
  ∃ a : ℕ → ℤ,
    a 0 = 1 ∧ a 1 = 1 ∧
    (∀ n : ℕ, 2 ≤ n →
      (a n : ℚ) = (n : ℚ) *
        ((a (n - 1) : ℚ) +
          Finset.sum (Finset.Icc 1 (n - 2)) (fun k =>
            ((k : ℚ) * ((k : ℚ) + 2) / ((k : ℚ) + 1)) *
              (a (k + 1) : ℚ) * (a (n - k - 1) : ℚ)))) ∧
    ∃ L : ℝ,
      L ≠ 0 ∧
        Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (Nat.factorial n : ℝ) ^ 2)
          Filter.atTop (nhds L)

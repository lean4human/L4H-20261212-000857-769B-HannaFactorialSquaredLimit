import Target
import HannaBase
import HannaBound
import HannaLimit

open Hanna

/-- In the normalized recurrence the terms away from the endpoints
    are nonnegative, so keeping only the first term gives a lower bound. -/
theorem Hanna.step_lower (n : ℕ) (hn : 3 ≤ n) :
    (1 - 1 / ((n : ℝ) * (n - 1))) * b (n-1) ≤ b n := by
  rw [b_recur n hn]
  apply le_add_of_nonneg_right
  apply Finset.sum_nonneg
  intro j hj
  have hj₂ : (2:ℝ) ≤ j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  have hj₀ : (0:ℝ) < j := by linarith
  have h : 0 ≤ (j:ℝ) - 1 / j := by
    rw [sub_nonneg, div_le_iff₀ hj₀]
    nlinarith
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) h)
    (b_nonneg _)) (b_nonneg _)) (sq_nonneg _)

theorem Hanna.step_upper (n : ℕ) (hn : 31 ≤ n)
    (hb : ∀ j, 2 ≤ j → j < n → b j ≤ 1) :
    b n ≤ b (n-1) + 10 / ((n:ℝ) * (n-1)) := by
  rw [b_recur n (by omega)]
  apply add_le_add _ (rem_upper b n hn
    (fun j hj hjn => ⟨b_nonneg j, hb j hj hjn⟩) b_two)
  have h : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have h₀ : 0 ≤ (n:ℝ) - 1 := sub_nonneg.mpr h
  apply mul_le_of_le_one_left (b_nonneg _)
  exact sub_le_self _ (by positivity)

theorem wishpool_solution : wishpool_target_prop := by
  obtain ⟨L, hL, ht⟩ := Hanna.convergence b b_two step_lower b_small step_upper
  exact ⟨a, a_zero, a_one, a_rec, L, by linarith, ht⟩

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Hanna

/- Store u n = a n / n at positive indices. In each convolution term
   the factor k+1 in a (k+1) then cancels its denominator. -/
private def nextTerm (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n < 2 then 1 else
    (n - 1) * f (n - 1) +
    ∑ k ∈ Finset.Icc 1 (n - 2),
      k * (k + 2) * f (k + 1) * ((n - k - 1) * f (n - k - 1))

private theorem nextTerm_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, f i = g i) :
    nextTerm f n = nextTerm g n := by
  unfold nextTerm
  split
  · rfl
  rw [h (n - 1) (by omega)]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  rw [h (k+1) (by omega), h (n-k-1) (by omega)]

private noncomputable def u (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive := fun _ => ℕ) n
    (fun t prev => nextTerm (fun i => if hi : i < t then prev i hi else 0) t)

private theorem u_step (n : ℕ) : u n = nextTerm u n := by
  rw [u, Nat.strongRecOn_eq]
  apply nextTerm_congr
  intro i hi
  simp only [dite_eq_left hi]
  rfl

noncomputable def a (n : ℕ) : ℤ := if n = 0 then 1 else ↑(n * u n)

noncomputable def b (n : ℕ) : ℝ := (a n : ℝ) / (Nat.factorial n : ℝ) ^ 2

theorem a_zero : a 0 = 1 := by simp [a]

theorem a_one : a 1 = 1 := by
  rw [a, u_step 1]
  norm_num [nextTerm]

private theorem a_posIndex (n : ℕ) (hn : 0 < n) : a n = ↑(n * u n) :=
  ite_eq_right (by omega)

theorem a_rec (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℚ) = (n : ℚ) *
      ((a (n - 1) : ℚ) +
        Finset.sum (Finset.Icc 1 (n - 2)) (fun k =>
          ((k : ℚ) * ((k : ℚ) + 2) / ((k : ℚ) + 1)) *
            (a (k + 1) : ℚ) * (a (n - k - 1) : ℚ))) := by
  rw [a_posIndex _ (by omega : 0 < n), u_step n, nextTerm,
    ite_eq_right (by omega : ¬ n < 2), a_posIndex _ (by omega : 0 < n-1)]
  push_cast
  congr 2
  refine Finset.sum_congr rfl ?_
  intro k hk
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  rw [a_posIndex _ (by omega : 0 < k+1), a_posIndex _ (by omega : 0 < n-k-1)]
  push_cast
  have hpos : (k : ℚ) + 1 ≠ 0 := by positivity
  field_simp

theorem b_nonneg (n : ℕ) : 0 ≤ b n := by
  have h : 0 ≤ a n := by unfold a; split <;> positivity
  unfold b
  positivity

theorem b_two : b 2 = 1/2 := by
  have h : a 2 = 2 := by
    rw [a_posIndex _ (by decide : 0 < 2), u_step 2, nextTerm]
    norm_num [u_step 1, nextTerm]
  norm_num [b, h, Nat.factorial]

/- A certificate for the initial interval. The kernel checks each proposed
   value against the recursion and verifies the bound after clearing 5(n!)². -/
private def sample (n : ℕ) : ℕ :=
  ([1,
    1,
    1,
    5,
    61,
    1284,
    40398,
    1760695,
    101335549,
    7445123168,
    680341611962,
    75726108576282,
    10090417107916146,
    1586280842447449368,
    290567856713736493980,
    61354032531280389865995,
    14794552383734891960639197,
    4040686447741327654755296904,
    1240928423825715031701546797730,
    425760988193662561234756407956790,
    162253549574955318390075256631067750,
    68322343950137944919935589332474342968,
    31638566244127683583891273365405406868580,
    16043053350694464705048084406478296298735718,
    8872901869902379530896011594584728666979870066,
    5333182939462925456483414923887052459734119567584,
    3472224860670656919980283747890509689736456105387012,
    2441173009790951994459805026444080661980127568827709364,
    1848100722014054665022323803835294683922567510818164284100,
    1502601512046762996435601075008943763998539634262796411874800,
    1308840055883633974854288569891414272754281292365719221246276280] : List ℕ)[n]?.getD 0

private theorem sample_check : ∀ i : Fin 31,
    sample i = nextTerm sample i ∧
    (2 ≤ i.val → 5 * (i.val * sample i) ≤ 3 * i.val.factorial ^ 2) := by
  decide +kernel

private theorem sample_exact (n : ℕ) (hn : n ≤ 30) : u n = sample n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [u_step]
    exact (nextTerm_congr (fun i hi => ih i hi (by omega))).trans
      (sample_check ⟨n, by omega⟩).1.symm

theorem b_small (n : ℕ) (hn : 2 ≤ n) (hlt : n ≤ 30) : b n ≤ 3/5 := by
  have hnat : 5 * (n * sample n) ≤ 3 * n.factorial ^ 2 :=
    (sample_check ⟨n, by omega⟩).2 hn
  have hreal : (5 : ℝ) * ((n : ℝ) * sample n) ≤ 3 * (n.factorial : ℝ) ^ 2 := by
    exact_mod_cast hnat
  rw [b, a_posIndex _ (by omega : 0 < n), sample_exact n hlt]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by norm_num), mul_comm _ (5 : ℝ)]
  exact hreal

private noncomputable def term (n j : ℕ) : ℝ :=
  (n : ℝ) * ((j : ℝ) - 1 / (j : ℝ)) * b j * b (n-j) / (n.choose j : ℝ)^2

private theorem a_real (n : ℕ) (hn : 2 ≤ n) :
    (a n : ℝ) = (n : ℝ) *
      ((a (n - 1) : ℝ) + ∑ k ∈ Finset.Icc 1 (n - 2),
          ((k : ℝ) * ((k : ℝ) + 2) / ((k : ℝ) + 1)) *
            (a (k + 1) : ℝ) * (a (n - k - 1) : ℝ)) := by
  have h := congrArg (fun t : ℚ => (t : ℝ)) (a_rec n hn)
  push_cast at h
  exact h

private theorem term_eq (n j : ℕ) (hj : j ≤ n) :
    term n j =
      (n : ℝ) * (((j : ℝ) - 1 / (j : ℝ)) * (a j : ℝ) * (a (n-j) : ℝ)) /
        (n.factorial : ℝ)^2 := by
  have hfac : (n.choose j : ℝ) * j.factorial * (n-j).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  unfold term b
  rw [← hfac, mul_pow, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem b_raw (n : ℕ) (hn : 3 ≤ n) :
    b n = b (n - 1) / n + ∑ j ∈ Finset.Icc 2 (n - 1), term n j := by
  conv_lhs =>
    rw [b, a_real n (by omega), mul_add, add_div, Finset.mul_sum]
    rhs
    rw [div_eq_mul_inv, Finset.sum_mul]
  congr 1
  · have hfac : n.factorial = n * (n - 1).factorial := by
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ n)] using Nat.factorial_succ (n-1)
    rw [hfac, Nat.cast_mul, b]
    have hpos : (0 : ℝ) < n := by positivity
    field_simp
  · refine Finset.sum_bij' (fun k _ => k+1) (fun j _ => j-1)
      (by intro k hk; simp only [Finset.mem_Icc] at *; omega)
      (by intro j hj; simp only [Finset.mem_Icc] at *; omega)
      (by intro k _; omega) (by intro j hj; simp only [Finset.mem_Icc] at *; omega) ?_
    intro k hk
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    have hc : (k : ℝ) * (k + 2) / (k + 1) = ((k : ℝ) + 1) - 1 / (k + 1) := by
      field_simp
      ring
    rw [← div_eq_mul_inv, term_eq _ _ (by omega), Nat.cast_add, Nat.cast_one, hc,
      show n - (k+1) = n-k-1 by omega]

theorem b_recur (n : ℕ) (hn : 3 ≤ n) :
    b n = (1 - 1 / ((n : ℝ) * (n - 1))) * b (n - 1) +
      ∑ j ∈ Finset.Icc 2 (n - 2),
        (n : ℝ) * ((j : ℝ) - 1 / (j : ℝ)) * b j * b (n-j) / (n.choose j : ℝ)^2 := by
  have hsplit : (∑ j ∈ Finset.Icc 2 (n-1), term n j) =
      (∑ j ∈ Finset.Icc 2 (n-2), term n j) + term n (n-1) := by
    simpa only [show n-2+1 = n-1 by omega] using
      Finset.sum_Icc_succ_top (by omega : 2 ≤ n-2+1) (term n)
  have hchoose : n.choose (n-1) = n := by
    rw [Nat.choose_symm (by omega : 1 ≤ n), Nat.choose_one_right]
  have hb : b 1 = 1 := by norm_num [b, a_one]
  rw [b_raw n hn, hsplit, add_comm (∑ j ∈ Finset.Icc 2 (n-2), term n j), ← add_assoc]
  apply congrArg (fun t => t + ∑ j ∈ Finset.Icc 2 (n-2), term n j)
  rw [term, hchoose, show n - (n-1) = 1 by omega, hb,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hpos : (0 : ℝ) < n := by positivity
  have hsub : (0 : ℝ) < (n : ℝ) - 1 := by
    exact sub_pos.mpr (by exact_mod_cast (by omega : 1 < n))
  field_simp
  ring

end Hanna

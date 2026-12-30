-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

noncomputable section

namespace Torus.Tail

private def lastTailTerm (n : ℕ) : ℝ :=
  ((n : ℝ) + 241) ^ 4 * (73 / 100 : ℝ) ^ (n + 239)

private theorem lastTailTerm_nonneg (n : ℕ) :
    0 ≤ lastTailTerm n := by
  unfold lastTailTerm
  positivity

private theorem lastTailTerm_succ_le (n : ℕ) :
    lastTailTerm (n + 1) ≤ lastTailTerm n * (3 / 4 : ℝ) := by
  have hn : 0 ≤ (n : ℝ) := by positivity
  have hlin : ((n + 1 : ℕ) : ℝ) + 241 ≤
      (201 / 200 : ℝ) * ((n : ℝ) + 241) := by
    push_cast
    linarith
  have hratio : (201 / 200 : ℝ) ^ 4 * (73 / 100) ≤ 3 / 4 := by
    norm_num
  calc
    lastTailTerm (n + 1)
        ≤ ((201 / 200 : ℝ) * ((n : ℝ) + 241)) ^ 4 *
            (73 / 100 : ℝ) ^ (n + 1 + 239) := by
          unfold lastTailTerm
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) hlin 4) (by positivity)
    _ = lastTailTerm n * ((201 / 200 : ℝ) ^ 4 * (73 / 100)) := by
          unfold lastTailTerm
          rw [Nat.add_right_comm n 1 239,
            pow_succ (73 / 100 : ℝ) (n + 239), mul_pow]
          ring
    _ ≤ lastTailTerm n * (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hratio (lastTailTerm_nonneg n)

private theorem lastTailPower_lt :
    (73 / 100 : ℝ) ^ 239 < 1 / 10 ^ 32 := by
  have h7 : (73 / 100 : ℝ) ^ 7 ≤ 1 / 9 := by
    norm_num
  calc
    (73 / 100 : ℝ) ^ 239
        = ((73 / 100 : ℝ) ^ 7) ^ 34 * (73 / 100) := by
          rw [show (239 : ℕ) = 7 * 34 + 1 by rfl, pow_succ, pow_mul]
    _ ≤ (1 / 9 : ℝ) ^ 34 * (73 / 100) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by norm_num) h7 34) (by norm_num)
    _ < 1 / 10 ^ 32 := by norm_num

private theorem lastTailTerm_zero_le :
    lastTailTerm 0 ≤ (241 : ℝ) ^ 4 * (1 / 10 ^ 32) := by
  unfold lastTailTerm
  rw [Nat.cast_zero, zero_add, Nat.zero_add]
  exact mul_le_mul_of_nonneg_left lastTailPower_lt.le (by positivity)

private theorem lastTailTerm_le_geometric (n : ℕ) :
    lastTailTerm n ≤
      ((241 : ℝ) ^ 4 * (1 / 10 ^ 32)) * (3 / 4 : ℝ) ^ n := by
  induction n with
  | zero =>
      rw [pow_zero, mul_one]
      exact lastTailTerm_zero_le
  | succ n ih =>
      calc
        lastTailTerm (n + 1)
            ≤ lastTailTerm n * (3 / 4 : ℝ) :=
              lastTailTerm_succ_le n
        _ ≤ (((241 : ℝ) ^ 4 * (1 / 10 ^ 32)) * (3 / 4 : ℝ) ^ n) *
              (3 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = ((241 : ℝ) ^ 4 * (1 / 10 ^ 32)) * (3 / 4 : ℝ) ^ (n + 1) := by
              rw [pow_succ (3 / 4 : ℝ) n, mul_assoc]

theorem last_tail_sum_lt :
    100000 * (∑' n : ℕ,
      ((n : ℝ) + 241) ^ 4 * (73 / 100 : ℝ) ^ (n + 239)) <
      (10 : ℝ) ^ (-14 : ℤ) := by
  let a : ℝ := 241 ^ 4 * (1 / 10 ^ 32)
  have hg : HasSum (fun n : ℕ => a * (3 / 4 : ℝ) ^ n)
      (a * (1 - (3 / 4 : ℝ))⁻¹) :=
    (hasSum_geometric_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)).mul_left a
  have hle : ∀ n : ℕ, lastTailTerm n ≤ a * (3 / 4 : ℝ) ^ n :=
    lastTailTerm_le_geometric
  have hs : Summable lastTailTerm :=
    Summable.of_nonneg_of_le lastTailTerm_nonneg hle hg.summable
  have hsum : (∑' n : ℕ, lastTailTerm n) ≤ a * (1 - (3 / 4 : ℝ))⁻¹ :=
    (hs.tsum_le_tsum hle hg.summable).trans hg.tsum_eq.le
  change 100000 * (∑' n : ℕ, lastTailTerm n) < (10 : ℝ) ^ (-14 : ℤ)
  calc
    100000 * (∑' n : ℕ, lastTailTerm n)
        ≤ 100000 * (a * (1 - (3 / 4 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ < (10 : ℝ) ^ (-14 : ℤ) := by norm_num [a]

end Torus.Tail

end

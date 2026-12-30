-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ColdTail
public import Torus.ShellStationary

@[expose] public section
noncomputable section
namespace Torus.Cold

open Finset
open Torus.Bernstein.Paper (Row)
open Torus.Bernstein.Paper (K e denom left certificate finite_identity certificate_pos)


/-!
# The common lower-range slope in Part IV.2

The finite certificate and the remainder bound use the same positive
normalization. The error carries a factor D, so the argument works
on the closed intervals without dividing by the squared distance.
-/

variable {q z : ℝ}

theorem E_four (w x y z : ℝ) :
    E ![w,x,y,z] = w*x + w*y + w*z + x*y + x*z + y*z := by
  rw [E, Fin.sum_univ_four,
    show Ioi (0 : I4) = {1,2,3} by decide, show Ioi (1 : I4) = {2,3} by decide,
    show Ioi (2 : I4) = {3} by decide, show Ioi (3 : I4) = ∅ by decide]
  norm_num
  ring

theorem E_row (r : Row) (z : ℝ) : E (row r z) + 3/4 = e r z * denom r z / 4 := by
  cases r <;> rw [row] <;> simp only [row1, row2, row3, E_four, e, denom] <;> ring

theorem scale_W (hq : 0 < q) (r : Row) (z : ℝ) :
    scale q * W q (row r z) = K r (q^2) z + (q^2)^2 * tail q r z := by
  rw [tail, mul_div_cancel₀ _ (by positivity : (q^2)^2 ≠ 0)]
  ring

private theorem scaled_gap (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row) (z : ℝ) :
    4 * (1-q^2)^2 * scale q * gap q (row r z) =
    (1-q^2)^2 * (4 * (scale q * W q (row r z) - scale q * W q target) -
      4 * e r z * denom r z * (scale q * W q target - scale q * W q other)) -
      2 * (q^2)^2 * e r z * denom r z * (scale q * W q target) := by
  have ht : 0 < 1-q^2 := by linarith [(t_bounds hq h1).2]
  rw [gap, slope, E_row]
  field_simp
  ring

/-- An exact equality between the product gap and the finite certificate
with its analytic correction. -/
theorem gap_identity (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row) (z : ℝ) :
    4 * (1-q^2)^2 * scale q * gap q (row r z) =
      (q^2)^2 * (denom r z * (certificate r (q^2) z + 1) / 10^14 + err q r z) := by
  rw [scaled_gap hq h1, ← target_one .second (by simp), ← other_zero, scale_W hq,
    scale_W hq, scale_W hq, err]
  linear_combination -(1 / 10^14) * finite_identity r (q^2) z

/-- Common positive coefficient in the lower bounds for all three rows. -/
def coeff (q : ℝ) : ℝ :=
  (q^2)^2 * (1 / 10^14 - 100000 * budget) / (4 * (1-q^2)^2 * scale q)

theorem coeff_pos (hq : 0 < q) (h1 : q ≤ 17/20) : 0 < coeff q := by
  have ht : 0 < 1-q^2 := by linarith [(t_bounds hq h1).2]
  have hn := scale_pos hq (q_lt_one h1)
  have hm := sub_pos.mpr budget_lt
  exact div_pos (mul_pos (by positivity) hm) (by positivity)

/-- Uniform quadratic lower bound on the first two rows and uniform
positive lower bound on the third. -/
private theorem comparison (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row)
    (hz : z ∈ Set.Icc (left r : ℝ) 2) :
    coeff q * denom r z ≤ gap q (row r z) ∧
    (0 < denom r z → coeff q * denom r z < gap q (row r z)) := by
  have ht := t_bounds hq h1
  have ht' : 0 < 1-q^2 := by linarith [ht.2]
  have hn := scale_pos hq (q_lt_one h1)
  have hz' : z ∈ Set.Icc (-2 : ℝ) 2 :=
    ⟨le_trans (by cases r <;> norm_num [left]) hz.1, hz.2⟩
  have hb := err_bound hq h1 r (fun hr => W_stationary hq (q_lt_one h1) r hr) hz'
  have hc := certificate_pos r ⟨ht.1.le, ht.2⟩ hz
  have hd := denom_nonneg r z
  have hpos : 0 < 4 * (1-q^2)^2 * scale q := by positivity
  simp only [coeff, div_mul_eq_mul_div, div_le_iff₀ hpos, div_lt_iff₀ hpos,
    mul_comm (gap q _) (4 * (1-q^2)^2 * scale q), gap_identity hq h1,
    mul_assoc ((q^2)^2) (1 / 10^14 - 100000 * budget)]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [(abs_le.mp hb).1, mul_nonneg hd hc.le]
  · intro hd'
    apply mul_lt_mul_of_pos_left _ (by positivity : 0 < (q^2)^2)
    linarith only [(abs_le.mp hb).1, mul_pos hd' hc]

theorem row_bound (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row)
    (hz : z ∈ Set.Icc (left r : ℝ) 2) :
    coeff q * denom r z ≤ gap q (row r z) := (comparison hq h1 r hz).1

theorem row1_strict (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2)
    (hne : z ≠ 1) : coeff q * (1-z)^2 < gap q (row1 z) := by
  rw [sub_sq_comm]
  exact (comparison hq h1 .first (z := z) (by simpa [left] using hz)).2
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem row2_strict (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (1:ℝ) 2)
    (hne : z ≠ 1) : coeff q * (1-z)^2 < gap q (row2 z) := by
  rw [sub_sq_comm]
  exact (comparison hq h1 .second (z := z) (by simpa [left] using hz)).2
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))

theorem row3_margin (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    coeff q < gap q (row3 z) := by
  simpa only [row, denom, mul_one] using
    (comparison hq h1 .third (z := z) (by simpa [left] using hz)).2 zero_lt_one

theorem row1_bound (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    coeff q * (1-z)^2 ≤ gap q (row1 z) := by
  rw [sub_sq_comm]
  exact row_bound hq h1 .first (by simpa [left] using hz)

theorem row2_bound (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (1:ℝ) 2) :
    coeff q * (1-z)^2 ≤ gap q (row2 z) := by
  rw [sub_sq_comm]
  exact row_bound hq h1 .second (by simpa [left] using hz)

theorem row3_bound (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    coeff q ≤ gap q (row3 z) := by
  simpa only [row, denom, mul_one] using
    row_bound hq h1 .third (z := z) (by simpa [left] using hz)

theorem row3_strict (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    0 < gap q (row3 z) := (coeff_pos hq h1).trans_le (row3_bound hq h1 hz)

theorem row1_divided (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2)
    (hne : z ≠ 1) : 0 < coeff q ∧ coeff q ≤ gap q (row1 z) / (1-z)^2 :=
  ⟨coeff_pos hq h1, (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))).mpr
    (row1_bound hq h1 hz)⟩

theorem row2_divided (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (1:ℝ) 2)
    (hne : z ≠ 1) : 0 < coeff q ∧ coeff q ≤ gap q (row2 z) / (1-z)^2 :=
  ⟨coeff_pos hq h1, (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))).mpr
    (row2_bound hq h1 hz)⟩

private theorem row_sharp (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row) (hr : r ≠ .third)
    (hz : z ∈ Set.Icc (left r : ℝ) 2) :
    0 ≤ gap q (row r z) ∧ (gap q (row r z) = 0 ↔ z = 1) := by
  have hb := row_bound hq h1 r hz
  have hp := coeff_pos hq h1
  refine ⟨(mul_nonneg hp.le (denom_nonneg r z)).trans hb, ⟨fun h => ?_, ?_⟩⟩
  · by_contra hn
    have hd : denom r z = (z-1)^2 := by cases r <;> simp_all [denom]
    rw [hd] at hb
    exact (lt_of_lt_of_le (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))) hb).ne' h
  · rintro rfl
    rw [gap, E_row, target_one r hr]
    cases r <;> simp_all [denom]

theorem row1_sharp (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (0:ℝ) 2) :
    0 ≤ gap q (row1 z) ∧ (gap q (row1 z) = 0 ↔ z = 1) :=
  row_sharp hq h1 .first (by simp) (by simpa [left] using hz)

theorem row2_sharp (hq : 0 < q) (h1 : q ≤ 17/20) (hz : z ∈ Set.Icc (1:ℝ) 2) :
    0 ≤ gap q (row2 z) ∧ (gap q (row2 z) = 0 ↔ z = 1) :=
  row_sharp hq h1 .second (by simp) (by simpa [left] using hz)

end Torus.Cold

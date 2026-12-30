-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements

public import Torus.Theta
public import Torus.Definitions

/-!
# Normalization of the Gaussian on the checkerboard torus

The two cosets of the reciprocal checkerboard give two absolutely convergent
series indexed by integer four-tuples. Their one-dimensional factors differ
by a half-period, hence by the sign of the cosine.
-/

@[expose] public section
noncomputable section
namespace Torus

open scoped Real

private def fourTupleEquiv : (I4 → ℤ) ≃ ((ℤ × ℤ) × ℤ) × ℤ where
  toFun j := (((j 0, j 1), j 2), j 3)
  invFun x := ![x.1.1.1, x.1.1.2, x.1.2, x.2]
  left_inv j := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

/-- Factorization of a sum over integer four-tuples, also usable for complex phases. -/
theorem hasSum_prod_four {K : Type*} [RCLike K] (f : I4 → ℤ → K) (s : I4 → K)
    (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun j : I4 → ℤ ↦ ∏ i, f i (j i)) (∏ i, s i) := by
  have h01 := (hf 0).mul (hf 1)
    (summable_mul_of_summable_norm (hf 0).summable.norm (hf 1).summable.norm)
  have h012 := h01.mul (hf 2)
    (summable_mul_of_summable_norm h01.summable.norm (hf 2).summable.norm)
  have h := h012.mul (hf 3)
    (summable_mul_of_summable_norm h012.summable.norm (hf 3).summable.norm)
  simp_rw [Fin.prod_univ_four]
  exact fourTupleEquiv.hasSum_iff.mpr h

theorem hasSum_gaussian_four {b : ℝ} (hb : 0 < b) (t : I4 → ℝ) :
    HasSum (fun j : I4 → ℤ ↦ Real.exp (-b * ∑ i, (t i + j i) ^ 2))
      (∏ i, ∑' k : ℤ, Real.exp (-b * (t i + k) ^ 2)) := by
  simp_rw [Finset.mul_sum, Real.exp_sum]
  exact hasSum_prod_four (fun i k ↦ Real.exp (-b * (t i + k) ^ 2)) _
    (fun i ↦ (Theta.summable_periodizedGaussian hb (t i)).hasSum)

theorem cos_arg_rel (x y : Point) (i : I4) :
    Real.cos (2 * π * ((rel y x i).arg / (2 * π))) = C y i x := by
  rw [mul_div_cancel₀ _ (by positivity : 2 * π ≠ 0)]
  simpa only [rel_norm, one_mul, C] using Complex.norm_mul_cos_arg (rel y x i)

/-- The normalization in Part II has the same positive factor on both cosets. -/
theorem V_normalization {b : ℝ} (hb : 0 < b) (x y : Point) :
    V b x y = Theta.gaussianFactor b ^ 4 *
      W (Real.exp (-π ^ 2 / b)) (fun i ↦ C y i x) := by
  unfold V
  rw [(hasSum_gaussian_four hb (fun i ↦ (rel y x i).arg / (2 * π))).tsum_eq,
    (hasSum_gaussian_four hb (fun i ↦ (rel y x i).arg / (2 * π) + 1 / 2)).tsum_eq]
  simp_rw [Theta.periodizedGaussian_add_half_eq_tprod hb, Theta.periodizedGaussian_eq_tprod hb,
    cos_arg_rel, Finset.prod_mul_distrib]
  simp only [W, p, Finset.prod_const, Finset.card_univ, I4, Fintype.card_fin, mul_add]

end Torus

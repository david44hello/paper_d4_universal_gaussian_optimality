-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Defs.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-- The canonical `D₄` comparison stack with `O_j = id`, `b_j = j • h`, `z_j = j`. -/
noncomputable def d4Stack : FCCStack where
  O := fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
  b := fun j => (j : ℝ) • hShift
  z := fun j => (j : ℝ)
  z_strictMono := fun _ _ h => Int.cast_lt.mpr h
  z_asymptotic_top := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_gt_atTop (0 : ℤ)] with j hj
    have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hj)
    exact (div_self hj').symm
  z_asymptotic_bot := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_lt_atBot (0 : ℤ)] with j hj
    have hj' : (j : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_lt hj)
    exact (div_self hj').symm

/-- Non-vacuous witness: the comparison stack `d4Stack` has point set literally equal to `D₄`. -/
theorem d4Stack_points_eq_D4Points : d4Stack.points = D4Points := by
  ext p
  simp only [FCCStack.points, FCCStack.layerSet, Set.mem_iUnion, Set.mem_ofPred_eq,
    D4Points, Set.mem_image, D4, D3]
  constructor
  · rintro ⟨j, v, hv, rfl⟩
    refine ⟨![v 0 + j, v 1, v 2, j], ?_, ?_⟩
    · rcases hv with ⟨k, hk⟩
      refine ⟨k + j, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · ext i
      fin_cases i
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
        change (v 1 : ℝ) = (v 1 : ℝ) + (j : ℝ) * (0 : ℝ)
        ring
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
        change (v 2 : ℝ) = (v 2 : ℝ) + (j : ℝ) * (0 : ℝ)
        ring
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
        rfl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w 3, ![w 0 - w 3, w 1, w 2], ?_, ?_⟩
    · rcases hw with ⟨k, hk⟩
      refine ⟨k - w 3, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      omega
    · ext i
      fin_cases i
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
        change (w 1 : ℝ) = (w 1 : ℝ) + (w 3 : ℝ) * (0 : ℝ)
        ring
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
        change (w 2 : ℝ) = (w 2 : ℝ) + (w 3 : ℝ) * (0 : ℝ)
        ring
      · simp [d4Stack, toEuclid4, toEuclid3, embedLayer, hShift]
        rfl

/-- Non-vacuous witness: `d4Stack.points` is a rigid copy of `D₄`. -/
theorem d4Stack_isRigidCopyOfD4 : IsRigidCopyOfD4 d4Stack.points := by
  refine ⟨LinearIsometryEquiv.refl ℝ _, 0, ?_⟩
  simp [d4Stack_points_eq_D4Points]

/-- Non-vacuous witness: `d4Stack.points` is full-rank periodic in `ℝ⁴`. -/
theorem d4Stack_isFullRankPeriodic : IsFullRankPeriodic d4Stack.points := by
  rw [d4Stack_points_eq_D4Points]
  let b : Fin 4 → Fin 4 → ℤ := ![
    ![2, 0, 0, 0],
    ![1, 1, 0, 0],
    ![1, 0, 1, 0],
    ![1, 0, 0, 1]
  ]
  refine ⟨fun k => toEuclid4 (b k), ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) => x 0) hc
    have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) => x 1) hc
    have h2 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) => x 2) hc
    have h3 := congr_arg (fun x : EuclideanSpace ℝ (Fin 4) => x 3) hc
    simp only [Fin.sum_univ_four, b, toEuclid4, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Int.cast_ofNat, Int.cast_one, Int.cast_zero, smul_eq_mul, mul_one, mul_zero,
      add_zero, zero_add] at h0 h1 h2 h3
    intro k
    fin_cases k <;> dsimp <;> linarith
  · intro k x
    have hbk : b k ∈ D4 := by
      fin_cases k <;> simp [b, D4]
    constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨fun i => v i + b k i, ?_, ?_⟩
      · rcases hv with ⟨m, hm⟩
        rcases hbk with ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        dsimp
        omega
      · ext i
        simp [toEuclid4]
    · rintro ⟨v, hv, hxv⟩
      refine ⟨fun i => v i - b k i, ?_, ?_⟩
      · rcases hv with ⟨m, hm⟩
        rcases hbk with ⟨n, hn⟩
        refine ⟨m - n, ?_⟩
        dsimp
        omega
      · ext i
        have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) => y i) hxv
        simp only [toEuclid4, PiLp.add_apply, WithLp.ofLp_toLp, Int.cast_sub] at hi ⊢
        linarith

/-- Non-vacuous witness: `r ↦ exp(-a r)` is a positive Gaussian mixture (Dirac measure at `a`). -/
theorem gaussianPot_isPositiveGaussianMixture (a : NNReal) :
    IsPositiveGaussianMixture (gaussianPot (a : ℝ)) := by
  refine ⟨Measure.dirac a, fun r _ => ?_⟩
  rw [lintegral_dirac' _ (by fun_prop)]
  rfl

/-- Non-vacuous witness: `r ↦ exp(-a r)` (`a ≥ 0`) is completely monotone on `(0, ∞)`. -/
theorem exp_isCompletelyMonotoneOnIoi {a : ℝ} (ha : 0 ≤ a) :
    IsCompletelyMonotoneOnIoi (fun r => Real.exp (-a * r)) := by
  constructor
  · exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn
  · intro k r _
    have hderiv : ∀ n : ℕ, iteratedDeriv n (fun t => Real.exp (-a * t)) =
        fun t => (-a) ^ n * Real.exp (-a * t) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [iteratedDeriv_succ, ih]
        ext t
        have h1 : HasDerivAt (fun s => -a * s) (-a) t := by
          simpa using (hasDerivAt_id t).const_mul (-a)
        have hd : HasDerivAt (fun s => (-a) ^ n * Real.exp (-a * s))
            ((-a) ^ n * (Real.exp (-a * t) * (-a))) t :=
          ((Real.hasDerivAt_exp (-a * t)).comp t h1).const_mul ((-a) ^ n)
        rw [hd.deriv]
        ring
    rw [hderiv k]
    have hpow : (-1 : ℝ) ^ k * (-a) ^ k = a ^ k := by
      rw [← mul_pow]
      ring
    calc 0 ≤ a ^ k * Real.exp (-a * r) := mul_nonneg (pow_nonneg ha k) (Real.exp_nonneg _)
      _ = (-1 : ℝ) ^ k * ((-a) ^ k * Real.exp (-a * r)) := by rw [← mul_assoc, hpow]

end D4LayerOptimality

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Defs.Basic

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

theorem main_theorem_density (S : FCCStack) :
    (∀ T : ℝ, (S.ballPoints T).Finite) ∧
    Tendsto (fun T : ℝ =>
      ((S.ballPoints T).ncard : ℝ) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T))
      atTop (nhds (1 / 2 : ℝ)) := by
  sorry

theorem main_theorem_gaussian_lower_bound (S : FCCStack) {a : ℝ} (ha : 0 < a) :
    Summable (fun v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 } =>
      Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)) ∧
    d4PairEnergy (gaussianPot a) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T := by
  sorry

theorem main_theorem_periodic_rigidity (S : FCCStack) {a : ℝ} (ha : 0 < a)
    (hper : IsFullRankPeriodic S.points)
    (heq : liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop =
      d4PairEnergy (gaussianPot a)) :
    IsRigidCopyOfD4 S.points := by
  sorry

theorem main_theorem_positive_mixture (S : FCCStack) {f : ℝ → ℝ≥0∞}
    (hf : IsPositiveGaussianMixture f) :
    d4PairEnergy f ≤ liminf (fun T : ℝ => orderedPairEnergy S f T) atTop := by
  sorry

theorem main_theorem_completely_monotone (S : FCCStack) {f : ℝ → ℝ}
    (hf : IsCompletelyMonotoneOnIoi f) (hBW : BernsteinWidderHyp) :
    d4PairEnergy (fun r => ENNReal.ofReal (f r)) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (fun r => ENNReal.ofReal (f r)) T) atTop := by
  sorry

end D4LayerOptimality

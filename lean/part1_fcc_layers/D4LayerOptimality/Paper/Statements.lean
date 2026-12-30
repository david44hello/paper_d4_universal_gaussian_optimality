-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Defs.Basic
import D4LayerOptimality.Proofs.Counting
import D4LayerOptimality.Proofs.RigidityMixtures

@[expose] public section

open scoped ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-- **Main Theorem (Part 1 — Density):** Every stack `S` of independently rotated and translated
FCC (`D₃`) layers at strictly increasing heights `z_j` with `z_j / j → 1` at both ends has
asymptotic density `1 / 2`: `|X ∩ B_T| / vol₄(B_T) → 1 / 2` as `T → ∞`, and `X ∩ B_T` is finite
for every `T`. -/
theorem main_theorem_density (S : FCCStack) :
    (∀ T : ℝ, (S.ballPoints T).Finite) ∧
    Tendsto (fun T : ℝ =>
      ((S.ballPoints T).ncard : ℝ) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T))
      atTop (nhds (1 / 2 : ℝ)) :=
  main_theorem_density_proof S

/-- **Main Theorem (Part 2 — Universal Gaussian optimality for all `a > 0` and arbitrary heights):**
For every `S : FCCStack` and every `a > 0`, the `D₄` Gaussian energy is summable and
`liminf_{T → ∞} (1 / |X ∩ B_T|) ∑_{x ≠ y ∈ X ∩ B_T} exp(-a ‖x - y‖²) ≥ ∑_{0 ≠ v ∈ D₄} exp(-a ‖v‖²)`,
stated both in `ℝ≥0∞` (covering configurations whose energy diverges to `+∞`) and as an explicit
`ε`-lower bound in `ℝ`. -/
theorem main_theorem_gaussian_lower_bound (S : FCCStack) {a : ℝ} (ha : 0 < a) :
    Summable (fun v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 } =>
      Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)) ∧
    d4PairEnergy (gaussianPot a) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T :=
  main_theorem_gaussian_lower_bound_proof S ha

/-- **Main Theorem (Part 3 — Full-rank periodic rigidity):** For every `S : FCCStack` and `a > 0`,
if `S.points` is full-rank periodic in `ℝ⁴` and achieves the `D₄` Gaussian lower bound, then
`S.points` is a rigid copy of `D₄`. -/
theorem main_theorem_periodic_rigidity (S : FCCStack) {a : ℝ} (ha : 0 < a)
    (hper : IsFullRankPeriodic S.points)
    (heq : liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop =
      d4PairEnergy (gaussianPot a)) :
    IsRigidCopyOfD4 S.points :=
  main_theorem_periodic_rigidity_proof S ha hper heq

/-- **Main Theorem (Part 4a — Positive Gaussian mixtures, unconditional):** For every `S : FCCStack`
and every positive Gaussian mixture `f(r) = ∫_{[0,∞)} exp(-a r) dμ(a)` (including an atom at `0`,
where both sides are `∞`),
`liminf_{T → ∞} (1 / |X ∩ B_T|) ∑_{x ≠ y ∈ X ∩ B_T} f(‖x - y‖²) ≥ ∑_{0 ≠ v ∈ D₄} f(‖v‖²)`. -/
theorem main_theorem_positive_mixture (S : FCCStack) {f : ℝ → ℝ≥0∞}
    (hf : IsPositiveGaussianMixture f) :
    d4PairEnergy f ≤ liminf (fun T : ℝ => orderedPairEnergy S f T) atTop :=
  main_theorem_positive_mixture_proof S hf

/-- **Main Theorem (Part 4b — Nonnegative completely monotone functions):** Assuming the classical
Hausdorff–Bernstein–Widder representation (`BernsteinWidderHyp`, Widder 1941, Ch. IV, Thm. 12a),
every nonnegative completely monotone function `f` on `(0, ∞)` satisfies the `D₄` lower bound. -/
theorem main_theorem_completely_monotone (S : FCCStack) {f : ℝ → ℝ}
    (hf : IsCompletelyMonotoneOnIoi f) (hBW : BernsteinWidderHyp) :
    d4PairEnergy (fun r => ENNReal.ofReal (f r)) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (fun r => ENNReal.ofReal (f r)) T) atTop :=
  main_theorem_completely_monotone_proof S hf hBW

end D4LayerOptimality

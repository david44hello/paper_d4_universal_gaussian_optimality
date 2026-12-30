-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

open scoped ContDiff ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-- The three-dimensional face-centered cubic (checkerboard) lattice
`D = D₃ = { n ∈ ℤ³ : n₀ + n₁ + n₂ ∈ 2ℤ }`. -/
def D3 : Set (Fin 3 → ℤ) :=
  { n | Even (n 0 + n 1 + n 2) }

/-- Canonical embedding of `ℤ³` into Euclidean `ℝ³`. -/
noncomputable def toEuclid3 (n : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (n i : ℝ))

/-- The FCC lattice `D₃` viewed as a subset of Euclidean `ℝ³`. -/
noncomputable def D3Points : Set (EuclideanSpace ℝ (Fin 3)) :=
  toEuclid3 '' D3

/-- The alternating horizontal shift `h = e₁ = (1, 0, 0) ∈ ℝ³`. -/
noncomputable def hShift : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 0, 0]

/-- The four-dimensional checkerboard lattice
`D₄ = { v ∈ ℤ⁴ : v₀ + v₁ + v₂ + v₃ ∈ 2ℤ }`. -/
def D4 : Set (Fin 4 → ℤ) :=
  { v | Even (v 0 + v 1 + v 2 + v 3) }

/-- Canonical embedding of `ℤ⁴` into Euclidean `ℝ⁴`. -/
noncomputable def toEuclid4 (v : Fin 4 → ℤ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

/-- The checkerboard lattice `D₄` viewed as a subset of Euclidean `ℝ⁴`. -/
noncomputable def D4Points : Set (EuclideanSpace ℝ (Fin 4)) :=
  toEuclid4 '' D4

/-- Embed a horizontal vector `x ∈ ℝ³` at height `z ∈ ℝ` into Euclidean `ℝ⁴`. -/
noncomputable def embedLayer (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (Fin.snoc (fun i : Fin 3 => x i) z)

/-- A stack of independently rotated and translated face-centered cubic (`D₃`) layers
placed at strictly increasing heights `z j` satisfying `z j / j → 1` as `j → ±∞`. -/
structure FCCStack where
  /-- Independent orthogonal transformation `O_j ∈ O(3)` of layer `j`. -/
  O : ℤ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
  /-- Independent horizontal translation `b_j ∈ ℝ³` of layer `j`. -/
  b : ℤ → EuclideanSpace ℝ (Fin 3)
  /-- Layer heights `z_j ∈ ℝ`. -/
  z : ℤ → ℝ
  /-- Strictly increasing heights. -/
  z_strictMono : StrictMono z
  /-- Asymptotic unit spacing at `+∞`: `z_j / j → 1` as `j → +∞`. -/
  z_asymptotic_top : Tendsto (fun j : ℤ => z j / (j : ℝ)) atTop (nhds 1)
  /-- Asymptotic unit spacing at `-∞`: `z_j / j → 1` as `j → -∞`. -/
  z_asymptotic_bot : Tendsto (fun j : ℤ => z j / (j : ℝ)) atBot (nhds 1)

/-- Layer `j` of an `FCCStack` as a subset of `ℝ⁴`: `(O_j D + b_j) × {z_j}`. -/
def FCCStack.layerSet (S : FCCStack) (j : ℤ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  { p | ∃ v ∈ D3, p = embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j) }

/-- The full point configuration `X = ⋃_{j ∈ ℤ} (O_j D + b_j) × {z_j} ⊆ ℝ⁴`. -/
def FCCStack.points (S : FCCStack) : Set (EuclideanSpace ℝ (Fin 4)) :=
  ⋃ j : ℤ, S.layerSet j

/-- Points of the stack inside the centered closed four-ball `B_T = {x ∈ ℝ⁴ : ‖x‖ ≤ T}`. -/
noncomputable def FCCStack.ballPoints (S : FCCStack) (T : ℝ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  S.points ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T

/-- Ordered pair energy per point in `B_T` for an `ℝ≥0∞`-valued potential `f` of squared distance:
`(1 / |X ∩ B_T|) ∑_{x ≠ y ∈ X ∩ B_T} f(‖x - y‖²)`. -/
noncomputable def orderedPairEnergy (S : FCCStack) (f : ℝ → ℝ≥0∞) (T : ℝ) : ℝ≥0∞ :=
  (∑' p : S.ballPoints T, ∑' q : S.ballPoints T,
    if p.1 ≠ q.1 then f (‖p.1 - q.1‖ ^ 2) else 0) / ((S.ballPoints T).ncard : ℝ≥0∞)

/-- Real-valued ordered Gaussian pair energy per point in `B_T` at parameter `a`:
`(1 / |X ∩ B_T|) ∑_{x ≠ y ∈ X ∩ B_T} exp(-a ‖x - y‖²)`. -/
noncomputable def orderedGaussianEnergy (S : FCCStack) (a T : ℝ) : ℝ :=
  (∑' p : S.ballPoints T, ∑' q : S.ballPoints T,
    if p.1 ≠ q.1 then Real.exp (-a * ‖p.1 - q.1‖ ^ 2) else 0) / ((S.ballPoints T).ncard : ℝ)

/-- The `D₄` pair energy `∑_{0 ≠ v ∈ D₄} f(‖v‖²)` in `ℝ≥0∞`. -/
noncomputable def d4PairEnergy (f : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 }, f (‖toEuclid4 v.1‖ ^ 2)

/-- The real-valued `D₄` Gaussian energy `∑_{0 ≠ v ∈ D₄} exp(-a ‖v‖²)`. -/
noncomputable def d4GaussianEnergy (a : ℝ) : ℝ :=
  ∑' v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 }, Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)

/-- The Gaussian potential `r ↦ exp(-a r)` viewed in `ℝ≥0∞`. -/
noncomputable def gaussianPot (a : ℝ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a * r))

/-- Full-rank periodicity in `ℝ⁴`: there exist four `ℝ`-linearly independent translation periods
preserving `X`. -/
def IsFullRankPeriodic (X : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ w : Fin 4 → EuclideanSpace ℝ (Fin 4),
    LinearIndependent ℝ w ∧ ∀ k : Fin 4, ∀ x, x ∈ X ↔ x + w k ∈ X

/-- `X ⊆ ℝ⁴` is a rigid copy of `D₄`: there exist `Q ∈ O(4)` and `c ∈ ℝ⁴` such that
`X = Q(D₄) + c`. -/
def IsRigidCopyOfD4 (X : Set (EuclideanSpace ℝ (Fin 4))) : Prop :=
  ∃ (Q : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
    (c : EuclideanSpace ℝ (Fin 4)),
    X = (fun v => Q v + c) '' D4Points

/-- A positive mixture of Gaussians on `(0, ∞)`: `f(r) = ∫_{[0,∞)} exp(-a r) dμ(a)`
for a Borel measure `μ` on `[0, ∞)` (allowing an atom at `a = 0`). -/
def IsPositiveGaussianMixture (f : ℝ → ℝ≥0∞) : Prop :=
  ∃ μ : Measure NNReal,
    ∀ r : ℝ, 0 < r → f r = ∫⁻ a : NNReal, ENNReal.ofReal (Real.exp (-(a : ℝ) * r)) ∂μ

/-- A nonnegative completely monotone function on `(0, ∞)`: smooth (`C^∞`) on `(0, ∞)` with
`(-1)^k f^(k)(r) ≥ 0` for all `k ≥ 0` and `r > 0`. -/
def IsCompletelyMonotoneOnIoi (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ (∞ : WithTop ℕ∞) f (Set.Ioi 0) ∧
    ∀ (k : ℕ) (r : ℝ), 0 < r → 0 ≤ (-1 : ℝ) ^ k * iteratedDeriv k f r

/-- Classical Hausdorff–Bernstein–Widder representation on `(0, ∞)` (Widder 1941, Ch. IV,
Thm. 12a): every completely monotone function on `(0, ∞)` is the Laplace transform of a
positive Borel measure on `[0, ∞)`. -/
def BernsteinWidderHyp : Prop :=
  ∀ f : ℝ → ℝ, IsCompletelyMonotoneOnIoi f →
    IsPositiveGaussianMixture (fun r => ENNReal.ofReal (f r))

end D4LayerOptimality

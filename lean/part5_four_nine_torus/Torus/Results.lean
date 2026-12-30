-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Parameters
public import Torus.Cold
public import Torus.Periodic
public import Torus.LiftExact
public import Torus.TransferGap

/-! The complete torus comparison and the Euclidean transfer. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory

theorem lower_valid (q : ℝ) (hq : 0 < q) (h : q ≤ 17/20) : Quadratic.Valid q (Cold.slope q) := by
  have hs : ArcTests q (Cold.slope q) :=
    ⟨fun _ hz => Cold.row1_sharp hq h hz, fun _ hz => Cold.row2_sharp hq h hz,
      fun _ hz => Cold.row3_strict hq h hz⟩
  have h1 : q < 1 := by linarith
  refine ⟨hq, h1, hs.supporting hq h1, ⟨?_,?_⟩⟩
  · refine ⟨Cold.coeff q, Cold.coeff_pos hq h, fun z hz => ?_⟩
    rw [Quadratic.gap_eq]
    exact Cold.row1_bound hq h hz
  · refine ⟨Cold.coeff q, Cold.coeff_pos hq h, fun z hz => ?_⟩
    rw [Quadratic.gap_eq]
    exact Cold.row2_bound hq h hz

theorem supporting_plane (q : ℝ) (hq : 0 < q) (h1 : q < 1) :
    ∃ B, SupportingPlane q B := by
  rcases le_total q (17/20) with h | h
  · exact ⟨_, (lower_valid q hq h).plane⟩
  · exact ⟨_, upper_plane h h1⟩

/-- Theorem 1, for every positive Gaussian rate. -/
theorem theorem1 : Theorem1 := theorem1_of_planes supporting_plane

/-- The qualitative assertion in the proposition of Part V.5.
The double integral includes the diagonal, and equality determines the full law. -/
theorem energy_rigidity {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (μ : Measure Point) [IsProbabilityMeasure μ] (hm : 1/9 ≤ collision μ) :
    0 ≤ excess q μ ∧ (excess q μ = 0 ↔ IsUniformNine μ) := by
  obtain ⟨B,h⟩ := supporting_plane q hq h1
  exact nine_measure_of_plane hq h1 h μ hm

/-- Theorem 3, assuming the small-rate criterion, local comparison and kissing bound.
For nine translates at scale √6 and four at scale 2 the shifts are unrestricted.
The absolute determinant is one. One tolerance controls the operator distance
to O(4) and all individual displacements, for all positive rates and nonnegative
mixtures. Periodic equality forces congruence for a Gaussian, and for a nonzero
mixture of finite lattice energy. -/
theorem theorem3 (G : Transfer.GTheorem2) (L : Transfer.LocalTheorem)
    (K : Transfer.KissingBound) : Transfer.Theorem3 := by
  refine Transfer.theorem3_of_lifts G L K Transfer.lift_nine Transfer.lift_four ?_
  rintro m (rfl|rfl)
  · exact Transfer.exactComparison_nine theorem1 Transfer.lift_nine
  · exact Transfer.exactComparison_four theorem1 Transfer.lift_four

end Torus

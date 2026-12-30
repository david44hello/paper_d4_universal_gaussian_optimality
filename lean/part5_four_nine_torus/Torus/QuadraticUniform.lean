-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Quadratic
public import Torus.Parameters
public import Torus.Cold

/-! # Uniform quadratic vanishing on the two closed branches of Part IV -/

@[expose] public section
noncomputable section
namespace Torus.Quadratic
open Set

theorem cold_rows {q : ℝ} (hq : 0 < q) (h : q ≤ 17/20) : Rows q (Cold.slope q) := by
  constructor
  · refine ⟨_, Cold.coeff_pos hq h, fun z hz ↦ ?_⟩
    rw [gap_eq]
    exact Cold.row1_bound hq h hz
  · refine ⟨_, Cold.coeff_pos hq h, fun z hz ↦ ?_⟩
    rw [gap_eq]
    exact Cold.row2_bound hq h hz

theorem valid_on_graph {J : Set ℝ} (hJ : J ⊆ Ioo 0 1) :
    ∀ p ∈ slopeGraph J, Valid p.1 p.2 := by
  apply graph_valid_of_lower _ hJ
  intro q hq h
  have h1 : q < 1 := by linarith
  have ha : ArcTests q (Cold.slope q) :=
    ⟨fun _ hz ↦ Cold.row1_sharp hq h hz, fun _ hz ↦ Cold.row2_sharp hq h hz,
      fun _ hz ↦ Cold.row3_strict hq h hz⟩
  exact ⟨hq, h1, ha.supporting hq h1, cold_rows hq h⟩

/-- No additional analytic hypotheses are needed for the specific slopes
of Part IV. Both are covered at q = 17/20. -/
theorem uniform {J : Set ℝ} (hc : IsCompact J) (hJ : J ⊆ Ioo 0 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ p ∈ slopeGraph J, ∀ x y : Point, ∃ l : Label,
      min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ^ 2 ≤
        d * residual p.1 p.2 (x,y) :=
  compact (graph_compact hc hJ) (valid_on_graph hJ)

/-- A single constant on any closed parameter interval in the open unit interval. -/
theorem interval {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ d : ℝ, 0 < d ∧ ∀ q ∈ Icc a b, ∀ B : ℝ,
      (q ≤ 17/20 ∧ B = Cold.slope q) ∨ (17/20 ≤ q ∧ B = Hot.slope q) →
      ∀ x y : Point, ∃ l : Label,
        min ‖x.val - (node y l).val‖ ‖x.val + (node y l).val‖ ^ 2 ≤
          d * residual q B (x,y) := by
  have hJ : Icc a b ⊆ Ioo 0 1 := fun _ h ↦ ⟨ha.trans_le h.1, h.2.trans_lt hb⟩
  obtain ⟨d,hd,h⟩ := uniform isCompact_Icc hJ
  refine ⟨d,hd,fun q hq B hs ↦ h (q,B) ?_⟩
  rcases hs with ⟨hl,rfl⟩|⟨hr,rfl⟩
  · exact Or.inl ⟨q, ⟨hq,hl⟩, rfl⟩
  · exact Or.inr ⟨q, ⟨hq,hr⟩, rfl⟩

end Torus.Quadratic

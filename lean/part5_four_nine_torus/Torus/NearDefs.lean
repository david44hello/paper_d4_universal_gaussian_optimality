-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Nine

/-! Chord distance modulo simultaneous negation and closed neighborhoods of the test zeros. -/
@[expose] public section
noncomputable section
namespace Torus.Near

/-- Supremum chord distance minimized over the two lifts of the second point. -/
def chord (x y : Point) : ℝ := min ‖x.val - y.val‖ ‖x.val + y.val‖

/-- The difference of the two points is within radius `r` of some test zero. -/
def near (r : ℝ) (x y : Point) : Prop := ∃ l : Label, chord x (node y l) ≤ r

theorem chord_nonneg (x y : Point) : 0 ≤ chord x y :=
  le_min (norm_nonneg _) (norm_nonneg _)

@[simp] theorem chord_self (x : Point) : chord x x = 0 :=
  le_antisymm ((min_le_left _ _).trans (by simp)) (chord_nonneg x x)

theorem chord_comm (x y : Point) : chord x y = chord y x := by
  unfold chord
  rw [norm_sub_rev, add_comm x.val]

theorem chord_triangle (x y z : Point) : chord x z ≤ chord x y + chord y z := by
  have hxy : ‖x.val - y.val‖ ≤ chord x y ∨ ‖x.val + y.val‖ ≤ chord x y :=
    min_le_iff.mp (le_refl (chord x y))
  have hyz : ‖y.val - z.val‖ ≤ chord y z ∨ ‖y.val + z.val‖ ≤ chord y z :=
    min_le_iff.mp (le_refl (chord y z))
  apply min_le_iff.mpr
  rcases hxy with h | h <;> rcases hyz with k | k
  · left
    rw [← sub_add_sub_cancel x.val y.val z.val]
    exact norm_add_le_of_le h k
  · right
    rw [show x.val + z.val = (x.val - y.val) + (y.val + z.val) by abel]
    exact norm_add_le_of_le h k
  · right
    rw [show x.val + z.val = (x.val + y.val) - (y.val - z.val) by abel]
    exact norm_sub_le_of_le h k
  · left
    rw [show x.val - z.val = (x.val + y.val) - (y.val + z.val) by abel]
    exact norm_sub_le_of_le h k

theorem near_mono {r s : ℝ} {x y : Point} (hrs : r ≤ s) (h : near r x y) : near s x y := by
  obtain ⟨l, hl⟩ := h
  exact ⟨l, hl.trans hrs⟩

/-- A projection can only interchange the two terms in the minimum. -/
theorem chord_project_right (x : Point) (z : Phases) (hz : ∀ i, ‖z i‖ = 1) :
    chord x (project z hz) = min ‖x.val - z‖ ‖x.val + z‖ := by
  unfold chord
  rcases project_cases z hz with h | h
  · rw [h]
  · rw [h, sub_neg_eq_add, ← sub_eq_add_neg, min_comm]

theorem chord_project_project (z w : Phases) (hz : ∀ i, ‖z i‖ = 1) (hw : ∀ i, ‖w i‖ = 1) :
    chord (project z hz) (project w hw) = min ‖z - w‖ ‖z + w‖ := by
  rw [chord_comm, chord_project_right]
  rcases project_cases w hw with h | h
  · rw [h, norm_sub_rev, add_comm]
  · rw [h, show -w - z = -(z + w) by abel, norm_neg, show -w + z = z - w by abel,
      min_comm]

theorem continuous_chord : Continuous (fun p : Point × Point => chord p.1 p.2) := by
  unfold chord
  fun_prop

/-- Removing the projection first avoids any continuity assumption on the Borel section. -/
theorem continuous_chord_node (l : Label) :
    Continuous (fun p : Point × Point => chord p.1 (node p.2 l)) := by
  simp only [node, chord_project_right]
  have hx : Continuous (fun p : Point × Point => p.1.val) := continuous_subtypeVal.comp continuous_fst
  have hy : Continuous (fun p : Point × Point => fun i => p.2.val i * root (labelWord l i)) :=
    continuous_pi fun i => ((continuous_apply i).comp
      (continuous_subtypeVal.comp continuous_snd)).mul continuous_const
  exact ((hx.sub hy).norm).min (hx.add hy).norm

theorem isClosed_near (r : ℝ) : IsClosed {p : Point × Point | near r p.1 p.2} := by
  unfold near
  rw [Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun l => isClosed_le (continuous_chord_node l) continuous_const

theorem measurableSet_near (r : ℝ) : MeasurableSet {p : Point × Point | near r p.1 p.2} :=
  (isClosed_near r).measurableSet

theorem measurable_near (r : ℝ) : Measurable (fun p : Point × Point => near r p.1 p.2) :=
  measurableSet_setOfPred.mp (measurableSet_near r)

end Torus.Near

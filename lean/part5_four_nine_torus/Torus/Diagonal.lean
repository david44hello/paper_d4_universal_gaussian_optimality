-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Results
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! The two formulas for the collision probability in Part V.5. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

/-- For a probability measure with measurable singletons, the squared point masses
sum to the mean point mass, even when the measure has a diffuse part. -/
theorem atom_square_mass (μ : Measure X) [IsProbabilityMeasure μ] :
    HasSum (fun x : X => μ.real {x} ^ 2) (∫ x, μ.real {x} ∂μ) := by
  classical
  let A : Set X := {x | 0 < μ {x}}
  have : Countable A := Measure.countable_meas_level_set_pos (μ := μ) measurable_id
  -- Expand the point mass function as a countable sum of singleton indicators.
  let f (a : X) := ({a} : Set X).indicator (fun _ => μ {a})
  have hf (a : A) : AEMeasurable (f a) μ :=
    (measurable_const.indicator (measurableSet_singleton (a : X))).aemeasurable
  have hpointwise (x : X) : μ {x} = ∑' a : A, f a x := by
    rw [tsum_subtype A (fun a => f a x), tsum_eq_single x]
    · by_cases hx : μ {x} = 0 <;> simp [A, f, Set.indicator, pos_iff_ne_zero, hx]
    · intro a ha
      simp [f, Set.indicator, Ne.symm ha]
  have hm : AEMeasurable (fun x => μ {x}) μ := by
    simp_rw [hpointwise]
    exact AEMeasurable.tsum hf
  have hlintegral : ∫⁻ x, μ {x} ∂μ = ∑' x : X, μ {x} ^ 2 := by
    rw [lintegral_congr hpointwise, lintegral_tsum hf]
    calc
      _ = ∑' a : A, μ {(a : X)} ^ 2 := by
        refine tsum_congr fun a => ?_
        unfold f
        rw [lintegral_indicator_const (measurableSet_singleton (a : X)), sq]
      _ = _ := by
        refine tsum_subtype_eq_of_support_subset (f := fun x => μ {x} ^ 2) ?_
        intro x hx
        simpa [A, Function.mem_support, pos_iff_ne_zero] using hx
  have hfin : ∑' x : X, μ {x} ^ 2 ≠ ∞ := by
    rw [← hlintegral]
    exact ne_top_of_le_ne_top (measure_ne_top μ Set.univ)
      ((lintegral_mono (g := fun _ => 1) fun _ => prob_le_one).trans_eq lintegral_one)
  have hsum := ENNReal.hasSum_toReal hfin
  rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin), ← hlintegral,
    ← integral_toReal hm (ae_of_all μ fun x => measure_lt_top μ {x})] at hsum
  simpa only [measureReal_def, ENNReal.toReal_pow] using hsum

theorem collision_eq_sum (μ : Measure Point) [IsProbabilityMeasure μ] :
    collision μ = ∑' x : Point, (μ.real {x}) ^ 2 :=
  (collision_eq_integral μ).trans (atom_square_mass μ).tsum_eq.symm

theorem energy_rigidity_of_sum {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (μ : Measure Point) [IsProbabilityMeasure μ] (hm : 1/9 ≤ ∑' x : Point, (μ.real {x}) ^ 2) :
    0 ≤ excess q μ ∧ (excess q μ = 0 ↔ IsUniformNine μ) :=
  energy_rigidity hq h1 μ ((collision_eq_sum μ).symm ▸ hm)

end Torus

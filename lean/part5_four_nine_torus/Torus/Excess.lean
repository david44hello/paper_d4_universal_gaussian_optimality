-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.NearDefs

/-! Estimates on exceptional pairs and individual atoms from the energy identity. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Near

def FarPairs : Set (Point × Point) :=
  {z | z.1 ≠ z.2 ∧ ¬ near (1/10) z.1 z.2}

theorem far_measurable : MeasurableSet FarPairs :=
  (measurableSet_diagonal (α := Point)).compl.inter (measurableSet_near _).compl

theorem finite_bins : ∃ N : ℕ, 0 < N ∧ ∃ bin : Fin N → Set Point,
    (∀ i, MeasurableSet (bin i)) ∧ (∀ x, ∃ i, x ∈ bin i) ∧
      ∀ i x y, x ∈ bin i → y ∈ bin i → chord x y ≤ 1/2 := by
  let s := Metric.closedBall (0 : Phases) 1
  have hs (x : Point) : x.val ∈ s := by
    unfold s
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact fun i => (x.property.1 i).le
  obtain ⟨t, _, ht, hc⟩ := finite_cover_balls_of_compact
    (isCompact_closedBall (0 : Phases) 1) (by norm_num : (0 : ℝ) < 1/4)
  let _ : Fintype t := ht.fintype
  let e := Fintype.equivFin t
  let bin (i : Fin (Fintype.card t)) := {x : Point | dist x.val (e.symm i).val < 1/4}
  have cover (x : Point) : ∃ i, x ∈ bin i := by
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (hc (hs x))
    obtain ⟨h,he⟩ := Set.mem_iUnion.mp hz
    refine ⟨e ⟨z,h⟩, ?_⟩
    simpa [bin, Metric.mem_ball] using he
  obtain ⟨i,_⟩ := cover origin
  refine ⟨_, Nat.zero_lt_of_lt i.isLt, bin, ?_, cover, ?_⟩
  · intro j
    exact measurableSet_lt (measurable_subtypeVal.dist measurable_const) measurable_const
  intro j x y hx hy
  have hxy := dist_triangle_right x.val y.val (e.symm j).val
  apply (min_le_left _ _).trans
  rw [← dist_eq_norm]
  change dist x.val _ < 1/4 at hx
  change dist y.val _ < 1/4 at hy
  linarith

def QuadraticControl (q B d : ℝ) : Prop :=
  ∀ x y : Point, ∃ l : Label, chord x (node y l)^2 ≤ d * residual q B (x,y)

variable {q B d : ℝ} {μ : Measure Point} [IsProbabilityMeasure μ]

theorem deficit_terms (hq : 0 < q) (h1 : q < 1) (hp : SupportingPlane q B)
    (hm : 1/9 ≤ collision μ) :
    residualSelf q B * (collision μ - 1/9) ≤ excess q μ ∧
    (∫ z, rest q B z ∂μ.prod μ) ≤ excess q μ := by
  have hfirst := mul_nonneg hp.strict.le (sub_nonneg.mpr hm)
  have hsecond := mul_nonneg hp.pos.le (roots_nonneg μ)
  have hthird := integral_nonneg (μ := μ.prod μ) hp.rest_nonneg
  rw [energy_identity μ hq h1 B]
  constructor <;> linarith only [hfirst,hsecond,hthird]

theorem far_cost (hq : 0 < q) (h1 : q < 1) (hp : SupportingPlane q B)
    (hm : 1/9 ≤ collision μ) (hd : 0 < d) (hc : QuadraticControl q B d) :
    (μ.prod μ).real FarPairs ≤ 100*d*excess q μ := by
  have hbound : FarPairs.indicator (fun _ => (1:ℝ)) ≤ fun z => 100*d*rest q B z := by
    intro z
    by_cases hz : z ∈ FarPairs
    · rw [Set.indicator_of_mem hz]
      rcases z with ⟨x,y⟩
      obtain ⟨l, hl⟩ := hc x y
      have hf : 1/10 < chord x (node y l) := lt_of_not_ge fun h => hz.2 ⟨l,h⟩
      change 1 ≤ 100 * d * rest q B (x,y)
      rw [rest_distinct (show x ≠ y from hz.1)]
      nlinarith only [hl, hf]
    · rw [Set.indicator_of_notMem hz]
      exact mul_nonneg (by positivity) (hp.rest_nonneg z)
  have ht := integral_mono ((integrable_const _).indicator far_measurable)
    ((integrable_rest μ hq h1).const_mul (100*d)) hbound
  rw [integral_indicator_const _ far_measurable, smul_eq_mul, mul_one, integral_const_mul] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (deficit_terms hq h1 hp hm).2 (by positivity))

theorem atom_cost (hq : 0 < q) (h1 : q < 1) (hp : SupportingPlane q B)
    (hm : 1/9 ≤ collision μ) (x y : Point) (hne : x ≠ y) :
    μ.real {x} * μ.real {y} * residual q B (x,y) ≤ excess q μ := by
  let s : Set (Point × Point) := {(x,y)}
  have hs : MeasurableSet s := measurableSet_singleton _
  have h : s.indicator (fun _ => residual q B (x,y)) ≤ rest q B := by
    intro z
    by_cases hz : z ∈ s
    · have he : z = (x,y) := hz
      rw [Set.indicator_of_mem hz, he, rest_distinct hne]
    · rw [Set.indicator_of_notMem hz]
      exact hp.rest_nonneg z
  have ht := integral_mono ((integrable_const _).indicator hs) (integrable_rest μ hq h1) h
  rw [integral_indicator_const _ hs, smul_eq_mul, show s = ({x} : Set Point) ×ˢ {y} by
    rw [Set.singleton_prod_singleton], measureReal_prod_prod] at ht
  exact ht.trans (deficit_terms hq h1 hp hm).2

theorem near_atoms (hq : 0 < q) (h1 : q < 1) (hp : SupportingPlane q B)
    (hm : 1/9 ≤ collision μ) (hd : 0 < d) (hc : QuadraticControl q B d)
    {c : ℝ} (hc' : 0 < c) {x y : Point} (hx : c ≤ μ.real {x}) (hy : c ≤ μ.real {y})
    (hne : x ≠ y) :
    near (Real.sqrt (d/c^2) * Real.sqrt (excess q μ)) x y := by
  obtain ⟨l,h⟩ := hc x y
  have hle : c^2 * residual q B (x,y) ≤ excess q μ := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hx hy hc'.le measureReal_nonneg)
      (hp.below _)).trans (atom_cost hq h1 hp hm x y hne)
  have hh : chord x (node y l)^2 ≤ (d/c^2)*excess q μ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right h (sq_nonneg c)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left hle hd.le])
  exact ⟨l, (le_abs_self _).trans (Stability.abs_le_sqrt_mul_sqrt_of_sq_le
    (energy_bound μ hq h1 hp hm).1 hh)⟩

end Torus

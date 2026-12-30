-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Energy

/-! Consequences of equality in the energy identity for arbitrary probability laws. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Filter

variable {μ : Measure Point} [IsProbabilityMeasure μ]

theorem collision_eq_integral (μ : Measure Point) [IsProbabilityMeasure μ] :
    collision μ = ∫ x, μ.real {x} ∂μ := by
  classical
  let f : Point × Point → ℝ := (Set.diagonal Point).indicator (fun _ => 1)
  have hi : Integrable f (μ.prod μ) :=
    (integrable_const _).indicator measurableSet_diagonal
  have hf : (∫ z, f z ∂μ.prod μ) = collision μ := integral_indicator_one measurableSet_diagonal
  rw [← hf, integral_prod f hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h : (fun y => f (x,y)) = ({x} : Set Point).indicator (fun _ => (1 : ℝ)) := by
    funext y
    simp [f, Set.diagonal, Set.indicator, eq_comm]
  change (∫ y, f (x,y) ∂μ) = μ.real {x}
  rw [h]
  exact integral_indicator_one (measurableSet_singleton _)

theorem C_symm (x y : Point) (i : I4) : C x i y = C y i x := by
  simp [C, rel, Complex.mul_re, mul_comm]

theorem test_symm (x y : Point) : test x y = test y x := by
  simp only [test, C_symm x y]

theorem zero_closed (x : Point) : IsClosed {y : Point | y = x ∨ test x y = 0} :=
  (isClosed_eq continuous_id continuous_const).union
    (isClosed_eq (show Continuous (test x) by unfold test; fun_prop) continuous_const)

theorem support_pairs (h : ∀ᵐ z ∂μ.prod μ, z.1 = z.2 ∨ test z.2 z.1 = 0)
    (x : Point) (hx : x ∈ μ.support) (y : Point) (hy : y ∈ μ.support) (hne : x ≠ y) :
    test x y = 0 := by
  have hxy : ∀ᵐ u ∂μ, u = y ∨ test y u = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod h] with u hu
    have hu' : {v : Point | v = u ∨ test u v = 0} ∈ ae μ := by
      change ∀ᵐ v ∂μ, v = u ∨ test u v = 0
      filter_upwards [hu] with v hv
      exact hv.imp Eq.symm (fun he => (test_symm u v).trans he)
    have hv : y = u ∨ test u y = 0 := Measure.support_subset_of_isClosed (zero_closed u) hu' hy
    exact hv.imp Eq.symm (fun he => (test_symm y u).trans he)
  have hh : x = y ∨ test y x = 0 := Measure.support_subset_of_isClosed (zero_closed y) hxy hx
  exact (test_symm x y).trans (hh.resolve_left hne)

private theorem ninth_weights {ι : Type} [Fintype ι] (w : ι → ℝ)
    (hcard : Fintype.card ι ≤ 9) (hs : (∑ i, w i) = 1) (hc : (∑ i, w i ^ 2) = 1/9) :
    Fintype.card ι = 9 ∧ ∀ i, w i = 1/9 := by
  have he : (∑ i, (w i - 1/9)^2) = ((Fintype.card ι : ℝ) - 9)/81 := by
    calc
      _ = ∑ i, (w i ^ 2 - 2/9 * w i + 1/81) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, hc,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hp : 0 ≤ ∑ i, (w i - 1/9)^2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hh : (Fintype.card ι : ℝ) ≤ 9 := by exact_mod_cast hcard
  have eq : (Fintype.card ι : ℝ) = 9 := by linarith
  refine ⟨by exact_mod_cast eq, fun i => ?_⟩
  have hle : (w i - 1 / 9)^2 ≤ ∑ j, (w j - 1/9)^2 :=
    Finset.single_le_sum (f := fun j => (w j - 1/9)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  nlinarith only [hle, he, eq]

theorem uniform_nine (h : collision μ = 1/9) (p : Fin 9 → Point)
    (hp : μ.support ⊆ Set.range p) :
    ∃ x : Fin 9 → Point, Function.Injective x ∧ Set.range x = μ.support ∧
      ∀ f : Point → ℝ, (∫ a, f a ∂μ) = ∑ i, 1/9 * f (x i) := by
  classical
  let _ : Fintype μ.support := ((Set.finite_range p).subset hp).fintype
  let _ : Fintype (Set.range p) := (Set.finite_range p).fintype
  have hcard : Fintype.card μ.support ≤ 9 := by
    have hs := Fintype.card_le_of_injective (Set.inclusion hp) (Set.inclusion_injective hp)
    exact hs.trans (by simpa using Fintype.card_range_le p)
  let w (x : μ.support) := μ.real {x.val}
  have ae : ∀ᵐ a ∂μ, ∃ x : μ.support, x.val = a := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with a ha
    exact ⟨⟨a,ha⟩,rfl⟩
  have hs := supported_integral (μ := μ) (fun x : μ.support => x.val) Subtype.val_injective ae
  have hm : (∑ x, w x) = 1 := by simpa [w] using (hs (fun _ => 1)).symm
  have hc : (∑ x, w x ^ 2) = 1/9 := by
    rw [collision_eq_integral, hs] at h
    simpa only [w, sq] using h
  obtain ⟨n, he⟩ := ninth_weights w hcard hm hc
  let e := Fintype.equivFinOfCardEq n
  refine ⟨fun i => (e.symm i).val, Subtype.val_injective.comp e.symm.injective, ?_, ?_⟩
  · ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e.symm i).property,
      fun hx => ⟨e ⟨x,hx⟩, by simp⟩⟩
  · intro f
    rw [hs]
    change ∑ x, w x * f x.val = _
    simp_rw [he]
    exact (Equiv.sum_comp e.symm (fun x => 1/9 * f x.val)).symm

end Torus

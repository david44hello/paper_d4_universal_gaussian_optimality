-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

noncomputable section

namespace Torus.Fourier

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {X : Type*} [MeasurableSpace X]

def phaseCorr (f : X → ℂ) (p : X × X) : ℝ :=
  (f p.1 * conj (f p.2)).re

def E (z : X → Fin 4 → ℂ) (p : X × X) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i,
    (z p.1 i * conj (z p.2 i)).re *
      (z p.1 j * conj (z p.2 j)).re

theorem measurable_phase_conj {f : X → ℂ} (hf : Measurable f) :
    Measurable (fun x => conj (f x)) :=
  (continuous_star : Continuous (star : ℂ → ℂ)).measurable.comp hf

theorem integrable_unit_phase (μ : Measure X) [IsFiniteMeasure μ]
    {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall fun x => (hu x).le

theorem phaseCorr_formula (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℂ} (hf : Measurable f) (hu : ∀ x, ‖f x‖ = 1) :
    Integrable f μ ∧
    Integrable (phaseCorr f) (μ.prod μ) ∧
    (∫ p, phaseCorr f p ∂μ.prod μ) = ‖∫ x, f x ∂μ‖ ^ 2 := by
  let K : X × X → ℂ := fun p => f p.1 * conj (f p.2)
  have hKm : Measurable K :=
    (hf.comp measurable_fst).mul
      ((measurable_phase_conj hf).comp measurable_snd)
  have hKu (p : X × X) : ‖K p‖ = 1 := by
    simp [K, hu]
  have hK : Integrable K (μ.prod μ) :=
    integrable_unit_phase (μ.prod μ) hKm hKu
  refine ⟨integrable_unit_phase μ hf hu, ?_, ?_⟩
  · have hm : Measurable (phaseCorr f) :=
      Complex.continuous_re.measurable.comp hKm
    refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun p => ?_
    change ‖(K p).re‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm (K p)).trans (hKu p).le
  · calc
      (∫ p, phaseCorr f p ∂μ.prod μ) =
          (∫ p, K p ∂μ.prod μ).re :=
        Complex.reCLM.integral_comp_comm hK
      _ = ((∫ x, f x ∂μ) * conj (∫ x, f x ∂μ)).re := by
        rw [integral_prod K hK]
        simp only [K, integral_const_mul, integral_mul_const, integral_conj]
      _ = ‖∫ x, f x ∂μ‖ ^ 2 := by
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

omit [MeasurableSpace X] in
theorem phaseCorr_mul (f g : X → ℂ) (p : X × X) :
    phaseCorr f p * phaseCorr g p =
      (1 / 2 : ℝ) *
        (phaseCorr (fun x => f x * g x) p +
          phaseCorr (fun x => f x * conj (g x)) p) := by
  simp only [phaseCorr, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem phaseCorr_pair_formula (μ : Measure X) [IsProbabilityMeasure μ]
    {f g : X → ℂ} (hf : Measurable f) (hg : Measurable g)
    (huf : ∀ x, ‖f x‖ = 1) (hug : ∀ x, ‖g x‖ = 1) :
    Integrable (fun p => phaseCorr f p * phaseCorr g p) (μ.prod μ) ∧
    (∫ p, phaseCorr f p * phaseCorr g p ∂μ.prod μ) =
      (1 / 2 : ℝ) *
        (‖∫ x, f x * g x ∂μ‖ ^ 2 +
          ‖∫ x, f x * conj (g x) ∂μ‖ ^ 2) := by
  have hp := phaseCorr_formula μ (f := fun x => f x * g x)
    (hf.mul hg) (by
      intro x
      simp [huf, hug])
  have hm := phaseCorr_formula μ (f := fun x => f x * conj (g x))
    (hf.mul (measurable_phase_conj hg)) (by
      intro x
      simp [huf, hug])
  simp_rw [phaseCorr_mul f g]
  constructor
  · exact (hp.2.1.add hm.2.1).const_mul (1 / 2 : ℝ)
  · rw [integral_const_mul, integral_add hp.2.1 hm.2.1,
      hp.2.2, hm.2.2]

private theorem finite_sum_integral_formula {ι : Type*}
    {μ : Measure X} [IsFiniteMeasure μ] (s : Finset ι)
    (F : ι → X → ℝ) (v : ι → ℝ)
    (h : ∀ i, Integrable (F i) μ ∧ (∫ x, F i x ∂μ) = v i) :
    Integrable (fun x => ∑ i ∈ s, F i x) μ ∧
    (∫ x, ∑ i ∈ s, F i x ∂μ) = ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_const (0 : ℝ), by simp⟩
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      refine ⟨(h a).1.add ih.1, ?_⟩
      rw [integral_add (h a).1 ih.1, (h a).2, ih.2]

theorem E_fourier (μ : Measure X) [IsProbabilityMeasure μ]
    (z : X → Fin 4 → ℂ) (hz : Measurable z)
    (hu : ∀ x i, ‖z x i‖ = 1) :
    Integrable (E z) (μ.prod μ) ∧
    (∫ p, E z p ∂μ.prod μ) =
      ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i,
        (1 / 2 : ℝ) *
          (‖∫ x, z x i * z x j ∂μ‖ ^ 2 +
            ‖∫ x, z x i * conj (z x j) ∂μ‖ ^ 2) := by
  have hc (i : Fin 4) : Measurable (fun x => z x i) :=
    (measurable_pi_apply i).comp hz
  unfold E
  refine finite_sum_integral_formula (μ := μ.prod μ)
    (Finset.univ : Finset (Fin 4)) _ _ ?_
  intro i
  refine finite_sum_integral_formula (μ := μ.prod μ)
    (Finset.Ioi i) _ _ ?_
  intro j
  exact phaseCorr_pair_formula μ (hc i) (hc j)
    (fun x => hu x i) (fun x => hu x j)

theorem integrable_E (μ : Measure X) [IsProbabilityMeasure μ]
    (z : X → Fin 4 → ℂ) (hz : Measurable z)
    (hu : ∀ x i, ‖z x i‖ = 1) :
    Integrable (E z) (μ.prod μ) :=
  (E_fourier μ z hz hu).1

theorem integral_E (μ : Measure X) [IsProbabilityMeasure μ]
    (z : X → Fin 4 → ℂ) (hz : Measurable z)
    (hu : ∀ x i, ‖z x i‖ = 1) :
    (∫ p, E z p ∂μ.prod μ) =
      ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i,
        (1 / 2 : ℝ) *
          (‖∫ x, z x i * z x j ∂μ‖ ^ 2 +
            ‖∫ x, z x i * conj (z x j) ∂μ‖ ^ 2) :=
  (E_fourier μ z hz hu).2

theorem integral_E_nonneg (μ : Measure X) [IsProbabilityMeasure μ]
    (z : X → Fin 4 → ℂ) (hz : Measurable z)
    (hu : ∀ x i, ‖z x i‖ = 1) :
    0 ≤ ∫ p, E z p ∂μ.prod μ := by
  rw [integral_E μ z hz hu]
  refine Finset.sum_nonneg fun i _ => ?_
  refine Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (by norm_num)
    (add_nonneg (sq_nonneg _) (sq_nonneg _))

end Torus.Fourier

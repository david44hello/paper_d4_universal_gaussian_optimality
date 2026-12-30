-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.HorizontalBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open scoped Real Complex ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### 3D Gaussian smoothing kernel and its real Fourier integral -/

/-- Normalized 3D Gaussian smoothing density `g_δ(u) = (δ / π)^(3/2) exp(-δ ‖u‖²)` on `ℝ³`. -/
noncomputable def gauss3D (δ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-δ * ‖u‖ ^ 2)

lemma gauss3D_pos {δ : ℝ} (hδ : 0 < δ) (u : EuclideanSpace ℝ (Fin 3)) :
    0 < gauss3D δ u := by
  unfold gauss3D; positivity

lemma gauss3D_nonneg {δ : ℝ} (hδ : 0 < δ) (u : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ gauss3D δ u :=
  (gauss3D_pos hδ u).le

lemma gauss3D_neg (δ : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    gauss3D δ (-u) = gauss3D δ u := by
  simp [gauss3D]

lemma integrable_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma integral_finset_sum_aux {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun x => ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_aux s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [integral_add h1 h2, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma intervalIntegrable_finset_sum_aux {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    exact (hf c (Finset.mem_insert_self c s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {a b : ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    simp only [Finset.sum_insert hc]
    have h2 := intervalIntegrable_finset_sum_aux s (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add (hf c (Finset.mem_insert_self c s)) h2,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- 1D real Gaussian cosine Fourier integral:
`∫ x : ℝ, √(δ / π) * exp(-δ x²) * cos(2 π w x) = exp(-(π² / δ) w²)`. -/
lemma integral_gauss1D_cos {δ : ℝ} (hδ : 0 < δ) (w : ℝ) :
    ∫ x : ℝ, Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.cos (2 * Real.pi * w * x) =
      Real.exp (-(Real.pi ^ 2 / δ) * w ^ 2) := by
  have hfc := fourierIntegral_gaussian (b := (δ : ℂ)) (by simp [hδ]) (2 * Real.pi * w)
  have hsqrt_inv : Real.sqrt (δ / Real.pi) * Real.sqrt (Real.pi / δ) = 1 := by
    rw [← Real.sqrt_mul (div_pos hδ Real.pi_pos).le]
    have : (δ / Real.pi) * (Real.pi / δ) = 1 := by field_simp [hδ.ne', Real.pi_ne_zero]
    rw [this, Real.sqrt_one]
  have hrhs : (((Real.pi : ℂ) / (δ : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-((2 * Real.pi * w : ℝ) : ℂ) ^ 2 / (4 * (δ : ℂ)))).re =
      Real.sqrt (Real.pi / δ) * Real.exp (-(Real.pi ^ 2 / δ) * w ^ 2) := by
    have h1 : ((Real.pi : ℂ) / (δ : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / δ) : ℂ) := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
      rw [hhalf, ← Complex.ofReal_div, ← Complex.ofReal_cpow (div_pos Real.pi_pos hδ).le,
        ← Real.sqrt_eq_rpow]
    have h2 : Complex.exp (-((2 * Real.pi * w : ℝ) : ℂ) ^ 2 / (4 * (δ : ℂ))) =
        (Real.exp (-(Real.pi ^ 2 / δ) * w ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
      push_cast; field_simp [hδc]; ring
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hint_c : Integrable (fun x : ℝ =>
      Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) *
        Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)) volume := by
    refine (integrable_exp_neg_mul_sq hδ).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous fun x : ℝ =>
        Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (-(δ : ℂ) * (x : ℂ) ^ 2).re = -δ * x ^ 2 := by
        rw [show -(δ : ℂ) * (x : ℂ) ^ 2 = ((-δ * x ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
      have hre2 : (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)).re = 0 := by
        rw [show Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ) =
          ((2 * Real.pi * w * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
        simp
      rw [hre1, hre2, Real.exp_zero, one_mul]
  have hlhs : (∫ x : ℝ, Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)).re =
      ∫ x : ℝ, Real.exp (-δ * x ^ 2) * Real.cos (2 * Real.pi * w * x) := by
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    change (Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)).re = _
    have h1 : Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2) = (Real.exp (-δ * x ^ 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have h2 : Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ) =
        ((2 * Real.pi * w * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h1, h2, mul_comm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hreal_int : ∫ x : ℝ, Real.exp (-δ * x ^ 2) * Real.cos (2 * Real.pi * w * x) =
      Real.sqrt (Real.pi / δ) * Real.exp (-(Real.pi ^ 2 / δ) * w ^ 2) := by
    have hre := congr_arg Complex.re hfc
    have hrew : (fun x : ℝ => Complex.exp (Complex.I * (2 * Real.pi * w : ℂ) * (x : ℂ)) *
        Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2)) =
        fun x : ℝ => Complex.exp (Complex.I * ((2 * Real.pi * w : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (-(δ : ℂ) * (x : ℂ) ^ 2) := by ext x; push_cast; rfl
    have hrhs' : ((Real.pi / (δ : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(2 * Real.pi * w : ℂ) ^ 2 / (4 * (δ : ℂ)))).re =
        Real.sqrt (Real.pi / δ) * Real.exp (-(Real.pi ^ 2 / δ) * w ^ 2) := by
      simpa using hrhs
    rw [hrew, hlhs, hrhs'] at hre
    exact hre
  have hmul : (fun x : ℝ => Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.cos (2 * Real.pi * w * x)) =
      fun x => Real.sqrt (δ / Real.pi) * (Real.exp (-δ * x ^ 2) * Real.cos (2 * Real.pi * w * x)) := by
    ext x; ring
  rw [hmul, integral_const_mul, hreal_int, ← mul_assoc, hsqrt_inv, one_mul]

/-- 1D real Gaussian sine integral vanishes by oddness. -/
lemma integral_gauss1D_sin {δ : ℝ} (w : ℝ) :
    ∫ x : ℝ, Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.sin (2 * Real.pi * w * x) = 0 := by
  have hneg : (∫ x : ℝ, Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.sin (2 * Real.pi * w * x)) =
      -(∫ x : ℝ, Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.sin (2 * Real.pi * w * x)) := by
    rw [← integral_neg]
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    conv_lhs => rw [← hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Real.sin_neg]
  linarith

/-- Integrability of `gauss3D δ` on `ℝ³`. -/
lemma integrable_gauss3D {δ : ℝ} (hδ : 0 < δ) :
    Integrable (gauss3D δ) (volume : Measure (EuclideanSpace ℝ (Fin 3))) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  refine (hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding).mp ?_
  have hrew : (gauss3D δ ∘ (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.symm) = fun u : Fin 3 → ℝ =>
      ∏ i : Fin 3, (Real.sqrt (δ / Real.pi) * Real.exp (-δ * (u i) ^ 2)) := by
    ext u
    simp only [Function.comp_apply, MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp, gauss3D,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpow : Real.sqrt (δ / Real.pi) ^ 3 = (δ / Real.pi) ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos hδ Real.pi_pos).le]
      norm_num
    rw [hpow]
    congr 1
    refine Finset.prod_congr rfl fun i _ => by simp
  rw [hrew]
  exact Integrable.fintype_prod fun _ => (integrable_exp_neg_mul_sq hδ).const_mul _

/-- **3D Gaussian real cosine Fourier integral:**
`∫ u : ℝ³, gauss3D δ u * cos(2π ⟨w, u⟩) = exp(-(π² / δ) ‖w‖²)`. -/
theorem integral_gauss3D_cos {δ : ℝ} (hδ : 0 < δ) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u * Real.cos (2 * Real.pi * @inner ℝ _ _ w u) =
      Real.exp (-(Real.pi ^ 2 / δ) * ‖w‖ ^ 2) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  let fC : Fin 3 → ℝ → ℂ := fun i x =>
    (Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) : ℂ) *
      Complex.exp (((2 * Real.pi * w i * x : ℝ) : ℂ) * Complex.I)
  have hfC_int : ∀ i : Fin 3, Integrable (fC i) volume := by
    intro i
    refine ((integrable_exp_neg_mul_sq hδ).const_mul (Real.sqrt (δ / Real.pi))).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · exact (by fun_prop : Continuous (fC i)).aestronglyMeasurable
    · simp only [fC, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _),
        Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_self, Real.exp_zero, mul_one, le_rfl]
  have h1d : ∀ i : Fin 3,
      ∫ x : ℝ, fC i x = (Real.exp (-(Real.pi ^ 2 / δ) * (w i) ^ 2) : ℂ) := by
    intro i
    apply Complex.ext
    · rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM (hfC_int i),
        Complex.ofReal_re]
      have hre : (fun x : ℝ => Complex.reCLM (fC i x)) =
          fun x => Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.cos (2 * Real.pi * w i * x) := by
        ext x
        rw [Complex.reCLM_apply]
        dsimp [fC]
        rw [← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      rw [hre, integral_gauss1D_cos hδ (w i)]
    · rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM (hfC_int i),
        Complex.ofReal_im]
      have him : (fun x : ℝ => Complex.imCLM (fC i x)) =
          fun x => Real.sqrt (δ / Real.pi) * Real.exp (-δ * x ^ 2) * Real.sin (2 * Real.pi * w i * x) := by
        ext x
        rw [Complex.imCLM_apply]
        dsimp [fC]
        rw [← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rw [him, integral_gauss1D_sin (w i)]
  have hprod_int : Integrable (fun u : Fin 3 → ℝ => ∏ i : Fin 3, fC i (u i)) volume :=
    Integrable.fintype_prod hfC_int
  have hprod_val : ∫ u : Fin 3 → ℝ, ∏ i : Fin 3, fC i (u i) =
      (Real.exp (-(Real.pi ^ 2 / δ) * ‖w‖ ^ 2) : ℂ) := by
    change ∫ u : Fin 3 → ℝ, ∏ i : Fin 3, fC i (u i) ∂Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) = _
    rw [integral_fintype_prod_eq_prod (f := fC)]
    simp_rw [h1d, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum]
    congr 3
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hre_prod := congr_arg Complex.re hprod_val
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hprod_int,
    Complex.ofReal_re] at hre_prod
  have hmp_int := hmp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun u : EuclideanSpace ℝ (Fin 3) => gauss3D δ u * Real.cos (2 * Real.pi * @inner ℝ _ _ w u))
  rw [← hmp_int, ← hre_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change gauss3D δ (WithLp.toLp 2 u) * Real.cos (2 * Real.pi * @inner ℝ _ _ w (WithLp.toLp 2 u)) =
    (∏ i : Fin 3, fC i (u i)).re
  have hprod_eq : (∏ i : Fin 3, fC i (u i)) =
      (gauss3D δ (WithLp.toLp 2 u) : ℂ) *
        Complex.exp (((2 * Real.pi * @inner ℝ _ _ w (WithLp.toLp 2 u) : ℝ) : ℂ) * Complex.I) := by
    simp only [fC, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Complex.exp_sum,
      ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 1
    · rw [← Complex.ofReal_mul]
      congr 1
      simp only [gauss3D, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.exp_sum, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      have hpow : Real.sqrt (δ / Real.pi) ^ 3 = (δ / Real.pi) ^ ((3 : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos hδ Real.pi_pos).le]
        norm_num
      rw [hpow]
      congr 1; congr 1; congr 1
      refine Finset.sum_congr rfl fun i _ => by simp
    · congr 1; congr 1; congr 1
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]
      ring
  rw [hprod_eq, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- `∫ u : ℝ³, gauss3D δ u = 1` for every `δ > 0`. -/
lemma integral_gauss3D {δ : ℝ} (hδ : 0 < δ) :
    ∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u = 1 := by
  simpa using integral_gauss3D_cos hδ 0

/-- 3D Gaussian sine integral vanishes by oddness `u ↦ -u`. -/
lemma integral_gauss3D_sin (δ : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    ∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u * Real.sin (2 * Real.pi * @inner ℝ _ _ w u) = 0 := by
  have hneg : (∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u * Real.sin (2 * Real.pi * @inner ℝ _ _ w u)) =
      -(∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u * Real.sin (2 * Real.pi * @inner ℝ _ _ w u)) := by
    rw [← integral_neg]
    have hmp := Measure.measurePreserving_neg (volume : Measure (EuclideanSpace ℝ (Fin 3)))
    conv_lhs => rw [← hmp.integral_comp (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 3))).measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp [gauss3D_neg, inner_neg_right, Real.sin_neg]
  linarith

/-! ### Exact PSD Gaussian-smoothed Gram matrices `gramHalf` on half-integer shells -/

/-- Real shell wave function `ψ_r(j, x) = N_r^(-1/2) ∑_{m ∈ shellHalf r} cos(2π ⟨O_j(m+1/2), x - b_j⟩)`. -/
noncomputable def shellWaveHalf (S : FCCStack) (r : ℕ) (j : ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ m ∈ shellHalf r,
    Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m)) (x - S.b j))) /
    Real.sqrt ((shellHalf r).card : ℝ)

lemma shellWaveHalf_abs_le (S : FCCStack) (r : ℕ) (j : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    |shellWaveHalf S r j x| ≤ Real.sqrt ((shellHalf r).card : ℝ) := by
  unfold shellWaveHalf
  by_cases hcard : (shellHalf r).card = 0
  · simp [hcard]
  · have hpos : 0 < Real.sqrt ((shellHalf r).card : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard))
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    calc |∑ m ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m)) (x - S.b j))|
        ≤ ∑ m ∈ shellHalf r, |Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m)) (x - S.b j))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ shellHalf r, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
      _ = ((shellHalf r).card : ℝ) := by simp

lemma continuous_shellWaveHalf (S : FCCStack) (r : ℕ) (j : ℤ) :
    Continuous (shellWaveHalf S r j) := by
  unfold shellWaveHalf
  fun_prop

/-- Exact Gaussian-smoothed Gram matrix on half-integer shell `r`:
`gramHalf S r δ c j k = ∫ u, gauss3D δ u * ψ_r(j, c - u) * ψ_r(k, c - u)`. -/
noncomputable def gramHalf (S : FCCStack) (r : ℕ) (δ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ) : ℝ :=
  ∫ u : EuclideanSpace ℝ (Fin 3),
    gauss3D δ u * shellWaveHalf S r j (c - u) * shellWaveHalf S r k (c - u)

lemma integrable_gauss3D_mul_shellWaveHalf (S : FCCStack) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ) :
    Integrable (fun u : EuclideanSpace ℝ (Fin 3) =>
      gauss3D δ u * shellWaveHalf S r j (c - u) * shellWaveHalf S r k (c - u)) volume := by
  refine ((integrable_gauss3D hδ).const_mul ((shellHalf r).card : ℝ)).mono' ?_
    (Filter.Eventually.of_forall fun u => ?_)
  · have hc : Continuous (fun u : EuclideanSpace ℝ (Fin 3) =>
        gauss3D δ u * shellWaveHalf S r j (c - u) * shellWaveHalf S r k (c - u)) := by
      have hg : Continuous (gauss3D δ) := by unfold gauss3D; fun_prop
      exact (hg.mul ((continuous_shellWaveHalf S r j).comp (continuous_const.sub continuous_id))).mul
        ((continuous_shellWaveHalf S r k).comp (continuous_const.sub continuous_id))
    exact hc.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ u)]
    have h1 := shellWaveHalf_abs_le S r j (c - u)
    have h2 := shellWaveHalf_abs_le S r k (c - u)
    have hmul : |shellWaveHalf S r j (c - u)| * |shellWaveHalf S r k (c - u)| ≤ ((shellHalf r).card : ℝ) := by
      calc |shellWaveHalf S r j (c - u)| * |shellWaveHalf S r k (c - u)|
          ≤ Real.sqrt ((shellHalf r).card : ℝ) * Real.sqrt ((shellHalf r).card : ℝ) :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.sqrt_nonneg _)
        _ = ((shellHalf r).card : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
    calc gauss3D δ u * |shellWaveHalf S r j (c - u)| * |shellWaveHalf S r k (c - u)|
        = gauss3D δ u * (|shellWaveHalf S r j (c - u)| * |shellWaveHalf S r k (c - u)|) := by ring
      _ ≤ gauss3D δ u * ((shellHalf r).card : ℝ) :=
          mul_le_mul_of_nonneg_left hmul (gauss3D_nonneg hδ u)
      _ = ((shellHalf r).card : ℝ) * gauss3D δ u := by ring

lemma gramHalf_symm (S : FCCStack) (r : ℕ) (δ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ) :
    gramHalf S r δ c j k = gramHalf S r δ c k j := by
  unfold gramHalf
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => by ring)

/-- **Positive semidefiniteness of `gramHalf`:** for any finite index set `ι` and real weights `α`,
`∑_{j, k ∈ ι} α j * α k * gramHalf S r δ c j k ≥ 0`. -/
theorem gramHalf_psd (S : FCCStack) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (ι : Finset ℤ) (α : ℤ → ℝ) :
    0 ≤ ∑ j ∈ ι, ∑ k ∈ ι, α j * α k * gramHalf S r δ c j k := by
  have heq : (∑ j ∈ ι, ∑ k ∈ ι, α j * α k * gramHalf S r δ c j k) =
      ∫ u : EuclideanSpace ℝ (Fin 3),
        gauss3D δ u * (∑ j ∈ ι, α j * shellWaveHalf S r j (c - u)) ^ 2 := by
    have hinner : ∀ j ∈ ι,
        (∑ k ∈ ι, α j * α k * gramHalf S r δ c j k) =
        ∫ u : EuclideanSpace ℝ (Fin 3),
          ∑ k ∈ ι, α j * α k * (gauss3D δ u * shellWaveHalf S r j (c - u) * shellWaveHalf S r k (c - u)) := by
      intro j _
      rw [integral_finset_sum_aux _ (fun k _ => (integrable_gauss3D_mul_shellWaveHalf S r hδ c j k).const_mul _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gramHalf, ← integral_const_mul]
    rw [Finset.sum_congr rfl hinner, ← integral_finset_sum_aux _ (fun j _ =>
      integrable_finset_sum_aux _ (fun k _ => (integrable_gauss3D_mul_shellWaveHalf S r hδ c j k).const_mul _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [heq]
  exact integral_nonneg fun u => mul_nonneg (gauss3D_nonneg hδ u) (sq_nonneg _)

/-- **Schur-product PSD theorem:** if `K(t) = ∫ ξ in Icc (-L) L, K_hat ξ * cos(2π ξ t)` with
`K_hat ≥ 0` integrable on `[-L, L]`, then `∑_{j, k ∈ ι} K(z_j - z_k) * gramHalf S r δ c j k ≥ 0`. -/
theorem gramHalf_kernel_psd (S : FCCStack) (r : ℕ) {δ L : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (ι : Finset ℤ) (z : ℤ → ℝ)
    (K K_hat : ℝ → ℝ)
    (hK_int : IntegrableOn K_hat (Set.Icc (-L) L) volume)
    (hK_nonneg : ∀ ξ ∈ Set.Icc (-L) L, 0 ≤ K_hat ξ)
    (hK_rep : ∀ t : ℝ, K t = ∫ ξ in Set.Icc (-L) L, K_hat ξ * Real.cos (2 * Real.pi * ξ * t)) :
    0 ≤ ∑ j ∈ ι, ∑ k ∈ ι, K (z j - z k) * gramHalf S r δ c j k := by
  have hint_term : ∀ j k : ℤ,
      IntegrableOn (fun ξ : ℝ => K_hat ξ * Real.cos (2 * Real.pi * ξ * (z j - z k)) * gramHalf S r δ c j k)
        (Set.Icc (-L) L) volume := by
    intro j k
    refine (hK_int.norm.const_mul |gramHalf S r δ c j k|).mono' ?_
      (Filter.Eventually.of_forall fun ξ => ?_)
    · exact ((hK_int.aestronglyMeasurable.mul
        (by fun_prop : Continuous fun ξ : ℝ => Real.cos (2 * Real.pi * ξ * (z j - z k))).aestronglyMeasurable).mul
        aestronglyMeasurable_const)
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |K_hat ξ| * |Real.cos (2 * Real.pi * ξ * (z j - z k))| * |gramHalf S r δ c j k|
          ≤ |K_hat ξ| * 1 * |gramHalf S r δ c j k| := by
            gcongr; exact Real.abs_cos_le_one _
        _ = |gramHalf S r δ c j k| * ‖K_hat ξ‖ := by rw [Real.norm_eq_abs]; ring
  have heq : (∑ j ∈ ι, ∑ k ∈ ι, K (z j - z k) * gramHalf S r δ c j k) =
      ∫ ξ in Set.Icc (-L) L, K_hat ξ *
        ((∑ j ∈ ι, ∑ k ∈ ι, Real.cos (2 * Real.pi * ξ * z j) * Real.cos (2 * Real.pi * ξ * z k) * gramHalf S r δ c j k) +
         (∑ j ∈ ι, ∑ k ∈ ι, Real.sin (2 * Real.pi * ξ * z j) * Real.sin (2 * Real.pi * ξ * z k) * gramHalf S r δ c j k)) := by
    have h1 : ∀ j ∈ ι, (∑ k ∈ ι, K (z j - z k) * gramHalf S r δ c j k) =
        ∫ ξ in Set.Icc (-L) L, ∑ k ∈ ι, K_hat ξ * Real.cos (2 * Real.pi * ξ * (z j - z k)) * gramHalf S r δ c j k := by
      intro j _
      rw [integral_finset_sum_aux _ (fun k _ => hint_term j k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hK_rep, ← integral_mul_const]
    rw [Finset.sum_congr rfl h1, ← integral_finset_sum_aux _ (fun j _ =>
      integrable_finset_sum_aux _ (fun k _ => hint_term j k))]
    refine setIntegral_congr_fun measurableSet_Icc fun ξ _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcos : Real.cos (2 * Real.pi * ξ * (z j - z k)) =
        Real.cos (2 * Real.pi * ξ * z j) * Real.cos (2 * Real.pi * ξ * z k) +
        Real.sin (2 * Real.pi * ξ * z j) * Real.sin (2 * Real.pi * ξ * z k) := by
      rw [mul_sub, Real.cos_sub]
    rw [hcos]; ring
  rw [heq]
  refine setIntegral_nonneg measurableSet_Icc fun ξ hξ => ?_
  exact mul_nonneg (hK_nonneg ξ hξ) (add_nonneg
    (gramHalf_psd S r hδ c ι (fun j => Real.cos (2 * Real.pi * ξ * z j)))
    (gramHalf_psd S r hδ c ι (fun j => Real.sin (2 * Real.pi * ξ * z j))))

/-- Exact finite-sum expansion of `gramHalf`:
`gramHalf S r δ c j k = (1 / N_r) ∑_{m₁, m₂ ∈ shellHalf r} exp(-(π²/δ) ‖O_j(m₁+1/2) - O_k(m₂+1/2)‖²) * cos(2π(⟨O_j(m₁+1/2), c - b_j⟩ - ⟨O_k(m₂+1/2), c - b_k⟩))`. -/
theorem gramHalf_eq_sum (S : FCCStack) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ) :
    gramHalf S r δ c j k =
      (1 / ((shellHalf r).card : ℝ)) *
        ∑ m₁ ∈ shellHalf r, ∑ m₂ ∈ shellHalf r,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - S.O k (dualHalfVec m₂)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k))) := by
  by_cases hcard : (shellHalf r).card = 0
  · have hemp : shellHalf r = ∅ := Finset.card_eq_zero.mp hcard
    simp [gramHalf, shellWaveHalf, hemp]
  · have hcard_pos : (0 : ℝ) < ((shellHalf r).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    -- Negation involution on `shellHalf r`: `m ↦ fun i => -1 - m i` negates `dualHalfVec m`!
    let negHalf : (Fin 3 → ℤ) → (Fin 3 → ℤ) := fun m i => -1 - m i
    have hneg_vec : ∀ m : Fin 3 → ℤ, dualHalfVec (negHalf m) = -dualHalfVec m := by
      intro m; ext i; simp [dualHalfVec, negHalf]; ring
    have hneg_mem : ∀ m ∈ shellHalf r, negHalf m ∈ shellHalf r := by
      intro m hm
      rw [mem_shellHalf_iff] at hm ⊢
      unfold fourNormHalf at hm ⊢
      have h1 : ∀ z : ℤ, (2 * (-1 - z) + 1).natAbs = (2 * z + 1).natAbs := fun z => by omega
      simp only [negHalf, h1]; exact hm
    have hneg_inv : ∀ m, negHalf (negHalf m) = m := fun m => by ext i; simp [negHalf]
    -- Rewrite integrand as `(1 / N) ∑_{m₁, m₂} gauss3D δ u * cos(A - B)`
    have hint_eq : ∀ u : EuclideanSpace ℝ (Fin 3),
        gauss3D δ u * shellWaveHalf S r j (c - u) * shellWaveHalf S r k (c - u) =
        (1 / ((shellHalf r).card : ℝ)) *
          ∑ m₁ ∈ shellHalf r, ∑ m₂ ∈ shellHalf r,
            gauss3D δ u *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                        @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k)) -
                        2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁) - S.O k (dualHalfVec m₂)) u) := by
      intro u
      unfold shellWaveHalf
      have hdiv : (∑ m₁ ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j))) /
            Real.sqrt ((shellHalf r).card : ℝ) *
          ((∑ m₂ ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) /
            Real.sqrt ((shellHalf r).card : ℝ)) =
          (1 / ((shellHalf r).card : ℝ)) *
            ∑ m₁ ∈ shellHalf r, ∑ m₂ ∈ shellHalf r,
              Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j)) *
              Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k)) := by
        rw [div_mul_div_comm, Real.mul_self_sqrt hcard_pos.le, Finset.sum_mul_sum, one_div, div_eq_inv_mul]
      rw [mul_assoc, hdiv]
      rw [show gauss3D δ u * ((1 / ((shellHalf r).card : ℝ)) *
            ∑ m₁ ∈ shellHalf r, ∑ m₂ ∈ shellHalf r,
              Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j)) *
              Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) =
          (1 / ((shellHalf r).card : ℝ)) *
            ∑ m₁ ∈ shellHalf r, ∑ m₂ ∈ shellHalf r,
              gauss3D δ u *
                (Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j)) *
                 Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) by
        rw [← mul_assoc, mul_comm (gauss3D δ u), mul_assoc, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun m₁ _ => by rw [Finset.mul_sum]]
      congr 1
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      -- Use `cos α cos β = (1/2)(cos(α - β) + cos(α + β))` and reindex `m₂ ↦ negHalf m₂` on the `+` sum!
      have hprod_cos : ∀ m₂ ∈ shellHalf r,
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j)) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k)) =
          (1 / 2 : ℝ) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j) -
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) +
          (1 / 2 : ℝ) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j) +
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) := by
        intro m₂ _
        have h1 := Real.cos_sub (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j))
          (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))
        have h2 := Real.cos_add (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j))
          (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))
        rw [← mul_sub] at h1
        rw [← mul_add] at h2
        linarith
      have hsum_plus :
          ∑ m₂ ∈ shellHalf r,
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j) +
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) =
          ∑ m₂ ∈ shellHalf r,
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j) -
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) := by
        refine Finset.sum_bij (fun m₂ _ => negHalf m₂) (fun m₂ hm₂ => hneg_mem m₂ hm₂)
          (fun a _ b _ h => by have := congr_arg negHalf h; rwa [hneg_inv, hneg_inv] at this)
          (fun m₂ hm₂ => ⟨negHalf m₂, hneg_mem m₂ hm₂, hneg_inv m₂⟩) (fun m₂ _ => ?_)
        rw [hneg_vec, map_neg, inner_neg_left, sub_neg_eq_add]
      have hstep : ∑ m₂ ∈ shellHalf r,
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j)) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k)) =
          ∑ m₂ ∈ shellHalf r,
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - u - S.b j) -
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - u - S.b k))) := by
        rw [Finset.sum_congr rfl hprod_cos, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hsum_plus]
        ring
      rw [← Finset.mul_sum, hstep, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      congr 2
      have ha1 : c - u - S.b j = (c - S.b j) - u := by abel
      have ha2 : c - u - S.b k = (c - S.b k) - u := by abel
      rw [ha1, ha2, inner_sub_right, inner_sub_right, inner_sub_left]
      have hsub1 : @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k - u) =
          @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k) - @inner ℝ _ _ (S.O k (dualHalfVec m₂)) u :=
        inner_sub_right _ _ _
      rw [hsub1]; ring
    unfold gramHalf
    simp_rw [hint_eq]
    rw [integral_const_mul]
    congr 1
    have hint_m : ∀ m₁ m₂ : Fin 3 → ℤ,
        Integrable (fun u : EuclideanSpace ℝ (Fin 3) =>
          gauss3D δ u *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k)) -
                      2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁) - S.O k (dualHalfVec m₂)) u)) volume := by
      intro m₁ m₂
      refine (integrable_gauss3D hδ).mono' ?_ (Filter.Eventually.of_forall fun u => ?_)
      · exact (by unfold gauss3D; fun_prop : Continuous _).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ u)]
        exact mul_le_of_le_one_right (gauss3D_nonneg hδ u) (Real.abs_cos_le_one _)
    rw [integral_finset_sum_aux _ (fun m₁ _ => integrable_finset_sum_aux _ (fun m₂ _ => hint_m m₁ m₂))]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [integral_finset_sum_aux _ (fun m₂ _ => hint_m m₁ m₂)]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    set A := 2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                            @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k))
    set w := S.O j (dualHalfVec m₁) - S.O k (dualHalfVec m₂)
    have hsplit : (fun u : EuclideanSpace ℝ (Fin 3) =>
        gauss3D δ u * Real.cos (A - 2 * Real.pi * @inner ℝ _ _ w u)) =
        fun u => Real.cos A * (gauss3D δ u * Real.cos (2 * Real.pi * @inner ℝ _ _ w u)) +
                 Real.sin A * (gauss3D δ u * Real.sin (2 * Real.pi * @inner ℝ _ _ w u)) := by
      ext u; rw [Real.cos_sub]; ring
    have hint_c : Integrable (fun u : EuclideanSpace ℝ (Fin 3) =>
        gauss3D δ u * Real.cos (2 * Real.pi * @inner ℝ _ _ w u)) volume := by
      refine (integrable_gauss3D hδ).mono' (by unfold gauss3D; fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ u)]
          exact mul_le_of_le_one_right (gauss3D_nonneg hδ u) (Real.abs_cos_le_one _))
    have hint_s : Integrable (fun u : EuclideanSpace ℝ (Fin 3) =>
        gauss3D δ u * Real.sin (2 * Real.pi * @inner ℝ _ _ w u)) volume := by
      refine (integrable_gauss3D hδ).mono' (by unfold gauss3D; fun_prop : Continuous _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ u)]
          exact mul_le_of_le_one_right (gauss3D_nonneg hδ u) (Real.abs_sin_le_one _))
    rw [hsplit, integral_add (hint_c.const_mul _) (hint_s.const_mul _),
      integral_const_mul, integral_const_mul, integral_gauss3D_cos hδ w, integral_gauss3D_sin δ w]
    ring

/-! ### Finite Fejér cosine inequality for `gramHalf` (Section 4 & 5 without Herglotz!) -/

private lemma integral_cos_mul_cos_two_pi (m k : ℤ) (hk : 0 < k) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ) =
      if m = k ∨ m = -k then Real.pi else 0 := by
  have hint_cos : ∀ n : ℤ,
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * θ) =
        if n = 0 then 2 * Real.pi else 0 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp
    · rw [if_neg hn]
      have hnr : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun t : ℝ => Real.sin ((n : ℝ) * t) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) θ := by
          simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
        have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * θ)).comp θ h1).div_const (n : ℝ)
        rwa [mul_div_cancel_right₀ _ hnr] at h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hsin : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
        rw [show (n : ℝ) * (2 * Real.pi) = ((2 * n : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi (2 * n)
      simp [hsin]
  have hprod : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ => (1 / 2 : ℝ) * Real.cos (((m - k : ℤ) : ℝ) * θ) +
               (1 / 2 : ℝ) * Real.cos (((m + k : ℤ) : ℝ) * θ) := by
    ext θ
    have h1 := Real.cos_sub ((m : ℝ) * θ) ((k : ℝ) * θ)
    have h2 := Real.cos_add ((m : ℝ) * θ) ((k : ℝ) * θ)
    have ha : ((m - k : ℤ) : ℝ) * θ = (m : ℝ) * θ - (k : ℝ) * θ := by push_cast; ring
    have hb : ((m + k : ℤ) : ℝ) * θ = (m : ℝ) * θ + (k : ℝ) * θ := by push_cast; ring
    rw [ha, hb]; linarith
  rw [hprod, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hint_cos (m - k), hint_cos (m + k)]
  by_cases h1 : m = k
  · subst h1
    have hne : m + m ≠ 0 := by omega
    simp [hne]
  · by_cases h2 : m = -k
    · subst h2
      have hne : -k - k ≠ 0 := by omega
      simp [hne, h1]
    · have ha : m - k ≠ 0 := by omega
      have hb : m + k ≠ 0 := by omega
      simp [h1, h2, ha, hb]

/-- **Finite Fejér cosine inequality on `M`-blocks:** for any `M ≥ 1`, any base index `j₀`, and any
even `n` with `1 ≤ n < M`:
`(1/M) ∑_{r<M} G_{j₀+r, j₀+r} - (1/M) ∑_{r<M-n} G_{j₀+r, j₀+r+n}
  ≤ n² * ((1/M) ∑_{r<M} G_{j₀+r, j₀+r} + (1/M) ∑_{r<M-1} G_{j₀+r, j₀+r+1})`. -/
theorem gramHalf_fejer_even_bound (S : FCCStack) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (j₀ : ℤ) {M n : ℕ} (hM : 0 < M) (hn_even : Even n)
    (hn_pos : 0 < n) (hn_lt : n < M) :
    (1 / (M : ℝ)) * (∑ p ∈ Finset.range M, gramHalf S r δ c (j₀ + p) (j₀ + p)) -
      (1 / (M : ℝ)) * (∑ p ∈ Finset.range (M - n), gramHalf S r δ c (j₀ + p) (j₀ + p + n)) ≤
      (n : ℝ) ^ 2 *
        ((1 / (M : ℝ)) * (∑ p ∈ Finset.range M, gramHalf S r δ c (j₀ + p) (j₀ + p)) +
         (1 / (M : ℝ)) * (∑ p ∈ Finset.range (M - 1), gramHalf S r δ c (j₀ + p) (j₀ + p + 1))) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  -- Prove the scalar inequality for EVERY sequence `a : ℕ → ℝ`, then integrate against `gauss3D δ u`!
  have hscalar : ∀ a : ℕ → ℝ,
      (∑ p ∈ Finset.range M, a p * a p) -
        (∑ p ∈ Finset.range (M - n), a p * a (p + n)) ≤
      (n : ℝ) ^ 2 *
        ((∑ p ∈ Finset.range M, a p * a p) +
         (∑ p ∈ Finset.range (M - 1), a p * a (p + 1))) := by
    intro a
    let F : ℝ → ℝ := fun θ =>
      (∑ p ∈ Finset.range M, a p * Real.cos ((p : ℝ) * θ)) ^ 2 +
      (∑ p ∈ Finset.range M, a p * Real.sin ((p : ℝ) * θ)) ^ 2
    have hF_nonneg : ∀ θ : ℝ, 0 ≤ F θ := fun θ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hF_expand : ∀ θ : ℝ,
        F θ = ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          a p * a q * Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) := by
      intro θ
      dsimp [F]
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have harg : (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ = (p : ℝ) * θ - (q : ℝ) * θ := by push_cast; ring
      rw [harg, Real.cos_sub]; ring
    -- Integrate `F θ * (1 - cos(n(θ - π))) ≤ F θ * (n² (1 - cos(θ - π)))` on `[0, 2π]`
    have hpt : ∀ θ : ℝ,
        F θ * (1 - Real.cos ((n : ℝ) * θ)) ≤ F θ * ((n : ℝ) ^ 2 * (1 + Real.cos θ)) := by
      intro θ
      apply mul_le_mul_of_nonneg_left _ (hF_nonneg θ)
      have h1 := one_sub_cos_int_mul_le (n : ℤ) (θ - Real.pi)
      have hcos_n : Real.cos (((n : ℤ) : ℝ) * (θ - Real.pi)) = Real.cos ((n : ℝ) * θ) := by
        rcases hn_even with ⟨k, rfl⟩
        rw [Int.cast_natCast]
        have harg : ((k + k : ℕ) : ℝ) * (θ - Real.pi) = (k + k : ℕ) * θ - (k : ℕ) * (2 * Real.pi) := by
          push_cast; ring
        rw [harg, Real.cos_sub_nat_mul_two_pi]
      have hcos_1 : Real.cos (θ - Real.pi) = -Real.cos θ := by
        rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]; ring
      rw [hcos_n, hcos_1] at h1
      simpa using h1
    have hint_le :
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * (1 - Real.cos ((n : ℝ) * θ)) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * ((n : ℝ) ^ 2 * (1 + Real.cos θ)) :=
      intervalIntegral.integral_mono_on (by positivity)
        (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _)
        (fun θ _ => hpt θ)
    -- Compute `∫_0^{2π} F θ * 1 = 2π ∑_{p<M} a_p²` and `∫_0^{2π} F θ * cos(k θ) = 2π ∑_{p<M-k} a_p a_{p+k}`
    have hF_int0 : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ =
        2 * Real.pi * ∑ p ∈ Finset.range M, a p * a p := by
      simp_rw [hF_expand]
      rw [intervalIntegral_finset_sum_aux _ (fun p _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hinner : ∀ p ∈ Finset.range M,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ q ∈ Finset.range M, a p * a q * Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) =
          2 * Real.pi * (a p * a p) := by
        intro p hp
        rw [intervalIntegral_finset_sum_aux _ (fun q _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hterm : ∀ q ∈ Finset.range M,
            ∫ θ in (0 : ℝ)..(2 * Real.pi), a p * a q * Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) =
            if q = p then 2 * Real.pi * (a p * a p) else 0 := by
          intro q _
          rw [intervalIntegral.integral_const_mul]
          by_cases hqp : q = p
          · subst hqp; simp; ring
          · rw [if_neg hqp]
            have hne : ((p : ℤ) - (q : ℤ)) ≠ 0 := by omega
            have hnr : (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hne
            have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
                HasDerivAt (fun t : ℝ => Real.sin ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t) / (((p : ℤ) - (q : ℤ) : ℤ) : ℝ))
                  (Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ)) θ := by
              intro θ _
              have h1 : HasDerivAt (fun t : ℝ => (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * t)
                  (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) θ := by simpa using (hasDerivAt_id θ).const_mul _
              have h2 := ((Real.hasDerivAt_sin ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ)).comp θ h1).div_const
                ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ))
              rwa [mul_div_cancel_right₀ _ hnr] at h2
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
              (Continuous.intervalIntegrable (by fun_prop) _ _)]
            have hsin : Real.sin ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) = 0 := by
              rw [show (((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * (2 * Real.pi) =
                  ((2 * ((p : ℤ) - (q : ℤ)) : ℤ) : ℝ) * Real.pi by push_cast; ring]
              exact Real.sin_int_mul_pi _
            rw [hsin]; simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hp]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have hF_intk : ∀ k : ℕ, 0 < k → k < M →
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * Real.cos ((k : ℝ) * θ) =
          2 * Real.pi * ∑ p ∈ Finset.range (M - k), a p * a (p + k) := by
      intro k hk0 hkM
      have hrew : (fun θ : ℝ => F θ * Real.cos ((k : ℝ) * θ)) =
          fun θ => ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            a p * a q * (Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) * Real.cos (((k : ℤ) : ℝ) * θ)) := by
        ext θ
        rw [hF_expand, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => by push_cast; ring
      rw [hrew, intervalIntegral_finset_sum_aux _ (fun p _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
      have hinner : ∀ p ∈ Finset.range M,
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            ∑ q ∈ Finset.range M, a p * a q *
              (Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) * Real.cos (((k : ℤ) : ℝ) * θ)) =
          (if p + k < M then Real.pi * (a p * a (p + k)) else 0) +
          (if k ≤ p then Real.pi * (a p * a (p - k)) else 0) := by
        intro p hp
        rw [Finset.mem_range] at hp
        rw [intervalIntegral_finset_sum_aux _ (fun q _ => Continuous.intervalIntegrable (by fun_prop) _ _)]
        have hterm : ∀ q ∈ Finset.range M,
            ∫ θ in (0 : ℝ)..(2 * Real.pi),
              a p * a q * (Real.cos ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * θ) * Real.cos (((k : ℤ) : ℝ) * θ)) =
            (if q = p + k then Real.pi * (a p * a q) else 0) +
            (if k ≤ p ∧ q = p - k then Real.pi * (a p * a q) else 0) := by
          intro q _
          rw [intervalIntegral.integral_const_mul, integral_cos_mul_cos_two_pi ((p : ℤ) - (q : ℤ)) (k : ℤ) (by omega)]
          by_cases hq1 : q = p + k
          · have h1 : (p : ℤ) - (q : ℤ) = (k : ℤ) ∨ (p : ℤ) - (q : ℤ) = -(k : ℤ) := Or.inr (by omega)
            have h2 : ¬ (k ≤ p ∧ q = p - k) := by omega
            rw [if_pos h1, if_pos hq1, if_neg h2]; ring
          · by_cases hq2 : k ≤ p ∧ q = p - k
            · have h1 : (p : ℤ) - (q : ℤ) = (k : ℤ) ∨ (p : ℤ) - (q : ℤ) = -(k : ℤ) := Or.inl (by omega)
              rw [if_pos h1, if_neg hq1, if_pos hq2]; ring
            · have h1 : ¬ ((p : ℤ) - (q : ℤ) = (k : ℤ) ∨ (p : ℤ) - (q : ℤ) = -(k : ℤ)) := by omega
              rw [if_neg h1, if_neg hq1, if_neg hq2]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_ite_eq']; simp [Finset.mem_range]
        · by_cases hkp : k ≤ p
          · simp only [hkp, true_and, ↓reduceIte]
            rw [Finset.sum_ite_eq']; simp [Finset.mem_range, show p - k < M by omega]
          · simp [hkp]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
      have hs1 : (∑ p ∈ Finset.range M, if p + k < M then Real.pi * (a p * a (p + k)) else 0) =
          Real.pi * ∑ p ∈ Finset.range (M - k), a p * a (p + k) := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hs2 : (∑ p ∈ Finset.range M, if k ≤ p then Real.pi * (a p * a (p - k)) else 0) =
          Real.pi * ∑ p ∈ Finset.range (M - k), a p * a (p + k) := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_bij (fun p _ => p - k) ?_ ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢; omega
        · intro p₁ hp₁ p₂ hp₂ h; simp only [Finset.mem_filter, Finset.mem_range] at hp₁ hp₂; omega
        · intro q hq; simp only [Finset.mem_range] at hq
          refine ⟨q + k, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_range]; omega
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_range] at hp
          have heq : p - k + k = p := by omega
          rw [heq]; ring
      rw [hs1, hs2]; ring
    have hlhs_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * (1 - Real.cos ((n : ℝ) * θ)) =
        2 * Real.pi * ((∑ p ∈ Finset.range M, a p * a p) -
          (∑ p ∈ Finset.range (M - n), a p * a (p + n))) := by
      have hsub : (fun θ : ℝ => F θ * (1 - Real.cos ((n : ℝ) * θ))) =
          fun θ => F θ - F θ * Real.cos ((n : ℝ) * θ) := by ext θ; ring
      rw [hsub, intervalIntegral.integral_sub
        (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _),
        hF_int0, hF_intk n hn_pos hn_lt]
      ring
    have hrhs_eval : ∫ θ in (0 : ℝ)..(2 * Real.pi), F θ * ((n : ℝ) ^ 2 * (1 + Real.cos θ)) =
        2 * Real.pi * ((n : ℝ) ^ 2 * ((∑ p ∈ Finset.range M, a p * a p) +
          (∑ p ∈ Finset.range (M - 1), a p * a (p + 1)))) := by
      have hadd : (fun θ : ℝ => F θ * ((n : ℝ) ^ 2 * (1 + Real.cos θ))) =
          fun θ => (n : ℝ) ^ 2 * (F θ + F θ * Real.cos ((1 : ℕ) * θ)) := by ext θ; simp; ring
      rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _)
        (Continuous.intervalIntegrable (by dsimp [F]; fun_prop) _ _),
        hF_int0, hF_intk 1 one_pos (by omega)]
      ring
    rw [hlhs_eval, hrhs_eval] at hint_le
    nlinarith [Real.pi_pos]
  -- Now integrate `hscalar (fun p => shellWaveHalf S r (j₀ + p) (c - u))` against `gauss3D δ u`!
  have h1 : (∑ p ∈ Finset.range M, gramHalf S r δ c (j₀ + p) (j₀ + p)) -
      (∑ p ∈ Finset.range (M - n), gramHalf S r δ c (j₀ + p) (j₀ + p + n)) ≤
      (n : ℝ) ^ 2 *
        ((∑ p ∈ Finset.range M, gramHalf S r δ c (j₀ + p) (j₀ + p)) +
         (∑ p ∈ Finset.range (M - 1), gramHalf S r δ c (j₀ + p) (j₀ + p + 1))) := by
    have hL : (∑ p ∈ Finset.range M, gramHalf S r δ c (j₀ + p) (j₀ + p)) -
        (∑ p ∈ Finset.range (M - n), gramHalf S r δ c (j₀ + p) (j₀ + p + n)) =
        ∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u *
          ((∑ p ∈ Finset.range M, shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u)) -
           (∑ p ∈ Finset.range (M - n), shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + n) (c - u))) := by
      simp only [gramHalf]
      rw [← integral_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u))
            (Finset.range M) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p)),
          ← integral_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + n) (c - u))
            (Finset.range (M - n)) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p + n)),
          ← integral_sub
            (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u))
              (Finset.range M) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p)))
            (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + n) (c - u))
              (Finset.range (M - n)) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p + n)))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
    have hR : (n : ℝ) ^ 2 *
        ((∑ p ∈ Finset.range M, gramHalf S r δ c (j₀ + p) (j₀ + p)) +
         (∑ p ∈ Finset.range (M - 1), gramHalf S r δ c (j₀ + p) (j₀ + p + 1))) =
        ∫ u : EuclideanSpace ℝ (Fin 3), gauss3D δ u *
          ((n : ℝ) ^ 2 *
            ((∑ p ∈ Finset.range M, shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u)) +
             (∑ p ∈ Finset.range (M - 1), shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + 1) (c - u)))) := by
      simp only [gramHalf]
      rw [← integral_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u))
            (Finset.range M) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p)),
          ← integral_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + 1) (c - u))
            (Finset.range (M - 1)) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p + 1)),
          ← integral_add
            (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u))
              (Finset.range M) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p)))
            (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + 1) (c - u))
              (Finset.range (M - 1)) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p + 1))),
          ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      dsimp only
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by ring
      · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [hL, hR]
    refine integral_mono ?_ ?_ (fun u => ?_)
    · have := (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u))
          (Finset.range M) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p))).sub
        (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + n) (c - u))
          (Finset.range (M - n)) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p + n)))
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.sub_apply]
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ => by ring
    · have := ((integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p) (c - u))
          (Finset.range M) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p))).add
        (integrable_finset_sum_aux (f := fun (p : ℕ) u => gauss3D δ u * shellWaveHalf S r (j₀ + p) (c - u) * shellWaveHalf S r (j₀ + p + 1) (c - u))
          (Finset.range (M - 1)) (fun p _ => integrable_gauss3D_mul_shellWaveHalf S r hδ c (j₀ + p) (j₀ + p + 1)))).const_mul ((n : ℝ) ^ 2)
      refine this.congr (Filter.Eventually.of_forall fun u => ?_)
      simp only [Pi.add_apply]
      rw [mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun p _ => by ring
      · rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    · apply mul_le_mul_of_nonneg_left _ (gauss3D_nonneg hδ u)
      simpa [add_assoc] using hscalar (fun p => shellWaveHalf S r (j₀ + (p : ℤ)) (c - u))
  have hdiv := mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hMpos.le)
  linarith

/-! ### 3D FCC Poisson summation for smoothed layer averages `layerAvgCos` -/

/-- Gaussian-smoothed average of `cos(2π ⟨w, x - b⟩)` over layer `j` centered at `c`. -/
noncomputable def layerAvgCos (S : FCCStack) (δ : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (j : ℤ) (w b : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
    gauss3D δ (S.O j (toEuclid3 v.1) + S.b j - c) *
      Real.cos (2 * Real.pi * @inner ℝ _ _ w (S.O j (toEuclid3 v.1) + S.b j - b))

/-- Exact 3D FCC Poisson summation for `layerAvgCos`:
`layerAvgCos S δ c j w b = ∑'_{η ∈ D₃*} exp(-(π²/δ) ‖O_j η - w‖²) cos(2π(⟨O_j η, c - b_j⟩ - ⟨w, c - b⟩))`. -/
theorem layerAvgCos_poisson (S : FCCStack) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (j : ℤ) (w b : EuclideanSpace ℝ (Fin 3)) :
    layerAvgCos S δ c j w b =
      (∑' m : Fin 3 → ℤ,
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualIntVec m) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
                                    @inner ℝ _ _ w (c - b)))) +
      (∑' m : Fin 3 → ℤ,
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
                                    @inner ℝ _ _ w (c - b)))) := by
  -- Pull back to `y = O_j⁻¹ (c - b_j)` and `ξ = O_j⁻¹ w`, with constant phase `φ = 2π ⟨w, b_j - b⟩`!
  let y : EuclideanSpace ℝ (Fin 3) := (S.O j).symm (c - S.b j)
  let ξ : EuclideanSpace ℝ (Fin 3) := (S.O j).symm w
  let φ : ℝ := 2 * Real.pi * @inner ℝ _ _ w (S.b j - b)
  have hnorm_v : ∀ v : Fin 3 → ℤ,
      ‖S.O j (toEuclid3 v) + S.b j - c‖ ^ 2 = ‖toEuclid3 v - y‖ ^ 2 := by
    intro v
    have h1 : S.O j (toEuclid3 v) + S.b j - c = S.O j (toEuclid3 v - y) := by
      simp [y, map_sub]; abel
    rw [h1, (S.O j).norm_map]
  have hinner_v : ∀ v : Fin 3 → ℤ,
      2 * Real.pi * @inner ℝ _ _ w (S.O j (toEuclid3 v) + S.b j - b) =
        2 * Real.pi * @inner ℝ _ _ ξ (toEuclid3 v) + φ := by
    intro v
    have h1 : S.O j (toEuclid3 v) + S.b j - b = S.O j (toEuclid3 v) + (S.b j - b) := by abel
    have h2 : @inner ℝ _ _ w (S.O j (toEuclid3 v)) = @inner ℝ _ _ ξ (toEuclid3 v) := by
      simpa [ξ] using (S.O j).inner_map_map ξ (toEuclid3 v)
    rw [h1, inner_add_right, h2]
    dsimp [φ]; ring
  -- Complex 3D sum: `2 * (δ/π)^(3/2) * exp(i φ) * ∑'_{v : D3} exp(-δ ‖v - y‖² + 2π i ⟨ξ, v⟩)`
  let gC : (Fin 3 → ℤ) → ℂ := fun v =>
    (Real.exp (-δ * ‖toEuclid3 v - y‖ ^ 2) : ℂ) *
      Complex.exp (((2 * Real.pi * @inner ℝ _ _ ξ (toEuclid3 v) : ℝ) : ℂ) * Complex.I)
  have hgC_norm : ∀ i : Fin 3,
      Summable (fun n : ℤ => ‖Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * (ξ i : ℂ) * (n : ℂ))‖) := by
    intro i
    have hrew : ∀ n : ℤ,
        ‖Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
          2 * Real.pi * Complex.I * (ξ i : ℂ) * (n : ℂ))‖ =
        Real.exp (-δ * ((n : ℝ) - y i) ^ 2) := by
      intro n
      have hexp : -(δ : ℂ) * ((n : ℂ) - y i) ^ 2 + 2 * Real.pi * Complex.I * (ξ i : ℂ) * (n : ℂ) =
          ((-δ * ((n : ℝ) - y i) ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * ξ i * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring_nf
    simp_rw [hrew]
    exact summable_exp_neg_int_sq_shift hδ (y i)
  have hgC_norm_alt : ∀ i : Fin 3,
      Summable (fun n : ℤ => ‖Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (n : ℂ))‖) := by
    intro i
    have hrew : ∀ n : ℤ,
        ‖Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
          2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (n : ℂ))‖ =
        Real.exp (-δ * ((n : ℝ) - y i) ^ 2) := by
      intro n
      have hexp : -(δ : ℂ) * ((n : ℂ) - y i) ^ 2 + 2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (n : ℂ) =
          ((-δ * ((n : ℝ) - y i) ^ 2 : ℝ) : ℂ) + ((2 * Real.pi * (ξ i + 1 / 2) * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring_nf
    simp_rw [hrew]
    exact summable_exp_neg_int_sq_shift hδ (y i)
  have h1d_int : ∀ i : Fin 3,
      ∑' n : ℤ, Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * (ξ i : ℂ) * (n : ℂ)) =
      (Real.sqrt (Real.pi / δ) : ℂ) *
        ∑' k : ℤ, Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ξ i) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ξ i) * y i) :=
    fun i => poisson_1d_complex hδ (y i) (ξ i)
  have h1d_half : ∀ i : Fin 3,
      ∑' n : ℤ, Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (n : ℂ)) =
      (Real.sqrt (Real.pi / δ) : ℂ) *
        ∑' k : ℤ, Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i) :=
    fun i => poisson_1d_complex hδ (y i) (ξ i + 1 / 2)
  -- Parity splitting for `gC`: `∑'_{v : D3} gC v = (1/2) (∏_i S_int(i) + ∏_i S_half(i))`
  have hprod_eq1 : ∀ v : Fin 3 → ℤ,
      ∏ i : Fin 3, Complex.exp (-(δ : ℂ) * ((v i : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * (ξ i : ℂ) * (v i : ℂ)) = gC v := by
    intro v
    rw [← Complex.exp_sum]
    dsimp [gC]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Finset.mul_sum, Finset.mul_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Real.norm_eq_abs, sq_abs, PiLp.sub_apply, toEuclid3,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by push_cast; ring
  have hprod_eq2 : ∀ v : Fin 3 → ℤ,
      ∏ i : Fin 3, Complex.exp (-(δ : ℂ) * ((v i : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (v i : ℂ)) =
      ((-1 : ℂ) ^ (v 0 + v 1 + v 2)) * gC v := by
    intro v
    have hstep : ∀ i : Fin 3,
        Complex.exp (-(δ : ℂ) * ((v i : ℂ) - y i) ^ 2 +
          2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (v i : ℂ)) =
        (-1 : ℂ) ^ (v i) *
          Complex.exp (-(δ : ℂ) * ((v i : ℂ) - y i) ^ 2 +
            2 * Real.pi * Complex.I * (ξ i : ℂ) * (v i : ℂ)) := by
      intro i
      have hphase : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (v i : ℂ)) = (-1 : ℂ) ^ (v i) := by
        rw [show 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (v i : ℂ) = (v i : ℂ) * (Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      rw [← hphase, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hstep, Finset.prod_mul_distrib, hprod_eq1]
    congr 1
    rw [Fin.prod_univ_three, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  have hsum_gC1 : Summable (fun v : Fin 3 → ℤ => gC v) :=
    (summable_fin3_prod_complex hgC_norm).congr hprod_eq1
  have hsum_gC2 : Summable (fun v : Fin 3 → ℤ => (-1 : ℂ) ^ (v 0 + v 1 + v 2) * gC v) :=
    (summable_fin3_prod_complex hgC_norm_alt).congr hprod_eq2
  have hparity : (2 : ℂ) * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, gC v.1 =
      (∏ i : Fin 3, ∑' n : ℤ, Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * (ξ i : ℂ) * (n : ℂ))) +
      (∏ i : Fin 3, ∑' n : ℤ, Complex.exp (-(δ : ℂ) * ((n : ℂ) - y i) ^ 2 +
        2 * Real.pi * Complex.I * ((ξ i + 1 / 2 : ℝ) : ℂ) * (n : ℂ))) := by
    rw [tsum_fin3_prod_complex hgC_norm, tsum_fin3_prod_complex hgC_norm_alt]
    simp_rw [hprod_eq1, hprod_eq2]
    rw [← Summable.tsum_add hsum_gC1 hsum_gC2, tsum_subtype D3 gC, ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ D3
    · rw [Set.indicator_of_mem hv]
      rcases hv with ⟨k, hk⟩
      have h1 : (-1 : ℂ) ^ (v 0 + v 1 + v 2) = 1 := by
        rw [hk, show k + k = 2 * k by ring, zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [h1]; ring
    · rw [Set.indicator_of_notMem hv]
      rcases Int.not_even_iff_odd.mp hv with ⟨k, hk⟩
      have h1 : (-1 : ℂ) ^ (v 0 + v 1 + v 2) = -1 := by
        rw [hk, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]
        norm_num
      rw [h1]; ring
  -- Now plug `h1d_int` and `h1d_half` into `hparity`, multiply by `(δ/π)^(3/2) * exp(i φ)`, and take `.re`!
  have hRHS_norm1 : ∀ i : Fin 3,
      Summable (fun k : ℤ => ‖Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ξ i) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ξ i) * y i)‖) := by
    intro i
    have hrew : ∀ k : ℤ,
        ‖Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ξ i) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ξ i) * y i)‖ =
        Real.exp (-(Real.pi ^ 2 / δ) * ((k : ℝ) - ξ i) ^ 2) := by
      intro k
      have hexp : -(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ξ i) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ξ i) * y i =
          ((-(Real.pi ^ 2 / δ) * ((k : ℝ) - ξ i) ^ 2 : ℝ) : ℂ) +
          ((-(2 * Real.pi * ((k : ℝ) - ξ i) * y i) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring_nf
    simp_rw [hrew]
    exact summable_exp_neg_int_sq_shift (by positivity) (ξ i)
  have hRHS_norm2 : ∀ i : Fin 3,
      Summable (fun k : ℤ => ‖Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i)‖) := by
    intro i
    have hrew : ∀ k : ℤ,
        ‖Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i)‖ =
        Real.exp (-(Real.pi ^ 2 / δ) * ((k : ℝ) - (ξ i + 1 / 2)) ^ 2) := by
      intro k
      have hexp : -(Real.pi ^ 2 / δ : ℂ) * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i =
          ((-(Real.pi ^ 2 / δ) * ((k : ℝ) - (ξ i + 1 / 2)) ^ 2 : ℝ) : ℂ) +
          ((-(2 * Real.pi * ((k : ℝ) - (ξ i + 1 / 2)) * y i) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hexp, Complex.norm_exp, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring_nf
    simp_rw [hrew]
    exact summable_exp_neg_int_sq_shift (by positivity) (ξ i + 1 / 2)
  have hscale_cancel : (((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (Real.sqrt (Real.pi / δ) : ℂ) ^ 3 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    norm_cast
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos Real.pi_pos hδ).le,
      show (1 / 2 : ℝ) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num,
      ← Real.mul_rpow (div_pos hδ Real.pi_pos).le (div_pos Real.pi_pos hδ).le]
    have : (δ / Real.pi) * (Real.pi / δ) = 1 := by field_simp [hδ.ne', Real.pi_ne_zero]
    rw [this, Real.one_rpow]
  have hC_main :
      (((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) *
        ((2 : ℂ) * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, gC v.1) =
      (∑' m : Fin 3 → ℤ,
        Complex.exp ((φ : ℂ) * Complex.I) *
          ∏ i : Fin 3, Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((m i : ℂ) - ξ i) ^ 2 -
            2 * Real.pi * Complex.I * ((m i : ℂ) - ξ i) * y i)) +
      (∑' m : Fin 3 → ℤ,
        Complex.exp ((φ : ℂ) * Complex.I) *
          ∏ i : Fin 3, Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((m i : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
            2 * Real.pi * Complex.I * ((m i : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i)) := by
    rw [hparity]
    simp_rw [h1d_int, h1d_half, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [tsum_fin3_prod_complex hRHS_norm1, tsum_fin3_prod_complex hRHS_norm2]
    rw [mul_add, ← mul_assoc, ← mul_assoc,
      show (((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * (Real.sqrt (Real.pi / δ) : ℂ) ^ 3 =
        Complex.exp ((φ : ℂ) * Complex.I) * ((((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (Real.sqrt (Real.pi / δ) : ℂ) ^ 3) by ring,
      hscale_cancel, mul_one, ← tsum_mul_left, ← tsum_mul_left]
  -- Take real parts!
  have hre := congr_arg Complex.re hC_main
  have hsum_v_sub : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => gC v.1) :=
    hsum_gC1.subtype (· ∈ D3)
  have hlhs_re :
      ((((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) *
        ((2 : ℂ) * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, gC v.1)).re =
      layerAvgCos S δ c j w b := by
    have hpull : (((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) *
          ((2 : ℂ) * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, gC v.1) =
        ((2 : ℝ) : ℂ) * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
          (((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) * gC v.1 := by
      rw [tsum_mul_left]; push_cast; ring
    rw [hpull]
    rw [Complex.re_ofReal_mul, Complex.re_tsum (hsum_v_sub.mul_left _)]
    unfold layerAvgCos
    congr 1
    refine tsum_congr fun v => ?_
    dsimp [gC]
    rw [show (((δ / Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) *
          ((Real.exp (-δ * ‖toEuclid3 v.1 - y‖ ^ 2) : ℂ) *
            Complex.exp (((2 * Real.pi * @inner ℝ _ _ ξ (toEuclid3 v.1) : ℝ) : ℂ) * Complex.I)) =
        (((δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-δ * ‖toEuclid3 v.1 - y‖ ^ 2) : ℝ) : ℂ) *
          Complex.exp (((2 * Real.pi * @inner ℝ _ _ ξ (toEuclid3 v.1) + φ : ℝ) : ℂ) * Complex.I) by
      rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
      congr 1; congr 1; push_cast; ring]
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    unfold gauss3D
    rw [hnorm_v v.1, hinner_v v.1]
  -- Evaluate the two RHS sums' real parts (note: shift `m ↦ fun i => m i + 1` on the second sum so `k - 1/2` becomes `m + 1/2`!)
  have hrhs1_re :
      (∑' m : Fin 3 → ℤ,
        Complex.exp ((φ : ℂ) * Complex.I) *
          ∏ i : Fin 3, Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((m i : ℂ) - ξ i) ^ 2 -
            2 * Real.pi * Complex.I * ((m i : ℂ) - ξ i) * y i)).re =
      ∑' m : Fin 3 → ℤ,
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualIntVec m) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
                                    @inner ℝ _ _ w (c - b))) := by
    rw [Complex.re_tsum ((summable_fin3_prod_complex hRHS_norm1).mul_left _)]
    refine tsum_congr fun m => ?_
    rw [← Complex.exp_sum, ← Complex.exp_add]
    have hnorm_m : ∑ i : Fin 3, ((m i : ℝ) - ξ i) ^ 2 = ‖S.O j (dualIntVec m) - w‖ ^ 2 := by
      have h1 : S.O j (dualIntVec m) - w = S.O j (dualIntVec m - ξ) := by simp [ξ, map_sub]
      rw [h1, (S.O j).norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [dualIntVec, toEuclid3]
    have hphase_m : φ - 2 * Real.pi * ∑ i : Fin 3, ((m i : ℝ) - ξ i) * y i =
        -(2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
                          @inner ℝ _ _ w (c - b))) := by
      have hiy : ∑ i : Fin 3, ((m i : ℝ) - ξ i) * y i =
          @inner ℝ _ _ (S.O j (dualIntVec m) - w) (c - S.b j) := by
        have h1 : @inner ℝ _ _ (S.O j (dualIntVec m) - w) (c - S.b j) =
            @inner ℝ _ _ (dualIntVec m - ξ) y := by
          have : S.O j (dualIntVec m) - w = S.O j (dualIntVec m - ξ) := by simp [ξ, map_sub]
          rw [this, show c - S.b j = S.O j y by simp [y], (S.O j).inner_map_map]
        rw [h1, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => by simp [dualIntVec, toEuclid3]; ring
      rw [hiy, inner_sub_left]
      have hcb : c - b = (c - S.b j) + (S.b j - b) := by abel
      rw [hcb, inner_add_right]
      dsimp [φ]; ring
    have hexp_eq :
        (φ : ℂ) * Complex.I +
          ∑ i : Fin 3, (-(Real.pi ^ 2 / δ : ℂ) * ((m i : ℂ) - ξ i) ^ 2 -
            2 * Real.pi * Complex.I * ((m i : ℂ) - ξ i) * y i) =
        ((-(Real.pi ^ 2 / δ) * ‖S.O j (dualIntVec m) - w‖ ^ 2 : ℝ) : ℂ) +
        ((-(2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
                            @inner ℝ _ _ w (c - b))) : ℝ) : ℂ) * Complex.I := by
      rw [← hnorm_m, ← hphase_m]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_div]
      rw [Finset.mul_sum]
      push_cast
      have hsum2 : ∑ i : Fin 3, 2 * (Real.pi : ℂ) * Complex.I * ((m i : ℂ) - (ξ i : ℂ)) * (y i : ℂ) =
          2 * (Real.pi : ℂ) * (∑ i : Fin 3, ((m i : ℂ) - (ξ i : ℂ)) * (y i : ℂ)) * Complex.I := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum2, ← Finset.mul_sum]
      ring
    rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have hrhs2_re :
      (∑' m : Fin 3 → ℤ,
        Complex.exp ((φ : ℂ) * Complex.I) *
          ∏ i : Fin 3, Complex.exp (-(Real.pi ^ 2 / δ : ℂ) * ((m i : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
            2 * Real.pi * Complex.I * ((m i : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i)).re =
      ∑' m : Fin 3 → ℤ,
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
                                    @inner ℝ _ _ w (c - b))) := by
    rw [Complex.re_tsum ((summable_fin3_prod_complex hRHS_norm2).mul_left _)]
    -- Reindex `m ↦ fun i => m i + 1` so `m_i - (ξ_i + 1/2)` becomes `(m_i + 1/2) - ξ_i`!
    let eShift : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
      { toFun := fun m i => m i + 1
        invFun := fun m i => m i - 1
        left_inv := fun m => by ext i; dsimp; omega
        right_inv := fun m => by ext i; dsimp; omega }
    rw [← eShift.tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [eShift, Equiv.coe_fn_mk]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    have hnorm_m : ∑ i : Fin 3, (((m i + 1 : ℤ) : ℝ) - (ξ i + 1 / 2)) ^ 2 = ‖S.O j (dualHalfVec m) - w‖ ^ 2 := by
      have h1 : S.O j (dualHalfVec m) - w = S.O j (dualHalfVec m - ξ) := by simp [ξ, map_sub]
      rw [h1, (S.O j).norm_map, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp [dualHalfVec]; ring_nf
    have hphase_m : φ - 2 * Real.pi * ∑ i : Fin 3, (((m i + 1 : ℤ) : ℝ) - (ξ i + 1 / 2)) * y i =
        -(2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
                          @inner ℝ _ _ w (c - b))) := by
      have hiy : ∑ i : Fin 3, (((m i + 1 : ℤ) : ℝ) - (ξ i + 1 / 2)) * y i =
          @inner ℝ _ _ (S.O j (dualHalfVec m) - w) (c - S.b j) := by
        have h1 : @inner ℝ _ _ (S.O j (dualHalfVec m) - w) (c - S.b j) =
            @inner ℝ _ _ (dualHalfVec m - ξ) y := by
          have : S.O j (dualHalfVec m) - w = S.O j (dualHalfVec m - ξ) := by simp [ξ, map_sub]
          rw [this, show c - S.b j = S.O j y by simp [y], (S.O j).inner_map_map]
        rw [h1, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => by simp [dualHalfVec]; ring
      rw [hiy, inner_sub_left]
      have hcb : c - b = (c - S.b j) + (S.b j - b) := by abel
      rw [hcb, inner_add_right]
      dsimp [φ]; ring
    have hexp_eq :
        (φ : ℂ) * Complex.I +
          ∑ i : Fin 3, (-(Real.pi ^ 2 / δ : ℂ) * (((m i + 1 : ℤ) : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) ^ 2 -
            2 * Real.pi * Complex.I * (((m i + 1 : ℤ) : ℂ) - ((ξ i + 1 / 2 : ℝ) : ℂ)) * y i) =
        ((-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m) - w‖ ^ 2 : ℝ) : ℂ) +
        ((-(2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
                            @inner ℝ _ _ w (c - b))) : ℝ) : ℂ) * Complex.I := by
      rw [← hnorm_m, ← hphase_m]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_div]
      rw [Finset.mul_sum]
      push_cast
      have hsum2 : ∑ i : Fin 3, 2 * (Real.pi : ℂ) * Complex.I * (((m i : ℂ) + 1) - ((ξ i : ℂ) + 1 / 2)) * (y i : ℂ) =
          2 * (Real.pi : ℂ) * (∑ i : Fin 3, (((m i : ℂ) + 1) - ((ξ i : ℂ) + 1 / 2)) * (y i : ℂ)) * Complex.I := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum2, ← Finset.mul_sum]
      ring
    rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hlhs_re, Complex.add_re, hrhs1_re, hrhs2_re] at hre
  exact hre

/-! ### Exact `D₄` layer-sum identity -/

/-- Exact decomposition of `1 + d4GaussianEnergy a` into horizontal FCC layers:
`1 + d4GaussianEnergy a = ∑' n : ℤ, exp(-a n²) * (if Even n then F_fcc a 0 else F_fcc a hShift)`. -/
theorem one_add_d4GaussianEnergy_eq_layer_sum {a : ℝ} (ha : 0 < a) :
    1 + d4GaussianEnergy a =
      ∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2) * (if Even n then F_fcc a 0 else F_fcc a hShift) := by
  have hsumD4 : Summable (fun v : { w : Fin 4 → ℤ // w ∈ D4 } => Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)) := by
    have hZ4 : Summable (fun w : Fin 4 → ℤ => Real.exp (-a * ‖toEuclid4 w‖ ^ 2)) := by
      have hprod : ∀ w : Fin 4 → ℤ, Real.exp (-a * ‖toEuclid4 w‖ ^ 2) =
          ∏ i : Fin 4, Real.exp (-a * (w i : ℝ) ^ 2) := by
        intro w
        rw [toEuclid4, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by simp
      simp_rw [hprod]
      have h1d : Summable (fun n : ℤ => ‖Real.exp (-a * (n : ℝ) ^ 2)‖) :=
        (summable_exp_neg_int_sq ha).congr fun n => by simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      -- Use `Fintype.piFinset` / `Fin 4` product via `(Fin 3 → ℤ) × ℤ`
      let e4 : (Fin 4 → ℤ) ≃ (Fin 3 → ℤ) × ℤ :=
        { toFun := fun w => (fun i => w i.castSucc, w 3)
          invFun := fun p => Fin.snoc p.1 p.2
          left_inv := fun w => by ext i; fin_cases i <;> rfl
          right_inv := fun ⟨u, z⟩ => by
            ext i
            · simp [Fin.snoc]
            · simp [Fin.snoc] }
      have h3 : Summable (fun u : Fin 3 → ℤ => ∏ i : Fin 3, Real.exp (-a * (u i : ℝ) ^ 2)) :=
        summable_fin3_prod (f := fun _ n => Real.exp (-a * (n : ℝ) ^ 2)) fun _ => h1d
      have hpair : Summable (fun p : (Fin 3 → ℤ) × ℤ =>
          (∏ i : Fin 3, Real.exp (-a * (p.1 i : ℝ) ^ 2)) * Real.exp (-a * (p.2 : ℝ) ^ 2)) :=
        Summable.mul_of_nonneg h3 (summable_exp_neg_int_sq ha)
          (fun _ => Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
          (fun _ => Real.exp_nonneg _)
      exact e4.symm.summable_iff.mp (hpair.congr fun ⟨u, z⟩ => by
        simp only [Function.comp_apply, e4, Equiv.coe_fn_symm_mk, Fin.prod_univ_four, Fin.prod_univ_three]
        have hs0 : (Fin.snoc u z : Fin 4 → ℤ) 0 = u 0 := Fin.snoc_castSucc (α := fun _ => ℤ) z u 0
        have hs1 : (Fin.snoc u z : Fin 4 → ℤ) 1 = u 1 := Fin.snoc_castSucc (α := fun _ => ℤ) z u 1
        have hs2 : (Fin.snoc u z : Fin 4 → ℤ) 2 = u 2 := Fin.snoc_castSucc (α := fun _ => ℤ) z u 2
        have hs3 : (Fin.snoc u z : Fin 4 → ℤ) 3 = z := Fin.snoc_last (α := fun _ => ℤ) z u
        rw [hs0, hs1, hs2, hs3])
    exact hZ4.subtype (· ∈ D4)
  -- Step 1: `1 + d4GaussianEnergy a = ∑'_{v : D4} exp(-a ‖v‖²)`
  have hzero_mem : (0 : Fin 4 → ℤ) ∈ D4 := by simp [D4]
  have h1add : 1 + d4GaussianEnergy a =
      ∑' v : { w : Fin 4 → ℤ // w ∈ D4 }, Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2) := by
    let z0 : { w : Fin 4 → ℤ // w ∈ D4 } := ⟨0, hzero_mem⟩
    have hsplit := hsumD4.tsum_eq_add_tsum_ite z0
    have hz0_val : Real.exp (-a * ‖toEuclid4 z0.1‖ ^ 2) = 1 := by
      have : toEuclid4 (0 : Fin 4 → ℤ) = 0 := by ext i; simp [toEuclid4]
      simp [z0, this]
    rw [hsplit, hz0_val]
    congr 1
    unfold d4GaussianEnergy
    let S_nz : Set { w : Fin 4 → ℤ // w ∈ D4 } := { v | v ≠ z0 }
    let eNZ : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 } ≃ S_nz :=
      { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congr_arg Subtype.val h)⟩
        invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hsub_eq : (∑' v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 }, Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)) =
        ∑' b : S_nz, Real.exp (-a * ‖toEuclid4 b.1.1‖ ^ 2) :=
      eNZ.tsum_eq (fun y : S_nz => Real.exp (-a * ‖toEuclid4 y.1.1‖ ^ 2))
    rw [hsub_eq, tsum_subtype S_nz (fun v : { w : Fin 4 → ℤ // w ∈ D4 } => Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2))]
    refine tsum_congr fun v => ?_
    by_cases hv : v = z0
    · subst hv; simp [S_nz]
    · simp [hv, S_nz, Set.indicator_of_mem]
  rw [h1add]
  let shiftOdd (n : ℤ) (u : Fin 3 → ℤ) : Fin 3 → ℤ :=
    if Even n then u else fun i => if i = 0 then u 0 + 1 else u i
  let unshiftOdd (n : ℤ) (u : Fin 3 → ℤ) : Fin 3 → ℤ :=
    if Even n then u else fun i => if i = 0 then u 0 - 1 else u i
  have hsnoc0 : ∀ (f : Fin 3 → ℤ) (n : ℤ), (Fin.snoc f n : Fin 4 → ℤ) 0 = f 0 :=
    fun f n => Fin.snoc_castSucc (α := fun _ => ℤ) n f 0
  have hsnoc1 : ∀ (f : Fin 3 → ℤ) (n : ℤ), (Fin.snoc f n : Fin 4 → ℤ) 1 = f 1 :=
    fun f n => Fin.snoc_castSucc (α := fun _ => ℤ) n f 1
  have hsnoc2 : ∀ (f : Fin 3 → ℤ) (n : ℤ), (Fin.snoc f n : Fin 4 → ℤ) 2 = f 2 :=
    fun f n => Fin.snoc_castSucc (α := fun _ => ℤ) n f 2
  have hsnoc3 : ∀ (f : Fin 3 → ℤ) (n : ℤ), (Fin.snoc f n : Fin 4 → ℤ) 3 = n :=
    fun f n => Fin.snoc_last (α := fun _ => ℤ) n f
  let eLayer : ℤ × { u : Fin 3 → ℤ // u ∈ D3 } ≃ { w : Fin 4 → ℤ // w ∈ D4 } :=
    { toFun := fun ⟨n, u⟩ => ⟨Fin.snoc (shiftOdd n u.1) n, by
        rcases u with ⟨u, hu⟩
        simp only [D4, Set.mem_ofPred_eq, hsnoc0, hsnoc1, hsnoc2, hsnoc3]
        by_cases hn : Even n
        · simp only [shiftOdd, if_pos hn]
          exact hu.add hn
        · simp only [shiftOdd, if_neg hn]
          have hodd : Odd n := Int.not_even_iff_odd.mp hn
          rcases hu with ⟨a, ha⟩
          rcases hodd with ⟨b, hb⟩
          refine ⟨a + b + 1, ?_⟩
          simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide]
          omega⟩
      invFun := fun ⟨w, hw⟩ => ⟨w 3, ⟨unshiftOdd (w 3) (fun i : Fin 3 => w i.castSucc), by
        simp only [D3, Set.mem_ofPred_eq, unshiftOdd]
        simp only [D4, Set.mem_ofPred_eq] at hw
        have hw0 : w ((0 : Fin 3).castSucc) = w 0 := rfl
        have hw1 : w ((1 : Fin 3).castSucc) = w 1 := rfl
        have hw2 : w ((2 : Fin 3).castSucc) = w 2 := rfl
        by_cases hn : Even (w 3)
        · simp only [if_pos hn, hw0, hw1, hw2]
          rcases hw with ⟨a, ha⟩; rcases hn with ⟨b, hb⟩
          exact ⟨a - b, by omega⟩
        · simp only [if_neg hn, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
            show (2 : Fin 3) ≠ 0 by decide, hw0, hw1, hw2]
          rcases hw with ⟨a, ha⟩; rcases Int.not_even_iff_odd.mp hn with ⟨b, hb⟩
          exact ⟨a - b - 1, by omega⟩⟩⟩
      left_inv := fun ⟨n, ⟨u, hu⟩⟩ => by
        refine Prod.ext (hsnoc3 (shiftOdd n u) n) ?_
        apply Subtype.ext
        funext i
        dsimp only
        rw [hsnoc3 (shiftOdd n u) n]
        have hcast : (fun j : Fin 3 => (Fin.snoc (shiftOdd n u) n : Fin 4 → ℤ) j.castSucc) = shiftOdd n u := by
          funext j; fin_cases j
          · exact hsnoc0 (shiftOdd n u) n
          · exact hsnoc1 (shiftOdd n u) n
          · exact hsnoc2 (shiftOdd n u) n
        rw [hcast]
        by_cases hn : Even n
        · simp [unshiftOdd, shiftOdd, hn]
        · simp only [unshiftOdd, shiftOdd, if_neg hn]
          by_cases hi : i = 0
          · subst hi; simp
          · simp [hi]
      right_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        funext i
        dsimp only
        fin_cases i <;> dsimp only
        · erw [hsnoc0]; by_cases hn : Even (w 3) <;> simp [shiftOdd, unshiftOdd, hn]
        · erw [hsnoc1]; by_cases hn : Even (w 3) <;> simp [shiftOdd, unshiftOdd, hn]
        · erw [hsnoc2]; by_cases hn : Even (w 3) <;> simp [shiftOdd, unshiftOdd, hn]
        · exact hsnoc3 _ _ }
  rw [← eLayer.tsum_eq]
  have hprod_sum : (∑' p : ℤ × { u : Fin 3 → ℤ // u ∈ D3 }, Real.exp (-a * ‖toEuclid4 (eLayer p).1‖ ^ 2)) =
      ∑' n : ℤ, ∑' u : { u : Fin 3 → ℤ // u ∈ D3 }, Real.exp (-a * ‖toEuclid4 (eLayer (n, u)).1‖ ^ 2) :=
    Summable.tsum_prod (eLayer.summable_iff.mpr hsumD4)
  rw [hprod_sum]
  refine tsum_congr fun n => ?_
  by_cases hn : Even n
  · rw [if_pos hn, F_fcc, ← tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [← Real.exp_add]
    congr 1
    have hsq : ‖toEuclid4 (eLayer (n, u)).1‖ ^ 2 = (n : ℝ) ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin 3)) - toEuclid3 u.1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [eLayer, Equiv.coe_fn_mk, shiftOdd, if_pos hn, toEuclid4, toEuclid3,
        zero_sub, PiLp.neg_apply, Real.norm_eq_abs, sq_abs, hsnoc0, hsnoc1, hsnoc2, hsnoc3]
      ring
    rw [hsq]; ring
  · rw [if_neg hn, F_fcc, ← tsum_mul_left]
    let negD3 : { u : Fin 3 → ℤ // u ∈ D3 } ≃ { u : Fin 3 → ℤ // u ∈ D3 } :=
      { toFun := fun u => ⟨fun i => -u.1 i, by
          rcases u.2 with ⟨k, hk⟩; exact ⟨-k, by dsimp; omega⟩⟩
        invFun := fun u => ⟨fun i => -u.1 i, by
          rcases u.2 with ⟨k, hk⟩; exact ⟨-k, by dsimp; omega⟩⟩
        left_inv := fun u => by ext i; simp
        right_inv := fun u => by ext i; simp }
    conv_rhs => rw [← negD3.tsum_eq]
    refine tsum_congr fun u => ?_
    rw [← Real.exp_add]
    congr 1
    have hsq : ‖toEuclid4 (eLayer (n, u)).1‖ ^ 2 = (n : ℝ) ^ 2 + ‖hShift - toEuclid3 (negD3 u).1‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
      simp only [eLayer, Equiv.coe_fn_mk, shiftOdd, if_neg hn, negD3, toEuclid4, toEuclid3,
        hShift, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hsnoc0, hsnoc1, hsnoc2, hsnoc3,
        ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      push_cast; ring
    rw [hsq]; ring

end D4LayerOptimality

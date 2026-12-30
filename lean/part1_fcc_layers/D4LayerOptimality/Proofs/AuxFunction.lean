-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.Interpolant
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open scoped Real
open MeasureTheory Filter

namespace D4LayerOptimality

private lemma intervalIntegral_eq_zero_of_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (h : ∀ x ∈ Set.uIoc a b, f x = 0) : ∫ x in a..b, f x = 0 := by
  rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume)]
  exact intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => h x hx)

private lemma intervalIntegral_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i t)
    have hft : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) volume a b := by
      convert IntervalIntegrable.sum t fun j hj => hf j (Finset.mem_insert_of_mem hj) using 1
      ext x; simp [Finset.sum_apply]
    rw [intervalIntegral.integral_add hfi hft, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-! ### Part 1: Profile `P` and its Fourier transform `profileP_hat` (§6.2) -/

/-- Fourier transform of `cos(π u / 2) / (1 - u²)`: `π cos(2π t)` on `[-1/4, 1/4]` and `0` outside. -/
noncomputable def qHat (t : ℝ) : ℝ :=
  if |t| ≤ 1 / 4 then Real.pi * Real.cos (2 * Real.pi * t) else 0

/-- Fourier transform of `P(u) = (cos(π u / 2) / (1 - u²))²`:
self-convolution `qHat * qHat`, supported on `[-1/2, 1/2]`. -/
noncomputable def profileP_hat (ξ : ℝ) : ℝ :=
  if |ξ| ≤ 1 / 2 then
    (Real.pi ^ 2 / 2) *
      ((1 / 2 - |ξ|) * Real.cos (2 * Real.pi * |ξ|) +
        Real.sin (2 * Real.pi * |ξ|) / (2 * Real.pi))
  else 0

lemma qHat_even (t : ℝ) : qHat (-t) = qHat t := by
  unfold qHat
  simp [abs_neg, Real.cos_neg]

lemma qHat_eq_min (t : ℝ) : qHat t = Real.pi * Real.cos (2 * Real.pi * min (1 / 4) |t|) := by
  unfold qHat
  split_ifs with ht
  · rw [min_eq_right ht]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  · push Not at ht
    rw [min_eq_left ht.le]
    have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two, mul_zero]

lemma continuous_qHat : Continuous qHat := by
  have heq : qHat = fun t => Real.pi * Real.cos (2 * Real.pi * min (1 / 4) |t|) :=
    funext qHat_eq_min
  rw [heq]
  fun_prop

lemma profileP_hat_even (ξ : ℝ) : profileP_hat (-ξ) = profileP_hat ξ := by
  unfold profileP_hat
  simp [abs_neg]

lemma profileP_hat_support {ξ : ℝ} (hξ : 1 / 2 ≤ |ξ|) : profileP_hat ξ = 0 := by
  unfold profileP_hat
  split_ifs with hle
  · have heq : |ξ| = 1 / 2 := le_antisymm hle hξ
    rw [heq]
    have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [harg, Real.sin_pi]
    ring
  · rfl

lemma profileP_hat_eq_min (ξ : ℝ) :
    profileP_hat ξ =
      (Real.pi ^ 2 / 2) *
        (max 0 (1 / 2 - |ξ|) * Real.cos (2 * Real.pi * min (1 / 2) |ξ|) +
          Real.sin (2 * Real.pi * min (1 / 2) |ξ|) / (2 * Real.pi)) := by
  unfold profileP_hat
  split_ifs with hξ
  · rw [max_eq_right (by linarith), min_eq_right hξ]
  · push Not at hξ
    rw [max_eq_left (by linarith), min_eq_left hξ.le]
    have harg : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    rw [harg, Real.sin_pi]
    ring

lemma continuous_profileP_hat : Continuous profileP_hat := by
  have heq : profileP_hat = fun ξ =>
      (Real.pi ^ 2 / 2) *
        (max 0 (1 / 2 - |ξ|) * Real.cos (2 * Real.pi * min (1 / 2) |ξ|) +
          Real.sin (2 * Real.pi * min (1 / 2) |ξ|) / (2 * Real.pi)) :=
    funext profileP_hat_eq_min
  rw [heq]
  fun_prop

/-- Closed form of `profileP_hat (1/2 - z)` for `z ∈ [0, 1/2]`:
`profileP_hat (1/2 - z) = (π / 4) * (sin(2π z) - 2π z cos(2π z))`. -/
lemma profileP_hat_one_half_sub {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    profileP_hat (1 / 2 - z) =
      (Real.pi / 4) * (Real.sin (2 * Real.pi * z) - (2 * Real.pi * z) * Real.cos (2 * Real.pi * z)) := by
  have habs : |1 / 2 - z| = 1 / 2 - z := abs_of_nonneg (by linarith)
  have hle : |1 / 2 - z| ≤ 1 / 2 := by rw [habs]; linarith
  unfold profileP_hat
  rw [if_pos hle, habs]
  have harg : 2 * Real.pi * (1 / 2 - z) = Real.pi - 2 * Real.pi * z := by ring
  rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
  field_simp [Real.pi_ne_zero]
  ring

private lemma sin_sub_mul_cos_nonneg {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi) :
    0 ≤ Real.sin θ - θ * Real.cos θ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    · ext s; simp
    · simp only [id_eq]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Real.sin_zero, zero_mul, sub_self, sub_zero] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_nonneg hθ0 fun t ht => ?_
  exact mul_nonneg ht.1 (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθpi))

private lemma sin_sub_mul_cos_le_cube {θ : ℝ} (hθ0 : 0 ≤ θ) :
    Real.sin θ - θ * Real.cos θ ≤ θ ^ 3 / 3 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun s => Real.sin s - s * Real.cos s) (t * Real.sin t) t := by
    intro t _
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    · ext s; simp
    · simp only [id_eq]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [Real.sin_zero, zero_mul, sub_self, sub_zero] at hftc
  have hcube : ∫ t in (0 : ℝ)..θ, t ^ 2 = θ ^ 3 / 3 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) θ, HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      intro t _
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    simpa using h
  rw [← hftc, ← hcube]
  refine intervalIntegral.integral_mono_on hθ0
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  have hsin : Real.sin t ≤ t := sin_le_id_nonneg ht.1
  nlinarith [ht.1]

lemma profileP_hat_nonneg (ξ : ℝ) : 0 ≤ profileP_hat ξ := by
  by_cases hξ : |ξ| ≤ 1 / 2
  · have heq : profileP_hat ξ = profileP_hat (1 / 2 - (1 / 2 - |ξ|)) := by
      rw [sub_sub_cancel]
      rcases le_total 0 ξ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, profileP_hat_even]
    rw [heq, profileP_hat_one_half_sub (by linarith) (by linarith [abs_nonneg ξ])]
    exact mul_nonneg (by positivity)
      (sin_sub_mul_cos_nonneg (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos, abs_nonneg ξ]))
  · push Not at hξ
    rw [profileP_hat_support hξ.le]

/-- Section 6.2 upper bound `profileP_hat (1/2 - z) ≤ (2 π⁴ / 3) z³` for `0 ≤ z ≤ 1/2`. -/
theorem profileP_hat_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1 / 2) :
    profileP_hat (1 / 2 - z) ≤ (2 * Real.pi ^ 4 / 3) * z ^ 3 := by
  rw [profileP_hat_one_half_sub hz0 hz1]
  have hle := sin_sub_mul_cos_le_cube (by positivity : 0 ≤ 2 * Real.pi * z)
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ Real.pi / 4)
  linarith [show (Real.pi / 4) * ((2 * Real.pi * z) ^ 3 / 3) = (2 * Real.pi ^ 4 / 3) * z ^ 3 by ring]

/-- Self-convolution identity `profileP_hat ξ = ∫_{-1/4}^{1/4} qHat t * qHat (ξ - t) dt`. -/
lemma profileP_hat_eq_conv (ξ : ℝ) :
    profileP_hat ξ = ∫ t in (-1 / 4 : ℝ)..(1 / 4), qHat t * qHat (ξ - t) := by
  wlog hξ0 : 0 ≤ ξ generalizing ξ
  · rw [← profileP_hat_even ξ, this (-ξ) (by linarith)]
    have hcomp := intervalIntegral.integral_comp_neg
      (fun t => qHat t * qHat (-ξ - t)) (a := (-1 / 4 : ℝ)) (b := (1 / 4 : ℝ))
    have hneg1 : -(-1 / 4 : ℝ) = 1 / 4 := by norm_num
    have hneg2 : -(1 / 4 : ℝ) = -1 / 4 := by norm_num
    rw [hneg2, hneg1] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [qHat_even t, show -ξ - -t = -(ξ - t) by ring, qHat_even]
  have hcont : Continuous (fun t => qHat t * qHat (ξ - t)) :=
    continuous_qHat.mul (continuous_qHat.comp (continuous_const.sub continuous_id))
  rcases le_or_gt ξ (1 / 2) with hξ12 | hξ12
  · -- Split `[-1/4, 1/4]` at `ξ - 1/4`
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / 4) (ξ - 1 / 4))
      (hcont.intervalIntegrable (μ := volume) (ξ - 1 / 4) (1 / 4))).symm
    rw [hsplit]
    have hleft : ∫ t in (-1 / 4 : ℝ)..(ξ - 1 / 4), qHat t * qHat (ξ - t) = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hgt : 1 / 4 ≤ ξ - t := by linarith [ht.2]
      have hq : qHat (ξ - t) = 0 := by
        rw [qHat_eq_min, abs_of_nonneg (by linarith), min_eq_left hgt]
        have harg : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
        rw [harg, Real.cos_pi_div_two, mul_zero]
      rw [hq, mul_zero]
    rw [hleft, zero_add]
    have hcongr : ∫ t in (ξ - 1 / 4 : ℝ)..(1 / 4), qHat t * qHat (ξ - t) =
        ∫ t in (ξ - 1 / 4 : ℝ)..(1 / 4),
          (Real.pi ^ 2 / 2) * (Real.cos (2 * Real.pi * ξ) + Real.cos (4 * Real.pi * t - 2 * Real.pi * ξ)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by linarith)] at ht
      have ht_abs : |t| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hxt_abs : |ξ - t| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      unfold qHat
      rw [if_pos ht_abs, if_pos hxt_abs]
      have hcos : Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * (ξ - t)) =
          (Real.cos (2 * Real.pi * ξ) + Real.cos (4 * Real.pi * t - 2 * Real.pi * ξ)) / 2 := by
        have h1 := Real.cos_add (2 * Real.pi * t) (2 * Real.pi * (ξ - t))
        have h2 := Real.cos_sub (2 * Real.pi * t) (2 * Real.pi * (ξ - t))
        have ha1 : 2 * Real.pi * t + 2 * Real.pi * (ξ - t) = 2 * Real.pi * ξ := by ring
        have ha2 : 2 * Real.pi * t - 2 * Real.pi * (ξ - t) = 4 * Real.pi * t - 2 * Real.pi * ξ := by ring
        rw [ha1] at h1
        rw [ha2] at h2
        linarith
      calc (Real.pi * Real.cos (2 * Real.pi * t)) * (Real.pi * Real.cos (2 * Real.pi * (ξ - t)))
          = Real.pi ^ 2 * (Real.cos (2 * Real.pi * t) * Real.cos (2 * Real.pi * (ξ - t))) := by ring
        _ = (Real.pi ^ 2 / 2) * (Real.cos (2 * Real.pi * ξ) + Real.cos (4 * Real.pi * t - 2 * Real.pi * ξ)) := by
            rw [hcos]; ring
    rw [hcongr]
    have hderiv : ∀ t ∈ Set.uIcc (ξ - 1 / 4 : ℝ) (1 / 4),
        HasDerivAt (fun s => (Real.pi ^ 2 / 2) * (s * Real.cos (2 * Real.pi * ξ) +
            Real.sin (4 * Real.pi * s - 2 * Real.pi * ξ) / (4 * Real.pi)))
          ((Real.pi ^ 2 / 2) * (Real.cos (2 * Real.pi * ξ) + Real.cos (4 * Real.pi * t - 2 * Real.pi * ξ))) t := by
      intro t _
      have h1 : HasDerivAt (fun s => s * Real.cos (2 * Real.pi * ξ)) (Real.cos (2 * Real.pi * ξ)) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.cos (2 * Real.pi * ξ))
      have hlin : HasDerivAt (fun s => 4 * Real.pi * s - 2 * Real.pi * ξ) (4 * Real.pi) t := by
        simpa using ((hasDerivAt_id t).const_mul (4 * Real.pi)).sub_const (2 * Real.pi * ξ)
      have h2 := ((Real.hasDerivAt_sin (4 * Real.pi * t - 2 * Real.pi * ξ)).comp t hlin).div_const (4 * Real.pi)
      have h2' : Real.cos (4 * Real.pi * t - 2 * Real.pi * ξ) * (4 * Real.pi) / (4 * Real.pi) =
          Real.cos (4 * Real.pi * t - 2 * Real.pi * ξ) :=
        mul_div_cancel_right₀ _ (by positivity)
      rw [h2'] at h2
      exact (h1.add h2).const_mul (Real.pi ^ 2 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have hsin1 : Real.sin (4 * Real.pi * (1 / 4) - 2 * Real.pi * ξ) = Real.sin (2 * Real.pi * ξ) := by
      rw [show 4 * Real.pi * (1 / 4 : ℝ) - 2 * Real.pi * ξ = Real.pi - 2 * Real.pi * ξ by ring,
        Real.sin_pi_sub]
    have hsin2 : Real.sin (4 * Real.pi * (ξ - 1 / 4) - 2 * Real.pi * ξ) = -Real.sin (2 * Real.pi * ξ) := by
      rw [show 4 * Real.pi * (ξ - 1 / 4) - 2 * Real.pi * ξ = -(Real.pi - 2 * Real.pi * ξ) by ring,
        Real.sin_neg, Real.sin_pi_sub]
    rw [hsin1, hsin2]
    unfold profileP_hat
    rw [abs_of_nonneg hξ0, if_pos hξ12]
    ring
  · -- `ξ > 1/2`: integrand is identically zero on `[-1/4, 1/4]`
    rw [profileP_hat_support (by rw [abs_of_nonneg hξ0]; exact hξ12.le)]
    symm
    refine intervalIntegral_eq_zero_of_eq_zero fun t ht => ?_
    rw [Set.uIoc_of_le (by norm_num)] at ht
    have hgt : 1 / 4 < ξ - t := by linarith [ht.2]
    have hq : qHat (ξ - t) = 0 := by
      unfold qHat; rw [abs_of_pos (by linarith), if_neg (not_le.mpr hgt)]
    rw [hq, mul_zero]

/-- Elementary integral `∫_0^π θ cos(π u - c θ) dθ` for `c ≠ 0`. -/
private lemma integral_mul_cos_sub {u c : ℝ} (hc : c ≠ 0) :
    ∫ θ in (0 : ℝ)..Real.pi, θ * Real.cos (Real.pi * u - c * θ) =
      -(Real.pi / c) * Real.sin (Real.pi * u - c * Real.pi) +
        (Real.cos (Real.pi * u - c * Real.pi) - Real.cos (Real.pi * u)) / c ^ 2 := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun t => -(t / c) * Real.sin (Real.pi * u - c * t) +
          Real.cos (Real.pi * u - c * t) / c ^ 2)
        (θ * Real.cos (Real.pi * u - c * θ)) θ := by
    intro θ _
    have hlin : HasDerivAt (fun t => Real.pi * u - c * t) (-c) θ := by
      convert (hasDerivAt_const θ (Real.pi * u)).sub ((hasDerivAt_id θ).const_mul c) using 1
      · ext t; simp
      · ring
    have h1 : HasDerivAt (fun t => -(t / c)) (-(1 / c)) θ := by
      convert ((hasDerivAt_id θ).div_const c).neg using 1
      ext t; simp
    have hsin := (Real.hasDerivAt_sin (Real.pi * u - c * θ)).comp θ hlin
    have hcos := ((Real.hasDerivAt_cos (Real.pi * u - c * θ)).comp θ hlin).div_const (c ^ 2)
    convert (h1.mul hsin).add hcos using 1
    · ext t; simp [Function.comp_apply]
    · simp only [Function.comp_apply]; field_simp [hc]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [zero_div, neg_zero, zero_mul, mul_zero, sub_zero, zero_add]
  ring

lemma profileP_even (u : ℝ) : profileP (-u) = profileP u := by
  unfold profileP
  simp [abs_neg, neg_div, Real.cos_neg]

/-- Exact 1D Fourier inversion for `profileP` on `[-1/2, 1/2]`. -/
theorem profileP_eq_fourier (u : ℝ) :
    profileP u = ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u) := by
  -- Reduce to `∫_0^π (sin θ - θ cos θ) cos(π u - u θ) dθ / 4`
  have hreduce : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u) =
      (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * u - u * θ) := by
    have hcont : Continuous (fun ξ => profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u)) :=
      continuous_profileP_hat.mul (by fun_prop)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) (-1 / 2) 0)
      (hcont.intervalIntegrable (μ := volume) 0 (1 / 2))).symm
    have hsymm : ∫ ξ in (-1 / 2 : ℝ)..0, profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u) =
        ∫ ξ in (0 : ℝ)..(1 / 2), profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u) := by
      have h := intervalIntegral.integral_comp_neg
        (fun ξ => profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u)) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      simp only [neg_zero] at h
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, ← h]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      rw [profileP_hat_even, show 2 * Real.pi * (-ξ) * u = -(2 * Real.pi * ξ * u) by ring, Real.cos_neg]
    rw [hsplit, hsymm, ← two_mul]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun ξ => profileP_hat ξ * Real.cos (2 * Real.pi * ξ * u)) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
    simp only [sub_zero, sub_self] at hsub
    rw [← hsub]
    have hcongr : ∫ z in (0 : ℝ)..(1 / 2), profileP_hat (1 / 2 - z) * Real.cos (2 * Real.pi * (1 / 2 - z) * u) =
        ∫ z in (0 : ℝ)..(1 / 2), (Real.pi / 4) *
          ((Real.sin (2 * Real.pi * z) - (2 * Real.pi * z) * Real.cos (2 * Real.pi * z)) *
            Real.cos (Real.pi * u - u * (2 * Real.pi * z))) := by
      refine intervalIntegral.integral_congr fun z hz => ?_
      rw [Set.uIcc_of_le (by norm_num)] at hz
      rw [profileP_hat_one_half_sub hz.1 hz.2]
      have harg : 2 * Real.pi * (1 / 2 - z) * u = Real.pi * u - u * (2 * Real.pi * z) := by ring
      rw [harg]; ring
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun θ => (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * u - u * θ))
      (a := (0 : ℝ)) (b := (1 / 2 : ℝ)) (c := 2 * Real.pi) (by positivity)
    have h2pi_half : 2 * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
    simp only [mul_zero, h2pi_half] at hmul
    rw [hmul, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  rw [hreduce]
  -- Evaluate the elementary 1D integral in cases `u = 0`, `|u| = 1`, and generic `u`
  by_cases hu0 : u = 0
  · subst hu0
    have hp0 : profileP 0 = 1 := by unfold profileP; norm_num
    rw [hp0]
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t => -2 * Real.cos t - t * Real.sin t)
          ((Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * 0 - 0 * θ)) θ := by
      intro θ _
      simp only [mul_zero, zero_mul, sub_self, Real.cos_zero, mul_one]
      have h1 := (Real.hasDerivAt_cos θ).const_mul (-2)
      have h2 := (hasDerivAt_id θ).mul (Real.hasDerivAt_sin θ)
      convert h1.sub h2 using 1
      · ext t; simp
      · simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    ring
  by_cases hu1 : |u| = 1
  · -- By evenness in `u`, reduce to `u = 1`
    have hcos_even : ∀ θ : ℝ, Real.cos (Real.pi * (-u) - (-u) * θ) = Real.cos (Real.pi * u - u * θ) := by
      intro θ
      rw [show Real.pi * (-u) - (-u) * θ = -(Real.pi * u - u * θ) by ring, Real.cos_neg]
    have hval1 : (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * 1 - 1 * θ) = (Real.pi / 4) ^ 2 := by
      have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * 1 - 1 * θ) =
          ∫ θ in (0 : ℝ)..Real.pi,
            (-Real.sin θ * Real.cos θ + θ * ((1 + Real.cos (2 * θ)) / 2)) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [mul_one, one_mul, Real.cos_pi_sub]
        have hsq : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
          linarith [Real.cos_two_mul θ]
        rw [← hsq]; ring
      rw [hcongr]
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t => Real.cos t ^ 2 / 2 + t ^ 2 / 4 + t * Real.sin (2 * t) / 4 + Real.cos (2 * t) / 8)
            (-Real.sin θ * Real.cos θ + θ * ((1 + Real.cos (2 * θ)) / 2)) θ := by
        intro θ _
        have h1 : HasDerivAt (fun t => Real.cos t ^ 2 / 2) (-Real.sin θ * Real.cos θ) θ := by
          have := ((Real.hasDerivAt_cos θ).pow 2).div_const 2
          convert this using 1; ring
        have h2 : HasDerivAt (fun t => t ^ 2 / 4) (θ / 2) θ := by
          convert (hasDerivAt_pow 2 θ).div_const 4 using 1; ring
        have hlin : HasDerivAt (fun t => 2 * t) 2 θ := by
          simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
        have h3 : HasDerivAt (fun t => t * Real.sin (2 * t) / 4)
            ((Real.sin (2 * θ) + 2 * θ * Real.cos (2 * θ)) / 4) θ := by
          have := ((hasDerivAt_id θ).mul ((Real.hasDerivAt_sin (2 * θ)).comp θ hlin)).div_const 4
          convert this using 1
          · ext t; simp [Function.comp_def]
          · simp [Function.comp_def]; ring
        have h4 : HasDerivAt (fun t => Real.cos (2 * t) / 8) (-Real.sin (2 * θ) / 4) θ := by
          have := ((Real.hasDerivAt_cos (2 * θ)).comp θ hlin).div_const 8
          convert this using 1
          · ext t; simp [Function.comp_def]
          · ring
        convert ((h1.add h2).add h3).add h4 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp only [Real.cos_pi, Real.sin_two_mul, Real.sin_pi, Real.cos_two_mul, Real.cos_zero, Real.sin_zero]
      ring
    unfold profileP
    simp only [hu1, ↓reduceIte]
    rcases eq_or_eq_neg_of_abs_eq hu1 with rfl | rfl
    · exact hval1.symm
    · have hcongr : ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * (-1) - (-1) * θ) =
          ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * 1 - 1 * θ) :=
        intervalIntegral.integral_congr fun θ _ => by
          rw [show Real.pi * (-1 : ℝ) - (-1 : ℝ) * θ = -(Real.pi * 1 - 1 * θ) by ring, Real.cos_neg]
      rw [hcongr, hval1]
  · -- Generic case: `u ≠ 0` and `|u| ≠ 1` (`u + 1 ≠ 0`, `u - 1 ≠ 0`)
    have hup1 : u + 1 ≠ 0 := by
      intro h; apply hu1
      have : u = -1 := by linarith
      rw [this]; norm_num
    have hum1 : u - 1 ≠ 0 := by
      intro h; apply hu1
      have : u = 1 := by linarith
      rw [this]; norm_num
    have h1u2 : 1 - u ^ 2 ≠ 0 := by
      have : 1 - u ^ 2 = -(u - 1) * (u + 1) := by ring
      rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hum1) hup1
    -- Integration by parts once: boundary terms vanish at `0` and `π`!
    have hibp : ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * u - u * θ) =
        (1 / u) * ∫ θ in (0 : ℝ)..Real.pi, θ * Real.sin θ * Real.sin (Real.pi * u - u * θ) := by
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun t => (Real.sin t - t * Real.cos t) * (-Real.sin (Real.pi * u - u * t) / u))
            ((θ * Real.sin θ) * (-Real.sin (Real.pi * u - u * θ) / u) +
              (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * u - u * θ)) θ := by
        intro θ _
        have hf : HasDerivAt (fun t => Real.sin t - t * Real.cos t) (θ * Real.sin θ) θ := by
          convert (Real.hasDerivAt_sin θ).sub ((hasDerivAt_id θ).mul (Real.hasDerivAt_cos θ)) using 1
          · ext t; simp
          · simp only [id_eq]; ring
        have hlin : HasDerivAt (fun t => Real.pi * u - u * t) (-u) θ := by
          convert (hasDerivAt_const θ (Real.pi * u)).sub ((hasDerivAt_id θ).const_mul u) using 1
          · ext t; simp
          · ring
        have hg : HasDerivAt (fun t => -Real.sin (Real.pi * u - u * t) / u)
            (Real.cos (Real.pi * u - u * θ)) θ := by
          have := (((Real.hasDerivAt_sin (Real.pi * u - u * θ)).comp θ hlin).neg).div_const u
          convert this using 1
          · ext t; simp
          · field_simp [hu0]
        exact hf.mul hg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hbnd : (Real.sin Real.pi - Real.pi * Real.cos Real.pi) *
            (-Real.sin (Real.pi * u - u * Real.pi) / u) -
          (Real.sin 0 - 0 * Real.cos 0) * (-Real.sin (Real.pi * u - u * 0) / u) = 0 := by
        have harg : Real.pi * u - u * Real.pi = 0 := by ring
        rw [harg, Real.sin_zero]; ring
      rw [hbnd] at hftc
      have hadd := intervalIntegral.integral_add
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous (fun θ =>
          (θ * Real.sin θ) * (-Real.sin (Real.pi * u - u * θ) / u))) 0 Real.pi)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop : Continuous (fun θ =>
          (Real.sin θ - θ * Real.cos θ) * Real.cos (Real.pi * u - u * θ))) 0 Real.pi)
      have h1eq : ∫ θ in (0 : ℝ)..Real.pi, (θ * Real.sin θ) * (-Real.sin (Real.pi * u - u * θ) / u) =
          -((1 / u) * ∫ θ in (0 : ℝ)..Real.pi, θ * Real.sin θ * Real.sin (Real.pi * u - u * θ)) := by
        rw [← neg_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun θ _ => by ring
      linarith [hftc, hadd, h1eq]
    rw [hibp]
    -- Product-to-sum: `sin θ sin(π u - u θ) = (cos(π u - (u+1)θ) - cos(π u - (u-1)θ)) / 2`
    have hsplit : ∫ θ in (0 : ℝ)..Real.pi, θ * Real.sin θ * Real.sin (Real.pi * u - u * θ) =
        (1 / 2 : ℝ) *
          ((∫ θ in (0 : ℝ)..Real.pi, θ * Real.cos (Real.pi * u - (u + 1) * θ)) -
           (∫ θ in (0 : ℝ)..Real.pi, θ * Real.cos (Real.pi * u - (u - 1) * θ))) := by
      rw [← intervalIntegral.integral_sub
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _),
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      have h1 := Real.cos_sub (Real.pi * u - u * θ) θ
      have h2 := Real.cos_add (Real.pi * u - u * θ) θ
      have ha1 : Real.pi * u - u * θ - θ = Real.pi * u - (u + 1) * θ := by ring
      have ha2 : Real.pi * u - u * θ + θ = Real.pi * u - (u - 1) * θ := by ring
      rw [ha1] at h1
      rw [ha2] at h2
      have hdiff : Real.cos (Real.pi * u - (u + 1) * θ) - Real.cos (Real.pi * u - (u - 1) * θ) =
          2 * Real.sin (Real.pi * u - u * θ) * Real.sin θ := by linarith
      have hrew : (1 / 2 : ℝ) * (θ * Real.cos (Real.pi * u - (u + 1) * θ) - θ * Real.cos (Real.pi * u - (u - 1) * θ)) =
          (1 / 2 : ℝ) * θ * (Real.cos (Real.pi * u - (u + 1) * θ) - Real.cos (Real.pi * u - (u - 1) * θ)) := by ring
      rw [hrew, hdiff]; ring
    rw [hsplit, integral_mul_cos_sub hup1, integral_mul_cos_sub hum1]
    have ha_p : Real.pi * u - (u + 1) * Real.pi = -Real.pi := by ring
    have ha_m : Real.pi * u - (u - 1) * Real.pi = Real.pi := by ring
    rw [ha_p, ha_m, Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi]
    unfold profileP
    simp only [hu1, ↓reduceIte]
    have hcos_dbl : 1 + Real.cos (Real.pi * u) = 2 * Real.cos (Real.pi * u / 2) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * u / 2)
      rw [show 2 * (Real.pi * u / 2) = Real.pi * u by ring] at this
      linarith
    rw [div_pow]
    have hcalc : (1 / 4 : ℝ) * ((1 / u) * ((1 / 2 : ℝ) *
        ((-(Real.pi / (u + 1)) * -0 + (-1 - Real.cos (Real.pi * u)) / (u + 1) ^ 2) -
         (-(Real.pi / (u - 1)) * 0 + (-1 - Real.cos (Real.pi * u)) / (u - 1) ^ 2)))) =
        (1 + Real.cos (Real.pi * u)) / (2 * (1 - u ^ 2) ^ 2) := by
      field_simp [hu0, hup1, hum1, h1u2]
      ring
    rw [hcalc, hcos_dbl]
    field_simp [h1u2]

lemma profileP_le_one (u : ℝ) : profileP u ≤ 1 := by
  have hp0 : profileP 0 = 1 := by unfold profileP; norm_num
  rw [← hp0, profileP_eq_fourier u, profileP_eq_fourier 0]
  refine intervalIntegral.integral_mono_on (by norm_num)
    ((continuous_profileP_hat.mul (by fun_prop : Continuous (fun ξ => Real.cos (2 * Real.pi * ξ * u)))).intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
    ((continuous_profileP_hat.mul (by fun_prop : Continuous (fun ξ => Real.cos (2 * Real.pi * ξ * 0)))).intervalIntegrable (μ := volume) (-1 / 2) (1 / 2))
    fun ξ _ => ?_
  simp only [mul_zero, Real.cos_zero, mul_one]
  exact mul_le_of_le_one_right (profileP_hat_nonneg ξ) (Real.cos_le_one _)

/-! ### Part 2: Row-scaled auxiliary function `G_sec6` and `G_sec6_hat` (§6.2) -/

lemma rowGammaDelta_delta_le_one {a : ℝ} (_ha : 0 < a) : (rowGammaDelta a).2 ≤ 1 := by
  unfold rowGammaDelta
  split_ifs with h0
  · dsimp only
    rw [Real.sqrt_le_one, div_le_one (by norm_num)]
    exact h0
  all_goals norm_num

/-- Row-selected auxiliary function `G(x) = G_aux γ δ x` for `(γ, δ) = rowGammaDelta a`. -/
noncomputable def G_sec6 (a x : ℝ) : ℝ :=
  let (γ, δ) := rowGammaDelta a
  G_aux γ δ x

/-- Fourier transform of `G_sec6 a`:
`(γ / δ) * (profileP_hat (ξ / δ) + (2 / 50) * profileP_hat (2 * ξ / δ))`. -/
noncomputable def G_sec6_hat (a ξ : ℝ) : ℝ :=
  let (γ, δ) := rowGammaDelta a
  (γ / δ) * (profileP_hat (ξ / δ) + (2 / 50) * profileP_hat (2 * ξ / δ))

lemma G_sec6_even (a x : ℝ) : G_sec6 a (-x) = G_sec6 a x := by
  unfold G_sec6 G_aux Pmix
  dsimp only
  rw [mul_neg, neg_div, profileP_even, profileP_even]

lemma G_sec6_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < G_sec6 a x := by
  unfold G_sec6 G_aux
  dsimp only
  exact mul_pos (rowGammaDelta_pos ha).1 (Pmix_pos _)

lemma G_sec6_hat_nonneg {a : ℝ} (ha : 0 < a) (ξ : ℝ) : 0 ≤ G_sec6_hat a ξ := by
  unfold G_sec6_hat
  dsimp only
  have hpos := rowGammaDelta_pos ha
  have h1 := profileP_hat_nonneg (ξ / (rowGammaDelta a).2)
  have h2 := profileP_hat_nonneg (2 * ξ / (rowGammaDelta a).2)
  exact mul_nonneg (div_nonneg hpos.1.le hpos.2.le) (by linarith)

lemma G_sec6_hat_even (a ξ : ℝ) : G_sec6_hat a (-ξ) = G_sec6_hat a ξ := by
  unfold G_sec6_hat
  dsimp only
  rw [neg_div, profileP_hat_even, show 2 * (-ξ) / (rowGammaDelta a).2 = -(2 * ξ / (rowGammaDelta a).2) by ring,
    profileP_hat_even]

lemma G_sec6_hat_support {a ξ : ℝ} (ha : 0 < a) (hξ : 1 / 2 ≤ |ξ|) : G_sec6_hat a ξ = 0 := by
  unfold G_sec6_hat
  dsimp only
  have hδ0 : 0 < (rowGammaDelta a).2 := (rowGammaDelta_pos ha).2
  have hδ1 : (rowGammaDelta a).2 ≤ 1 := rowGammaDelta_delta_le_one ha
  have h1 : 1 / 2 ≤ |ξ / (rowGammaDelta a).2| := by
    rw [abs_div, abs_of_pos hδ0, le_div_iff₀ hδ0]; linarith
  have h2 : 1 / 2 ≤ |2 * ξ / (rowGammaDelta a).2| := by
    rw [abs_div, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hδ0, le_div_iff₀ hδ0]; linarith
  rw [profileP_hat_support h1, profileP_hat_support h2]
  ring

lemma continuous_G_sec6_hat (a : ℝ) : Continuous (G_sec6_hat a) := by
  unfold G_sec6_hat
  dsimp only
  exact continuous_const.mul
    ((continuous_profileP_hat.comp (continuous_id.div_const _)).add
      (continuous_const.mul (continuous_profileP_hat.comp ((continuous_const.mul continuous_id).div_const _))))

/-- Scaling upper bound on `profileP_hat (c * (1/2 - z))` for `c ≥ 1` and `z ≥ 0`. -/
private lemma profileP_hat_scaled_upper {c z : ℝ} (hc : 1 ≤ c) (hz : 0 ≤ z) :
    profileP_hat (c * (1 / 2 - z)) ≤ (2 * Real.pi ^ 4 / 3) * (c * z) ^ 3 := by
  have hc0 : 0 < c := by linarith
  by_cases hsup : 1 / 2 ≤ |c * (1 / 2 - z)|
  · rw [profileP_hat_support hsup]; positivity
  · push Not at hsup
    set z' : ℝ := 1 / 2 - |c * (1 / 2 - z)|
    have hz'0 : 0 ≤ z' := by dsimp [z']; linarith
    have hz'1 : z' ≤ 1 / 2 := by dsimp [z']; linarith [abs_nonneg (c * (1 / 2 - z))]
    have hz'_le : z' ≤ c * z := by
      dsimp [z']
      have hge : c * (1 / 2 - z) ≤ |c * (1 / 2 - z)| := le_abs_self _
      nlinarith
    have heq : profileP_hat (c * (1 / 2 - z)) = profileP_hat (1 / 2 - z') := by
      have hsub : 1 / 2 - z' = |c * (1 / 2 - z)| := by dsimp [z']; ring
      rw [hsub]
      rcases le_total 0 (c * (1 / 2 - z)) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, profileP_hat_even]
    rw [heq]
    calc profileP_hat (1 / 2 - z')
        ≤ (2 * Real.pi ^ 4 / 3) * z' ^ 3 := profileP_hat_upper hz'0 hz'1
      _ ≤ (2 * Real.pi ^ 4 / 3) * (c * z) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz'0 hz'_le 3) (by positivity)

/-- Section 6.2 upper bound `Ĝ(1/2 - z) ≤ (2 π⁴ / 3)(1 + 16/50) (γ / δ⁴) z³` for all `z ≥ 0`. -/
theorem G_sec6_hat_upper {a z : ℝ} (ha : 0 < a) (hz : 0 ≤ z) :
    let (γ, δ) := rowGammaDelta a
    G_sec6_hat a (1 / 2 - z) ≤
      (2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4) * z ^ 3 := by
  dsimp only
  set γ := (rowGammaDelta a).1
  set δ := (rowGammaDelta a).2
  have hγ0 : 0 < γ := (rowGammaDelta_pos ha).1
  have hδ0 : 0 < δ := (rowGammaDelta_pos ha).2
  have hδ1 : δ ≤ 1 := rowGammaDelta_delta_le_one ha
  have hinv1 : 1 ≤ 1 / δ := (one_le_div hδ0).mpr hδ1
  have hinv2 : 1 ≤ 2 / δ := (one_le_div hδ0).mpr (by linarith)
  have hb1 := profileP_hat_scaled_upper hinv1 hz
  have hb2 := profileP_hat_scaled_upper hinv2 hz
  have hrew1 : (1 / 2 - z) / δ = (1 / δ) * (1 / 2 - z) := by ring
  have hrew2 : 2 * (1 / 2 - z) / δ = (2 / δ) * (1 / 2 - z) := by ring
  unfold G_sec6_hat
  dsimp only
  change (γ / δ) * (profileP_hat ((1 / 2 - z) / δ) + (2 / 50) * profileP_hat (2 * (1 / 2 - z) / δ)) ≤ _
  rw [hrew1, hrew2]
  have hcomb : profileP_hat ((1 / δ) * (1 / 2 - z)) + (2 / 50) * profileP_hat ((2 / δ) * (1 / 2 - z)) ≤
      (2 * Real.pi ^ 4 / 3) * (1 / δ * z) ^ 3 + (2 / 50) * ((2 * Real.pi ^ 4 / 3) * (2 / δ * z) ^ 3) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hγ0.le hδ0.le)
  have halg : (γ / δ) * ((2 * Real.pi ^ 4 / 3) * (1 / δ * z) ^ 3 +
      (2 / 50) * ((2 * Real.pi ^ 4 / 3) * (2 / δ * z) ^ 3)) =
      (2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4) * z ^ 3 := by
    field_simp [hδ0.ne']; ring
  linarith

/-- Scaled Fourier inversion helper for `profileP (c * x)` when `0 < c ≤ 1`. -/
private lemma profileP_scaled_eq_fourier {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (x : ℝ) :
    profileP (c * x) =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (1 / c) * profileP_hat (ξ / c) * Real.cos (2 * Real.pi * ξ * x) := by
  have hcont : Continuous (fun ξ => (1 / c) * profileP_hat (ξ / c) * Real.cos (2 * Real.pi * ξ * x)) :=
    (continuous_const.mul (continuous_profileP_hat.comp (continuous_id.div_const c))).mul (by fun_prop)
  have h1 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-1 / 2) (-c / 2))
    (hcont.intervalIntegrable (μ := volume) (-c / 2) (1 / 2))).symm
  have h2 := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := volume) (-c / 2) (c / 2))
    (hcont.intervalIntegrable (μ := volume) (c / 2) (1 / 2))).symm
  rw [h1, h2]
  have hL : ∫ ξ in (-1 / 2 : ℝ)..(-c / 2), (1 / c) * profileP_hat (ξ / c) * Real.cos (2 * Real.pi * ξ * x) = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun ξ hξ => ?_
    rw [Set.uIoc_of_le (by linarith)] at hξ
    have hge : 1 / 2 ≤ |ξ / c| := by
      rw [abs_div, abs_of_pos hc0, le_div_iff₀ hc0]
      have : -ξ ≤ |ξ| := neg_le_abs ξ
      linarith [hξ.2]
    rw [profileP_hat_support hge]; ring
  have hR : ∫ ξ in (c / 2 : ℝ)..(1 / 2), (1 / c) * profileP_hat (ξ / c) * Real.cos (2 * Real.pi * ξ * x) = 0 := by
    refine intervalIntegral_eq_zero_of_eq_zero fun ξ hξ => ?_
    rw [Set.uIoc_of_le (by linarith)] at hξ
    have hge : 1 / 2 ≤ |ξ / c| := by
      rw [abs_div, abs_of_pos hc0, le_div_iff₀ hc0]
      have : ξ ≤ |ξ| := le_abs_self ξ
      linarith [hξ.1]
    rw [profileP_hat_support hge]; ring
  rw [hL, hR, zero_add, add_zero, profileP_eq_fourier (c * x)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun ξ => profileP_hat (ξ / c) * Real.cos (2 * Real.pi * ξ * x))
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (c := c) hc0.ne'
  have ha : c * (-1 / 2 : ℝ) = -c / 2 := by ring
  have hb : c * (1 / 2 : ℝ) = c / 2 := by ring
  rw [ha, hb, smul_eq_mul] at hcomp
  have hL_eq : ∫ t in (-1 / 2 : ℝ)..(1 / 2), profileP_hat t * Real.cos (2 * Real.pi * t * (c * x)) =
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), profileP_hat (c * t / c) * Real.cos (2 * Real.pi * (c * t) * x) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_div_cancel_left₀ t hc0.ne']
    have harg : 2 * Real.pi * (c * t) * x = 2 * Real.pi * t * (c * x) := by ring
    rw [harg]
  rw [hL_eq, hcomp, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  rw [one_div]; ring

/-- Exact 1D Fourier inversion for `G_sec6 a` on `[-1/2, 1/2]`. -/
theorem G_sec6_eq_fourier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    G_sec6 a x = ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), G_sec6_hat a ξ * Real.cos (2 * Real.pi * ξ * x) := by
  set γ := (rowGammaDelta a).1
  set δ := (rowGammaDelta a).2
  have hδ0 : 0 < δ := (rowGammaDelta_pos ha).2
  have hδ1 : δ ≤ 1 := rowGammaDelta_delta_le_one ha
  have h1 := profileP_scaled_eq_fourier hδ0 hδ1 x
  have h2 := profileP_scaled_eq_fourier (by linarith : 0 < δ / 2) (by linarith : δ / 2 ≤ 1) x
  have harg2 : δ * x / 2 = (δ / 2) * x := by ring
  unfold G_sec6 G_aux Pmix G_sec6_hat
  dsimp only
  change γ * (profileP (δ * x) + profileP (δ * x / 2) / 50) =
    ∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
      (γ / δ) * (profileP_hat (ξ / δ) + (2 / 50) * profileP_hat (2 * ξ / δ)) * Real.cos (2 * Real.pi * ξ * x)
  rw [harg2, h1, h2]
  have hint1 : IntervalIntegrable (fun ξ => (1 / δ) * profileP_hat (ξ / δ) * Real.cos (2 * Real.pi * ξ * x))
      volume (-1 / 2) (1 / 2) :=
    ((continuous_const.mul (continuous_profileP_hat.comp (continuous_id.div_const δ))).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ξ => ((1 / (δ / 2)) * profileP_hat (ξ / (δ / 2)) * Real.cos (2 * Real.pi * ξ * x)) / 50)
      volume (-1 / 2) (1 / 2) :=
    ((((continuous_const.mul (continuous_profileP_hat.comp (continuous_id.div_const (δ / 2)))).mul (by fun_prop)).div_const 50)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  have hdiv : ξ / (δ / 2) = 2 * ξ / δ := by ring
  rw [hdiv]
  field_simp [hδ0.ne']

/-- Quartic decay `|G_sec6 a x| ≤ C / (1 + |x|)⁴` for any `a > 0`. -/
theorem G_sec6_decay_x4 {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |G_sec6 a x| ≤ C / (1 + |x|) ^ 4 := by
  set γ := (rowGammaDelta a).1
  set δ := (rowGammaDelta a).2
  have hγ0 : 0 < γ := (rowGammaDelta_pos ha).1
  have hδ0 : 0 < δ := (rowGammaDelta_pos ha).2
  have hδ1 : δ ≤ 1 := rowGammaDelta_delta_le_one ha
  refine ⟨1300 * γ / δ ^ 4, by positivity, fun x => ?_⟩
  rw [abs_of_pos (G_sec6_pos ha x)]
  -- First show `Pmix u ≤ 1300 / (1 + |u|)⁴` for all `u`
  have hPmix : Pmix (δ * x) ≤ 1300 / (1 + |δ * x|) ^ 4 := by
    have heven : Pmix (δ * x) = Pmix |δ * x| := by
      rcases le_total 0 (δ * x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h]; unfold Pmix; rw [profileP_even, neg_div, profileP_even]
    rw [heven]
    set u := |δ * x|
    have hu0 : 0 ≤ u := abs_nonneg _
    rw [le_div_iff₀ (by positivity)]
    rcases le_total u 4 with hu4 | hu4
    · have hle2 : Pmix u ≤ 2 := by
        unfold Pmix; linarith [profileP_le_one u, profileP_le_one (u / 2)]
      have hpow : (1 + u) ^ 4 ≤ 625 := by
        calc (1 + u) ^ 4 ≤ 5 ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = 625 := by norm_num
      nlinarith [Pmix_nonneg u]
    · have htail := (Pmix_tail_bounds hu4).2
      have h1u : (1 + u) ^ 4 ≤ 3 * u ^ 4 := by
        have : 1 + u ≤ (5 / 4 : ℝ) * u := by linarith
        have h4 : (1 + u) ^ 4 ≤ ((5 / 4 : ℝ) * u) ^ 4 := pow_le_pow_left₀ (by linarith) this 4
        have hnum : ((5 / 4 : ℝ) * u) ^ 4 = (625 / 256 : ℝ) * u ^ 4 := by ring
        nlinarith [pow_nonneg hu0 4]
      have hu4p : 0 < u ^ 4 := by positivity
      calc Pmix u * (1 + u) ^ 4
          ≤ ((171 / 100 : ℝ) / u ^ 4) * (3 * u ^ 4) :=
            mul_le_mul htail h1u (by positivity) (by positivity)
        _ = 513 / 100 := by field_simp [hu4p.ne']; ring
        _ ≤ 1300 := by norm_num
  have hden : δ * (1 + |x|) ≤ 1 + |δ * x| := by
    rw [abs_mul, abs_of_pos hδ0]; linarith
  have hden4 : δ ^ 4 * (1 + |x|) ^ 4 ≤ (1 + |δ * x|) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hden 4
    rwa [mul_pow] at this
  unfold G_sec6 G_aux
  dsimp only
  change γ * Pmix (δ * x) ≤ 1300 * γ / δ ^ 4 / (1 + |x|) ^ 4
  calc γ * Pmix (δ * x)
      ≤ γ * (1300 / (1 + |δ * x|) ^ 4) := mul_le_mul_of_nonneg_left hPmix hγ0.le
    _ ≤ γ * (1300 / (δ ^ 4 * (1 + |x|) ^ 4)) := by
        apply mul_le_mul_of_nonneg_left _ hγ0.le
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden4
    _ = 1300 * γ / δ ^ 4 / (1 + |x|) ^ 4 := by field_simp [hδ0.ne', (show (1 + |x|) ^ 4 ≠ 0 by positivity)]

/-! ### Part 3: Section 6.2 auxiliary functions `H0_sec6`, `J_sec6`, and their Fourier transforms -/

lemma h_hat_even (A ξ : ℝ) : h_hat A (-ξ) = h_hat A ξ := by
  unfold h_hat; simp [abs_neg]

lemma h_hat_support {A ξ : ℝ} (hξ : 1 ≤ |ξ|) : h_hat A ξ = 0 := by
  unfold h_hat
  split_ifs with hle
  · have heq : 1 - |ξ| = 0 := by linarith
    simp [heq]
  · rfl

lemma continuous_h_hat {A : ℝ} (hA : 0 < A) : Continuous (h_hat A) := by
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  let g : ℕ → ℝ → ℝ := fun j ξ =>
    let z := max 0 (1 - |ξ|)
    2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) *
      (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((j + 1 : ℕ) : ℝ) * z) -
        2 * β * ((j + 1 : ℕ) : ℝ) * z)
  have heq : h_hat A = fun ξ => Real.sqrt (β / Real.pi) * ∑' j : ℕ, g j ξ := by
    ext ξ
    unfold h_hat
    dsimp only [g]
    split_ifs with hξ
    · rw [max_eq_right (by linarith)]
    · push Not at hξ
      rw [max_eq_left (by linarith)]
      simp
  rw [heq]
  let M : ℕ → ℝ := fun j =>
    2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * (j : ℝ) ^ 2) +
      4 * β * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2))
  have hM_sum : Summable M := by
    have h0 : Summable (fun j : ℕ => Real.exp (-β * (j : ℝ) ^ 2)) :=
      ((summable_exp_neg_int_sq hβ).comp_injective Int.ofNat_injective).congr fun j => by simp
    have h2 : Summable (fun j : ℕ => (j : ℝ) ^ 2 * Real.exp (-β * (j : ℝ) ^ 2)) :=
      (summable_nat_add_iff 1).mp (summable_c_term hβ)
    have hpart1 : Summable (fun j : ℕ => 2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * (j : ℝ) ^ 2)) := by
      refine ((h0.mul_left 2).add (h2.mul_left 4)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      have hj : 2 * ((j + 1 : ℕ) : ℝ) ≤ 2 + 4 * (j : ℝ) ^ 2 := by
        rcases j with _ | j
        · norm_num
        · have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
          push_cast; nlinarith
      have he0 := Real.exp_nonneg (-β * (j : ℝ) ^ 2)
      nlinarith
    exact hpart1.add ((summable_c_term hβ).mul_left (4 * β))
  have hbound : ∀ (j : ℕ) (ξ : ℝ), ‖g j ξ‖ ≤ M j := by
    intro j ξ
    set z := max 0 (1 - |ξ|)
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hz0 : 0 ≤ z := le_max_left 0 _
    have hz1 : z ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg ξ])
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_pos j
    have hm_sub : (j : ℝ) = m - 1 := by dsimp [m]; push_cast; ring
    rw [Real.norm_eq_abs]
    dsimp only [g, M]
    have hsinh_le : |Real.sinh (2 * β * m * z)| ≤ Real.exp (2 * β * m * z) := by
      rw [Real.sinh_eq]
      have harg : 0 ≤ 2 * β * m * z := by positivity
      have hle : Real.exp (-(2 * β * m * z)) ≤ Real.exp (2 * β * m * z) :=
        Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (by linarith)]
      linarith [Real.exp_pos (-(2 * β * m * z)), Real.exp_pos (2 * β * m * z)]
    have hexp_comb : Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * z)) ≤
        Real.exp (-β * (j : ℝ) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : (j : ℝ) ^ 2 ≤ (m - z) ^ 2 := by rw [hm_sub]; nlinarith
      nlinarith
    have htri : |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z) - 2 * β * m * z)| ≤
        |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z))| +
        |2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z)| := by
      rw [mul_sub]; exact abs_sub _ _
    have h1 : |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z))| ≤
        2 * m * Real.exp (-β * (j : ℝ) ^ 2) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : 0 ≤ m),
        abs_of_nonneg (Real.exp_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
      calc 2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * |Real.sinh (2 * β * m * z)|)
          ≤ 2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * z)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsinh_le (Real.exp_nonneg _)) (by positivity)
        _ = 2 * m * (Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * z))) := by ring
        _ ≤ 2 * m * Real.exp (-β * (j : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have h2 : |2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z)| ≤ 4 * β * (m ^ 2 * Real.exp (-β * m ^ 2)) := by
      rw [abs_of_nonneg (by positivity)]
      have : 2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z) =
          (4 * β * (m ^ 2 * Real.exp (-β * m ^ 2))) * z := by ring
      rw [this]
      exact mul_le_of_le_one_right (by positivity) hz1
    linarith
  exact continuous_const.mul (continuous_tsum (fun j => by dsimp only [g]; fun_prop) hM_sum hbound)

/-- Half-integer shell weight `B_{r/4} = |shellHalf r| * exp(-(r/4)(π²/a))` matching Section 6.2. -/
noncomputable def halfShellWeight (a : ℝ) (r : ℕ) : ℝ :=
  ((shellHalf r).card : ℝ) * Real.exp (-(r : ℝ) / 4 * (Real.pi ^ 2 / a))

/-- Horizontal defect scale `D₀(a) = 12.1 * exp(-π²/a)` from Section 6. -/
noncomputable def D0_sec6 (a : ℝ) : ℝ :=
  (121 / 10 : ℝ) * Real.exp (-(Real.pi ^ 2 / a))

/-- Shell auxiliary coefficient `J_{r/4}(x) = B_{r/4} h_{4a}(x/2) + 1_{r=3} D₀ G(x)` from (10). -/
noncomputable def J_sec6 (a : ℝ) (r : ℕ) (x : ℝ) : ℝ :=
  halfShellWeight a r * h_func (4 * a) (x / 2) + (if r = 3 then D0_sec6 a * G_sec6 a x else 0)

/-- Fourier transform of `J_sec6 a r`, supported on `[-1/2, 1/2]`. -/
noncomputable def J_sec6_hat (a : ℝ) (r : ℕ) (ξ : ℝ) : ℝ :=
  halfShellWeight a r * (2 * h_hat (4 * a) (2 * ξ)) + (if r = 3 then D0_sec6 a * G_sec6_hat a ξ else 0)

/-- Scalar auxiliary function `H₀(x)` from (10). -/
noncomputable def H0_sec6 (a x : ℝ) : ℝ :=
  W_minus a * h_func a x + (∑' r : ℕ, halfShellWeight a r) * h_func (4 * a) (x / 2) -
    D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x

/-- Fourier transform of `H0_sec6 a`, supported on `[-1, 1]`. -/
noncomputable def H0_sec6_hat (a ξ : ℝ) : ℝ :=
  W_minus a * h_hat a ξ + (∑' r : ℕ, halfShellWeight a r) * (2 * h_hat (4 * a) (2 * ξ)) -
    (D0_sec6 a / 2) * (G_sec6_hat a (ξ - 1 / 2) + G_sec6_hat a (ξ + 1 / 2))

/-- Group any summable function on `ℤ³` by half-integer shell norm `fourNormHalf`. -/
private lemma summable_and_tsum_shellHalf {f : (Fin 3 → ℤ) → ℝ} (hf : Summable f) :
    Summable (fun r : ℕ => ∑ m ∈ shellHalf r, f m) ∧
    (∑' r : ℕ, ∑ m ∈ shellHalf r, f m) = ∑' m : Fin 3 → ℤ, f m := by
  have hdisj : Set.PairwiseDisjoint (Set.univ : Set ℕ) shellHalf := by
    intro r₁ _ r₂ _ hne
    change Disjoint (shellHalf r₁) (shellHalf r₂)
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [mem_shellHalf_iff] at hm1 hm2
    exact hne (hm1.symm.trans hm2)
  have hbi : ∀ (g : (Fin 3 → ℤ) → ℝ) (N : ℕ),
      ∑ r ∈ Finset.range N, ∑ m ∈ shellHalf r, g m =
        ∑ m ∈ (Finset.range N).biUnion shellHalf, g m := by
    intro g N
    exact (Finset.sum_biUnion (fun r₁ _ r₂ _ hne => hdisj (Set.mem_univ r₁) (Set.mem_univ r₂) hne)).symm
  have hfabs : Summable (fun m => |f m|) := hf.abs
  have hsum_abs_shell : Summable (fun r : ℕ => ∑ m ∈ shellHalf r, |f m|) := by
    refine summable_of_sum_range_le (c := ∑' m, |f m|)
      (fun r => Finset.sum_nonneg fun _ _ => abs_nonneg _) fun N => ?_
    rw [hbi (fun m => |f m|) N]
    exact hfabs.sum_le_tsum _ (fun _ _ => abs_nonneg _)
  have hsum_shell : Summable (fun r : ℕ => ∑ m ∈ shellHalf r, f m) :=
    hsum_abs_shell.of_norm_bounded fun r => by
      rw [Real.norm_eq_abs]; exact Finset.abs_sum_le_sum_abs _ _
  refine ⟨hsum_shell, ?_⟩
  have hco : Tendsto (fun N : ℕ => (Finset.range N).biUnion shellHalf) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro s
    refine ⟨s.sup fourNormHalf + 1, fun N hN m hm => ?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨fourNormHalf m, Finset.mem_range.mpr ?_, (mem_shellHalf_iff _ _).mpr rfl⟩
    have hle : fourNormHalf m ≤ s.sup fourNormHalf := Finset.le_sup hm
    omega
  have hlim1 : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, ∑ m ∈ shellHalf r, f m) atTop
      (nhds (∑' m : Fin 3 → ℤ, f m)) := by
    have h := hf.hasSum.comp hco
    exact h.congr fun N => (hbi f N).symm
  have hlim2 : Tendsto (fun N : ℕ => ∑ r ∈ Finset.range N, ∑ m ∈ shellHalf r, f m) atTop
      (nhds (∑' r : ℕ, ∑ m ∈ shellHalf r, f m)) :=
    hsum_shell.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim2 hlim1

private lemma summable_exp_dualHalfVec {a : ℝ} (ha : 0 < a) :
    Summable (fun m : Fin 3 → ℤ => Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2)) := by
  have hβ : 0 < Real.pi ^ 2 / a := by positivity
  have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) =
      ∏ i : Fin 3, Real.exp (-(Real.pi ^ 2 / a) * ((m i : ℝ) + 1 / 2) ^ 2) := by
    intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [hrew]
  have hs1 : Summable (fun n : ℤ => Real.exp (-(Real.pi ^ 2 / a) * ((n : ℝ) + 1 / 2) ^ 2)) :=
    (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
  exact summable_fin3_prod (f := fun _ n => Real.exp (-(Real.pi ^ 2 / a) * ((n : ℝ) + 1 / 2) ^ 2))
    fun _ => hs1.congr fun _ => by simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]

lemma halfShellWeight_eq_sum {a : ℝ} (r : ℕ) :
    halfShellWeight a r = ∑ m ∈ shellHalf r, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) := by
  have hcongr : ∑ m ∈ shellHalf r, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) =
      ∑ _m ∈ shellHalf r, Real.exp (-(r : ℝ) / 4 * (Real.pi ^ 2 / a)) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [dualHalfVec_norm_sq, (mem_shellHalf_iff r m).mp hm]
    congr 1; ring
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, halfShellWeight]

lemma halfShellWeight_mul_phi_eq_sum (a : ℝ) (r : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    halfShellWeight a r * phiShellHalf r y =
      ∑ m ∈ shellHalf r, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) := by
  unfold halfShellWeight phiShellHalf
  by_cases hc : (shellHalf r).card = 0
  · rw [Finset.card_eq_zero.mp hc]; simp
  · have hc' : ((shellHalf r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have hcongr : ∑ m ∈ shellHalf r, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) =
        Real.exp (-(r : ℝ) / 4 * (Real.pi ^ 2 / a)) *
          ∑ m ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [dualHalfVec_norm_sq, (mem_shellHalf_iff r m).mp hm]
      congr 2; ring
    rw [hcongr]
    field_simp [hc']

lemma summable_halfShellWeight {a : ℝ} (ha : 0 < a) : Summable (halfShellWeight a) := by
  have h := (summable_and_tsum_shellHalf (summable_exp_dualHalfVec ha)).1
  exact h.congr fun r => (halfShellWeight_eq_sum r).symm

lemma halfShellWeight_tsum_eq {a : ℝ} (ha : 0 < a) :
    (∑' r : ℕ, halfShellWeight a r) =
      ∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) := by
  have h := (summable_and_tsum_shellHalf (summable_exp_dualHalfVec ha)).2
  rw [← h]
  exact tsum_congr fun r => halfShellWeight_eq_sum r

lemma halfShellWeight_mul_phi_summable {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    Summable (fun r : ℕ => halfShellWeight a r * phiShellHalf r y) := by
  have hsum : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
    (summable_exp_dualHalfVec ha).of_norm_bounded fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  exact (summable_and_tsum_shellHalf hsum).1.congr fun r => (halfShellWeight_mul_phi_eq_sum a r y).symm

lemma halfShellWeight_mul_phi_tsum_eq {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) =
      ∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) := by
  have hsum : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
    (summable_exp_dualHalfVec ha).of_norm_bounded fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  rw [← (summable_and_tsum_shellHalf hsum).2]
  exact tsum_congr fun r => halfShellWeight_mul_phi_eq_sum a r y

lemma halfShellWeight_nonneg (a : ℝ) (r : ℕ) : 0 ≤ halfShellWeight a r := by
  unfold halfShellWeight; positivity

lemma D0_sec6_pos (a : ℝ) : 0 < D0_sec6 a := by
  unfold D0_sec6; positivity

lemma J_sec6_hat_nonneg {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (r : ℕ) (ξ : ℝ) :
    0 ≤ J_sec6_hat a r ξ := by
  unfold J_sec6_hat
  have h1 : 0 ≤ halfShellWeight a r * (2 * h_hat (4 * a) (2 * ξ)) :=
    mul_nonneg (halfShellWeight_nonneg a r)
      (mul_nonneg zero_le_two (h_hat_nonneg (by linarith) (by linarith) (2 * ξ)))
  split_ifs
  · exact add_nonneg h1 (mul_nonneg (D0_sec6_pos a).le (G_sec6_hat_nonneg ha0 ξ))
  · linarith

lemma J_sec6_hat_even (a : ℝ) (r : ℕ) (ξ : ℝ) : J_sec6_hat a r (-ξ) = J_sec6_hat a r ξ := by
  unfold J_sec6_hat
  rw [mul_neg, h_hat_even, G_sec6_hat_even]

lemma J_sec6_hat_support {a ξ : ℝ} (ha : 0 < a) (r : ℕ) (hξ : 1 / 2 ≤ |ξ|) :
    J_sec6_hat a r ξ = 0 := by
  unfold J_sec6_hat
  have h2ξ : 1 ≤ |2 * ξ| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  rw [h_hat_support h2ξ, G_sec6_hat_support ha hξ]
  split_ifs <;> ring

lemma continuous_J_sec6_hat {a : ℝ} (ha : 0 < a) (r : ℕ) : Continuous (J_sec6_hat a r) := by
  unfold J_sec6_hat
  have h1 : Continuous (fun ξ => halfShellWeight a r * (2 * h_hat (4 * a) (2 * ξ))) :=
    continuous_const.mul (continuous_const.mul ((continuous_h_hat (by linarith)).comp (continuous_const.mul continuous_id)))
  split_ifs
  · exact h1.add (continuous_const.mul (continuous_G_sec6_hat a))
  · exact h1.add continuous_const

lemma continuousOn_J_sec6_hat {a : ℝ} (ha : 0 < a) (r : ℕ) :
    ContinuousOn (J_sec6_hat a r) (Set.Icc (-1 / 2) (1 / 2)) :=
  (continuous_J_sec6_hat ha r).continuousOn

/-- Fourier inversion for `h_func (4 * a) (x / 2)` on `[-1/2, 1/2]`. -/
private lemma h_func_4a_half_eq_fourier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    h_func (4 * a) (x / 2) =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x) := by
  rw [h_func_eq_fourier (by linarith : 0 < 4 * a) (x / 2)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun t => h_hat (4 * a) t * Real.cos (2 * Real.pi * t * (x / 2)))
    (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ)) (c := (2 : ℝ)) two_ne_zero
  norm_num [smul_eq_mul] at hcomp
  have h2 : ∫ t in (-1 : ℝ)..1, h_hat (4 * a) t * Real.cos (2 * Real.pi * t * (x / 2)) =
      2 * ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), h_hat (4 * a) (2 * ξ) * Real.cos (2 * Real.pi * (2 * ξ) * (x / 2)) := by
    linarith
  rw [h2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun ξ _ => ?_
  have harg : 2 * Real.pi * (2 * ξ) * (x / 2) = 2 * Real.pi * ξ * x := by ring
  rw [harg]; ring

/-- Exact 1D Fourier inversion for `J_sec6 a r` on `[-1/2, 1/2]`. -/
theorem J_sec6_eq_fourier {a : ℝ} (ha : 0 < a) (r : ℕ) (x : ℝ) :
    J_sec6 a r x = ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), J_sec6_hat a r ξ * Real.cos (2 * Real.pi * ξ * x) := by
  unfold J_sec6 J_sec6_hat
  have hint1 : IntervalIntegrable
      (fun ξ => halfShellWeight a r * (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x))
      volume (-1 / 2) (1 / 2) :=
    (((continuous_const.mul (continuous_const.mul ((continuous_h_hat (by linarith)).comp
      (continuous_const.mul continuous_id)))).mul (by fun_prop))).intervalIntegrable _ _
  split_ifs with hr
  · have hint2 : IntervalIntegrable
        (fun ξ => D0_sec6 a * G_sec6_hat a ξ * Real.cos (2 * Real.pi * ξ * x))
        volume (-1 / 2) (1 / 2) :=
      (((continuous_const.mul (continuous_G_sec6_hat a)).mul (by fun_prop))).intervalIntegrable _ _
    have hcongr : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
          (halfShellWeight a r * (2 * h_hat (4 * a) (2 * ξ)) + D0_sec6 a * G_sec6_hat a ξ) *
            Real.cos (2 * Real.pi * ξ * x) =
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
          (halfShellWeight a r * (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x) +
           D0_sec6 a * G_sec6_hat a ξ * Real.cos (2 * Real.pi * ξ * x)) :=
      intervalIntegral.integral_congr fun ξ _ => by ring
    rw [hcongr, intervalIntegral.integral_add hint1 hint2,
      h_func_4a_half_eq_fourier ha x, G_sec6_eq_fourier ha x,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    · exact intervalIntegral.integral_congr fun ξ _ => by ring
    · exact intervalIntegral.integral_congr fun ξ _ => by ring
  · simp only [add_zero]
    rw [h_func_4a_half_eq_fourier ha x, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun ξ _ => by ring

/-- Quartic decay `|J_sec6 a r x| ≤ C / (1 + |x|)⁴`. -/
theorem J_sec6_decay_x4 {a : ℝ} (ha : 0 < a) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |J_sec6 a r x| ≤ C / (1 + |x|) ^ 4 := by
  obtain ⟨Ch, hCh, hh⟩ := h_func_decay_x4 (by linarith : 0 < 4 * a)
  obtain ⟨CG, hCG, hG⟩ := G_sec6_decay_x4 ha
  set C := halfShellWeight a r * (16 * Ch) + D0_sec6 a * CG + 1
  refine ⟨C, by have := halfShellWeight_nonneg a r; have := D0_sec6_pos a; positivity, fun x => ?_⟩
  have hhx : |h_func (4 * a) (x / 2)| ≤ 16 * Ch / (1 + |x|) ^ 4 := by
    have h1 := hh (x / 2)
    have hden : 1 + |x| ≤ 2 * (1 + |x / 2|) := by rw [abs_div, abs_two]; linarith
    have hden4 : (1 + |x|) ^ 4 ≤ 16 * (1 + |x / 2|) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hden 4
      linarith [show (2 * (1 + |x / 2|)) ^ 4 = 16 * (1 + |x / 2|) ^ 4 by ring]
    calc |h_func (4 * a) (x / 2)|
        ≤ Ch / (1 + |x / 2|) ^ 4 := h1
      _ = 16 * Ch / (16 * (1 + |x / 2|) ^ 4) := by field_simp
      _ ≤ 16 * Ch / (1 + |x|) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden4
  unfold J_sec6
  have h1 : |halfShellWeight a r * h_func (4 * a) (x / 2)| ≤ halfShellWeight a r * (16 * Ch) / (1 + |x|) ^ 4 := by
    rw [abs_mul, abs_of_nonneg (halfShellWeight_nonneg a r)]
    calc halfShellWeight a r * |h_func (4 * a) (x / 2)|
        ≤ halfShellWeight a r * (16 * Ch / (1 + |x|) ^ 4) :=
          mul_le_mul_of_nonneg_left hhx (halfShellWeight_nonneg a r)
      _ = halfShellWeight a r * (16 * Ch) / (1 + |x|) ^ 4 := by ring
  split_ifs
  · have h2 : |D0_sec6 a * G_sec6 a x| ≤ D0_sec6 a * CG / (1 + |x|) ^ 4 := by
      rw [abs_mul, abs_of_pos (D0_sec6_pos a)]
      calc D0_sec6 a * |G_sec6 a x|
          ≤ D0_sec6 a * (CG / (1 + |x|) ^ 4) := mul_le_mul_of_nonneg_left (hG x) (D0_sec6_pos a).le
        _ = D0_sec6 a * CG / (1 + |x|) ^ 4 := by ring
    calc |halfShellWeight a r * h_func (4 * a) (x / 2) + D0_sec6 a * G_sec6 a x|
        ≤ |halfShellWeight a r * h_func (4 * a) (x / 2)| + |D0_sec6 a * G_sec6 a x| := abs_add_le _ _
      _ ≤ halfShellWeight a r * (16 * Ch) / (1 + |x|) ^ 4 + D0_sec6 a * CG / (1 + |x|) ^ 4 := add_le_add h1 h2
      _ ≤ C / (1 + |x|) ^ 4 := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by positivity)
  · rw [add_zero]
    exact h1.trans (div_le_div_of_nonneg_right (by dsimp [C]; have := D0_sec6_pos a; nlinarith) (by positivity))

lemma H0_sec6_hat_even (a ξ : ℝ) : H0_sec6_hat a (-ξ) = H0_sec6_hat a ξ := by
  unfold H0_sec6_hat
  rw [h_hat_even, mul_neg, h_hat_even]
  have h1 : G_sec6_hat a (-ξ - 1 / 2) = G_sec6_hat a (ξ + 1 / 2) := by
    rw [show -ξ - 1 / 2 = -(ξ + 1 / 2) by ring, G_sec6_hat_even]
  have h2 : G_sec6_hat a (-ξ + 1 / 2) = G_sec6_hat a (ξ - 1 / 2) := by
    rw [show -ξ + 1 / 2 = -(ξ - 1 / 2) by ring, G_sec6_hat_even]
  rw [h1, h2, add_comm (G_sec6_hat a (ξ + 1 / 2))]

lemma H0_sec6_hat_support {a ξ : ℝ} (ha : 0 < a) (hξ : 1 ≤ |ξ|) : H0_sec6_hat a ξ = 0 := by
  unfold H0_sec6_hat
  have h2ξ : 1 ≤ |2 * ξ| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
  have hm : 1 / 2 ≤ |ξ - 1 / 2| := by
    have := abs_sub_abs_le_abs_sub ξ (1 / 2)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith
  have hp : 1 / 2 ≤ |ξ + 1 / 2| := by
    have := abs_sub_abs_le_abs_sub ξ (-(1 / 2 : ℝ))
    rw [sub_neg_eq_add, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
    linarith
  rw [h_hat_support hξ, h_hat_support h2ξ, G_sec6_hat_support ha hm, G_sec6_hat_support ha hp]
  ring

lemma H0_sec6_hat_boundary {a : ℝ} (ha : 0 < a) :
    H0_sec6_hat a 1 = 0 ∧ ∀ r : ℕ, J_sec6_hat a r (1 / 2) = 0 :=
  ⟨H0_sec6_hat_support ha (by norm_num), fun r => J_sec6_hat_support ha r (by norm_num)⟩

lemma continuous_H0_sec6_hat {a : ℝ} (ha : 0 < a) : Continuous (H0_sec6_hat a) := by
  unfold H0_sec6_hat
  have h1 : Continuous (fun ξ => W_minus a * h_hat a ξ) :=
    continuous_const.mul (continuous_h_hat ha)
  have h2 : Continuous (fun ξ => (∑' r : ℕ, halfShellWeight a r) * (2 * h_hat (4 * a) (2 * ξ))) :=
    continuous_const.mul (continuous_const.mul ((continuous_h_hat (by linarith)).comp (continuous_const.mul continuous_id)))
  have h3 : Continuous (fun ξ => (D0_sec6 a / 2) * (G_sec6_hat a (ξ - 1 / 2) + G_sec6_hat a (ξ + 1 / 2))) :=
    continuous_const.mul
      (((continuous_G_sec6_hat a).comp (continuous_id.sub continuous_const)).add
        ((continuous_G_sec6_hat a).comp (continuous_id.add continuous_const)))
  exact (h1.add h2).sub h3

lemma continuousOn_H0_sec6_hat {a : ℝ} (ha : 0 < a) :
    ContinuousOn (H0_sec6_hat a) (Set.Icc (-1) 1) :=
  (continuous_H0_sec6_hat ha).continuousOn

/-- Uniform 6-row bound `γ * a² / δ⁴ ≤ 0.52` for all `0 < a ≤ 1.3`. -/
private lemma rowGammaDelta_fourier_ratio {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) :
    let (γ, δ) := rowGammaDelta a
    γ * a ^ 2 / δ ^ 4 ≤ 52 / 100 := by
  unfold rowGammaDelta
  split_ifs with h0 h1 h2 h3 h4
  · dsimp only
    have hsq : Real.sqrt (a / (65 / 100)) ^ 4 = (a / (65 / 100)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hsq]
    have hcalc : 1 * a ^ 2 / (a / (65 / 100)) ^ 2 = (65 / 100 : ℝ) ^ 2 := by
      field_simp [ha0.ne']
    rw [hcalc]; norm_num
  all_goals dsimp only; simp only [one_pow, div_one]; nlinarith

/-- **Section 6.2 Fourier nonnegativity:** `0 ≤ H0_sec6_hat a ξ` for all `0 < a ≤ 1.3` and `ξ : ℝ`. -/
theorem H0_sec6_hat_nonneg {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (ξ : ℝ) :
    0 ≤ H0_sec6_hat a ξ := by
  wlog hξ0 : 0 ≤ ξ generalizing ξ
  · rw [← H0_sec6_hat_even a ξ]; exact this (-ξ) (by linarith)
  rcases le_or_gt 1 ξ with hξ1 | hξ1
  · rw [H0_sec6_hat_support ha0 (by rw [abs_of_nonneg hξ0]; exact hξ1)]
  · -- `0 ≤ ξ < 1`: use `W_minus > 0.96`, `(9)`, and `G_sec6_hat_upper`
    unfold H0_sec6_hat
    have hmid_nn : 0 ≤ (∑' r : ℕ, halfShellWeight a r) * (2 * h_hat (4 * a) (2 * ξ)) :=
      mul_nonneg (tsum_nonneg fun r => halfShellWeight_nonneg a r)
        (mul_nonneg zero_le_two (h_hat_nonneg (by linarith) (by linarith) (2 * ξ)))
    have hGplus : G_sec6_hat a (ξ + 1 / 2) = 0 :=
      G_sec6_hat_support ha0 (by rw [abs_of_nonneg (by linarith)]; linarith)
    rw [hGplus, add_zero]
    set z := 1 - ξ
    have hz0 : 0 ≤ z := by dsimp [z]; linarith
    have hξ_sub : ξ - 1 / 2 = 1 / 2 - z := by dsimp [z]; ring
    rw [hξ_sub]
    set b := Real.pi ^ 2 / a
    set q := Real.exp (-b)
    set γ := (rowGammaDelta a).1
    set δ := (rowGammaDelta a).2
    have hδ0 : 0 < δ := (rowGammaDelta_pos ha0).2
    have hW := W_minus_gt_096 ha0 ha13
    have hh := h_hat_lower_bound_9 (ξ := ξ) ha0 ha13 (by rw [abs_of_nonneg hξ0]; exact hξ1.le)
    have hξabs : 1 - |ξ| = z := by rw [abs_of_nonneg hξ0]
    rw [hξabs] at hh
    have hL : (96 / 100 : ℝ) * (2 * b ^ 2 * Real.sqrt (b / Real.pi) * q * z ^ 3) ≤ W_minus a * h_hat a ξ := by
      have hhh : 0 ≤ 2 * b ^ 2 * Real.sqrt (b / Real.pi) * q * z ^ 3 := by positivity
      exact mul_le_mul hW.le hh hhh (by linarith)
    have hG := G_sec6_hat_upper ha0 hz0
    dsimp only at hG
    have hR : (D0_sec6 a / 2) * G_sec6_hat a (1 / 2 - z) ≤
        ((121 / 20 : ℝ) * q) * ((2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4) * z ^ 3) := by
      have hD0 : D0_sec6 a / 2 = (121 / 20 : ℝ) * q := by unfold D0_sec6; dsimp [q, b]; ring
      rw [hD0]
      exact mul_le_mul_of_nonneg_left hG (by positivity)
    -- Compare the coefficients after cancelling `π⁴ * q * z³ / a²`:
    -- `1331 * (γ * a² / δ⁴) ≤ 1331 * 0.52 = 692.12 < 744 ≤ 480 * √(π / a)`!
    have hcoeff : (121 / 20 : ℝ) * ((2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4)) ≤
        (96 / 100 : ℝ) * (2 * b ^ 2 * Real.sqrt (b / Real.pi)) := by
      have hratio := rowGammaDelta_fourier_ratio ha0 ha13
      dsimp only at hratio
      have hb_pi : b / Real.pi = Real.pi / a := by
        dsimp [b]; field_simp [ha0.ne', Real.pi_ne_zero]
      rw [hb_pi]
      have hsqrt : (744 / 480 : ℝ) ≤ Real.sqrt (Real.pi / a) := by
        rw [Real.le_sqrt (by norm_num) (by positivity), le_div_iff₀ ha0]
        have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
        nlinarith
      have hmain : 1331 * (γ * a ^ 2 / δ ^ 4) ≤ 480 * Real.sqrt (Real.pi / a) := by linarith
      have hscale : (1331 / 250 : ℝ) * (γ / δ ^ 4) * Real.pi ^ 4 ≤
          (48 / 25 : ℝ) * (Real.pi ^ 4 / a ^ 2) * Real.sqrt (Real.pi / a) := by
        have hpos : 0 < Real.pi ^ 4 / (250 * a ^ 2) := by positivity
        have hmul := mul_le_mul_of_nonneg_right hmain hpos.le
        have hL' : 1331 * (γ * a ^ 2 / δ ^ 4) * (Real.pi ^ 4 / (250 * a ^ 2)) =
            (1331 / 250 : ℝ) * (γ / δ ^ 4) * Real.pi ^ 4 := by
          field_simp [ha0.ne', hδ0.ne']
        have hR' : 480 * Real.sqrt (Real.pi / a) * (Real.pi ^ 4 / (250 * a ^ 2)) =
            (48 / 25 : ℝ) * (Real.pi ^ 4 / a ^ 2) * Real.sqrt (Real.pi / a) := by
          field_simp [ha0.ne']; ring
        linarith
      have hL_eq : (121 / 20 : ℝ) * ((2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4)) =
          (1331 / 250 : ℝ) * (γ / δ ^ 4) * Real.pi ^ 4 := by ring
      have hR_eq : (96 / 100 : ℝ) * (2 * b ^ 2 * Real.sqrt (Real.pi / a)) =
          (48 / 25 : ℝ) * (Real.pi ^ 4 / a ^ 2) * Real.sqrt (Real.pi / a) := by
        dsimp [b]; rw [div_pow, show (Real.pi ^ 2) ^ 2 = Real.pi ^ 4 by ring]; ring
      linarith
    have hqz : 0 ≤ q * z ^ 3 := by positivity
    have hfinal := mul_le_mul_of_nonneg_right hcoeff hqz
    linarith [show ((121 / 20 : ℝ) * q) * ((2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4) * z ^ 3) =
        (121 / 20 : ℝ) * ((2 * Real.pi ^ 4 / 3) * (1 + 16 / 50) * (γ / δ ^ 4)) * (q * z ^ 3) by ring,
      show (96 / 100 : ℝ) * (2 * b ^ 2 * Real.sqrt (b / Real.pi) * q * z ^ 3) =
        (96 / 100 : ℝ) * (2 * b ^ 2 * Real.sqrt (b / Real.pi)) * (q * z ^ 3) by ring]

/-- Cosine modulation identity on `[-1/2, 1/2]`: if `φ_hat` is continuous and supported in `[-1/2, 1/2]`,
then `cos(π x) * ∫_{-1/2}^{1/2} φ_hat t cos(2π t x) dt = ∫_{-1}^1 (1/2)(φ_hat(ξ-1/2) + φ_hat(ξ+1/2)) cos(2π ξ x) dξ`. -/
private lemma cos_pi_mul_fourier_half {φ_hat : ℝ → ℝ} (hcont : Continuous φ_hat)
    (hsup : ∀ ξ, 1 / 2 ≤ |ξ| → φ_hat ξ = 0) (x : ℝ) :
    Real.cos (Real.pi * x) * (∫ t in (-1 / 2 : ℝ)..(1 / 2), φ_hat t * Real.cos (2 * Real.pi * t * x)) =
      ∫ ξ in (-1 : ℝ)..1, (1 / 2 : ℝ) * (φ_hat (ξ - 1 / 2) + φ_hat (ξ + 1 / 2)) * Real.cos (2 * Real.pi * ξ * x) := by
  have hint_p : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t + 1 / 2) * x)))
      volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (hcont.mul (by fun_prop))).intervalIntegrable _ _
  have hint_m : IntervalIntegrable (fun t => (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t - 1 / 2) * x)))
      volume (-1 / 2) (1 / 2) :=
    (continuous_const.mul (hcont.mul (by fun_prop))).intervalIntegrable _ _
  have hprod : Real.cos (Real.pi * x) * (∫ t in (-1 / 2 : ℝ)..(1 / 2), φ_hat t * Real.cos (2 * Real.pi * t * x)) =
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t + 1 / 2) * x))) +
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t - 1 / 2) * x))) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint_p hint_m]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 := Real.cos_add (2 * Real.pi * t * x) (Real.pi * x)
    have h2 := Real.cos_sub (2 * Real.pi * t * x) (Real.pi * x)
    have ha1 : 2 * Real.pi * t * x + Real.pi * x = 2 * Real.pi * (t + 1 / 2) * x := by ring
    have ha2 : 2 * Real.pi * t * x - Real.pi * x = 2 * Real.pi * (t - 1 / 2) * x := by ring
    rw [ha1] at h1
    rw [ha2] at h2
    have hsum : Real.cos (2 * Real.pi * (t + 1 / 2) * x) + Real.cos (2 * Real.pi * (t - 1 / 2) * x) =
        2 * Real.cos (2 * Real.pi * t * x) * Real.cos (Real.pi * x) := by linarith
    have hrew : (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t + 1 / 2) * x)) +
        (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t - 1 / 2) * x)) =
        (1 / 2 : ℝ) * φ_hat t * (Real.cos (2 * Real.pi * (t + 1 / 2) * x) + Real.cos (2 * Real.pi * (t - 1 / 2) * x)) := by ring
    rw [hrew, hsum]; ring
  -- Shift first integral `ξ = t + 1/2` (`t = ξ - 1/2`) from `[-1/2, 1/2]` to `[0, 1]`, then extend to `[-1, 1]`
  have hshift1 : ∫ t in (-1 / 2 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t + 1 / 2) * x)) =
      ∫ ξ in (-1 : ℝ)..1, (1 / 2 : ℝ) * φ_hat (ξ - 1 / 2) * Real.cos (2 * Real.pi * ξ * x) := by
    have hc1 : Continuous (fun ξ => (1 / 2 : ℝ) * φ_hat (ξ - 1 / 2) * Real.cos (2 * Real.pi * ξ * x)) :=
      (continuous_const.mul (hcont.comp (continuous_id.sub continuous_const))).mul (by fun_prop)
    have hsub := intervalIntegral.integral_comp_sub_right
      (fun t => (1 / 2 : ℝ) * φ_hat t * Real.cos (2 * Real.pi * (t + 1 / 2) * x)) (1 / 2 : ℝ) (a := (0 : ℝ)) (b := 1)
    norm_num at hsub
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (μ := volume) (-1) 0) (hc1.intervalIntegrable (μ := volume) 0 1)).symm
    have hzero : ∫ ξ in (-1 : ℝ)..0, (1 / 2 : ℝ) * φ_hat (ξ - 1 / 2) * Real.cos (2 * Real.pi * ξ * x) = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      have hge : 1 / 2 ≤ |ξ - 1 / 2| := by rw [abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]
      rw [hsup _ hge]; ring
    rw [hsplit, hzero, zero_add, hsub, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
    exact intervalIntegral.integral_congr fun t _ => by ring
  -- Shift second integral `ξ = t - 1/2` (`t = ξ + 1/2`) from `[-1/2, 1/2]` to `[-1, 0]`, then extend to `[-1, 1]`
  have hshift2 : ∫ t in (-1 / 2 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (φ_hat t * Real.cos (2 * Real.pi * (t - 1 / 2) * x)) =
      ∫ ξ in (-1 : ℝ)..1, (1 / 2 : ℝ) * φ_hat (ξ + 1 / 2) * Real.cos (2 * Real.pi * ξ * x) := by
    have hc2 : Continuous (fun ξ => (1 / 2 : ℝ) * φ_hat (ξ + 1 / 2) * Real.cos (2 * Real.pi * ξ * x)) :=
      (continuous_const.mul (hcont.comp (continuous_id.add continuous_const))).mul (by fun_prop)
    have hadd := intervalIntegral.integral_comp_add_right
      (fun t => (1 / 2 : ℝ) * φ_hat t * Real.cos (2 * Real.pi * (t - 1 / 2) * x)) (1 / 2 : ℝ) (a := (-1 : ℝ)) (b := 0)
    norm_num at hadd
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hc2.intervalIntegrable (μ := volume) (-1) 0) (hc2.intervalIntegrable (μ := volume) 0 1)).symm
    have hzero : ∫ ξ in (0 : ℝ)..1, (1 / 2 : ℝ) * φ_hat (ξ + 1 / 2) * Real.cos (2 * Real.pi * ξ * x) = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      have hge : 1 / 2 ≤ |ξ + 1 / 2| := by rw [abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.1]
      rw [hsup _ hge]; ring
    rw [hsplit, hzero, add_zero, hadd, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [hprod, hshift1, hshift2]
  have hint1 : IntervalIntegrable (fun ξ => (1 / 2 : ℝ) * φ_hat (ξ - 1 / 2) * Real.cos (2 * Real.pi * ξ * x)) volume (-1) 1 :=
    ((continuous_const.mul (hcont.comp (continuous_id.sub continuous_const))).mul (by fun_prop)).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ξ => (1 / 2 : ℝ) * φ_hat (ξ + 1 / 2) * Real.cos (2 * Real.pi * ξ * x)) volume (-1) 1 :=
    ((continuous_const.mul (hcont.comp (continuous_id.add continuous_const))).mul (by fun_prop)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_congr fun ξ _ => by ring

/-- Exact 1D Fourier inversion for `H0_sec6 a` on `[-1, 1]`. -/
theorem H0_sec6_eq_fourier {a : ℝ} (ha : 0 < a) (x : ℝ) :
    H0_sec6 a x = ∫ ξ in (-1 : ℝ)..1, H0_sec6_hat a ξ * Real.cos (2 * Real.pi * ξ * x) := by
  -- Extend `h_func (4*a) (x/2)` integral from `[-1/2, 1/2]` to `[-1, 1]`
  have h4a_full : h_func (4 * a) (x / 2) =
      ∫ ξ in (-1 : ℝ)..1, (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x) := by
    have hc : Continuous (fun ξ => (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x)) :=
      (continuous_const.mul ((continuous_h_hat (by linarith)).comp (continuous_const.mul continuous_id))).mul (by fun_prop)
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1) (-1 / 2)) (hc.intervalIntegrable (μ := volume) (-1 / 2) 1)).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-1 / 2) (1 / 2)) (hc.intervalIntegrable (μ := volume) (1 / 2) 1)).symm
    rw [h1, h2]
    have hL : ∫ ξ in (-1 : ℝ)..(-1 / 2), (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x) = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      have hge : 1 ≤ |2 * ξ| := by rw [abs_mul, abs_of_pos zero_lt_two, abs_of_nonpos (by linarith [hξ.2])]; linarith [hξ.2]
      rw [h_hat_support hge]; ring
    have hR : ∫ ξ in (1 / 2 : ℝ)..1, (2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x) = 0 := by
      refine intervalIntegral_eq_zero_of_eq_zero fun ξ hξ => ?_
      rw [Set.uIoc_of_le (by norm_num)] at hξ
      have hge : 1 ≤ |2 * ξ| := by rw [abs_mul, abs_of_pos zero_lt_two, abs_of_nonneg (by linarith [hξ.1])]; linarith [hξ.1]
      rw [h_hat_support hge]; ring
    rw [hL, hR, zero_add, add_zero, h_func_4a_half_eq_fourier ha x]
  have hcosG : Real.cos (Real.pi * x) * G_sec6 a x =
      ∫ ξ in (-1 : ℝ)..1, (1 / 2 : ℝ) * (G_sec6_hat a (ξ - 1 / 2) + G_sec6_hat a (ξ + 1 / 2)) *
        Real.cos (2 * Real.pi * ξ * x) := by
    rw [G_sec6_eq_fourier ha x]
    exact cos_pi_mul_fourier_half (continuous_G_sec6_hat a) (fun _ hξ => G_sec6_hat_support ha hξ) x
  unfold H0_sec6 H0_sec6_hat
  rw [h_func_eq_fourier ha x, h4a_full, mul_assoc (D0_sec6 a), hcosG]
  have hint1 : IntervalIntegrable (fun ξ => W_minus a * (h_hat a ξ * Real.cos (2 * Real.pi * ξ * x))) volume (-1) 1 :=
    (continuous_const.mul ((continuous_h_hat ha).mul (by fun_prop))).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun ξ => (∑' r : ℕ, halfShellWeight a r) *
      ((2 * h_hat (4 * a) (2 * ξ)) * Real.cos (2 * Real.pi * ξ * x))) volume (-1) 1 :=
    (continuous_const.mul ((continuous_const.mul ((continuous_h_hat (by linarith)).comp
      (continuous_const.mul continuous_id))).mul (by fun_prop))).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun ξ => D0_sec6 a *
      ((1 / 2 : ℝ) * (G_sec6_hat a (ξ - 1 / 2) + G_sec6_hat a (ξ + 1 / 2)) * Real.cos (2 * Real.pi * ξ * x)))
      volume (-1) 1 :=
    (continuous_const.mul ((continuous_const.mul
      (((continuous_G_sec6_hat a).comp (continuous_id.sub continuous_const)).add
        ((continuous_G_sec6_hat a).comp (continuous_id.add continuous_const)))).mul (by fun_prop))).intervalIntegrable _ _
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hint1 hint2,
    ← intervalIntegral.integral_sub (hint1.add hint2) hint3]
  exact intervalIntegral.integral_congr fun ξ _ => by ring

/-- Quartic decay `|H0_sec6 a x| ≤ C / (1 + |x|)⁴` for any `a > 0`. -/
theorem H0_sec6_decay_x4 {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |H0_sec6 a x| ≤ C / (1 + |x|) ^ 4 := by
  obtain ⟨C1, hC1, hh1⟩ := h_func_decay_x4 ha
  obtain ⟨C2, hC2, hh2⟩ := h_func_decay_x4 (by linarith : 0 < 4 * a)
  obtain ⟨CG, hCG, hG⟩ := G_sec6_decay_x4 ha
  set S := ∑' r : ℕ, halfShellWeight a r
  have hS : 0 ≤ S := tsum_nonneg fun r => halfShellWeight_nonneg a r
  set C := |W_minus a| * C1 + S * (16 * C2) + D0_sec6 a * CG + 1
  refine ⟨C, by have := D0_sec6_pos a; positivity, fun x => ?_⟩
  have hh2x : |h_func (4 * a) (x / 2)| ≤ 16 * C2 / (1 + |x|) ^ 4 := by
    have h1 := hh2 (x / 2)
    have hden : 1 + |x| ≤ 2 * (1 + |x / 2|) := by rw [abs_div, abs_two]; linarith
    have hden4 : (1 + |x|) ^ 4 ≤ 16 * (1 + |x / 2|) ^ 4 := by
      have := pow_le_pow_left₀ (by positivity) hden 4
      linarith [show (2 * (1 + |x / 2|)) ^ 4 = 16 * (1 + |x / 2|) ^ 4 by ring]
    calc |h_func (4 * a) (x / 2)|
        ≤ C2 / (1 + |x / 2|) ^ 4 := h1
      _ = 16 * C2 / (16 * (1 + |x / 2|) ^ 4) := by field_simp
      _ ≤ 16 * C2 / (1 + |x|) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden4
  have h1 : |W_minus a * h_func a x| ≤ |W_minus a| * C1 / (1 + |x|) ^ 4 := by
    rw [abs_mul]
    calc |W_minus a| * |h_func a x|
        ≤ |W_minus a| * (C1 / (1 + |x|) ^ 4) := mul_le_mul_of_nonneg_left (hh1 x) (abs_nonneg _)
      _ = |W_minus a| * C1 / (1 + |x|) ^ 4 := by ring
  have h2 : |S * h_func (4 * a) (x / 2)| ≤ S * (16 * C2) / (1 + |x|) ^ 4 := by
    rw [abs_mul, abs_of_nonneg hS]
    calc S * |h_func (4 * a) (x / 2)|
        ≤ S * (16 * C2 / (1 + |x|) ^ 4) := mul_le_mul_of_nonneg_left hh2x hS
      _ = S * (16 * C2) / (1 + |x|) ^ 4 := by ring
  have h3 : |D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x| ≤ D0_sec6 a * CG / (1 + |x|) ^ 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (D0_sec6_pos a)]
    have hcos : |Real.cos (Real.pi * x)| ≤ 1 := Real.abs_cos_le_one _
    have hstep : D0_sec6 a * |Real.cos (Real.pi * x)| * |G_sec6 a x| ≤ D0_sec6 a * |G_sec6 a x| :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (D0_sec6_pos a).le hcos) (abs_nonneg _)
    calc D0_sec6 a * |Real.cos (Real.pi * x)| * |G_sec6 a x|
        ≤ D0_sec6 a * |G_sec6 a x| := hstep
      _ ≤ D0_sec6 a * (CG / (1 + |x|) ^ 4) := mul_le_mul_of_nonneg_left (hG x) (D0_sec6_pos a).le
      _ = D0_sec6 a * CG / (1 + |x|) ^ 4 := by ring
  unfold H0_sec6
  calc |W_minus a * h_func a x + S * h_func (4 * a) (x / 2) - D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x|
      ≤ |W_minus a * h_func a x + S * h_func (4 * a) (x / 2)| + |D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x| :=
        abs_sub _ _
    _ ≤ (|W_minus a * h_func a x| + |S * h_func (4 * a) (x / 2)|) + |D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|W_minus a| * C1 / (1 + |x|) ^ 4 + S * (16 * C2) / (1 + |x|) ^ 4) + D0_sec6 a * CG / (1 + |x|) ^ 4 :=
        add_le_add (add_le_add h1 h2) h3
    _ = (|W_minus a| * C1 + S * (16 * C2) + D0_sec6 a * CG) / (1 + |x|) ^ 4 := by ring
    _ ≤ C / (1 + |x|) ^ 4 := div_le_div_of_nonneg_right (by dsimp [C]; linarith) (by positivity)

/-! ### Part 4: Pointwise comparison (10), strictness, equality cases, and D₄ sharpness -/

lemma abs_phiShellHalf_le_one (r : ℕ) (y : EuclideanSpace ℝ (Fin 3)) :
    |phiShellHalf r y| ≤ 1 := by
  unfold phiShellHalf
  by_cases hc : (shellHalf r).card = 0
  · rw [hc]; simp
  · have hcp : (0 : ℝ) < ((shellHalf r).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [abs_div, abs_of_pos hcp, div_le_one hcp]
    calc |∑ m ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)|
        ≤ ∑ m ∈ shellHalf r, |Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ shellHalf r, (1 : ℝ) := Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _
      _ = ((shellHalf r).card : ℝ) := by simp

lemma abs_phi_fcc_le_one (y : EuclideanSpace ℝ (Fin 3)) : |phi_fcc y| ≤ 1 := by
  rw [← phiShellHalf_three_eq]; exact abs_phiShellHalf_le_one 3 y

lemma summable_J_sec6_mul_phi {a : ℝ} (ha : 0 < a) (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    Summable (fun r : ℕ => J_sec6 a r x * phiShellHalf r y) := by
  have h1 : Summable (fun r : ℕ => (halfShellWeight a r * phiShellHalf r y) * h_func (4 * a) (x / 2)) :=
    (halfShellWeight_mul_phi_summable ha y).mul_right _
  have h2 : Summable (fun r : ℕ => (if r = 3 then D0_sec6 a * G_sec6 a x else 0) * phiShellHalf r y) :=
    summable_of_ne_finset_zero (s := {3}) fun r hr => by
      simp only [Finset.mem_singleton] at hr; simp [hr]
  refine (h1.add h2).congr fun r => ?_
  unfold J_sec6; ring

lemma R_func_nonneg {A : ℝ} (hA0 : 0 < A) (hA52 : A ≤ 52 / 10) (x : ℝ) : 0 ≤ R_func A x := by
  unfold R_func
  refine mul_nonneg (sq_nonneg _) ?_
  have hlb := R_func_integral_lower_8 hA0 hA52 x
  have hnn : 0 ≤ c_func A * max (1 / (1 + A * x ^ 2 / (Real.pi ^ 2 / A - 3 / 2)))
      (Real.exp (-A * x ^ 2 / (Real.pi ^ 2 / A))) :=
    mul_nonneg (c_func_pos hA0).le (le_max_of_le_right (Real.exp_nonneg _))
  exact le_trans hnn hlb

lemma R_func_zero {A : ℝ} (hA : 0 < A) : R_func A 0 = c_func A := by
  unfold R_func
  simp [sincPi_zero, integral_c_deriv_eq_c_func hA]

/-- Lower bound `(W_- / D₀) * R_a(x) ≥ V_a(x) * s(x)²` from Section 6.2. -/
private lemma W_minus_div_D0_mul_R_ge_V {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (x : ℝ) :
    V_func a x * sincPi x ^ 2 ≤ (W_minus a / D0_sec6 a) * R_func a x := by
  have hW := W_minus_gt_096 ha0 ha13
  have hD0 := D0_sec6_pos a
  have hR8 := R_func_integral_lower_8 ha0 (by linarith) x
  have hc1 := c_func_ge_first_term ha0
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hB0_lt : (986 / 100 : ℝ) / a < Real.pi ^ 2 / a :=
    div_lt_div_of_pos_right (by nlinarith) ha0
  have hB0_sub : 0 < (986 / 100 : ℝ) / a - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / a := by rw [lt_div_iff₀ ha0]; linarith
    linarith
  have hβ_sub : 0 < Real.pi ^ 2 / a - 3 / 2 := by linarith
  have hbranch : 1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2)) ≤
      1 / (1 + a * x ^ 2 / (Real.pi ^ 2 / a - 3 / 2)) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ a * x ^ 2) hB0_sub
      (show (986 / 100 : ℝ) / a - 3 / 2 ≤ Real.pi ^ 2 / a - 3 / 2 by linarith)
    linarith
  have hcoef_num : (55 / 10 : ℝ) ≤ (96 / 100 : ℝ) / (121 / 10 : ℝ) * (4 * Real.pi ^ ((5 : ℝ) / 2)) := by
    have hsqrt_pi : (177 / 100 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith
    have hp52 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 2, ← Real.rpow_add Real.pi_pos]; norm_num
    rw [hp52]
    have hpi2 : (985 / 100 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    nlinarith
  have hcoef : (55 / 10 : ℝ) / a ^ ((3 : ℝ) / 2) ≤ (W_minus a / D0_sec6 a) * c_func a := by
    have h1 : (96 / 100 : ℝ) / D0_sec6 a * (4 * Real.pi ^ ((5 : ℝ) / 2) / a ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / a))) ≤
        (W_minus a / D0_sec6 a) * c_func a :=
      mul_le_mul (div_le_div_of_nonneg_right hW.le hD0.le) hc1 (by positivity) (div_nonneg (by linarith) hD0.le)
    have hsimp : (96 / 100 : ℝ) / D0_sec6 a * (4 * Real.pi ^ ((5 : ℝ) / 2) / a ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / a))) =
        ((96 / 100 : ℝ) / (121 / 10 : ℝ) * (4 * Real.pi ^ ((5 : ℝ) / 2))) / a ^ ((3 : ℝ) / 2) := by
      unfold D0_sec6
      have hexp : Real.exp (-(Real.pi ^ 2 / a)) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hexp, (Real.rpow_pos_of_pos ha0 _).ne']
    rw [hsimp] at h1
    exact le_trans (div_le_div_of_nonneg_right hcoef_num (Real.rpow_nonneg ha0.le _)) h1
  unfold V_func R_func
  dsimp only
  have hstep1 : (55 / 10 : ℝ) / (a ^ ((3 : ℝ) / 2) * (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2))) ≤
      (W_minus a / D0_sec6 a) * ∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u := by
    have hdiv : (55 / 10 : ℝ) / (a ^ ((3 : ℝ) / 2) * (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2))) =
        ((55 / 10 : ℝ) / a ^ ((3 : ℝ) / 2)) * (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2))) := by
      rw [div_mul_div_comm, mul_one]
    rw [hdiv]
    calc ((55 / 10 : ℝ) / a ^ ((3 : ℝ) / 2)) * (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2)))
        ≤ ((W_minus a / D0_sec6 a) * c_func a) *
            max (1 / (1 + a * x ^ 2 / (Real.pi ^ 2 / a - 3 / 2))) (Real.exp (-a * x ^ 2 / (Real.pi ^ 2 / a))) :=
          mul_le_mul hcoef (hbranch.trans (le_max_left _ _)) (by positivity)
            (mul_nonneg (div_nonneg (by linarith) hD0.le) (c_func_pos ha0).le)
      _ = (W_minus a / D0_sec6 a) *
            (c_func a * max (1 / (1 + a * x ^ 2 / (Real.pi ^ 2 / a - 3 / 2))) (Real.exp (-a * x ^ 2 / (Real.pi ^ 2 / a)))) := by
          ring
      _ ≤ (W_minus a / D0_sec6 a) * ∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u :=
          mul_le_mul_of_nonneg_left hR8 (div_nonneg (by linarith) hD0.le)
  have hmul := mul_le_mul_of_nonneg_right hstep1 (sq_nonneg (sincPi x))
  linarith [show (W_minus a / D0_sec6 a) * (∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u) * sincPi x ^ 2 =
      (W_minus a / D0_sec6 a) * (sincPi x ^ 2 * ∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u) by ring]

/-- Lower bound `(B_{3/4} / D₀) * R_{4a}(x/2) ≥ U_a(|x|) * sin²(π x / 2)` for `x ≠ 0` from Section 6.2. -/
private lemma B3_div_D0_mul_R_ge_U {a x : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (hx : x ≠ 0) :
    U_func a |x| * Real.sin (Real.pi * x / 2) ^ 2 ≤
      (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (x / 2) := by
  have hD0 := D0_sec6_pos a
  have h4a0 : 0 < 4 * a := by linarith
  have h4a52 : 4 * a ≤ 52 / 10 := by linarith
  have hR8 := R_func_integral_lower_8 h4a0 h4a52 (x / 2)
  have hc1 := c_func_ge_first_term h4a0
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have hax2 : 4 * a * (x / 2) ^ 2 = a * x ^ 2 := by ring
  have hB0_lt : (986 / 100 : ℝ) / a / 4 < Real.pi ^ 2 / (4 * a) := by
    rw [show (986 / 100 : ℝ) / a / 4 = (986 / 100 : ℝ) / (4 * a) by ring]
    exact div_lt_div_of_pos_right (by nlinarith) h4a0
  have hB0_sub : 0 < (986 / 100 : ℝ) / a / 4 - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / (4 * a) := by rw [lt_div_iff₀ h4a0]; linarith
    linarith [show (986 / 100 : ℝ) / a / 4 = (986 / 100 : ℝ) / (4 * a) by ring]
  have hβ4_sub : 0 < Real.pi ^ 2 / (4 * a) - 3 / 2 := by linarith
  have hbr1 : 1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)) ≤
      1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)) := by
    rw [hax2]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ a * x ^ 2) hB0_sub
      (show (986 / 100 : ℝ) / a / 4 - 3 / 2 ≤ Real.pi ^ 2 / (4 * a) - 3 / 2 by linarith)
    linarith
  have hbr2 : Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a)) ≤
      Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a))) := by
    apply Real.exp_le_exp.mpr
    have h1 : -4 * a * x ^ 2 / ((986 / 100 : ℝ) / a) = -(4 * a ^ 2 * x ^ 2) / (986 / 100 : ℝ) := by
      field_simp [ha0.ne']
    have h2 : -(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)) = -(4 * a ^ 2 * x ^ 2) / Real.pi ^ 2 := by
      field_simp [ha0.ne', Real.pi_ne_zero]; ring
    rw [h1, h2, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have hmax := max_le_max hbr1 hbr2
  -- Coefficient bound: `(8 / 12.1) * (4 π^(5/2) / 8) * (4 / π²) = (16 √π / 12.1) ≥ 2.34`
  have hcoef_num : (234 / 100 : ℝ) ≤ (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi := by
    have hsqrt_pi : (177 / 100 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith
    nlinarith
  have hB3_val : halfShellWeight a 3 = 8 * Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) := by
    unfold halfShellWeight; rw [shellHalf_three_card]; norm_num
  have h4pow : (4 * a) ^ ((3 : ℝ) / 2) = 8 * a ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) ha0.le]
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      have : (4 : ℝ) ^ ((3 : ℝ) / 2) = (4 : ℝ) * Real.sqrt 4 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num
      rw [this, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    rw [h4]
  have hp52 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 2, ← Real.rpow_add Real.pi_pos]; norm_num
  have hB3c : (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 ≤
      (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) := by
    have hsinc : sincPi (x / 2) ^ 2 = (4 / (Real.pi ^ 2 * x ^ 2)) * Real.sin (Real.pi * x / 2) ^ 2 := by
      unfold sincPi
      have hx2ne : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
      simp only [hx2ne, ↓reduceIte]
      rw [show Real.pi * (x / 2) = Real.pi * x / 2 by ring]
      field_simp [Real.pi_ne_zero, hx]
      ring
    have hexp_cancel : Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) * Real.exp (-(Real.pi ^ 2 / (4 * a))) /
        Real.exp (-(Real.pi ^ 2 / a)) = 1 := by
      rw [← Real.exp_add, show -(3 : ℝ) / 4 * (Real.pi ^ 2 / a) + -(Real.pi ^ 2 / (4 * a)) = -(Real.pi ^ 2 / a) by ring,
        div_self (Real.exp_pos _).ne']
    have hcalc : (halfShellWeight a 3 / D0_sec6 a) *
        (sincPi (x / 2) ^ 2 * (4 * Real.pi ^ ((5 : ℝ) / 2) / (4 * a) ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / (4 * a))))) =
        (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 := by
      rw [hB3_val, hsinc, h4pow, hp52]
      unfold D0_sec6
      have hexp : Real.exp (-(Real.pi ^ 2 / a)) ≠ 0 := (Real.exp_pos _).ne'
      have hAp : a ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
      have hre : Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) * Real.exp (-(Real.pi ^ 2 / (4 * a))) =
          Real.exp (-(Real.pi ^ 2 / a)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc 8 * Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) / ((121 / 10 : ℝ) * Real.exp (-(Real.pi ^ 2 / a))) *
            (4 / (Real.pi ^ 2 * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 *
              (4 * (Real.pi ^ 2 * Real.sqrt Real.pi) / (8 * a ^ ((3 : ℝ) / 2)) * Real.exp (-(Real.pi ^ 2 / (4 * a)))))
          = (Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) * Real.exp (-(Real.pi ^ 2 / (4 * a)))) /
              Real.exp (-(Real.pi ^ 2 / a)) *
            ((16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2) := by
            field_simp [hexp, hAp, Real.pi_ne_zero, hx]; ring
        _ = (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 := by
            rw [hre, div_self hexp, one_mul]
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 (sq_nonneg _))
      (div_nonneg (halfShellWeight_nonneg a 3) hD0.le)
  unfold U_func R_func
  dsimp only
  rw [sq_abs]
  have h1 : (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 ≤
      (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) :=
    le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef_num (by positivity)) (sq_nonneg _)) hB3c
  have hmul := mul_le_mul h1 hmax (le_max_of_le_right (Real.exp_nonneg _))
    (mul_nonneg (div_nonneg (halfShellWeight_nonneg a 3) hD0.le) (mul_nonneg (sq_nonneg _) (c_func_pos h4a0).le))
  have hstep2 : (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) *
        max (1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)))
            (Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)))) ≤
      (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * ∫ u in (0 : ℝ)..(4 * a), Real.exp (-(4 * a - u) * (x / 2) ^ 2) * c_deriv u) := by
    have hre : (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) *
          max (1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)))
              (Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)))) =
        (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 *
          (c_func (4 * a) * max (1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)))
              (Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)))))) := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR8 (sq_nonneg _))
      (div_nonneg (halfShellWeight_nonneg a 3) hD0.le)
  linarith [show (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) *
      max (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2))) (Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a))) *
      Real.sin (Real.pi * x / 2) ^ 2 =
    (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 *
      max (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2))) (Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a))) by ring]

/-- Equation (11) lower bound on the pointwise gap `(exp(-a x²) W(y) - aux(x, y)) / D₀`. -/
private noncomputable def gap11 (a x t : ℝ) : ℝ :=
  (W_minus a / D0_sec6 a) * R_func a x +
    (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (x / 2) * (1 + t) -
    Real.exp (-a * x ^ 2) * (1 - |t|) +
    G_sec6 a x * (Real.cos (Real.pi * x) - t)

private lemma pointwise_gap_ge_D0_mul_gap11 {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    D0_sec6 a * gap11 a x (phi_fcc y) ≤
      Real.exp (-a * x ^ 2) * W_fcc a y - (H0_sec6 a x + ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y) := by
  have hW6 := W_fcc_ge_section6 ha0 ha13 y
  dsimp only at hW6
  have hsum_half_1add :
      (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
      ∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y) := by
    have hsum1 := summable_exp_dualHalfVec ha0
    have hsum2 : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
      hsum1.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    have hL : (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
        (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2)) +
        (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
      rw [← Summable.tsum_add hsum1 hsum2]; exact tsum_congr fun m => by ring
    have hR : (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) =
        (∑' r : ℕ, halfShellWeight a r) + (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) := by
      rw [← Summable.tsum_add (summable_halfShellWeight ha0) (halfShellWeight_mul_phi_summable ha0 y)]
      exact tsum_congr fun r => by ring
    rw [hL, hR, halfShellWeight_tsum_eq ha0, halfShellWeight_mul_phi_tsum_eq ha0 y]
  rw [hsum_half_1add] at hW6
  -- Expand `∑' r, J_sec6 a r x * phiShellHalf r y`
  have hJsum : ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y =
      (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) * h_func (4 * a) (x / 2) +
        D0_sec6 a * G_sec6 a x * phi_fcc y := by
    have hs1 : Summable (fun r : ℕ => halfShellWeight a r * phiShellHalf r y * h_func (4 * a) (x / 2)) :=
      (halfShellWeight_mul_phi_summable ha0 y).mul_right _
    have hs2 : Summable (fun r : ℕ => (if r = 3 then D0_sec6 a * G_sec6 a x * phiShellHalf r y else 0)) :=
      summable_of_ne_finset_zero (s := {3}) fun r hr => by simp only [Finset.mem_singleton] at hr; simp [hr]
    have hcongr : (fun r : ℕ => J_sec6 a r x * phiShellHalf r y) =
        fun r => halfShellWeight a r * phiShellHalf r y * h_func (4 * a) (x / 2) +
          (if r = 3 then D0_sec6 a * G_sec6 a x * phiShellHalf r y else 0) := by
      ext r; unfold J_sec6; split_ifs <;> ring
    rw [hcongr, Summable.tsum_add hs1 hs2, tsum_mul_right, tsum_ite_eq, phiShellHalf_three_eq]
  have hR_def1 : Real.exp (-a * x ^ 2) - h_func a x = R_func a x := by unfold h_func; ring
  have hR_def2 : Real.exp (-a * x ^ 2) - h_func (4 * a) (x / 2) = R_func (4 * a) (x / 2) := by
    unfold h_func
    have : -(4 * a) * (x / 2) ^ 2 = -a * x ^ 2 := by ring
    rw [this]; ring
  have hsum_1add : Summable (fun r : ℕ => halfShellWeight a r * (1 + phiShellHalf r y)) := by
    refine ((summable_halfShellWeight ha0).add (halfShellWeight_mul_phi_summable ha0 y)).congr fun r => by ring
  have hterm3 : halfShellWeight a 3 * (1 + phi_fcc y) ≤ ∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y) := by
    have h0 := hsum_1add.le_tsum 3 fun r _ =>
      mul_nonneg (halfShellWeight_nonneg a r) (by linarith [(abs_le.mp (abs_phiShellHalf_le_one r y)).1])
    rwa [phiShellHalf_three_eq] at h0
  have hR4_nn : 0 ≤ R_func (4 * a) (x / 2) := R_func_nonneg (by linarith) (by linarith) (x / 2)
  have hterm3_mul : halfShellWeight a 3 * (1 + phi_fcc y) * R_func (4 * a) (x / 2) ≤
      (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) * R_func (4 * a) (x / 2) :=
    mul_le_mul_of_nonneg_right hterm3 hR4_nn
  have hWmul := mul_le_mul_of_nonneg_left hW6 (Real.exp_nonneg (-a * x ^ 2))
  have hsum_split : ∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y) =
      (∑' r : ℕ, halfShellWeight a r) + (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) := by
    rw [← Summable.tsum_add (summable_halfShellWeight ha0) (halfShellWeight_mul_phi_summable ha0 y)]
    exact tsum_congr fun r => by ring
  have hD0ne : D0_sec6 a ≠ 0 := (D0_sec6_pos a).ne'
  have hD0_eq : D0_sec6 a = (121 / 10 : ℝ) * Real.exp (-(Real.pi ^ 2 / a)) := rfl
  unfold gap11 H0_sec6
  rw [hJsum]
  have hexp_gap : D0_sec6 a * ((W_minus a / D0_sec6 a) * R_func a x +
      (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (x / 2) * (1 + phi_fcc y) -
      Real.exp (-a * x ^ 2) * (1 - |phi_fcc y|) + G_sec6 a x * (Real.cos (Real.pi * x) - phi_fcc y)) =
      W_minus a * R_func a x + halfShellWeight a 3 * (1 + phi_fcc y) * R_func (4 * a) (x / 2) -
      D0_sec6 a * Real.exp (-a * x ^ 2) * (1 - |phi_fcc y|) + D0_sec6 a * G_sec6 a x * (Real.cos (Real.pi * x) - phi_fcc y) := by
    field_simp [hD0ne]
  rw [hexp_gap]
  rw [← hD0_eq] at hWmul
  have hid :
      Real.exp (-a * x ^ 2) * (W_minus a + (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) - D0_sec6 a * (1 - |phi_fcc y|)) -
      (W_minus a * h_func a x + (∑' r : ℕ, halfShellWeight a r) * h_func (4 * a) (x / 2) -
        D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x +
        ((∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) * h_func (4 * a) (x / 2) + D0_sec6 a * G_sec6 a x * phi_fcc y)) =
      W_minus a * R_func a x + (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) * R_func (4 * a) (x / 2) -
      D0_sec6 a * Real.exp (-a * x ^ 2) * (1 - |phi_fcc y|) + D0_sec6 a * G_sec6 a x * (Real.cos (Real.pi * x) - phi_fcc y) := by
    rw [← hR_def1, ← hR_def2, hsum_split]; ring
  linarith only [hWmul, hterm3_mul, hid]

/-- `gap11 a x 0 > 0` for EVERY `0 < a ≤ 1.3` and EVERY `x : ℝ`. -/
private lemma gap11_zero_pos {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (x : ℝ) :
    0 < gap11 a x 0 := by
  unfold gap11
  simp only [add_zero, abs_zero, sub_zero, mul_one]
  by_cases hx : x = 0
  · subst hx
    have hV0 := W_minus_div_D0_mul_R_ge_V ha0 ha13 0
    rw [sincPi_zero, one_pow, mul_one] at hV0
    have hV_gt1 : (1 : ℝ) < V_func a 0 := by
      unfold V_func; dsimp only
      simp only [zero_pow two_ne_zero, mul_zero, zero_div, add_zero, mul_one]
      have ha32 : a ^ ((3 : ℝ) / 2) < 55 / 10 := by
        have hle : a ^ ((3 : ℝ) / 2) ≤ (13 / 10 : ℝ) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow ha0.le ha13 (by norm_num)
        have h13 : (13 / 10 : ℝ) ^ ((3 : ℝ) / 2) = (13 / 10 : ℝ) * Real.sqrt (13 / 10) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num
        have hsq : Real.sqrt (13 / 10 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        linarith
      rw [one_lt_div (Real.rpow_pos_of_pos ha0 _)]
      exact ha32
    have hR4_nn : 0 ≤ (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (0 / 2) :=
      mul_nonneg (div_nonneg (halfShellWeight_nonneg a 3) (D0_sec6_pos a).le)
        (R_func_nonneg (by linarith) (by linarith) _)
    have hG0 : 0 < G_sec6 a 0 := G_sec6_pos ha0 0
    simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, Real.cos_zero, mul_one]
    linarith
  · have hcert := (scalar_cert_12 ha0 ha13 (abs_pos.mpr hx)).2
    change Real.exp (-a * |x| ^ 2) <
      V_func a |x| * sincPi |x| ^ 2 + U_func a |x| * Real.sin (Real.pi * |x| / 2) ^ 2 +
        G_sec6 a |x| * Real.cos (Real.pi * |x|) at hcert
    have hV := W_minus_div_D0_mul_R_ge_V ha0 ha13 x
    have hU := B3_div_D0_mul_R_ge_U ha0 ha13 hx
    have hV_even : V_func a |x| = V_func a x := by unfold V_func; dsimp only; rw [sq_abs]
    have hsinc_even : sincPi |x| ^ 2 = sincPi x ^ 2 := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, sincPi_even]
    have hsin_even : Real.sin (Real.pi * |x| / 2) ^ 2 = Real.sin (Real.pi * x / 2) ^ 2 := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, neg_div, Real.sin_neg, neg_sq]
    have hcos_even : Real.cos (Real.pi * |x|) = Real.cos (Real.pi * x) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    have hG_even : G_sec6 a |x| = G_sec6 a x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, G_sec6_even]
    rw [sq_abs, hV_even, hsinc_even, hsin_even, hcos_even, hG_even] at hcert
    linarith

private lemma gap11_neg_one_nonneg {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (x : ℝ) :
    0 ≤ gap11 a x (-1) := by
  unfold gap11
  simp only [add_neg_cancel, mul_zero, add_zero, abs_neg, abs_one, sub_self, sub_zero, sub_neg_eq_add]
  have h1 : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
    mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
      (R_func_nonneg ha0 (by linarith) x)
  have h2 : 0 ≤ G_sec6 a x * (Real.cos (Real.pi * x) + 1) :=
    mul_nonneg (G_sec6_pos ha0 x).le (by linarith [Real.neg_one_le_cos (Real.pi * x)])
  linarith

private lemma gap11_pos_one_nonneg {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (x : ℝ) :
    0 ≤ gap11 a x 1 := by
  unfold gap11
  simp only [abs_one, sub_self, mul_zero, sub_zero]
  have h1 : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
    mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
      (R_func_nonneg ha0 (by linarith) x)
  have htrig : Real.cos (Real.pi * x) - 1 = -2 * Real.sin (Real.pi * x / 2) ^ 2 := by
    have := Real.cos_two_mul (Real.pi * x / 2)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
    rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at this
    linarith
  rw [htrig]
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, zero_div, Real.sin_zero, zero_pow two_ne_zero]
    have h2 : 0 ≤ (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) 0 * (1 + 1) :=
      mul_nonneg (mul_nonneg (div_nonneg (halfShellWeight_nonneg a 3) (D0_sec6_pos a).le)
        (R_func_nonneg (by linarith) (by linarith) 0)) (by norm_num)
    linarith
  · have hcert := (scalar_cert_12 ha0 ha13 (abs_pos.mpr hx)).1
    change 2 * G_sec6 a |x| < U_func a |x| at hcert
    have hG_even : G_sec6 a |x| = G_sec6 a x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, G_sec6_even]
    rw [hG_even] at hcert
    have hU := B3_div_D0_mul_R_ge_U ha0 ha13 hx
    have hG0 := G_sec6_pos ha0 x
    nlinarith [sq_nonneg (Real.sin (Real.pi * x / 2))]

private lemma gap11_eq_convex_neg {a x t : ℝ} (ht : t ≤ 0) :
    gap11 a x t = (-t) * gap11 a x (-1) + (1 + t) * gap11 a x 0 := by
  unfold gap11
  rw [abs_of_nonpos ht]
  simp only [add_neg_cancel, mul_zero, add_zero, abs_neg, abs_one, sub_self, sub_zero, abs_zero, mul_one]
  ring

private lemma gap11_eq_convex_pos {a x t : ℝ} (ht : 0 ≤ t) :
    gap11 a x t = (1 - t) * gap11 a x 0 + t * gap11 a x 1 := by
  unfold gap11
  rw [abs_of_nonneg ht]
  simp only [add_zero, abs_zero, sub_zero, mul_one, abs_one, sub_self, mul_zero]
  ring

/-- **Section 6.2 Pointwise Comparison (10):** For all `0 < a ≤ 1.3`, `x ∈ ℝ`, and `y ∈ ℝ³`:
`H0_sec6 a x + ∑' r, J_sec6 a r x * phiShellHalf r y ≤ exp(-a x²) * W_fcc a y`. -/
theorem pointwise_aux_10 {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    H0_sec6 a x + ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y ≤
      Real.exp (-a * x ^ 2) * W_fcc a y := by
  have hgap := pointwise_gap_ge_D0_mul_gap11 ha0 ha13 x y
  have hphi := abs_le.mp (abs_phi_fcc_le_one y)
  have h11_nn : 0 ≤ gap11 a x (phi_fcc y) := by
    rcases le_total (phi_fcc y) 0 with ht | ht
    · rw [gap11_eq_convex_neg ht]
      exact add_nonneg (mul_nonneg (by linarith) (gap11_neg_one_nonneg ha0 ha13 x))
        (mul_nonneg (by linarith [hphi.1]) (gap11_zero_pos ha0 ha13 x).le)
    · rw [gap11_eq_convex_pos ht]
      exact add_nonneg (mul_nonneg (by linarith [hphi.2]) (gap11_zero_pos ha0 ha13 x).le)
        (mul_nonneg ht (gap11_pos_one_nonneg ha0 ha13 x))
  have hmul : 0 ≤ D0_sec6 a * gap11 a x (phi_fcc y) := mul_nonneg (D0_sec6_pos a).le h11_nn
  linarith

/-- Helper: `cos(2π t) = -1 → ∃ k : ℤ, t = k + 1/2`. -/
private lemma cos_two_pi_eq_neg_one_aux {t : ℝ} (h : Real.cos (2 * Real.pi * t) = -1) :
    ∃ k : ℤ, t = (k : ℝ) + 1 / 2 := by
  let k : ℤ := ⌊t⌋
  let u : ℝ := t - (k : ℝ)
  have hu0 : 0 ≤ u := sub_nonneg.mpr (Int.floor_le t)
  have hu1 : u < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)
  have hcos_u : Real.cos (2 * Real.pi * u) = -1 := by
    have hsplit : 2 * Real.pi * t = 2 * Real.pi * u + (k : ℤ) * (2 * Real.pi) := by
      simp only [u]; ring
    rw [hsplit, Real.cos_add_int_mul_two_pi] at h
    exact h
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu_eq : 2 * Real.pi * u = Real.pi := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hanti := Real.strictAntiOn_cos ⟨by nlinarith, hlt.le⟩ ⟨hpi.le, le_rfl⟩ hlt
      rw [hcos_u, Real.cos_pi] at hanti
      exact lt_irrefl _ hanti
    · have hmem1 : 2 * Real.pi - 2 * Real.pi * u ∈ Set.Icc 0 Real.pi := ⟨by nlinarith, by linarith⟩
      have hanti := Real.strictAntiOn_cos hmem1 ⟨hpi.le, le_rfl⟩ (by linarith)
      rw [Real.cos_two_pi_sub, hcos_u, Real.cos_pi] at hanti
      exact lt_irrefl _ hanti
  refine ⟨k, ?_⟩
  have hu_half : u = 1 / 2 := by
    have : 2 * u = 1 := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    linarith
  dsimp [u] at hu_half
  linarith

/-- **Section 6.2 Strictness of (10) away from `x = 0`:** equality forces `x ∈ ℤ` with
either `Odd x ∧ φ(y) = -1` or `Even x ∧ φ(y) = 1`. -/
theorem pointwise_aux_10_strict {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    {x : ℝ} (hx : x ≠ 0) (y : EuclideanSpace ℝ (Fin 3))
    (heq : H0_sec6 a x + ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y =
      Real.exp (-a * x ^ 2) * W_fcc a y) :
    ∃ k : ℤ, x = (k : ℝ) ∧ ((Odd k ∧ phi_fcc y = -1) ∨ (Even k ∧ phi_fcc y = 1)) := by
  have hgap := pointwise_gap_ge_D0_mul_gap11 ha0 ha13 x y
  rw [heq, sub_self] at hgap
  have hphi := abs_le.mp (abs_phi_fcc_le_one y)
  have h11_le : gap11 a x (phi_fcc y) ≤ 0 := nonpos_of_mul_nonpos_right hgap (D0_sec6_pos a)
  have h0_pos := gap11_zero_pos ha0 ha13 x
  rcases le_total (phi_fcc y) 0 with ht | ht
  · rw [gap11_eq_convex_neg ht] at h11_le
    have h1_nn : 0 ≤ (-phi_fcc y) * gap11 a x (-1) :=
      mul_nonneg (by linarith) (gap11_neg_one_nonneg ha0 ha13 x)
    have hphi_eq : phi_fcc y = -1 := by
      by_contra hne
      have hpos : 0 < 1 + phi_fcc y := lt_of_le_of_ne (by linarith [hphi.1]) (fun h => hne (by linarith))
      nlinarith
    rw [hphi_eq] at h11_le
    have hneg1_eq : gap11 a x (-1) = 0 := le_antisymm (by linarith) (gap11_neg_one_nonneg ha0 ha13 x)
    unfold gap11 at hneg1_eq
    simp only [add_neg_cancel, mul_zero, add_zero, abs_neg, abs_one, sub_self, sub_zero, sub_neg_eq_add] at hneg1_eq
    have hR_nn : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
      mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
        (R_func_nonneg ha0 (by linarith) x)
    have hcos_eq : Real.cos (Real.pi * x) = -1 := by
      have hle : G_sec6 a x * (Real.cos (Real.pi * x) + 1) ≤ 0 := by linarith
      have hge : 0 ≤ Real.cos (Real.pi * x) + 1 := by linarith [Real.neg_one_le_cos (Real.pi * x)]
      have hle' : Real.cos (Real.pi * x) + 1 ≤ 0 := nonpos_of_mul_nonpos_right hle (G_sec6_pos ha0 x)
      linarith
    have hcos2 : Real.cos (2 * Real.pi * (x / 2)) = -1 := by
      rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring]; exact hcos_eq
    obtain ⟨m, hm⟩ := cos_two_pi_eq_neg_one_aux hcos2
    refine ⟨2 * m + 1, ?_, Or.inl ⟨⟨m, by ring⟩, hphi_eq⟩⟩
    push_cast; linarith
  · rw [gap11_eq_convex_pos ht] at h11_le
    have h1_nn : 0 ≤ phi_fcc y * gap11 a x 1 := mul_nonneg ht (gap11_pos_one_nonneg ha0 ha13 x)
    have hphi_eq : phi_fcc y = 1 := by
      by_contra hne
      have hpos : 0 < 1 - phi_fcc y := lt_of_le_of_ne (by linarith [hphi.2]) (fun h => hne (by linarith))
      nlinarith
    rw [hphi_eq] at h11_le
    have hpos1_eq : gap11 a x 1 = 0 := le_antisymm (by linarith) (gap11_pos_one_nonneg ha0 ha13 x)
    unfold gap11 at hpos1_eq
    simp only [abs_one, sub_self, mul_zero, sub_zero] at hpos1_eq
    have hR_nn : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
      mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
        (R_func_nonneg ha0 (by linarith) x)
    have htrig : Real.cos (Real.pi * x) - 1 = -2 * Real.sin (Real.pi * x / 2) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * x / 2)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
      rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at this
      linarith
    rw [htrig] at hpos1_eq
    have hcert := (scalar_cert_12 ha0 ha13 (abs_pos.mpr hx)).1
    change 2 * G_sec6 a |x| < U_func a |x| at hcert
    have hG_even : G_sec6 a |x| = G_sec6 a x := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, G_sec6_even]
    rw [hG_even] at hcert
    have hU := B3_div_D0_mul_R_ge_U ha0 ha13 hx
    have hG0 := G_sec6_pos ha0 x
    have hsin0 : Real.sin (Real.pi * x / 2) = 0 := by
      have hsq0 : Real.sin (Real.pi * x / 2) ^ 2 = 0 := by
        have hUG : 0 < U_func a |x| - G_sec6 a x := by linarith
        nlinarith [sq_nonneg (Real.sin (Real.pi * x / 2))]
      exact sq_eq_zero_iff.mp hsq0
    have hcos_eq : Real.cos (Real.pi * x) = 1 := by
      rw [hsin0] at htrig; linarith
    have hcos2 : Real.cos (2 * Real.pi * ((x + 1) / 2)) = -1 := by
      rw [show 2 * Real.pi * ((x + 1) / 2) = Real.pi * x + Real.pi by ring, Real.cos_add_pi, hcos_eq]
    obtain ⟨m, hm⟩ := cos_two_pi_eq_neg_one_aux hcos2
    refine ⟨2 * m, ?_, Or.inr ⟨⟨m, by ring⟩, hphi_eq⟩⟩
    push_cast; linarith

lemma sincPi_int_of_ne_zero {k : ℤ} (hk : k ≠ 0) : sincPi (k : ℝ) = 0 := by
  unfold sincPi
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  simp only [hk', ↓reduceIte]
  rw [show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.sin_int_mul_pi, zero_div]

lemma h_func_int_of_ne_zero {A : ℝ} {k : ℤ} (hk : k ≠ 0) :
    h_func A (k : ℝ) = Real.exp (-A * (k : ℝ) ^ 2) := by
  unfold h_func R_func
  rw [sincPi_int_of_ne_zero hk]
  ring

lemma J_sec6_mul_phiShellHalf_zero (a : ℝ) (r : ℕ) (x : ℝ) :
    J_sec6 a r x * phiShellHalf r 0 = J_sec6 a r x := by
  by_cases hc : (shellHalf r).card = 0
  · have hne3 : r ≠ 3 := by intro h; subst h; rw [shellHalf_three_card] at hc; norm_num at hc
    unfold J_sec6 halfShellWeight
    simp [hc, hne3]
  · have hphi : phiShellHalf r 0 = 1 := by
      unfold phiShellHalf
      simp only [inner_zero_right, mul_zero, Real.cos_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr hc)
    rw [hphi, mul_one]

lemma J_sec6_mul_phiShellHalf_hShift (a : ℝ) (r : ℕ) (x : ℝ) :
    J_sec6 a r x * phiShellHalf r hShift = -J_sec6 a r x := by
  by_cases hc : (shellHalf r).card = 0
  · have hne3 : r ≠ 3 := by intro h; subst h; rw [shellHalf_three_card] at hc; norm_num at hc
    unfold J_sec6 halfShellWeight
    simp [hc, hne3]
  · have hphi : phiShellHalf r hShift = -1 := by
      unfold phiShellHalf
      have hcongr : ∑ m ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) hShift) =
          ∑ _m ∈ shellHalf r, (-1 : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        have hi : @inner ℝ _ _ (dualHalfVec m) hShift = (m 0 : ℝ) + 1 / 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [dualHalfVec, hShift]
        rw [hi, show 2 * Real.pi * ((m 0 : ℝ) + 1 / 2) = ((2 * m 0 + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
          Real.cos_int_mul_pi]
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; norm_num
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
      have hne : ((shellHalf r).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
      field_simp [hne]
    rw [hphi]; ring

/-- Exact equality in (10) at every nonzero even integer `k` with `y = 0`. -/
theorem pointwise_aux_10_eq_even {a : ℝ} (ha : 0 < a) {k : ℤ} (hk0 : k ≠ 0) (heven : Even k) :
    H0_sec6 a (k : ℝ) + ∑' r : ℕ, J_sec6 a r (k : ℝ) * phiShellHalf r 0 =
      Real.exp (-a * (k : ℝ) ^ 2) * W_fcc a 0 := by
  rcases heven with ⟨m, rfl⟩
  have hm0 : m ≠ 0 := by intro h; subst h; exact hk0 rfl
  have hk_eq : ((m + m : ℤ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hh1 : h_func a ((m + m : ℤ) : ℝ) = Real.exp (-a * ((m + m : ℤ) : ℝ) ^ 2) :=
    h_func_int_of_ne_zero hk0
  have hh2 : h_func (4 * a) (((m + m : ℤ) : ℝ) / 2) = Real.exp (-a * ((m + m : ℤ) : ℝ) ^ 2) := by
    rw [hk_eq, h_func_int_of_ne_zero hm0]
    congr 1; push_cast; ring
  have hcos : Real.cos (Real.pi * ((m + m : ℤ) : ℝ)) = 1 := by
    rw [show Real.pi * ((m + m : ℤ) : ℝ) = ((2 * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
  have hJsum : ∑' r : ℕ, J_sec6 a r ((m + m : ℤ) : ℝ) * phiShellHalf r 0 =
      (∑' r : ℕ, halfShellWeight a r) * h_func (4 * a) (((m + m : ℤ) : ℝ) / 2) +
        D0_sec6 a * G_sec6 a ((m + m : ℤ) : ℝ) := by
    simp_rw [J_sec6_mul_phiShellHalf_zero]
    have hs1 : Summable (fun r : ℕ => halfShellWeight a r * h_func (4 * a) (((m + m : ℤ) : ℝ) / 2)) :=
      (summable_halfShellWeight ha).mul_right _
    have hs2 : Summable (fun r : ℕ => if r = 3 then D0_sec6 a * G_sec6 a ((m + m : ℤ) : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {3}) fun r hr => by simp only [Finset.mem_singleton] at hr; simp [hr]
    unfold J_sec6
    rw [Summable.tsum_add hs1 hs2, tsum_mul_right, tsum_ite_eq]
  have hW0 : W_fcc a 0 = W_minus a + 2 * (∑' r : ℕ, halfShellWeight a r) := by
    rw [W_fcc_poisson ha 0, W_minus_poisson ha, halfShellWeight_tsum_eq ha]
    simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
    ring
  unfold H0_sec6
  rw [hJsum, hh1, hh2, hcos, hW0]
  ring

/-- Exact equality in (10) at every odd integer `k` with `y = hShift`. -/
theorem pointwise_aux_10_eq_odd {a : ℝ} (ha : 0 < a) {k : ℤ} (hodd : Odd k) :
    H0_sec6 a (k : ℝ) + ∑' r : ℕ, J_sec6 a r (k : ℝ) * phiShellHalf r hShift =
      Real.exp (-a * (k : ℝ) ^ 2) * W_fcc a hShift := by
  rcases hodd with ⟨m, rfl⟩
  have hk0 : (2 * m + 1 : ℤ) ≠ 0 := by omega
  have hh1 : h_func a ((2 * m + 1 : ℤ) : ℝ) = Real.exp (-a * ((2 * m + 1 : ℤ) : ℝ) ^ 2) :=
    h_func_int_of_ne_zero hk0
  have hcos : Real.cos (Real.pi * ((2 * m + 1 : ℤ) : ℝ)) = -1 := by
    rw [mul_comm, Real.cos_int_mul_pi, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
      show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; norm_num
  have hJsum : ∑' r : ℕ, J_sec6 a r ((2 * m + 1 : ℤ) : ℝ) * phiShellHalf r hShift =
      -((∑' r : ℕ, halfShellWeight a r) * h_func (4 * a) (((2 * m + 1 : ℤ) : ℝ) / 2) +
        D0_sec6 a * G_sec6 a ((2 * m + 1 : ℤ) : ℝ)) := by
    simp_rw [J_sec6_mul_phiShellHalf_hShift, tsum_neg]
    congr 1
    have hs1 : Summable (fun r : ℕ => halfShellWeight a r * h_func (4 * a) (((2 * m + 1 : ℤ) : ℝ) / 2)) :=
      (summable_halfShellWeight ha).mul_right _
    have hs2 : Summable (fun r : ℕ => if r = 3 then D0_sec6 a * G_sec6 a ((2 * m + 1 : ℤ) : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {3}) fun r hr => by simp only [Finset.mem_singleton] at hr; simp [hr]
    unfold J_sec6
    rw [Summable.tsum_add hs1 hs2, tsum_mul_right, tsum_ite_eq]
  unfold H0_sec6 W_minus
  rw [hJsum, hh1, hcos]
  ring

/-- Diagonal correction `D_*(a) = W(0) - H₀(0) - ∑_r J_r(0)` from Section 6.4. -/
noncomputable def D_star_sec6 (a : ℝ) : ℝ :=
  W_fcc a 0 - H0_sec6 a 0 - ∑' r : ℕ, J_sec6 a r 0

/-! ### Part 5: Elementary 1D Fejér summation and `D₄` sharpness -/

/-- Elementary 1D Fejér kernel `K_M(ξ) = (1/M) ((∑ cos(2π k ξ))² + (∑ sin(2π k ξ))²)`. -/
private noncomputable def fejerKernel (M : ℕ) (ξ : ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ((∑ k ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ξ)) ^ 2 +
     (∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ξ)) ^ 2)

private lemma fejerKernel_nonneg (M : ℕ) (ξ : ℝ) : 0 ≤ fejerKernel M ξ := by
  unfold fejerKernel; positivity

private lemma fejerKernel_periodic_one (M : ℕ) (ξ : ℝ) :
    fejerKernel M (ξ + 1) = fejerKernel M ξ := by
  unfold fejerKernel
  congr 1
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_one, show 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.cos_add_int_mul_two_pi]
  · congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, mul_one, show 2 * Real.pi * (k : ℝ) = (k : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]

private lemma fejerKernel_even (M : ℕ) (ξ : ℝ) : fejerKernel M (-ξ) = fejerKernel M ξ := by
  unfold fejerKernel
  congr 1
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun k _ => by rw [mul_neg, Real.cos_neg]
  · have : (∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * (-ξ))) =
        -(∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ξ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [mul_neg, Real.sin_neg]
    rw [this, neg_sq]

private lemma fejerKernel_eq_sum {M : ℕ} (hM : 0 < M) (ξ : ℝ) :
    fejerKernel M ξ =
      ∑ n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        (1 - |(n : ℝ)| / (M : ℝ)) * Real.cos (2 * Real.pi * (n : ℝ) * ξ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsq : (∑ k ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ξ)) ^ 2 +
      (∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ξ)) ^ 2 =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M,
        Real.cos (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * ξ) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.sum_product]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := Real.cos_sub (2 * Real.pi * (j : ℝ) * ξ) (2 * Real.pi * (k : ℝ) * ξ)
    have harg : 2 * Real.pi * (j : ℝ) * ξ - 2 * Real.pi * (k : ℝ) * ξ =
        2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * ξ := by push_cast; ring
    linarith [harg ▸ this]
  unfold fejerKernel
  rw [hsq]
  have hmaps : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
      ((p.1 : ℤ) - (p.2 : ℤ)) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Icc]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_Icc] at hn
  have hcongr : ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n),
        Real.cos (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * ξ) =
      (((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card : ℝ) *
        Real.cos (2 * Real.pi * (n : ℝ) * ξ) := by
    have h1 : ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n),
          Real.cos (2 * Real.pi * (((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℝ) * ξ) =
        ∑ _p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n),
          Real.cos (2 * Real.pi * (n : ℝ) * ξ) :=
      Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.range M ×ˢ Finset.range M).filter (fun p => (p.1 : ℤ) - (p.2 : ℤ) = n)).card =
      M - n.natAbs := by
    rw [← Finset.card_range (M - n.natAbs)]
    rcases le_total 0 n with hn0 | hn0
    · refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rcases hp with ⟨⟨h1, h2⟩, h3⟩
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        have h1 := hp₁.2; have h2 := hp₂.2
        ext
        · omega
        · exact h
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(k + n.natAbs, k), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
    · refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro p hp
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
        rcases hp with ⟨⟨h1, h2⟩, h3⟩
        rw [Finset.mem_range]; omega
      · intro p₁ hp₁ p₂ hp₂ h
        rw [Finset.mem_filter] at hp₁ hp₂
        have h1 := hp₁.2; have h2 := hp₂.2
        ext
        · exact h
        · omega
      · intro j hj
        rw [Finset.mem_range] at hj
        refine ⟨(j, j + n.natAbs), ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        omega
  rw [hcongr, hcard]
  have hle : n.natAbs ≤ M := by omega
  have habs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [Nat.cast_sub hle, ← habs]
  field_simp [hM0]

private lemma integral_fejerKernel_half {M : ℕ} (hM : 0 < M) :
    ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), fejerKernel M ξ = 1 := by
  have hcongr : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), fejerKernel M ξ =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∑ n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        (1 - |(n : ℝ)| / (M : ℝ)) * Real.cos (2 * Real.pi * (n : ℝ) * ξ) :=
    intervalIntegral.integral_congr fun ξ _ => fejerKernel_eq_sum hM ξ
  rw [hcongr, intervalIntegral_finset_sum_aux _ (fun n _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hterm : ∀ n : ℤ, ∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
        (1 - |(n : ℝ)| / (M : ℝ)) * Real.cos (2 * Real.pi * (n : ℝ) * ξ) =
      if n = 0 then 1 else 0 := by
    intro n
    rw [intervalIntegral.integral_const_mul]
    by_cases hn : n = 0
    · subst hn; norm_num
    · rw [if_neg hn]
      have hne : 2 * Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hn)
      have hderiv : ∀ ξ ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2),
          HasDerivAt (fun t => Real.sin (2 * Real.pi * (n : ℝ) * t) / (2 * Real.pi * (n : ℝ)))
            (Real.cos (2 * Real.pi * (n : ℝ) * ξ)) ξ := by
        intro ξ _
        have hlin : HasDerivAt (fun t => 2 * Real.pi * (n : ℝ) * t) (2 * Real.pi * (n : ℝ)) ξ := by
          simpa using (hasDerivAt_id ξ).const_mul (2 * Real.pi * (n : ℝ))
        have := ((Real.hasDerivAt_sin (2 * Real.pi * (n : ℝ) * ξ)).comp ξ hlin).div_const (2 * Real.pi * (n : ℝ))
        rwa [mul_div_cancel_right₀ _ hne] at this
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous (fun ξ => Real.cos (2 * Real.pi * (n : ℝ) * ξ))).intervalIntegrable (-1 / 2) (1 / 2))]
      have ha1 : 2 * Real.pi * (n : ℝ) * (1 / 2 : ℝ) = (n : ℝ) * Real.pi := by ring
      have ha2 : 2 * Real.pi * (n : ℝ) * (-1 / 2 : ℝ) = -(n : ℝ) * Real.pi := by ring
      rw [ha1, ha2, neg_mul, Real.sin_neg, Real.sin_int_mul_pi]
      ring
  simp_rw [hterm]
  rw [Finset.sum_ite_eq']
  have hmem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
  rw [if_pos hmem]

private lemma fejerKernel_le_inv_sin_sq {M : ℕ} (hM : 0 < M) {ξ : ℝ} (hsin : Real.sin (Real.pi * ξ) ≠ 0) :
    fejerKernel M ξ ≤ 1 / ((M : ℝ) * Real.sin (Real.pi * ξ) ^ 2) := by
  set θ := Real.pi * ξ
  have hC : 2 * Real.sin θ * ∑ k ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ξ) =
      Real.sin ((2 * (M : ℝ) - 1) * θ) + Real.sin θ := by
    rw [Finset.mul_sum]
    have hcongr : ∑ k ∈ Finset.range M, 2 * Real.sin θ * Real.cos (2 * Real.pi * (k : ℝ) * ξ) =
        ∑ k ∈ Finset.range M,
          (Real.sin ((2 * ((k + 1 : ℕ) : ℝ) - 1) * θ) - Real.sin ((2 * (k : ℝ) - 1) * θ)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := Real.sin_add (2 * (k : ℝ) * θ) θ
      have h2 := Real.sin_sub (2 * (k : ℝ) * θ) θ
      have ha1 : 2 * (k : ℝ) * θ + θ = (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ := by push_cast; ring
      have ha2 : 2 * (k : ℝ) * θ - θ = (2 * (k : ℝ) - 1) * θ := by ring
      have ha3 : 2 * Real.pi * (k : ℝ) * ξ = 2 * (k : ℝ) * θ := by dsimp [θ]; ring
      rw [ha1] at h1; rw [ha2] at h2; rw [ha3]; linarith
    rw [hcongr, Finset.sum_range_sub (fun k => Real.sin ((2 * (k : ℝ) - 1) * θ)) M]
    simp only [Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, Real.sin_neg, sub_neg_eq_add]
  have hS : 2 * Real.sin θ * ∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ξ) =
      Real.cos θ - Real.cos ((2 * (M : ℝ) - 1) * θ) := by
    rw [Finset.mul_sum]
    have hcongr : ∑ k ∈ Finset.range M, 2 * Real.sin θ * Real.sin (2 * Real.pi * (k : ℝ) * ξ) =
        ∑ k ∈ Finset.range M,
          (-Real.cos ((2 * ((k + 1 : ℕ) : ℝ) - 1) * θ) - (-Real.cos ((2 * (k : ℝ) - 1) * θ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := Real.cos_sub (2 * (k : ℝ) * θ) θ
      have h2 := Real.cos_add (2 * (k : ℝ) * θ) θ
      have ha1 : 2 * (k : ℝ) * θ - θ = (2 * (k : ℝ) - 1) * θ := by ring
      have ha2 : 2 * (k : ℝ) * θ + θ = (2 * ((k + 1 : ℕ) : ℝ) - 1) * θ := by push_cast; ring
      have ha3 : 2 * Real.pi * (k : ℝ) * ξ = 2 * (k : ℝ) * θ := by dsimp [θ]; ring
      rw [ha1] at h1; rw [ha2] at h2; rw [ha3]; linarith
    rw [hcongr, Finset.sum_range_sub (fun k => -Real.cos ((2 * (k : ℝ) - 1) * θ)) M]
    simp only [Nat.cast_zero, mul_zero, zero_sub, neg_one_mul, Real.cos_neg]
    ring
  have hsum_sq : (2 * Real.sin θ) ^ 2 *
      ((∑ k ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ξ)) ^ 2 +
       (∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ξ)) ^ 2) ≤ 4 := by
    have hcalc : (2 * Real.sin θ) ^ 2 *
        ((∑ k ∈ Finset.range M, Real.cos (2 * Real.pi * (k : ℝ) * ξ)) ^ 2 +
         (∑ k ∈ Finset.range M, Real.sin (2 * Real.pi * (k : ℝ) * ξ)) ^ 2) =
        (Real.sin ((2 * (M : ℝ) - 1) * θ) + Real.sin θ) ^ 2 +
          (Real.cos θ - Real.cos ((2 * (M : ℝ) - 1) * θ)) ^ 2 := by
      rw [← hC, ← hS]; ring
    rw [hcalc]
    have h1 := Real.sin_sq_add_cos_sq ((2 * (M : ℝ) - 1) * θ)
    have h2 := Real.sin_sq_add_cos_sq θ
    have hadd := Real.cos_add ((2 * (M : ℝ) - 1) * θ) θ
    have hge := Real.neg_one_le_cos (((2 * (M : ℝ) - 1) * θ) + θ)
    nlinarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsin2 : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hsin
  unfold fejerKernel
  rw [one_div_mul_eq_div, div_le_div_iff₀ hMpos (mul_pos hMpos hsin2)]
  nlinarith

/-- Fejér approximate identity on `[-1/2, 1/2]` for a continuous function. -/
private lemma tendsto_integral_fejerKernel_half {h : ℝ → ℝ} (hcont : ContinuousOn h (Set.Icc (-1 / 2) (1 / 2))) :
    Tendsto (fun M : ℕ => ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), h ξ * fejerKernel M ξ) atTop (nhds (h 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C := max B 0 + |h 0| + 1
  have hC : 0 < C := by positivity
  have hbound : ∀ ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2), |h ξ - h 0| ≤ C := by
    intro ξ hξ
    have h1 := hB ξ hξ
    rw [Real.norm_eq_abs] at h1
    have h2 := abs_sub (h ξ) (h 0)
    have h3 : B ≤ max B 0 := le_max_left B 0
    dsimp [C]; linarith
  have hcont0 : ContinuousAt h 0 :=
    hcont.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨δ₀, hδ₀, hδ₀_prop⟩ := hcont0 (ε / 2) (by linarith)
  set δ := min (δ₀ / 2) (1 / 4)
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ12 : δ < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hδ_lt : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hsin_pos : 0 < Real.sin (Real.pi * δ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_mono : ∀ ξ ∈ Set.Icc δ (1 / 2), Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * ξ) := by
    intro ξ hξ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sin) (f' := Real.cos) (a := Real.pi * δ) (b := Real.pi * ξ)
      (fun t _ => Real.hasDerivAt_sin t) (Continuous.intervalIntegrable Real.continuous_cos _ _)
    have hnn : 0 ≤ ∫ t in (Real.pi * δ)..(Real.pi * ξ), Real.cos t :=
      intervalIntegral.integral_nonneg (by nlinarith [Real.pi_pos, hξ.1]) fun t ht =>
        Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hδ0, ht.1], by nlinarith [Real.pi_pos, hξ.2, ht.2]⟩
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * C / (ε * Real.sin (Real.pi * δ) ^ 2))
  refine ⟨max N 1, fun M hM => ?_⟩
  have hMpos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N 1) hM)
  have hMN : (2 * C / (ε * Real.sin (Real.pi * δ) ^ 2)) < (M : ℝ) :=
    lt_of_lt_of_le hN (by exact_mod_cast le_trans (le_max_left N 1) hM)
  have hKcont : Continuous (fejerKernel M) := by unfold fejerKernel; fun_prop
  have hdiff_cont : ContinuousOn (fun ξ => (h ξ - h 0) * fejerKernel M ξ) (Set.Icc (-1 / 2) (1 / 2)) :=
    (hcont.sub continuousOn_const).mul hKcont.continuousOn
  have hsub_eq : (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), h ξ * fejerKernel M ξ) - h 0 =
      ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (h ξ - h 0) * fejerKernel M ξ := by
    have h1 := intervalIntegral.integral_sub
      ((hcont.mul hKcont.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      (((continuousOn_const (c := h 0)).mul hKcont.continuousOn).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    simp only [Pi.mul_apply] at h1
    rw [intervalIntegral.integral_const_mul, integral_fejerKernel_half hMpos, mul_one] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun ξ _ => by ring
  rw [Real.dist_eq, hsub_eq]
  have habs_le := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2)
    (f := fun ξ => (h ξ - h 0) * fejerKernel M ξ)
  -- Split `[-1/2, 1/2]` into `[-1/2, -δ]`, `[-δ, δ]`, `[δ, 1/2]`
  have hi_l : IntervalIntegrable (fun ξ => |(h ξ - h 0) * fejerKernel M ξ|) volume (-1 / 2) (-δ) :=
    (hdiff_cont.abs.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi_mr : IntervalIntegrable (fun ξ => |(h ξ - h 0) * fejerKernel M ξ|) volume (-δ) (1 / 2) :=
    (hdiff_cont.abs.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hi_m : IntervalIntegrable (fun ξ => |(h ξ - h 0) * fejerKernel M ξ|) volume (-δ) δ :=
    (hdiff_cont.abs.mono (Set.Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi_r : IntervalIntegrable (fun ξ => |(h ξ - h 0) * fejerKernel M ξ|) volume δ (1 / 2) :=
    (hdiff_cont.abs.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hi_l hi_mr).symm
  have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals hi_m hi_r).symm
  have hmid : ∫ ξ in (-δ)..δ, |(h ξ - h 0) * fejerKernel M ξ| ≤ ε / 2 := by
    have h1 : ∫ ξ in (-δ)..δ, |(h ξ - h 0) * fejerKernel M ξ| ≤
        ∫ ξ in (-δ)..δ, (ε / 2) * fejerKernel M ξ := by
      refine intervalIntegral.integral_mono_on (by linarith) hi_m
        ((continuous_const.mul hKcont).intervalIntegrable (μ := volume) (-δ) δ) fun ξ hξ => ?_
      rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M ξ)]
      have hdist : dist ξ 0 < δ₀ := by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hξ.1, hξ.2]
      have hlt := hδ₀_prop hdist
      rw [Real.dist_eq] at hlt
      exact mul_le_mul_of_nonneg_right hlt.le (fejerKernel_nonneg M ξ)
    have h2 : ∫ ξ in (-δ)..δ, fejerKernel M ξ ≤ 1 := by
      rw [← integral_fejerKernel_half hMpos]
      have ha := (intervalIntegral.integral_add_adjacent_intervals
        (hKcont.intervalIntegrable (μ := volume) (-1 / 2) (-δ)) (hKcont.intervalIntegrable (μ := volume) (-δ) (1 / 2))).symm
      have hb := (intervalIntegral.integral_add_adjacent_intervals
        (hKcont.intervalIntegrable (μ := volume) (-δ) δ) (hKcont.intervalIntegrable (μ := volume) δ (1 / 2))).symm
      have hnn1 : 0 ≤ ∫ ξ in (-1 / 2 : ℝ)..(-δ), fejerKernel M ξ :=
        intervalIntegral.integral_nonneg (by linarith) fun ξ _ => fejerKernel_nonneg M ξ
      have hnn2 : 0 ≤ ∫ ξ in δ..(1 / 2 : ℝ), fejerKernel M ξ :=
        intervalIntegral.integral_nonneg (by linarith) fun ξ _ => fejerKernel_nonneg M ξ
      linarith
    rw [intervalIntegral.integral_const_mul] at h1
    nlinarith
  have htailR : ∫ ξ in δ..(1 / 2 : ℝ), |(h ξ - h 0) * fejerKernel M ξ| ≤
      (1 / 2) * (C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2)) := by
    have h1 : ∫ ξ in δ..(1 / 2 : ℝ), |(h ξ - h 0) * fejerKernel M ξ| ≤
        ∫ _ξ in δ..(1 / 2 : ℝ), (C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith) hi_r
        intervalIntegrable_const fun ξ hξ => ?_
      rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M ξ)]
      have hsin_ge := hsin_mono ξ hξ
      have hsin_ne : Real.sin (Real.pi * ξ) ≠ 0 := (lt_of_lt_of_le hsin_pos hsin_ge).ne'
      have hK_le := fejerKernel_le_inv_sin_sq hMpos hsin_ne
      have hK_le' : fejerKernel M ξ ≤ 1 / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) :=
        hK_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_pos.le hsin_ge 2) (Nat.cast_nonneg M)))
      have hhb := hbound ξ ⟨by linarith [hξ.1, hδ0], hξ.2⟩
      calc |h ξ - h 0| * fejerKernel M ξ
          ≤ C * (1 / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2)) :=
            mul_le_mul hhb hK_le' (fejerKernel_nonneg M ξ) hC.le
        _ = C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) := by ring
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : 1 / 2 - δ ≤ 1 / 2 := by linarith
    have hnn : 0 ≤ C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) := by positivity
    nlinarith
  have htailL : ∫ ξ in (-1 / 2 : ℝ)..(-δ), |(h ξ - h 0) * fejerKernel M ξ| ≤
      (1 / 2) * (C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2)) := by
    have h1 : ∫ ξ in (-1 / 2 : ℝ)..(-δ), |(h ξ - h 0) * fejerKernel M ξ| ≤
        ∫ _ξ in (-1 / 2 : ℝ)..(-δ), (C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2)) := by
      refine intervalIntegral.integral_mono_on (by linarith) hi_l
        intervalIntegrable_const fun ξ hξ => ?_
      rw [abs_mul, abs_of_nonneg (fejerKernel_nonneg M ξ)]
      have hsin_ge := hsin_mono (-ξ) ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
      have hsin_sq : Real.sin (Real.pi * ξ) ^ 2 = Real.sin (Real.pi * (-ξ)) ^ 2 := by
        rw [mul_neg, Real.sin_neg, neg_sq]
      have hsin_ne : Real.sin (Real.pi * ξ) ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero] at hsin_sq
        have := sq_pos_of_pos (lt_of_lt_of_le hsin_pos hsin_ge); linarith
      have hK_le := fejerKernel_le_inv_sin_sq hMpos hsin_ne
      rw [hsin_sq] at hK_le
      have hK_le' : fejerKernel M ξ ≤ 1 / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) :=
        hK_le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_pos.le hsin_ge 2) (Nat.cast_nonneg M)))
      have hhb := hbound ξ ⟨hξ.1, by linarith [hξ.2, hδ0]⟩
      calc |h ξ - h 0| * fejerKernel M ξ
          ≤ C * (1 / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2)) :=
            mul_le_mul hhb hK_le' (fejerKernel_nonneg M ξ) hC.le
        _ = C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) := by ring
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h1
    have hlen : -δ - (-1 / 2 : ℝ) ≤ 1 / 2 := by linarith
    have hnn : 0 ≤ C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) := by positivity
    nlinarith
  have hsmall : C / ((M : ℝ) * Real.sin (Real.pi * δ) ^ 2) < ε / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : 0 < ε * Real.sin (Real.pi * δ) ^ 2)).mp hMN
    nlinarith
  linarith

/-- **1D Fejér/Poisson summation at `0`:** If `g` is continuous on `[-1, 1]`, vanishes at `±1`,
`f n = ∫_{-1}^1 g ξ cos(2π ξ n) dξ` for all `n : ℤ`, and `∑ |f n| < ∞`, then `∑' n : ℤ, f n = g 0`. -/
theorem tsum_int_eq_fourier_zero {f g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc (-1) 1)) (hg_neg : g (-1) = 0) (hg_pos : g 1 = 0)
    (hf_eq : ∀ n : ℤ, f (n : ℝ) = ∫ ξ in (-1 : ℝ)..1, g ξ * Real.cos (2 * Real.pi * ξ * (n : ℝ)))
    (hf_abs : Summable (fun n : ℤ => |f (n : ℝ)|)) :
    (∑' n : ℤ, f (n : ℝ)) = g 0 := by
  -- Step 1: Cesàro sums `S_M = ∑_{|n| < M} (1 - |n|/M) f(n)` converge to `∑' n, f n`
  have hcesaro : Tendsto (fun M : ℕ =>
      ∑ n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (1 - |(n : ℝ)| / (M : ℝ)) * f (n : ℝ))
      atTop (nhds (∑' n : ℤ, f (n : ℝ))) := by
    let term : ℕ → ℤ → ℝ := fun M n =>
      if n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) then (1 - |(n : ℝ)| / (M : ℝ)) * f (n : ℝ) else 0
    have hdom : Tendsto (fun M : ℕ => ∑' n : ℤ, term M n) atTop (nhds (∑' n : ℤ, f (n : ℝ))) := by
      refine tendsto_tsum_of_dominated_convergence hf_abs (fun n => ?_) ?_
      · have hconst : Tendsto (fun M : ℕ => (1 - |(n : ℝ)| / (M : ℝ)) * f (n : ℝ)) atTop (nhds (f (n : ℝ))) := by
          have h0 : Tendsto (fun M : ℕ => |(n : ℝ)| / (M : ℝ)) atTop (nhds 0) := by
            simpa using tendsto_const_div_atTop_nhds_zero_nat |(n : ℝ)|
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul (tendsto_const_nhds (x := f (n : ℝ)))
          simpa using h1
        refine hconst.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (n.natAbs + 1)] with M hM
        have hmem : n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by rw [Finset.mem_Icc]; omega
        dsimp only [term]; simp only [hmem, ↓reduceIte]
      · refine Filter.Eventually.of_forall fun M n => ?_
        dsimp only [term]
        split_ifs with hmem
        · rw [Finset.mem_Icc] at hmem
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
          have hnle : |(n : ℝ)| ≤ (M : ℝ) := by
            rw [abs_le]; constructor <;> [exact_mod_cast (show -(M : ℤ) ≤ n by omega); exact_mod_cast (show n ≤ (M : ℤ) by omega)]
          have h01 : 0 ≤ 1 - |(n : ℝ)| / (M : ℝ) ∧ 1 - |(n : ℝ)| / (M : ℝ) ≤ 1 := by
            constructor
            · have : |(n : ℝ)| / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hnle; linarith
            · have : 0 ≤ |(n : ℝ)| / (M : ℝ) := by positivity
              linarith
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h01.1]
          exact mul_le_of_le_one_left (abs_nonneg _) h01.2
        · simp [abs_nonneg]
    refine hdom.congr fun M => ?_
    rw [tsum_eq_sum (s := Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1))]
    · refine Finset.sum_congr rfl fun n hn => by dsimp only [term]; simp only [hn, ↓reduceIte]
    · intro n hn; dsimp only [term]; simp only [hn, ↓reduceIte]
  -- Step 2: For `M ≥ 1`, `S_M = ∫_{-1}^1 g ξ * fejerKernel M ξ dξ`
  have hfejer_eq : ∀ M : ℕ, 0 < M →
      (∑ n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (1 - |(n : ℝ)| / (M : ℝ)) * f (n : ℝ)) =
        ∫ ξ in (-1 : ℝ)..1, g ξ * fejerKernel M ξ := by
    intro M hM
    simp_rw [hf_eq]
    have hpull : ∀ n : ℤ, (1 - |(n : ℝ)| / (M : ℝ)) * ∫ ξ in (-1 : ℝ)..1, g ξ * Real.cos (2 * Real.pi * ξ * (n : ℝ)) =
        ∫ ξ in (-1 : ℝ)..1, g ξ * ((1 - |(n : ℝ)| / (M : ℝ)) * Real.cos (2 * Real.pi * (n : ℝ) * ξ)) := by
      intro n
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      have harg : 2 * Real.pi * ξ * (n : ℝ) = 2 * Real.pi * (n : ℝ) * ξ := by ring
      rw [harg]; ring
    simp_rw [hpull]
    rw [← intervalIntegral_finset_sum_aux]
    · refine intervalIntegral.integral_congr fun ξ _ => ?_
      rw [fejerKernel_eq_sum hM ξ, Finset.mul_sum]
    · intro n _
      exact (hg_cont.mul (by fun_prop : Continuous _).continuousOn).intervalIntegrable_of_Icc (by norm_num)
  let h_wrap : ℝ → ℝ := fun t => if t ≤ 0 then g (t + 1) else g (t - 1)
  have hh_wrap_0 : h_wrap 0 = 0 := by simp [h_wrap, hg_pos]
  have hh_wrap_cont : ContinuousOn h_wrap (Set.Icc (-1 / 2) (1 / 2)) := by
    have hL : ContinuousOn h_wrap (Set.Icc (-1 / 2) 0) :=
      (hg_cont.comp (by fun_prop : Continuous (fun t : ℝ => t + 1)).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => by simp [h_wrap, ht.2]
    have hR : ContinuousOn h_wrap (Set.Icc 0 (1 / 2)) :=
      (hg_cont.comp (by fun_prop : Continuous (fun t : ℝ => t - 1)).continuousOn
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => by
          by_cases ht0 : t = 0
          · subst ht0; simp [h_wrap, hg_pos, hg_neg]
          · have hgt : ¬(t ≤ 0) := not_le.mpr (lt_of_le_of_ne ht.1 (Ne.symm ht0))
            simp [h_wrap, hgt]
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · obtain ⟨δ, hδ, hprop⟩ := Metric.continuousOn_iff.mp hL t ⟨ht.1, hlt.le⟩ ε hε
      refine ⟨min δ (-t), lt_min hδ (by linarith), fun s hs hdist => hprop s ⟨hs.1, ?_⟩ (lt_of_lt_of_le hdist (min_le_left _ _))⟩
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [lt_of_lt_of_le hdist.2 (min_le_right _ _)]
    · obtain ⟨δ₁, hδ₁, hprop₁⟩ := Metric.continuousOn_iff.mp hL 0 ⟨by norm_num, le_rfl⟩ ε hε
      obtain ⟨δ₂, hδ₂, hprop₂⟩ := Metric.continuousOn_iff.mp hR 0 ⟨le_rfl, by norm_num⟩ ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hdist => ?_⟩
      rcases le_total s 0 with hs0 | hs0
      · exact hprop₁ s ⟨hs.1, hs0⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
      · exact hprop₂ s ⟨hs0, hs.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
    · obtain ⟨δ, hδ, hprop⟩ := Metric.continuousOn_iff.mp hR t ⟨hgt.le, ht.2⟩ ε hε
      refine ⟨min δ t, lt_min hδ hgt, fun s hs hdist => hprop s ⟨?_, hs.2⟩ (lt_of_lt_of_le hdist (min_le_left _ _))⟩
      rw [Real.dist_eq, abs_lt] at hdist
      linarith [lt_of_le_of_lt (neg_le_neg (min_le_right δ t)) hdist.1]
  have hint_wrap : ∀ M : ℕ,
      (∫ ξ in (-1 : ℝ)..1, g ξ * fejerKernel M ξ) =
        (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), g ξ * fejerKernel M ξ) +
        (∫ t in (-1 / 2 : ℝ)..(1 / 2), h_wrap t * fejerKernel M t) := by
    intro M
    have hKcont : Continuous (fejerKernel M) := by unfold fejerKernel; fun_prop
    have hgK : ContinuousOn (fun ξ => g ξ * fejerKernel M ξ) (Set.Icc (-1) 1) :=
      hg_cont.mul hKcont.continuousOn
    have hi1 : IntervalIntegrable (fun ξ => g ξ * fejerKernel M ξ) volume (-1) (-1 / 2) :=
      (hgK.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun ξ => g ξ * fejerKernel M ξ) volume (-1 / 2) 1 :=
      (hgK.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi3 : IntervalIntegrable (fun ξ => g ξ * fejerKernel M ξ) volume (-1 / 2) (1 / 2) :=
      (hgK.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hi4 : IntervalIntegrable (fun ξ => g ξ * fejerKernel M ξ) volume (1 / 2) 1 :=
      (hgK.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have h1 := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have h2 := (intervalIntegral.integral_add_adjacent_intervals hi3 hi4).symm
    rw [h1, h2]
    have hleft : ∫ ξ in (-1 : ℝ)..(-1 / 2), g ξ * fejerKernel M ξ =
        ∫ t in (0 : ℝ)..(1 / 2), h_wrap t * fejerKernel M t := by
      have hsub := intervalIntegral.integral_comp_sub_right (fun ξ => g ξ * fejerKernel M ξ) (1 : ℝ) (a := (0 : ℝ)) (b := (1 / 2 : ℝ))
      rw [show (0 : ℝ) - 1 = -1 by norm_num, show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr_ae ?_
      rw [Set.uIoc_of_le (by norm_num)]
      refine ae_of_all _ fun t ht => ?_
      have ht0 : ¬(t ≤ 0) := not_le.mpr ht.1
      have hper : fejerKernel M (t - 1) = fejerKernel M t := by
        have := (fejerKernel_periodic_one M (t - 1)).symm; rwa [sub_add_cancel] at this
      simp [h_wrap, ht0, hper]
    have hright : ∫ ξ in (1 / 2 : ℝ)..1, g ξ * fejerKernel M ξ =
        ∫ t in (-1 / 2 : ℝ)..0, h_wrap t * fejerKernel M t := by
      have hadd := intervalIntegral.integral_comp_add_right (fun ξ => g ξ * fejerKernel M ξ) (1 : ℝ) (a := (-1 / 2 : ℝ)) (b := (0 : ℝ))
      rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num] at hadd
      rw [← hadd]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      simp [h_wrap, ht.2, fejerKernel_periodic_one]
    have hw1 : IntervalIntegrable (fun t => h_wrap t * fejerKernel M t) volume (-1 / 2) 0 :=
      ((hh_wrap_cont.mul hKcont.continuousOn).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hw2 : IntervalIntegrable (fun t => h_wrap t * fejerKernel M t) volume 0 (1 / 2) :=
      ((hh_wrap_cont.mul hKcont.continuousOn).mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))).intervalIntegrable_of_Icc (by norm_num)
    have hwrap_split := (intervalIntegral.integral_add_adjacent_intervals hw1 hw2).symm
    rw [hwrap_split, ← hleft, ← hright]
    ring
  have hlim_rhs : Tendsto (fun M : ℕ => ∫ ξ in (-1 : ℝ)..1, g ξ * fejerKernel M ξ) atTop (nhds (g 0)) := by
    simp_rw [hint_wrap]
    have h1 := tendsto_integral_fejerKernel_half
      (hg_cont.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
    have h2 := tendsto_integral_fejerKernel_half hh_wrap_cont
    rw [hh_wrap_0] at h2
    simpa using h1.add h2
  have hev : (fun M : ℕ => ∑ n ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), (1 - |(n : ℝ)| / (M : ℝ)) * f (n : ℝ)) =ᶠ[atTop]
      (fun M : ℕ => ∫ ξ in (-1 : ℝ)..1, g ξ * fejerKernel M ξ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    exact hfejer_eq M (by omega)
  exact tendsto_nhds_unique hcesaro (hlim_rhs.congr' hev.symm)

/-- Summability of `1 / (1 + |n|)⁴` over `ℤ`. -/
private lemma summable_inv_one_add_abs_int_pow4 :
    Summable (fun n : ℤ => 1 / (1 + |(n : ℝ)|) ^ 4) := by
  have hnat : Summable (fun k : ℕ => 1 / (1 + (k : ℝ)) ^ 4) := by
    refine summable_of_sum_range_le (c := 2) (fun _ => by positivity) fun N => ?_
    have hle : ∀ k : ℕ, 1 / (1 + (k : ℝ)) ^ 4 ≤ 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
      intro k
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk4 : ((k : ℝ) + 1) ^ 2 ≤ (1 + (k : ℝ)) ^ 4 := by
        have hsq : 1 ≤ (1 + (k : ℝ)) ^ 2 := by nlinarith
        have h1 : (1 + (k : ℝ)) ^ 2 ≤ (1 + (k : ℝ)) ^ 4 := by
          nlinarith [show (1 + (k : ℝ)) ^ 4 = ((1 + (k : ℝ)) ^ 2) ^ 2 by ring]
        linarith [show ((k : ℝ) + 1) ^ 2 = (1 + (k : ℝ)) ^ 2 by ring]
      have hdiff : 2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
        field_simp; ring
      rw [hdiff]
      have hden : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * (1 + (k : ℝ)) ^ 4 := by
        have : ((k : ℝ) + 1) * ((k : ℝ) + 2) ≤ 2 * ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
        linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ∑ k ∈ Finset.range N, 1 / (1 + (k : ℝ)) ^ 4
        ≤ ∑ k ∈ Finset.range N, (-(2 / (((k + 1 : ℕ) : ℝ) + 1)) - -(2 / ((k : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hsub : -(2 / (((k + 1 : ℕ) : ℝ) + 1)) - -(2 / ((k : ℝ) + 1)) =
              2 * (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by push_cast; ring
          linarith [hle k, hsub]
      _ = -(2 / ((N : ℝ) + 1)) - -(2 / ((0 : ℝ) + 1)) := by
          simpa using Finset.sum_range_sub (fun k : ℕ => -(2 / ((k : ℝ) + 1))) N
      _ ≤ 2 := by
          have h0 : -(2 / ((0 : ℝ) + 1)) = -2 := by norm_num
          have hN : 0 < 2 / ((N : ℝ) + 1) := by positivity
          linarith
  let eP : ℕ × Bool ≃ ℤ :=
    { toFun := fun p => if p.2 then (p.1 : ℤ) else -((p.1 : ℤ) + 1)
      invFun := fun n => if 0 ≤ n then (n.toNat, true) else ((-n - 1).toNat, false)
      left_inv := fun ⟨k, b⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hnot : ¬((0 : ℤ) ≤ -((k : ℤ) + 1)) := by omega
          simp only [hnot, ↓reduceIte, Prod.mk.injEq, and_true]
          omega
        · simp only [↓reduceIte, Nat.cast_nonneg, Int.toNat_natCast]
      right_inv := fun n => by
        by_cases h : 0 ≤ n
        · simp only [h, ↓reduceIte]; omega
        · simp only [h, ↓reduceIte, Bool.false_eq_true]; omega }
  rw [← eP.summable_iff]
  have h1 : Summable (fun p : ℕ × Bool => 1 / (1 + (p.1 : ℝ)) ^ 4) := by
    have hb : Summable (fun _ : Bool => (1 : ℝ)) := Summable.of_finite
    simpa using hnat.mul_of_nonneg hb (fun _ => by positivity) (fun _ => zero_le_one)
  refine h1.of_nonneg_of_le (fun _ => by dsimp only [Function.comp_apply]; positivity) fun ⟨k, b⟩ => ?_
  dsimp only [Function.comp_apply, eP, Equiv.coe_fn_mk]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, abs_neg]
    have habs : |(k : ℝ) + 1| = (k : ℝ) + 1 := abs_of_nonneg (by positivity)
    rw [habs]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 4)
  · simp only [↓reduceIte, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    exact le_rfl

/-- `∑' n : ℤ, H0_sec6 a n = H0_sec6_hat a 0`. -/
theorem tsum_H0_sec6_int {a : ℝ} (ha : 0 < a) :
    (∑' n : ℤ, H0_sec6 a (n : ℝ)) = H0_sec6_hat a 0 := by
  obtain ⟨C, hC, hdec⟩ := H0_sec6_decay_x4 ha
  have habs : Summable (fun n : ℤ => |H0_sec6 a (n : ℝ)|) :=
    (summable_inv_one_add_abs_int_pow4.mul_left C).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
      have h := hdec (n : ℝ); linarith [show C * (1 / (1 + |(n : ℝ)|) ^ 4) = C / (1 + |(n : ℝ)|) ^ 4 by ring]
  exact tsum_int_eq_fourier_zero (continuousOn_H0_sec6_hat ha)
    (H0_sec6_hat_support ha (by norm_num)) (H0_sec6_hat_support ha (by norm_num))
    (fun n => H0_sec6_eq_fourier ha (n : ℝ)) habs

/-- `∑' n : ℤ, (-1)^n * J_sec6 a r n = 0` for every shell `r : ℕ`. -/
theorem tsum_alt_J_sec6_int {a : ℝ} (ha : 0 < a) (r : ℕ) :
    (∑' n : ℤ, (-1 : ℝ) ^ n * J_sec6 a r (n : ℝ)) = 0 := by
  let g : ℝ → ℝ := fun ξ => (1 / 2 : ℝ) * (J_sec6_hat a r (ξ - 1 / 2) + J_sec6_hat a r (ξ + 1 / 2))
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) :=
    (continuous_const.mul
      (((continuous_J_sec6_hat ha r).comp (continuous_id.sub continuous_const)).add
        ((continuous_J_sec6_hat ha r).comp (continuous_id.add continuous_const)))).continuousOn
  have hg_neg : g (-1) = 0 := by
    dsimp only [g]
    rw [J_sec6_hat_support ha r (by norm_num), J_sec6_hat_support ha r (by norm_num)]; ring
  have hg_pos : g 1 = 0 := by
    dsimp only [g]
    rw [J_sec6_hat_support ha r (by norm_num), J_sec6_hat_support ha r (by norm_num)]; ring
  have hg_zero : g 0 = 0 := by
    dsimp only [g]
    rw [J_sec6_hat_support ha r (by norm_num), J_sec6_hat_support ha r (by norm_num)]; ring
  have hf_eq : ∀ n : ℤ, Real.cos (Real.pi * (n : ℝ)) * J_sec6 a r (n : ℝ) =
      ∫ ξ in (-1 : ℝ)..1, g ξ * Real.cos (2 * Real.pi * ξ * (n : ℝ)) := by
    intro n
    rw [J_sec6_eq_fourier ha r (n : ℝ)]
    exact cos_pi_mul_fourier_half (continuous_J_sec6_hat ha r) (fun _ hξ => J_sec6_hat_support ha r hξ) (n : ℝ)
  have hcos_n : ∀ n : ℤ, Real.cos (Real.pi * (n : ℝ)) = (-1 : ℝ) ^ n := fun n => by
    rw [mul_comm, Real.cos_int_mul_pi]
  obtain ⟨C, hC, hdec⟩ := J_sec6_decay_x4 ha r
  have habs : Summable (fun n : ℤ => |Real.cos (Real.pi * (n : ℝ)) * J_sec6 a r (n : ℝ)|) :=
    (summable_inv_one_add_abs_int_pow4.mul_left C).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => by
      rw [hcos_n n, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      have h := hdec (n : ℝ); linarith [show C * (1 / (1 + |(n : ℝ)|) ^ 4) = C / (1 + |(n : ℝ)|) ^ 4 by ring]
  have hmain := tsum_int_eq_fourier_zero (f := fun x => Real.cos (Real.pi * x) * J_sec6 a r x)
    hg_cont hg_neg hg_pos hf_eq habs
  rw [hg_zero] at hmain
  rw [← hmain]
  exact tsum_congr fun n => by rw [hcos_n n]

/-- **Section 6.4 Sharpness for `D₄`:**
`∑' n : ℤ, exp(-a n²) * (if Even n then W(0) else W(h)) = H0_sec6_hat a 0 + D_star_sec6 a`. -/
theorem d4_sharpness_sec6 {a : ℝ} (ha0 : 0 < a) (_ha13 : a ≤ 13 / 10) :
    (∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2) * (if Even n then W_fcc a 0 else W_fcc a hShift)) =
      H0_sec6_hat a 0 + D_star_sec6 a := by
  -- Pointwise decomposition for every `n : ℤ`
  have hpt : ∀ n : ℤ,
      Real.exp (-a * (n : ℝ) ^ 2) * (if Even n then W_fcc a 0 else W_fcc a hShift) =
        (if n = 0 then D_star_sec6 a else 0) + H0_sec6 a (n : ℝ) +
          ∑' r : ℕ, (-1 : ℝ) ^ n * J_sec6 a r (n : ℝ) := by
    intro n
    by_cases hn0 : n = 0
    · subst hn0
      have hev : Even (0 : ℤ) := ⟨0, by ring⟩
      simp only [hev, ↓reduceIte, Int.cast_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
        one_mul, zpow_zero, D_star_sec6]
      ring
    · simp only [hn0, ↓reduceIte, zero_add]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        rw [← pointwise_aux_10_eq_even ha0 hn0 hev]
        congr 1
        rcases hev with ⟨m, rfl⟩
        have h1 : (-1 : ℝ) ^ (m + m) = 1 := by
          rw [show m + m = 2 * m by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
        refine tsum_congr fun r => by rw [J_sec6_mul_phiShellHalf_zero, h1, one_mul]
      · have hodd : Odd n := Int.not_even_iff_odd.mp hev
        simp only [hev, ↓reduceIte]
        rw [← pointwise_aux_10_eq_odd ha0 hodd]
        congr 1
        rcases hodd with ⟨m, rfl⟩
        have h1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
          rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; norm_num
        refine tsum_congr fun r => by rw [J_sec6_mul_phiShellHalf_hShift, h1]; ring
  simp_rw [hpt]
  -- Joint summability of `(n, r) ↦ (-1)^n * J_sec6 a r n`
  obtain ⟨Ch, hCh, hh⟩ := h_func_decay_x4 (by linarith : 0 < 4 * a)
  obtain ⟨CG, hCG, hG⟩ := G_sec6_decay_x4 ha0
  have hJ_bound : ∀ (n : ℤ) (r : ℕ),
      ‖(-1 : ℝ) ^ n * J_sec6 a r (n : ℝ)‖ ≤
        (1 / (1 + |(n : ℝ)|) ^ 4) *
          (halfShellWeight a r * (16 * Ch) + (if r = 3 then D0_sec6 a * CG else 0)) := by
    intro n r
    rw [Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    have hhx : |h_func (4 * a) ((n : ℝ) / 2)| ≤ 16 * Ch / (1 + |(n : ℝ)|) ^ 4 := by
      have h1 := hh ((n : ℝ) / 2)
      have hden : 1 + |(n : ℝ)| ≤ 2 * (1 + |(n : ℝ) / 2|) := by rw [abs_div, abs_two]; linarith
      have hden4 : (1 + |(n : ℝ)|) ^ 4 ≤ 16 * (1 + |(n : ℝ) / 2|) ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) hden 4
        linarith [show (2 * (1 + |(n : ℝ) / 2|)) ^ 4 = 16 * (1 + |(n : ℝ) / 2|) ^ 4 by ring]
      calc |h_func (4 * a) ((n : ℝ) / 2)|
          ≤ Ch / (1 + |(n : ℝ) / 2|) ^ 4 := h1
        _ = 16 * Ch / (16 * (1 + |(n : ℝ) / 2|) ^ 4) := by field_simp
        _ ≤ 16 * Ch / (1 + |(n : ℝ)|) ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) hden4
    unfold J_sec6
    have h1 : |halfShellWeight a r * h_func (4 * a) ((n : ℝ) / 2)| ≤
        (1 / (1 + |(n : ℝ)|) ^ 4) * (halfShellWeight a r * (16 * Ch)) := by
      rw [abs_mul, abs_of_nonneg (halfShellWeight_nonneg a r)]
      calc halfShellWeight a r * |h_func (4 * a) ((n : ℝ) / 2)|
          ≤ halfShellWeight a r * (16 * Ch / (1 + |(n : ℝ)|) ^ 4) :=
            mul_le_mul_of_nonneg_left hhx (halfShellWeight_nonneg a r)
        _ = (1 / (1 + |(n : ℝ)|) ^ 4) * (halfShellWeight a r * (16 * Ch)) := by ring
    split_ifs
    · have h2 : |D0_sec6 a * G_sec6 a (n : ℝ)| ≤ (1 / (1 + |(n : ℝ)|) ^ 4) * (D0_sec6 a * CG) := by
        rw [abs_mul, abs_of_pos (D0_sec6_pos a)]
        calc D0_sec6 a * |G_sec6 a (n : ℝ)|
            ≤ D0_sec6 a * (CG / (1 + |(n : ℝ)|) ^ 4) := mul_le_mul_of_nonneg_left (hG (n : ℝ)) (D0_sec6_pos a).le
          _ = (1 / (1 + |(n : ℝ)|) ^ 4) * (D0_sec6 a * CG) := by ring
      calc |halfShellWeight a r * h_func (4 * a) ((n : ℝ) / 2) + D0_sec6 a * G_sec6 a (n : ℝ)|
          ≤ |halfShellWeight a r * h_func (4 * a) ((n : ℝ) / 2)| + |D0_sec6 a * G_sec6 a (n : ℝ)| := abs_add_le _ _
        _ ≤ (1 / (1 + |(n : ℝ)|) ^ 4) * (halfShellWeight a r * (16 * Ch)) +
            (1 / (1 + |(n : ℝ)|) ^ 4) * (D0_sec6 a * CG) := add_le_add h1 h2
        _ = (1 / (1 + |(n : ℝ)|) ^ 4) * (halfShellWeight a r * (16 * Ch) + D0_sec6 a * CG) := by ring
    · rw [add_zero, add_zero]; exact h1
  have hsum_r : Summable (fun r : ℕ => halfShellWeight a r * (16 * Ch) + (if r = 3 then D0_sec6 a * CG else 0)) :=
    ((summable_halfShellWeight ha0).mul_right (16 * Ch)).add
      (summable_of_ne_finset_zero (s := {3}) fun r hr => by simp only [Finset.mem_singleton] at hr; simp [hr])
  have hsum_prod : Summable (fun p : ℤ × ℕ => (-1 : ℝ) ^ p.1 * J_sec6 a p.2 (p.1 : ℝ)) := by
    have hdom := summable_inv_one_add_abs_int_pow4.mul_of_nonneg hsum_r
      (fun _ => by positivity) (fun r => by
        have := halfShellWeight_nonneg a r; have := D0_sec6_pos a; split_ifs <;> positivity)
    exact hdom.of_norm_bounded fun p => hJ_bound p.1 p.2
  have hsum_J_outer : Summable (fun n : ℤ => ∑' r : ℕ, (-1 : ℝ) ^ n * J_sec6 a r (n : ℝ)) := by
    refine (summable_inv_one_add_abs_int_pow4.mul_right
      (∑' r : ℕ, (halfShellWeight a r * (16 * Ch) + (if r = 3 then D0_sec6 a * CG else 0)))).of_norm_bounded fun n => ?_
    have hinner : Summable (fun r : ℕ => (-1 : ℝ) ^ n * J_sec6 a r (n : ℝ)) :=
      (hsum_r.mul_left (1 / (1 + |(n : ℝ)|) ^ 4)).of_norm_bounded fun r => hJ_bound n r
    have hnorm := norm_tsum_le_tsum_norm hinner.norm
    have hle := hinner.norm.tsum_le_tsum (fun r => hJ_bound n r) (hsum_r.mul_left _)
    rw [tsum_mul_left] at hle
    exact hnorm.trans hle
  have hsum_J_zero : (∑' n : ℤ, ∑' r : ℕ, (-1 : ℝ) ^ n * J_sec6 a r (n : ℝ)) = 0 := by
    rw [← Summable.tsum_prod hsum_prod]
    rw [← (Equiv.prodComm ℕ ℤ).tsum_eq]
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    have hcomm : Summable (fun p : ℕ × ℤ => (-1 : ℝ) ^ p.2 * J_sec6 a p.1 (p.2 : ℝ)) :=
      (Equiv.prodComm ℕ ℤ).summable_iff.mpr hsum_prod
    rw [Summable.tsum_prod hcomm]
    have h0 : ∀ r : ℕ, (∑' n : ℤ, (-1 : ℝ) ^ n * J_sec6 a r (n : ℝ)) = 0 := fun r => tsum_alt_J_sec6_int ha0 r
    simp [h0]
  have hsum_Dstar : Summable (fun n : ℤ => if n = 0 then D_star_sec6 a else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn => by simp only [Finset.mem_singleton] at hn; simp [hn]
  have hsum_H0 : Summable (fun n : ℤ => H0_sec6 a (n : ℝ)) := by
    obtain ⟨C, _, hdec⟩ := H0_sec6_decay_x4 ha0
    exact (summable_inv_one_add_abs_int_pow4.mul_left C).of_norm_bounded fun n => by
      rw [Real.norm_eq_abs]; have h := hdec (n : ℝ)
      linarith [show C * (1 / (1 + |(n : ℝ)|) ^ 4) = C / (1 + |(n : ℝ)|) ^ 4 by ring]
  rw [Summable.tsum_add (hsum_Dstar.add hsum_H0) hsum_J_outer,
    Summable.tsum_add hsum_Dstar hsum_H0, tsum_ite_eq, tsum_H0_sec6_int ha0, hsum_J_zero]
  ring

end D4LayerOptimality

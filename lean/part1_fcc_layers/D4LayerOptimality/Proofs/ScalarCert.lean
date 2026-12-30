-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open scoped Real

namespace D4LayerOptimality

/-! ### Section 6.2–6.3 real scalar functions -/

/-- Normalized sinc function `s(x) = sin(π x) / (π x)` with `s(0) = 1`. -/
noncomputable def sincPi (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

/-- Unscaled profile `P(u) = (cos(π u / 2) / (1 - u²))²` with removable value `(π/4)²` at `|u| = 1`. -/
noncomputable def profileP (u : ℝ) : ℝ :=
  if |u| = 1 then (Real.pi / 4) ^ 2 else (Real.cos (Real.pi * u / 2) / (1 - u ^ 2)) ^ 2

/-- Combined profile `P(u) + P(u/2)/50`. -/
noncomputable def Pmix (u : ℝ) : ℝ :=
  profileP u + profileP (u / 2) / 50

/-- Auxiliary function `G(x) = γ (P(δ x) + P(δ x / 2) / 50)` for a row parameter `γ` and scale `δ`. -/
noncomputable def G_aux (γ δ x : ℝ) : ℝ :=
  γ * Pmix (δ * x)

/-- Lower bound `U_a(x)` from Section 6.2 (`B₀ = 9.86 / a`). -/
noncomputable def U_func (a x : ℝ) : ℝ :=
  let B0 := (986 / 100 : ℝ) / a
  ((234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2)) *
    max (1 / (1 + a * x ^ 2 / (B0 / 4 - 3 / 2))) (Real.exp (-4 * a * x ^ 2 / B0))

/-- Lower bound `V_a(x)` from Section 6.2 (`B₀ = 9.86 / a`). -/
noncomputable def V_func (a x : ℝ) : ℝ :=
  let B0 := (986 / 100 : ℝ) / a
  (55 / 10 : ℝ) / (a ^ ((3 : ℝ) / 2) * (1 + a * x ^ 2 / (B0 - 3 / 2)))

lemma sincPi_zero : sincPi 0 = 1 := by simp [sincPi]

lemma sincPi_even (x : ℝ) : sincPi (-x) = sincPi x := by
  by_cases hx : x = 0
  · subst hx; simp [sincPi]
  · simp [sincPi, hx, Real.sin_neg, mul_neg, neg_div_neg_eq]

/-- Integral representation `sincPi x = ∫_{0}^{1} cos(s π x) ds` for every `x ∈ ℝ`. -/
lemma sincPi_eq_integral (x : ℝ) :
    sincPi x = ∫ s in (0 : ℝ)..1, Real.cos (s * (Real.pi * x)) := by
  by_cases hx : x = 0
  · subst hx; simp [sincPi]
  · have hpx : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
    rw [sincPi, if_neg hx]
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => Real.sin (t * (Real.pi * x)) / (Real.pi * x))
          (Real.cos (s * (Real.pi * x))) s := by
      intro s _
      have h1 : HasDerivAt (fun t : ℝ => t * (Real.pi * x)) (Real.pi * x) s := by
        simpa using (hasDerivAt_id s).mul_const (Real.pi * x)
      have h2 := ((Real.hasDerivAt_sin (s * (Real.pi * x))).comp s h1).div_const (Real.pi * x)
      have hval : Real.cos (s * (Real.pi * x)) * (Real.pi * x) / (Real.pi * x) =
          Real.cos (s * (Real.pi * x)) := mul_div_cancel_right₀ _ hpx
      rwa [hval] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp

/-- Global Lipschitz bound `|sincPi x - sincPi y| ≤ (π / 2) |x - y|`. -/
lemma abs_sincPi_sub_le (x y : ℝ) :
    |sincPi x - sincPi y| ≤ (Real.pi / 2) * |x - y| := by
  rw [sincPi_eq_integral x, sincPi_eq_integral y,
    ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hle : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |Real.cos (s * (Real.pi * x)) - Real.cos (s * (Real.pi * y))| ≤
        s * (Real.pi * |x - y|) := by
    intro s hs
    have hlip := Real.abs_cos_sub_cos_le (s * (Real.pi * x)) (s * (Real.pi * y))
    have hrew : s * (Real.pi * x) - s * (Real.pi * y) = s * Real.pi * (x - y) := by ring
    rw [hrew, abs_mul, abs_mul, abs_of_nonneg hs.1, abs_of_pos Real.pi_pos] at hlip
    linarith
  have h1 : |∫ s in (0 : ℝ)..1, (Real.cos (s * (Real.pi * x)) - Real.cos (s * (Real.pi * y)))| ≤
      ∫ s in (0 : ℝ)..1, |Real.cos (s * (Real.pi * x)) - Real.cos (s * (Real.pi * y))| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have h2 : ∫ s in (0 : ℝ)..1, |Real.cos (s * (Real.pi * x)) - Real.cos (s * (Real.pi * y))| ≤
      ∫ s in (0 : ℝ)..1, s * (Real.pi * |x - y|) :=
    intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hle
  have h3 : ∫ s in (0 : ℝ)..1, s * (Real.pi * |x - y|) = (Real.pi / 2) * |x - y| := by
    rw [intervalIntegral.integral_mul_const]
    have hid : ∫ s in (0 : ℝ)..1, s = 1 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s : ℝ => s) (a := 0) (b := 1)
        (fun s _ => by
          have := (hasDerivAt_pow 2 s).div_const 2
          have hv : (2 : ℕ) * s ^ (2 - 1) / 2 = s := by norm_num
          rw [hv] at this; exact this)
        (Continuous.intervalIntegrable continuous_id _ _)
      simpa using h
    rw [hid]
    ring
  linarith

/-- Uniform identity `profileP u = (π / (2 (1 + u)) * sincPi ((u - 1) / 2))²` for all `u ≥ 0`. -/
lemma profileP_eq_sincPi {u : ℝ} (hu : 0 ≤ u) :
    profileP u = (Real.pi / (2 * (1 + u)) * sincPi ((u - 1) / 2)) ^ 2 := by
  unfold profileP
  by_cases hu1 : u = 1
  · subst hu1
    simp [sincPi_zero]
    ring
  · have habs : |u| ≠ 1 := by rw [abs_of_nonneg hu]; exact hu1
    rw [if_neg habs]
    have hne : (u - 1) / 2 ≠ 0 := by intro h; apply hu1; linarith
    rw [sincPi, if_neg hne]
    have hsin : Real.sin (Real.pi * ((u - 1) / 2)) = -Real.cos (Real.pi * u / 2) := by
      have harg : Real.pi * ((u - 1) / 2) = Real.pi * u / 2 - Real.pi / 2 := by ring
      rw [harg, Real.sin_sub_pi_div_two]
    rw [hsin]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1u : 1 + u ≠ 0 := by linarith
    have h1u' : 1 - u ≠ 0 := by intro h; apply hu1; linarith
    have h1u2 : 1 - u ^ 2 ≠ 0 := by
      have : 1 - u ^ 2 = (1 - u) * (1 + u) := by ring
      rw [this]; exact mul_ne_zero h1u' h1u
    have hinner : Real.pi / (2 * (1 + u)) * (-Real.cos (Real.pi * u / 2) / (Real.pi * ((u - 1) / 2))) =
        Real.cos (Real.pi * u / 2) / (1 - u ^ 2) := by
      field_simp [hpi, h1u, h1u', h1u2]
      ring
    rw [hinner]

lemma profileP_nonneg (u : ℝ) : 0 ≤ profileP u := by
  unfold profileP; split_ifs <;> positivity

lemma Pmix_nonneg (u : ℝ) : 0 ≤ Pmix u := by
  unfold Pmix; linarith [profileP_nonneg u, profileP_nonneg (u / 2)]

/-- `Pmix u > 0` for every `u ∈ ℝ`: `P(u)` and `P(u/2)` have disjoint zero sets! -/
lemma Pmix_pos (u : ℝ) : 0 < Pmix u := by
  unfold Pmix
  have h1 := profileP_nonneg u
  have h2 := profileP_nonneg (u / 2)
  by_contra hle; push Not at hle
  have hp1 : profileP u = 0 := by linarith
  have hp2 : profileP (u / 2) = 0 := by linarith
  -- If `profileP u = 0`, then `|u| ≠ 1` and `cos(π u / 2) = 0`, so `u` is an odd integer `2k + 1`
  have hc1 : Real.cos (Real.pi * u / 2) = 0 := by
    unfold profileP at hp1
    split_ifs at hp1 with h
    · have : (0 : ℝ) < (Real.pi / 4) ^ 2 := by positivity
      linarith
    · have h0 := sq_eq_zero_iff.mp hp1
      have hden : 1 - u ^ 2 ≠ 0 := by
        intro hd
        have : |u| ^ 2 = 1 := by rw [sq_abs]; linarith
        have : |u| = 1 := by nlinarith [abs_nonneg u]
        exact h this
      exact (div_eq_zero_iff.mp h0).resolve_right hden
  have hc2 : Real.cos (Real.pi * (u / 2) / 2) = 0 := by
    unfold profileP at hp2
    split_ifs at hp2 with h
    · have : (0 : ℝ) < (Real.pi / 4) ^ 2 := by positivity
      linarith
    · have h0 := sq_eq_zero_iff.mp hp2
      have hden : 1 - (u / 2) ^ 2 ≠ 0 := by
        intro hd
        have : |u / 2| ^ 2 = 1 := by rw [sq_abs]; linarith
        have : |u / 2| = 1 := by nlinarith [abs_nonneg (u / 2)]
        exact h this
      exact (div_eq_zero_iff.mp h0).resolve_right hden
  -- But `cos(2 θ) = 2 cos²(θ) - 1`, so `cos(π u / 4) = 0` forces `cos(π u / 2) = -1 ≠ 0`!
  have hdbl : Real.cos (Real.pi * u / 2) = 2 * (Real.cos (Real.pi * (u / 2) / 2)) ^ 2 - 1 := by
    rw [show Real.pi * u / 2 = 2 * (Real.pi * (u / 2) / 2) by ring, Real.cos_two_mul]
  rw [hc1, hc2] at hdbl
  norm_num at hdbl

/-! ### Section 6.3 Tail bounds for `u ≥ 4` -/

lemma Pmix_tail_bounds {u : ℝ} (hu : 4 ≤ u) :
    (14 / 100 : ℝ) / u ^ 4 ≤ Pmix u ∧ Pmix u ≤ (171 / 100 : ℝ) / u ^ 4 := by
  have hu0 : 0 < u := by linarith
  have h1ne : |u| ≠ 1 := by rw [abs_of_pos hu0]; linarith
  have h2ne : |u / 2| ≠ 1 := by rw [abs_of_pos (by linarith)]; linarith
  unfold Pmix profileP
  rw [if_neg h1ne, if_neg h2ne]
  have hden1_pos : (15 / 16 : ℝ) * u ^ 2 ≤ u ^ 2 - 1 := by nlinarith
  have hden2_pos : (3 / 16 : ℝ) * u ^ 2 ≤ (u / 2) ^ 2 - 1 := by nlinarith
  have hden1_lt : u ^ 2 - 1 ≤ u ^ 2 := by linarith
  have hden2_lt : (u / 2) ^ 2 - 1 ≤ u ^ 2 / 4 := by nlinarith
  constructor
  · -- Lower bound: `cos²(2θ) + cos²(θ) ≥ 7/16`
    set θ := Real.pi * u / 4
    have hcos_sum : (7 / 16 : ℝ) ≤ (Real.cos (2 * θ)) ^ 2 + (Real.cos θ) ^ 2 := by
      rw [Real.cos_two_mul]
      nlinarith [sq_nonneg (Real.cos θ ^ 2 - 3 / 8)]
    have harg1 : Real.pi * u / 2 = 2 * θ := by simp [θ]; ring
    have harg2 : Real.pi * (u / 2) / 2 = θ := by simp [θ]; ring
    rw [harg1, harg2]
    have hp1 : (Real.cos (2 * θ)) ^ 2 / u ^ 4 ≤ (Real.cos (2 * θ) / (1 - u ^ 2)) ^ 2 := by
      rw [div_pow, show (1 - u ^ 2) ^ 2 = (u ^ 2 - 1) ^ 2 by ring]
      have hsq : (u ^ 2 - 1) ^ 2 ≤ u ^ 4 := by nlinarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith : 0 < (u ^ 2 - 1) ^ 2) hsq
    have hp2 : (16 / 50 : ℝ) * (Real.cos θ) ^ 2 / u ^ 4 ≤
        (Real.cos θ / (1 - (u / 2) ^ 2)) ^ 2 / 50 := by
      rw [div_pow, show (1 - (u / 2) ^ 2) ^ 2 = ((u / 2) ^ 2 - 1) ^ 2 by ring]
      have hsq : ((u / 2) ^ 2 - 1) ^ 2 ≤ (u ^ 2 / 4) ^ 2 := by nlinarith
      have hdiv : (Real.cos θ) ^ 2 / (u ^ 2 / 4) ^ 2 ≤ (Real.cos θ) ^ 2 / ((u / 2) ^ 2 - 1) ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by nlinarith : 0 < ((u / 2) ^ 2 - 1) ^ 2) hsq
      have hrew : (16 / 50 : ℝ) * (Real.cos θ) ^ 2 / u ^ 4 = ((Real.cos θ) ^ 2 / (u ^ 2 / 4) ^ 2) / 50 := by
        field_simp [hu0.ne']; ring
      rw [hrew]
      linarith
    have hu4pos : 0 < u ^ 4 := by positivity
    have hcomb : (14 / 100 : ℝ) / u ^ 4 ≤ (Real.cos (2 * θ)) ^ 2 / u ^ 4 + (16 / 50 : ℝ) * (Real.cos θ) ^ 2 / u ^ 4 := by
      rw [← add_div]
      refine div_le_div_of_nonneg_right ?_ hu4pos.le
      nlinarith [sq_nonneg (Real.cos (2 * θ)), sq_nonneg (Real.cos θ)]
    linarith
  · -- Upper bound: `(16/15)² + (16/50)(4/3)² = 768/450 ≤ 1.71`
    have hp1 : (Real.cos (Real.pi * u / 2) / (1 - u ^ 2)) ^ 2 ≤ (16 / 15 : ℝ) ^ 2 / u ^ 4 := by
      rw [div_pow, show (1 - u ^ 2) ^ 2 = (u ^ 2 - 1) ^ 2 by ring]
      have hnum : (Real.cos (Real.pi * u / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hden : ((15 / 16 : ℝ) * u ^ 2) ^ 2 ≤ (u ^ 2 - 1) ^ 2 := by nlinarith
      calc (Real.cos (Real.pi * u / 2)) ^ 2 / (u ^ 2 - 1) ^ 2
          ≤ 1 / ((15 / 16 : ℝ) * u ^ 2) ^ 2 :=
            div_le_div₀ zero_le_one hnum (by positivity) hden
        _ = (16 / 15 : ℝ) ^ 2 / u ^ 4 := by field_simp [hu0.ne']
    have hp2 : (Real.cos (Real.pi * (u / 2) / 2) / (1 - (u / 2) ^ 2)) ^ 2 / 50 ≤
        ((16 / 50 : ℝ) * (4 / 3 : ℝ) ^ 2) / u ^ 4 := by
      rw [div_pow, show (1 - (u / 2) ^ 2) ^ 2 = ((u / 2) ^ 2 - 1) ^ 2 by ring]
      have hnum : (Real.cos (Real.pi * (u / 2) / 2)) ^ 2 ≤ 1 := Real.cos_sq_le_one _
      have hden : ((3 / 16 : ℝ) * u ^ 2) ^ 2 ≤ ((u / 2) ^ 2 - 1) ^ 2 := by nlinarith
      have h1 : (Real.cos (Real.pi * (u / 2) / 2)) ^ 2 / ((u / 2) ^ 2 - 1) ^ 2 ≤
          1 / ((3 / 16 : ℝ) * u ^ 2) ^ 2 :=
        div_le_div₀ zero_le_one hnum (by positivity) hden
      have h2 : (1 / ((3 / 16 : ℝ) * u ^ 2) ^ 2) / 50 = ((16 / 50 : ℝ) * (4 / 3 : ℝ) ^ 2) / u ^ 4 := by
        field_simp [hu0.ne']; ring
      linarith
    have hu4pos : 0 < u ^ 4 := by positivity
    calc (Real.cos (Real.pi * u / 2) / (1 - u ^ 2)) ^ 2 +
          (Real.cos (Real.pi * (u / 2) / 2) / (1 - (u / 2) ^ 2)) ^ 2 / 50
        ≤ (16 / 15 : ℝ) ^ 2 / u ^ 4 + ((16 / 50 : ℝ) * (4 / 3 : ℝ) ^ 2) / u ^ 4 := add_le_add hp1 hp2
      _ = ((16 / 15 : ℝ) ^ 2 + (16 / 50 : ℝ) * (4 / 3 : ℝ) ^ 2) / u ^ 4 := by ring
      _ ≤ (171 / 100 : ℝ) / u ^ 4 := by
          refine div_le_div_of_nonneg_right (by norm_num) hu4pos.le

/-! ### Elementary polynomial Taylor bounds for `cos` and `sin` on `[0, ∞)` -/

private lemma nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hc : Continuous f') (h0 : 0 ≤ f 0) (hd : ∀ x ≥ 0, 0 ≤ f' x) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hf x (by rw [Set.uIcc_of_le ht] at hx; exact hx.1))
    (hc.intervalIntegrable 0 t)
  have hnn : 0 ≤ ∫ x in (0 : ℝ)..t, f' x :=
    intervalIntegral.integral_nonneg ht (fun x hx => hd x hx.1)
  linarith

lemma sin_le_id_nonneg {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t := by
  have := nonneg_of_deriv_nonneg (f := fun x => x - Real.sin x) (f' := fun x => 1 - Real.cos x)
    (fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x)) (by fun_prop)
    (by simp) (fun x _ => by linarith [Real.cos_le_one x]) ht
  linarith

lemma cos_ge_t2 {t : ℝ} (ht : 0 ≤ t) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  have := nonneg_of_deriv_nonneg (f := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (f' := fun x => -Real.sin x + x)
    (fun x _ => by
      have h1 := Real.hasDerivAt_cos x
      have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
        convert this using 1; ring
      convert h1.sub h2 using 1; ring) (by fun_prop)
    (by simp) (fun x hx => by linarith [sin_le_id_nonneg hx]) ht
  linarith

lemma sin_ge_t3 {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 6 ≤ Real.sin t := by
  have := nonneg_of_deriv_nonneg (f := fun x => Real.sin x - (x - x ^ 3 / 6))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (fun x _ => by
      have h1 := Real.hasDerivAt_sin x
      have h2 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6) (1 - x ^ 2 / 2) x := by
        have h := (hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)
        have hv : 1 - (3 : ℕ) * x ^ (3 - 1) / 6 = 1 - x ^ 2 / 2 := by norm_num; ring
        rw [hv] at h; exact h
      exact h1.sub h2) (by fun_prop)
    (by simp) (fun x hx => by linarith [cos_ge_t2 hx]) ht
  linarith

lemma cos_le_t4 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have := nonneg_of_deriv_nonneg (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6))
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24) (-x + x ^ 3 / 6) x := by
        have := (((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 x).div_const 24)
        convert this using 1; ring
      convert h1.sub (Real.hasDerivAt_cos x) using 1; ring) (by fun_prop)
    (by simp) (fun x hx => by linarith [sin_ge_t3 hx]) ht
  linarith

lemma sin_le_t5 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have := nonneg_of_deriv_nonneg (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120) (1 - x ^ 2 / 2 + x ^ 4 / 24) x := by
        have h := ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)
        have hv : 1 - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120 =
            1 - x ^ 2 / 2 + x ^ 4 / 24 := by norm_num; ring
        rw [hv] at h; exact h
      exact h1.sub (Real.hasDerivAt_sin x)) (by fun_prop)
    (by simp) (fun x hx => by linarith [cos_le_t4 hx]) ht
  linarith

lemma cos_ge_t6 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720)
          (-x + x ^ 3 / 6 - x ^ 5 / 120) x := by
        have := ((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)
        convert this using 1; ring
      convert (Real.hasDerivAt_cos x).sub h1 using 1; ring) (by fun_prop)
    (by simp) (fun x hx => by linarith [sin_le_t5 hx]) ht
  linarith

lemma sin_ge_t7 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 ≤ Real.sin t := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720) x := by
        have h := (((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)
        have hv : 1 - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120 -
            (7 : ℕ) * x ^ (7 - 1) / 5040 = 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 := by
          norm_num; ring
        rw [hv] at h; exact h
      exact (Real.hasDerivAt_sin x).sub h1) (by fun_prop)
    (by simp) (fun x hx => by linarith [cos_ge_t6 hx]) ht
  linarith

lemma cos_le_t8 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040))
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320)
          (-x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040) x := by
        have := (((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)
        convert this using 1; ring
      convert h1.sub (Real.hasDerivAt_cos x) using 1; ring) (by fun_prop)
    (by simp) (fun x hx => by linarith [sin_ge_t7 hx]) ht
  linarith

lemma sin_le_t9 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - Real.cos x)
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320) x := by
        have h := ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)
        have hv : 1 - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120 -
            (7 : ℕ) * x ^ (7 - 1) / 5040 + (9 : ℕ) * x ^ (9 - 1) / 362880 =
            1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by norm_num; ring
        rw [hv] at h; exact h
      exact h1.sub (Real.hasDerivAt_sin x)) (by fun_prop)
    (by simp) (fun x hx => by linarith [cos_le_t8 hx]) ht
  linarith

lemma cos_ge_t10 {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800 ≤ Real.cos t := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (f' := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - Real.sin x)
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 + y ^ 8 / 40320 - y ^ 10 / 3628800)
          (-x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 - x ^ 9 / 362880) x := by
        have := ((((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)
        convert this using 1; ring
      convert (Real.hasDerivAt_cos x).sub h1 using 1; ring) (by fun_prop)
    (by simp) (fun x hx => by linarith [sin_le_t9 hx]) ht
  linarith

lemma sin_ge_t11 {t : ℝ} (ht : 0 ≤ t) :
    t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - t ^ 11 / 39916800 ≤ Real.sin t := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 - x ^ 11 / 39916800))
    (f' := fun x => Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800))
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 + y ^ 9 / 362880 - y ^ 11 / 39916800)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800) x := by
        have h := (((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)
        have hv : 1 - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120 -
            (7 : ℕ) * x ^ (7 - 1) / 5040 + (9 : ℕ) * x ^ (9 - 1) / 362880 -
            (11 : ℕ) * x ^ (11 - 1) / 39916800 =
            1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 := by
          norm_num; ring
        rw [hv] at h; exact h
      exact (Real.hasDerivAt_sin x).sub h1) (by fun_prop)
    (by simp) (fun x hx => by linarith [cos_ge_t10 hx]) ht
  linarith

lemma cos_le_t12 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 +
      x ^ 9 / 362880 - x ^ 11 / 39916800))
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 +
          y ^ 8 / 40320 - y ^ 10 / 3628800 + y ^ 12 / 479001600)
          (-x + x ^ 3 / 6 - x ^ 5 / 120 + x ^ 7 / 5040 - x ^ 9 / 362880 + x ^ 11 / 39916800) x := by
        have := (((((((hasDerivAt_pow 2 x).div_const 2).const_sub 1).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub ((hasDerivAt_pow 6 x).div_const 720)).add
          ((hasDerivAt_pow 8 x).div_const 40320)).sub ((hasDerivAt_pow 10 x).div_const 3628800)).add
          ((hasDerivAt_pow 12 x).div_const 479001600)
        convert this using 1; ring
      convert h1.sub (Real.hasDerivAt_cos x) using 1; ring) (by fun_prop)
    (by simp) (fun x hx => by linarith [sin_ge_t11 hx]) ht
  linarith

lemma sin_le_t13 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 -
      t ^ 11 / 39916800 + t ^ 13 / 6227020800 := by
  have := nonneg_of_deriv_nonneg
    (f := fun x => x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - Real.sin x)
    (f' := fun x => 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - Real.cos x)
    (fun x _ => by
      have h1 : HasDerivAt (fun y : ℝ => y - y ^ 3 / 6 + y ^ 5 / 120 - y ^ 7 / 5040 +
          y ^ 9 / 362880 - y ^ 11 / 39916800 + y ^ 13 / 6227020800)
          (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
            x ^ 10 / 3628800 + x ^ 12 / 479001600) x := by
        have h := ((((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
          ((hasDerivAt_pow 5 x).div_const 120)).sub ((hasDerivAt_pow 7 x).div_const 5040)).add
          ((hasDerivAt_pow 9 x).div_const 362880)).sub ((hasDerivAt_pow 11 x).div_const 39916800)).add
          ((hasDerivAt_pow 13 x).div_const 6227020800)
        have hv : 1 - (3 : ℕ) * x ^ (3 - 1) / 6 + (5 : ℕ) * x ^ (5 - 1) / 120 -
            (7 : ℕ) * x ^ (7 - 1) / 5040 + (9 : ℕ) * x ^ (9 - 1) / 362880 -
            (11 : ℕ) * x ^ (11 - 1) / 39916800 + (13 : ℕ) * x ^ (13 - 1) / 6227020800 =
            1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
              x ^ 10 / 3628800 + x ^ 12 / 479001600 := by norm_num; ring
        rw [hv] at h; exact h
      exact h1.sub (Real.hasDerivAt_sin x)) (by fun_prop)
    (by simp) (fun x hx => by linarith [cos_le_t12 hx]) ht
  linarith

end D4LayerOptimality

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.ScalarCertCompute

@[expose] public section

open scoped Real

namespace D4LayerOptimality

/-! ### Row selection `(γ, δ)` for Section 6.2 -/

/-- Row parameters `(γ, δ)` as a function of `a ∈ (0, 1.3]` from Section 6.2. -/
noncomputable def rowGammaDelta (a : ℝ) : ℝ × ℝ :=
  if a ≤ 65 / 100 then (1, Real.sqrt (a / (65 / 100)))
  else if a ≤ 80 / 100 then (80 / 100, 1)
  else if a ≤ 95 / 100 then (48 / 100, 1)
  else if a ≤ 110 / 100 then (24 / 100, 1)
  else if a ≤ 120 / 100 then (14 / 100, 1)
  else (9 / 100, 1)

lemma rowGammaDelta_pos {a : ℝ} (ha : 0 < a) :
    0 < (rowGammaDelta a).1 ∧ 0 < (rowGammaDelta a).2 := by
  unfold rowGammaDelta
  split_ifs <;> constructor <;> positivity

/-! ### Soundness of `cosPiEnc` and `sincPiAbsEnc` -/

private lemma abs_sub_nearest_mul_FP_S (mS : ℤ) :
    let k := (mS + FP_S / 2) / FP_S
    |mS - k * FP_S| ≤ FP_S / 2 := by
  intro k
  have hS : FP_S = 1000000000000 := rfl
  have hmod := Int.mul_ediv_add_emod (mS + FP_S / 2) FP_S
  have hr0 : 0 ≤ (mS + FP_S / 2) % FP_S := Int.emod_nonneg _ (by decide)
  have hr1 : (mS + FP_S / 2) % FP_S < FP_S := Int.emod_lt_of_pos _ (by decide)
  have heq : mS - k * FP_S = (mS + FP_S / 2) % FP_S - FP_S / 2 := by
    dsimp [k]; linarith
  rw [heq, abs_le]
  omega

lemma cosPiEnc_sound (mS : ℤ) :
    fpR (cosPiEnc mS).1 ≤ Real.cos (Real.pi * fpR mS) ∧
    Real.cos (Real.pi * fpR mS) ≤ fpR (cosPiEnc mS).2 := by
  unfold cosPiEnc
  dsimp only
  set k : ℤ := (mS + FP_S / 2) / FP_S
  set rS : ℤ := |mS - k * FP_S|
  set tLo : ℤ := mulLo piLo rS
  set tHi : ℤ := mulHi piHi rS
  set err : ℤ := tHi - tLo
  have hrS0 : 0 ≤ rS := abs_nonneg _
  have hpiLo0 : (0 : ℤ) ≤ piLo := by decide
  have htLo0 : 0 ≤ tLo := mulLo_nonneg hpiLo0 hrS0
  have htLo_le : fpR tLo ≤ Real.pi * fpR rS :=
    mulLo_le.trans (mul_le_mul_of_nonneg_right piLo_lt_pi.le (fpR_nonneg hrS0))
  have htHi_ge : Real.pi * fpR rS ≤ fpR tHi :=
    (mul_le_mul_of_nonneg_right pi_lt_piHi.le (fpR_nonneg hrS0)).trans mulHi_ge
  have hlip : |Real.cos (Real.pi * fpR rS) - Real.cos (fpR tLo)| ≤ fpR err := by
    have h1 := Real.abs_cos_sub_cos_le (Real.pi * fpR rS) (fpR tLo)
    have h2 : |Real.pi * fpR rS - fpR tLo| = Real.pi * fpR rS - fpR tLo :=
      abs_of_nonneg (by linarith)
    rw [h2] at h1
    have herr : fpR err = fpR tHi - fpR tLo := fpR_sub tHi tLo
    linarith
  have hlip' := abs_le.mp hlip
  have hpolyL := cosPolyLo_le htLo0
  have hpolyH := cosPolyHi_ge htLo0
  have hcos_r : fpR (cosPolyLo tLo - err) ≤ Real.cos (Real.pi * fpR rS) ∧
      Real.cos (Real.pi * fpR rS) ≤ fpR (cosPolyHi tLo + err) := by
    rw [fpR_sub, fpR_add]
    exact ⟨by linarith, by linarith⟩
  have hshift : Real.pi * fpR mS = Real.pi * fpR (mS - k * FP_S) + (k : ℝ) * Real.pi := by
    unfold fpR
    have hSp : (FP_S : ℝ) ≠ 0 := fpS_pos.ne'
    push_cast
    field_simp [hSp]
    ring
  have hcos_abs : Real.cos (Real.pi * fpR (mS - k * FP_S)) = Real.cos (Real.pi * fpR rS) := by
    rcases le_total 0 (mS - k * FP_S) with h | h
    · have : rS = mS - k * FP_S := abs_of_nonneg h
      rw [this]
    · have : rS = -(mS - k * FP_S) := abs_of_nonpos h
      rw [this, fpR_neg, mul_neg, Real.cos_neg]
  have hcos_m : Real.cos (Real.pi * fpR mS) = (-1 : ℝ) ^ k * Real.cos (Real.pi * fpR rS) := by
    rw [hshift, Real.cos_add_int_mul_pi, hcos_abs]
  rw [hcos_m]
  by_cases hev : k % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h1 : (-1 : ℝ) ^ k = 1 := by
      have hk : k = 2 * (k / 2) := by omega
      rw [hk, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    rw [h1, one_mul]
    exact hcos_r
  · simp only [hev, ↓reduceIte, fpR_neg]
    have h1 : (-1 : ℝ) ^ k = -1 := by
      have hk : k = 2 * (k / 2) + 1 := by omega
      rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]
      norm_num
    rw [h1]
    exact ⟨by linarith [hcos_r.2], by linarith [hcos_r.1]⟩

private lemma abs_sinc_rad_sub_le (x y : ℝ) :
    |(if x = 0 then 1 else Real.sin x / x) - (if y = 0 then 1 else Real.sin y / y)| ≤ |x - y| := by
  have hrew : ∀ t : ℝ, (if t = 0 then 1 else Real.sin t / t) = sincPi (t / Real.pi) := by
    intro t
    unfold sincPi
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    by_cases ht : t = 0
    · simp [ht]
    · have htp : t / Real.pi ≠ 0 := div_ne_zero ht hpi
      rw [if_neg ht, if_neg htp, mul_div_cancel₀ t hpi]
  rw [hrew x, hrew y]
  have h := abs_sincPi_sub_le (x / Real.pi) (y / Real.pi)
  have hsub : |x / Real.pi - y / Real.pi| = |x - y| / Real.pi := by
    rw [← sub_div, abs_div, abs_of_pos Real.pi_pos]
  rw [hsub] at h
  have h1 : (Real.pi / 2) * (|x - y| / Real.pi) = |x - y| / 2 := by
    field_simp [Real.pi_ne_zero]
  rw [h1] at h
  linarith [abs_nonneg (x - y)]

lemma sincPiAbsEnc_sound (vS : ℤ) :
    0 ≤ (sincPiAbsEnc vS).1 ∧
    fpR (sincPiAbsEnc vS).1 ≤ |sincPi (fpR vS)| ∧
    |sincPi (fpR vS)| ≤ fpR (sincPiAbsEnc vS).2 := by
  unfold sincPiAbsEnc
  dsimp only
  set avS : ℤ := |vS|
  have hav0 : 0 ≤ avS := abs_nonneg _
  have hpiLo0 : (0 : ℤ) ≤ piLo := by decide
  have hsinc_even : |sincPi (fpR vS)| = |sincPi (fpR avS)| := by
    rcases le_total 0 vS with h | h
    · rw [show avS = vS from abs_of_nonneg h]
    · rw [show avS = -vS from abs_of_nonpos h, fpR_neg, sincPi_even]
  rw [hsinc_even]
  split_ifs with hle
  · -- Case `avS ≤ FP_S / 2`: `0 ≤ π * fpR avS ≤ π / 2`, so `sincPi (fpR avS) ≥ 0`
    set tLo : ℤ := mulLo piLo avS
    set tHi : ℤ := mulHi piHi avS
    set err : ℤ := tHi - tLo
    have htLo0 : 0 ≤ tLo := mulLo_nonneg hpiLo0 hav0
    have htLo_le : fpR tLo ≤ Real.pi * fpR avS :=
      mulLo_le.trans (mul_le_mul_of_nonneg_right piLo_lt_pi.le (fpR_nonneg hav0))
    have htHi_ge : Real.pi * fpR avS ≤ fpR tHi :=
      (mul_le_mul_of_nonneg_right pi_lt_piHi.le (fpR_nonneg hav0)).trans mulHi_ge
    have hnonneg : 0 ≤ sincPi (fpR avS) := by
      unfold sincPi
      by_cases h0 : fpR avS = 0
      · simp [h0]
      · rw [if_neg h0]
        have hav_le_half : fpR avS ≤ 1 / 2 := by
          unfold fpR
          have hle' : (avS : ℝ) ≤ (FP_S : ℝ) / 2 := by
            have : (2 : ℤ) * avS ≤ FP_S := by omega
            have : (2 : ℝ) * (avS : ℝ) ≤ (FP_S : ℝ) := by exact_mod_cast this
            linarith
          rw [div_le_iff₀ fpS_pos]; linarith
        have hsin0 : 0 ≤ Real.sin (Real.pi * fpR avS) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (fpR_nonneg hav0))
            (by nlinarith [Real.pi_pos])
        exact div_nonneg hsin0 (mul_nonneg Real.pi_pos.le (fpR_nonneg hav0))
    rw [abs_of_nonneg hnonneg]
    have hsinc_eq : sincPi (fpR avS) =
        if Real.pi * fpR avS = 0 then 1 else Real.sin (Real.pi * fpR avS) / (Real.pi * fpR avS) := by
      unfold sincPi
      by_cases h0 : fpR avS = 0
      · simp [h0]
      · rw [if_neg h0, if_neg (mul_ne_zero Real.pi_ne_zero h0)]
    have hlip := abs_sinc_rad_sub_le (Real.pi * fpR avS) (fpR tLo)
    rw [← hsinc_eq] at hlip
    have hdiff : |Real.pi * fpR avS - fpR tLo| ≤ fpR err := by
      rw [abs_of_nonneg (by linarith), fpR_sub]; linarith
    have hlip' := abs_le.mp (hlip.trans hdiff)
    have hpolyL := sincPolyLo_le htLo0
    have hpolyH := sincPolyHi_ge htLo0
    refine ⟨le_max_left 0 _, ?_, ?_⟩
    · rcases le_total 0 (sincPolyLo tLo - err) with hm | hm
      · rw [max_eq_right hm, fpR_sub]; linarith
      · rw [max_eq_left hm, fpR_zero]; exact hnonneg
    · rw [fpR_add]; linarith
  · -- Case `avS > FP_S / 2`: use period reduction of `|sin(π * fpR avS)| / (π * fpR avS)`
    push Not at hle
    set k : ℤ := (avS + FP_S / 2) / FP_S
    set rS : ℤ := |avS - k * FP_S|
    set tLo : ℤ := mulLo piLo rS
    set tHi : ℤ := mulHi piHi rS
    set err : ℤ := tHi - tLo
    set sLo : ℤ := max 0 (sinPolyLo tLo - err)
    set sHi : ℤ := sinPolyHi tLo + err
    have hrS0 : 0 ≤ rS := abs_nonneg _
    have hrS_le : rS ≤ FP_S / 2 := abs_sub_nearest_mul_FP_S avS
    have htLo0 : 0 ≤ tLo := mulLo_nonneg hpiLo0 hrS0
    have htLo_le : fpR tLo ≤ Real.pi * fpR rS :=
      mulLo_le.trans (mul_le_mul_of_nonneg_right piLo_lt_pi.le (fpR_nonneg hrS0))
    have htHi_ge : Real.pi * fpR rS ≤ fpR tHi :=
      (mul_le_mul_of_nonneg_right pi_lt_piHi.le (fpR_nonneg hrS0)).trans mulHi_ge
    have hsin_nonneg : 0 ≤ Real.sin (Real.pi * fpR rS) := by
      have hr_half : fpR rS ≤ 1 / 2 := by
        unfold fpR
        have : (2 : ℤ) * rS ≤ FP_S := by omega
        have : (2 : ℝ) * (rS : ℝ) ≤ (FP_S : ℝ) := by exact_mod_cast this
        rw [div_le_iff₀ fpS_pos]; linarith
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (fpR_nonneg hrS0))
        (by nlinarith [Real.pi_pos])
    have hsin_eq : |Real.sin (Real.pi * fpR avS)| = Real.sin (Real.pi * fpR rS) := by
      have hshift : Real.pi * fpR avS = Real.pi * fpR (avS - k * FP_S) + (k : ℝ) * Real.pi := by
        unfold fpR
        have hSp : (FP_S : ℝ) ≠ 0 := fpS_pos.ne'
        push_cast; field_simp [hSp]; ring
      rw [hshift, Real.sin_add_int_mul_pi, abs_mul]
      have h1 : |(-1 : ℝ) ^ k| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      rw [h1, one_mul]
      rcases le_total 0 (avS - k * FP_S) with h | h
      · rw [show rS = avS - k * FP_S from abs_of_nonneg h] at hsin_nonneg ⊢
        exact abs_of_nonneg hsin_nonneg
      · rw [show rS = -(avS - k * FP_S) from abs_of_nonpos h] at hsin_nonneg ⊢
        rw [fpR_neg, mul_neg, Real.sin_neg] at hsin_nonneg ⊢
        rw [abs_of_nonpos (by linarith)]
    have hlip : |Real.sin (Real.pi * fpR rS) - Real.sin (fpR tLo)| ≤ fpR err := by
      have h1 := Real.abs_sin_sub_sin_le (Real.pi * fpR rS) (fpR tLo)
      have h2 : |Real.pi * fpR rS - fpR tLo| = Real.pi * fpR rS - fpR tLo :=
        abs_of_nonneg (by linarith)
      rw [h2] at h1
      rw [fpR_sub]; linarith
    have hlip' := abs_le.mp hlip
    have hpolyL := sinPolyLo_le htLo0
    have hpolyH := sinPolyHi_ge htLo0
    have hsLo_le : fpR sLo ≤ Real.sin (Real.pi * fpR rS) := by
      dsimp [sLo]
      rcases le_total 0 (sinPolyLo tLo - err) with hm | hm
      · rw [max_eq_right hm, fpR_sub]; linarith
      · rw [max_eq_left hm, fpR_zero]; exact hsin_nonneg
    have hsHi_ge : Real.sin (Real.pi * fpR rS) ≤ fpR sHi := by
      dsimp [sHi]; rw [fpR_add]; linarith
    have hav_pos : 0 < fpR avS := by
      unfold fpR; exact div_pos (by exact_mod_cast (show (0 : ℤ) < avS by omega)) fpS_pos
    have hdenLo_pos : 0 < mulLo piLo avS := by
      unfold mulLo
      have h1 : 1 * FP_S ≤ piLo * avS := by
        have hpi : (3 * FP_S : ℤ) ≤ piLo := by decide
        have hav1 : FP_S / 2 < avS := hle
        have hS : (1000000000000 : ℤ) = FP_S := rfl
        nlinarith
      have h2 : (1 : ℤ) ≤ (piLo * avS) / FP_S := (Int.le_ediv_iff_mul_le (by decide)).mpr h1
      omega
    have hdenHi_pos : 0 < mulHi piHi avS := by
      have h1 : fpR (mulLo piLo avS) ≤ fpR (mulHi piHi avS) :=
        mulLo_le.trans ((mul_le_mul_of_nonneg_right (by linarith [piLo_lt_pi, pi_lt_piHi]) (fpR_nonneg hav0)).trans mulHi_ge)
      have h2 : 0 < fpR (mulLo piLo avS) := div_pos (by exact_mod_cast hdenLo_pos) fpS_pos
      have h3 : 0 < fpR (mulHi piHi avS) := lt_of_lt_of_le h2 h1
      unfold fpR at h3
      have h4 : (0 : ℝ) < (mulHi piHi avS : ℝ) := (div_pos_iff_of_pos_right fpS_pos).mp h3
      exact_mod_cast h4
    have hdenLo_le : fpR (mulLo piLo avS) ≤ Real.pi * fpR avS :=
      mulLo_le.trans (mul_le_mul_of_nonneg_right piLo_lt_pi.le (fpR_nonneg hav0))
    have hdenHi_ge : Real.pi * fpR avS ≤ fpR (mulHi piHi avS) :=
      (mul_le_mul_of_nonneg_right pi_lt_piHi.le (fpR_nonneg hav0)).trans mulHi_ge
    have hsinc_abs : |sincPi (fpR avS)| = Real.sin (Real.pi * fpR rS) / (Real.pi * fpR avS) := by
      unfold sincPi
      rw [if_neg hav_pos.ne', abs_div, abs_of_pos (mul_pos Real.pi_pos hav_pos), hsin_eq]
    rw [hsinc_abs]
    have hsLo0 : 0 ≤ sLo := le_max_left 0 _
    refine ⟨Int.ediv_nonneg (mul_nonneg hsLo0 (by decide)) hdenHi_pos.le, ?_, ?_⟩
    · exact (divLo_le hdenHi_pos).trans
        (div_le_div₀ hsin_nonneg hsLo_le (mul_pos Real.pi_pos hav_pos) hdenHi_ge)
    · have hdenLo_rpos : 0 < fpR (mulLo piLo avS) := div_pos (by exact_mod_cast hdenLo_pos) fpS_pos
      exact (div_le_div₀ (le_trans hsin_nonneg hsHi_ge) hsHi_ge hdenLo_rpos hdenLo_le).trans
        (divHi_ge hdenLo_pos)

/-! ### Monotonicity of `U_func` and `V_func` -/

lemma U_func_anti_x {a x₁ x₂ : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (hx1 : 0 < x₁) (hx12 : x₁ ≤ x₂) :
    U_func a x₂ ≤ U_func a x₁ := by
  unfold U_func
  dsimp only
  have hB0_pos : 0 < (986 / 100 : ℝ) / a := by positivity
  have hB0_sub : 0 < (986 / 100 : ℝ) / a / 4 - 3 / 2 := by
    have hdiv : (986 / 100 : ℝ) / a / 4 = (986 / 100 : ℝ) / (4 * a) := by ring
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / (4 * a) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hx2 : 0 < x₂ := lt_of_lt_of_le hx1 hx12
  have hxsq : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith
  have hpref : (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x₂ ^ 2) ≤
      (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x₁ ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left hxsq (by positivity)
  have hb1 : 1 / (1 + a * x₂ ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)) ≤
      1 / (1 + a * x₁ ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)) := by
    have hden1 : 0 < 1 + a * x₁ ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2) := by positivity
    apply div_le_div_of_nonneg_left zero_le_one hden1
    have : a * x₁ ^ 2 ≤ a * x₂ ^ 2 := mul_le_mul_of_nonneg_left hxsq ha0.le
    linarith [div_le_div_of_nonneg_right this hB0_sub.le]
  have hb2 : Real.exp (-4 * a * x₂ ^ 2 / ((986 / 100 : ℝ) / a)) ≤
      Real.exp (-4 * a * x₁ ^ 2 / ((986 / 100 : ℝ) / a)) := by
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hB0_pos.le
    nlinarith
  have hmax : max (1 / (1 + a * x₂ ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)))
      (Real.exp (-4 * a * x₂ ^ 2 / ((986 / 100 : ℝ) / a))) ≤
      max (1 / (1 + a * x₁ ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)))
      (Real.exp (-4 * a * x₁ ^ 2 / ((986 / 100 : ℝ) / a))) := max_le_max hb1 hb2
  exact mul_le_mul hpref hmax (le_max_of_le_right (Real.exp_nonneg _)) (by positivity)

lemma U_func_anti_a {a₁ a₂ x : ℝ} (ha1 : 0 < a₁) (ha12 : a₁ ≤ a₂) (ha2 : a₂ ≤ 13 / 10)
    (hx : 0 < x) :
    U_func a₂ x ≤ U_func a₁ x := by
  unfold U_func
  dsimp only
  have ha2pos : 0 < a₂ := lt_of_lt_of_le ha1 ha12
  have hB1 : 0 < (986 / 100 : ℝ) / a₁ := by positivity
  have hB2 : 0 < (986 / 100 : ℝ) / a₂ := by positivity
  have hB12 : (986 / 100 : ℝ) / a₂ ≤ (986 / 100 : ℝ) / a₁ :=
    div_le_div_of_nonneg_left (by norm_num) ha1 ha12
  have hB2_sub : 0 < (986 / 100 : ℝ) / a₂ / 4 - 3 / 2 := by
    have hdiv : (986 / 100 : ℝ) / a₂ / 4 = (986 / 100 : ℝ) / (4 * a₂) := by ring
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / (4 * a₂) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hB1_sub : (986 / 100 : ℝ) / a₂ / 4 - 3 / 2 ≤ (986 / 100 : ℝ) / a₁ / 4 - 3 / 2 := by linarith
  have hpow : a₁ ^ ((3 : ℝ) / 2) ≤ a₂ ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow ha1.le ha12 (by norm_num)
  have hpref : (234 / 100 : ℝ) / (a₂ ^ ((3 : ℝ) / 2) * x ^ 2) ≤
      (234 / 100 : ℝ) / (a₁ ^ ((3 : ℝ) / 2) * x ^ 2) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg x)
  have hb1 : 1 / (1 + a₂ * x ^ 2 / ((986 / 100 : ℝ) / a₂ / 4 - 3 / 2)) ≤
      1 / (1 + a₁ * x ^ 2 / ((986 / 100 : ℝ) / a₁ / 4 - 3 / 2)) := by
    have hB1p : 0 < (986 / 100 : ℝ) / a₁ / 4 - 3 / 2 := by linarith
    have hden1 : 0 < 1 + a₁ * x ^ 2 / ((986 / 100 : ℝ) / a₁ / 4 - 3 / 2) := by positivity
    apply div_le_div_of_nonneg_left zero_le_one hden1
    have hnum : a₁ * x ^ 2 ≤ a₂ * x ^ 2 := mul_le_mul_of_nonneg_right ha12 (sq_nonneg x)
    have hdiv := div_le_div₀ (by positivity) hnum hB2_sub hB1_sub
    linarith
  have hb2 : Real.exp (-4 * a₂ * x ^ 2 / ((986 / 100 : ℝ) / a₂)) ≤
      Real.exp (-4 * a₁ * x ^ 2 / ((986 / 100 : ℝ) / a₁)) := by
    apply Real.exp_le_exp.mpr
    have heq : ∀ a : ℝ, 0 < a → -4 * a * x ^ 2 / ((986 / 100 : ℝ) / a) = -(4 / (986 / 100 : ℝ)) * a ^ 2 * x ^ 2 := by
      intro a ha; field_simp [ha.ne']
    rw [heq a₁ ha1, heq a₂ ha2pos]
    have : a₁ ^ 2 ≤ a₂ ^ 2 := by nlinarith
    nlinarith [sq_nonneg x]
  exact mul_le_mul hpref (max_le_max hb1 hb2) (le_max_of_le_right (Real.exp_nonneg _)) (by positivity)

lemma U_func_rescale_row0 {a x : ℝ} (ha0 : 0 < a) (ha65 : a ≤ 65 / 100) (hx : 0 < x) :
    U_func (65 / 100) (Real.sqrt (a / (65 / 100)) * x) ≤ U_func a x := by
  set u := Real.sqrt (a / (65 / 100)) * x
  have hu2 : (65 / 100 : ℝ) * u ^ 2 = a * x ^ 2 := by
    dsimp [u]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  unfold U_func
  dsimp only
  have hpow : a ^ ((3 : ℝ) / 2) * x ^ 2 ≤ (65 / 100 : ℝ) ^ ((3 : ℝ) / 2) * u ^ 2 := by
    have ha_split : a ^ ((3 : ℝ) / 2) = a ^ ((1 : ℝ) / 2) * a := by
      rw [← Real.rpow_add_one ha0.ne']; norm_num
    have h65_split : (65 / 100 : ℝ) ^ ((3 : ℝ) / 2) = (65 / 100 : ℝ) ^ ((1 : ℝ) / 2) * (65 / 100 : ℝ) := by
      rw [← Real.rpow_add_one (by norm_num)]; norm_num
    rw [ha_split, h65_split, mul_assoc, mul_assoc, hu2]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha0.le ha65 (by norm_num)) (by positivity)
  have hpref : (234 / 100 : ℝ) / ((65 / 100 : ℝ) ^ ((3 : ℝ) / 2) * u ^ 2) ≤
      (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
  have hB_le : (986 / 100 : ℝ) / (65 / 100) ≤ (986 / 100 : ℝ) / a :=
    div_le_div_of_nonneg_left (by norm_num) ha0 ha65
  have hB65_sub : 0 < (986 / 100 : ℝ) / (65 / 100) / 4 - 3 / 2 := by norm_num
  have hb1 : 1 / (1 + (65 / 100 : ℝ) * u ^ 2 / ((986 / 100 : ℝ) / (65 / 100) / 4 - 3 / 2)) ≤
      1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)) := by
    rw [hu2]
    have hden1 : 0 < 1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2) := by
      have : 0 < (986 / 100 : ℝ) / a / 4 - 3 / 2 := by linarith
      positivity
    apply div_le_div_of_nonneg_left zero_le_one hden1
    have hB_le' : (986 / 100 : ℝ) / (65 / 100) / 4 - 3 / 2 ≤ (986 / 100 : ℝ) / a / 4 - 3 / 2 := by linarith
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ a * x ^ 2) hB65_sub hB_le'
    linarith
  have hb2 : Real.exp (-4 * (65 / 100 : ℝ) * u ^ 2 / ((986 / 100 : ℝ) / (65 / 100))) ≤
      Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a)) := by
    apply Real.exp_le_exp.mpr
    have h1 : -4 * (65 / 100 : ℝ) * u ^ 2 / ((986 / 100 : ℝ) / (65 / 100)) =
        -(4 * (a * x ^ 2)) / ((986 / 100 : ℝ) / (65 / 100)) := by rw [← hu2]; ring
    have h2 : -4 * a * x ^ 2 / ((986 / 100 : ℝ) / a) =
        -(4 * (a * x ^ 2)) / ((986 / 100 : ℝ) / a) := by ring
    rw [h1, h2, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hB_le
  exact mul_le_mul hpref (max_le_max hb1 hb2) (le_max_of_le_right (Real.exp_nonneg _)) (by positivity)

lemma V_func_anti {a₁ a₂ x₁ x₂ : ℝ} (ha1 : 0 < a₁) (ha12 : a₁ ≤ a₂) (ha2 : a₂ ≤ 13 / 10)
    (hx1 : 0 ≤ x₁) (hx12 : x₁ ≤ x₂) :
    V_func a₂ x₂ ≤ V_func a₁ x₁ := by
  unfold V_func
  dsimp only
  have ha2pos : 0 < a₂ := lt_of_lt_of_le ha1 ha12
  have hB12 : (986 / 100 : ℝ) / a₂ ≤ (986 / 100 : ℝ) / a₁ :=
    div_le_div_of_nonneg_left (by norm_num) ha1 ha12
  have hB2_sub : 0 < (986 / 100 : ℝ) / a₂ - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / a₂ := by rw [lt_div_iff₀ ha2pos]; linarith
    linarith
  have hB1_sub : 0 < (986 / 100 : ℝ) / a₁ - 3 / 2 := by linarith
  have hpow : a₁ ^ ((3 : ℝ) / 2) ≤ a₂ ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow ha1.le ha12 (by norm_num)
  have hax : a₁ * x₁ ^ 2 ≤ a₂ * x₂ ^ 2 := by
    have hxsq : x₁ ^ 2 ≤ x₂ ^ 2 := by nlinarith
    exact mul_le_mul ha12 hxsq (sq_nonneg x₁) ha2pos.le
  have hfrac : a₁ * x₁ ^ 2 / ((986 / 100 : ℝ) / a₁ - 3 / 2) ≤
      a₂ * x₂ ^ 2 / ((986 / 100 : ℝ) / a₂ - 3 / 2) :=
    div_le_div₀ (by positivity) hax hB2_sub (by linarith)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact mul_le_mul hpow (by linarith) (by positivity) (by positivity)

lemma V_func_nonneg {a x : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) : 0 ≤ V_func a x := by
  unfold V_func
  dsimp only
  have hB : 0 < (986 / 100 : ℝ) / a - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / a := by rw [lt_div_iff₀ ha0]; linarith
    linarith
  positivity

/-! ### Helper: combining `2 G < U` and `exp(-α u²) < G` into (12) -/

private lemma combine_strong_to_12 {V U G E x : ℝ} (hV : 0 ≤ V)
    (h1 : 2 * G < U) (h2 : E < G) :
    E < V * sincPi x ^ 2 + U * Real.sin (Real.pi * x / 2) ^ 2 + G * Real.cos (Real.pi * x) := by
  have htrig : 2 * Real.sin (Real.pi * x / 2) ^ 2 + Real.cos (Real.pi * x) = 1 := by
    have := Real.cos_two_mul (Real.pi * x / 2)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
    have harg : 2 * (Real.pi * x / 2) = Real.pi * x := by ring
    rw [harg] at this
    linarith
  have hsin2 : 0 ≤ Real.sin (Real.pi * x / 2) ^ 2 := sq_nonneg _
  have hVterm : 0 ≤ V * sincPi x ^ 2 := mul_nonneg hV (sq_nonneg _)
  have hUterm : 2 * G * Real.sin (Real.pi * x / 2) ^ 2 ≤ U * Real.sin (Real.pi * x / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right h1.le hsin2
  have hsum : 2 * G * Real.sin (Real.pi * x / 2) ^ 2 + G * Real.cos (Real.pi * x) = G := by
    calc 2 * G * Real.sin (Real.pi * x / 2) ^ 2 + G * Real.cos (Real.pi * x)
        = G * (2 * Real.sin (Real.pi * x / 2) ^ 2 + Real.cos (Real.pi * x)) := by ring
      _ = G * 1 := by rw [htrig]
      _ = G := mul_one G
  linarith

/-! ### Tail `u ≥ 4` for all 6 rows -/

private lemma exp_tail_four {u : ℝ} (hu : 4 ≤ u) :
    u ^ 4 * Real.exp (-(65 / 100 : ℝ) * u ^ 2) < 126 / 10000 := by
  -- First show `u^4 * exp(-0.65 u^2) ≤ 4^4 * exp(-0.65 * 16)` since `0.65 * u^2 - 4 log u` increases on `[4, ∞)`!
  -- Even simpler: `u^4 * exp(-0.65 u^2) = u^4 * exp(-0.15 u^2) * exp(-0.5 u^2)`.
  -- For `t = 0.15 u^2 ≥ 2.4`, `exp(t) ≥ t^2 / 2` so `u^4 * exp(-0.15 u^2) ≤ 2 / 0.15^2 < 90`!
  -- Wait: `exp(0.5 * 16) = exp(8) > 2980`, `90 / 2980 = 0.030` (not quite `< 0.0126`).
  -- Use `0.65 = 0.10 + 0.55`: `exp(0.10 u^2) ≥ (0.10 u^2)^2 / 2`, still `200 / exp(8.8) ≈ 0.03`.
  -- Better: `exp(0.65 u^2) = exp(0.65 (u^2 - 16)) * exp(10.4)`.
  -- For `u ≥ 4`, `u^4 / 4^4 = (1 + (u^2 - 16)/16)^2 ≤ exp((u^2 - 16)/8) ≤ exp(0.65 (u^2 - 16))`!
  -- Because `1 + w ≤ exp(w)` gives `(1 + w)^2 ≤ exp(2w)` and `2/16 = 0.125 ≤ 0.65`!!
  -- AND `exp(10.4) = (exp(1.04))^10 ≥ (1 + 1.04 + 1.04^2/2 + 1.04^3/6)^10 ≥ (2.768)^10 > 26000`!
  -- Then `256 / 26000 < 0.01 < 0.0126`!!
  have hu2 : 16 ≤ u ^ 2 := by nlinarith
  have h1 : (u / 4) ^ 4 ≤ Real.exp ((65 / 100 : ℝ) * (u ^ 2 - 16)) := by
    have hw : (u / 4) ^ 2 = 1 + (u ^ 2 - 16) / 16 := by ring
    have he1 : 1 + (u ^ 2 - 16) / 16 ≤ Real.exp ((u ^ 2 - 16) / 16) := by
      linarith [Real.add_one_le_exp ((u ^ 2 - 16) / 16)]
    have he2 : (u / 4) ^ 4 ≤ Real.exp (2 * ((u ^ 2 - 16) / 16)) := by
      rw [show (u / 4) ^ 4 = ((u / 4) ^ 2) ^ 2 by ring, hw,
        show (2 : ℝ) * ((u ^ 2 - 16) / 16) = (2 : ℕ) * ((u ^ 2 - 16) / 16) by norm_num,
        Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by linarith) he1 2
    exact he2.trans (Real.exp_le_exp.mpr (by linarith))
  have hexp104 : (275 / 100 : ℝ) ≤ Real.exp (104 / 100) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 104 / 100) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp10 : (24000 : ℝ) ≤ Real.exp ((65 / 100 : ℝ) * 16) := by
    have h10 : (24000 : ℝ) ≤ (275 / 100 : ℝ) ^ 10 := by norm_num
    have hpow : (275 / 100 : ℝ) ^ 10 ≤ Real.exp (104 / 100) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hexp104 10
    rw [← Real.exp_natCast_mul] at hpow
    have harg : ((10 : ℕ) : ℝ) * (104 / 100 : ℝ) = (65 / 100 : ℝ) * 16 := by norm_num
    rw [harg] at hpow
    linarith
  have hprod : u ^ 4 ≤ (256 / 24000 : ℝ) * Real.exp ((65 / 100 : ℝ) * u ^ 2) := by
    have hsplit : Real.exp ((65 / 100 : ℝ) * u ^ 2) =
        Real.exp ((65 / 100 : ℝ) * (u ^ 2 - 16)) * Real.exp ((65 / 100 : ℝ) * 16) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hu4 : u ^ 4 = 256 * (u / 4) ^ 4 := by ring
    rw [hu4]
    have hpos : 0 ≤ Real.exp ((65 / 100 : ℝ) * (u ^ 2 - 16)) := Real.exp_nonneg _
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(65 / 100 : ℝ) * u ^ 2))
  have hcancel : Real.exp ((65 / 100 : ℝ) * u ^ 2) * Real.exp (-(65 / 100 : ℝ) * u ^ 2) = 1 := by
    rw [← Real.exp_add]; norm_num
  have hle : u ^ 4 * Real.exp (-(65 / 100 : ℝ) * u ^ 2) ≤ 256 / 24000 := by
    calc u ^ 4 * Real.exp (-(65 / 100 : ℝ) * u ^ 2)
        ≤ (256 / 24000 : ℝ) * Real.exp ((65 / 100 : ℝ) * u ^ 2) * Real.exp (-(65 / 100 : ℝ) * u ^ 2) := hmul
      _ = (256 / 24000 : ℝ) * (Real.exp ((65 / 100 : ℝ) * u ^ 2) * Real.exp (-(65 / 100 : ℝ) * u ^ 2)) := by ring
      _ = 256 / 24000 := by rw [hcancel, mul_one]
  linarith

private lemma tail_U_gt_two_G {β γ u : ℝ} (hβ0 : 0 < β) (hβ13 : β ≤ 13 / 10)
    (hγ0 : 0 < γ) (hu : 4 ≤ u)
    (hcheck : (2 * (171 / 100 : ℝ) * γ) * (β ^ ((3 : ℝ) / 2) * (1 / 16 + β / ((986 / 100 : ℝ) / (4 * β) - 3 / 2))) < 234 / 100) :
    2 * G_aux γ 1 u < U_func β u := by
  have hu0 : 0 < u := by linarith
  have hu4 : 0 < u ^ 4 := by positivity
  have hP := (Pmix_tail_bounds hu).2
  have hG : 2 * G_aux γ 1 u ≤ (2 * (171 / 100 : ℝ) * γ) / u ^ 4 := by
    unfold G_aux; rw [one_mul]
    have := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2 * γ)
    linarith [show 2 * γ * ((171 / 100 : ℝ) / u ^ 4) = (2 * (171 / 100 : ℝ) * γ) / u ^ 4 by ring]
  have hB_eq : (986 / 100 : ℝ) / β / 4 - 3 / 2 = (986 / 100 : ℝ) / (4 * β) - 3 / 2 := by ring
  have hB_sub : 0 < (986 / 100 : ℝ) / β / 4 - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / (4 * β) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hB_sub4 : 0 < (986 / 100 : ℝ) / (4 * β) - 3 / 2 := by rw [← hB_eq]; exact hB_sub
  have hU_ge : (234 / 100 : ℝ) / (β ^ ((3 : ℝ) / 2) * (1 / 16 + β / ((986 / 100 : ℝ) / (4 * β) - 3 / 2))) / u ^ 4 ≤ U_func β u := by
    unfold U_func
    dsimp only
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
    have hden_pos : 0 < β ^ ((3 : ℝ) / 2) * u ^ 2 * (1 + β * u ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)) := by
      positivity
    rw [div_mul_div_comm, mul_one, div_div, ← hB_eq]
    apply div_le_div_of_nonneg_left (by norm_num) hden_pos
    have hu2_ge : (16 : ℝ) ≤ u ^ 2 := by nlinarith
    have hinv : 1 / u ^ 2 ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hu2_ge
    have heq1 : β ^ ((3 : ℝ) / 2) * u ^ 2 * (1 + β * u ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)) =
        β ^ ((3 : ℝ) / 2) * (1 / u ^ 2 + β / ((986 / 100 : ℝ) / β / 4 - 3 / 2)) * u ^ 4 := by
      field_simp [hu0.ne']
    rw [heq1]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hu4.le
  have hstrict : (2 * (171 / 100 : ℝ) * γ) / u ^ 4 <
      (234 / 100 : ℝ) / (β ^ ((3 : ℝ) / 2) * (1 / 16 + β / ((986 / 100 : ℝ) / (4 * β) - 3 / 2))) / u ^ 4 := by
    apply div_lt_div_of_pos_right _ hu4
    have hden_tail : 0 < β ^ ((3 : ℝ) / 2) * (1 / 16 + β / ((986 / 100 : ℝ) / (4 * β) - 3 / 2)) := by positivity
    rw [lt_div_iff₀ hden_tail]
    exact hcheck
  linarith

private lemma tail_E_lt_G {α γ u : ℝ} (hα : 65 / 100 ≤ α) (hγ : 9 / 100 ≤ γ) (hu : 4 ≤ u) :
    Real.exp (-α * u ^ 2) < G_aux γ 1 u := by
  have hu4 : 0 < u ^ 4 := by positivity
  have hP := (Pmix_tail_bounds hu).1
  have hG : (126 / 10000 : ℝ) / u ^ 4 ≤ G_aux γ 1 u := by
    unfold G_aux; rw [one_mul]
    have h1 : (14 / 100 : ℝ) * (9 / 100 : ℝ) ≤ γ * (14 / 100 : ℝ) := by nlinarith
    have h2 : γ * ((14 / 100 : ℝ) / u ^ 4) ≤ γ * Pmix u :=
      mul_le_mul_of_nonneg_left hP (by linarith)
    have h3 : (126 / 10000 : ℝ) / u ^ 4 = (14 / 100 : ℝ) * (9 / 100 : ℝ) / u ^ 4 := by norm_num
    have h4 : γ * ((14 / 100 : ℝ) / u ^ 4) = γ * (14 / 100 : ℝ) / u ^ 4 := by ring
    rw [h3]; rw [h4] at h2
    exact le_trans (div_le_div_of_nonneg_right h1 hu4.le) h2
  have hE1 : Real.exp (-α * u ^ 2) ≤ Real.exp (-(65 / 100 : ℝ) * u ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg u])
  have hE2 : Real.exp (-(65 / 100 : ℝ) * u ^ 2) < (126 / 10000 : ℝ) / u ^ 4 := by
    rw [lt_div_iff₀ hu4]
    linarith [exp_tail_four hu]
  linarith

/-! ### Soundness of `checkRowInterval row i = true` on `[l, r] ⊆ [0, 4]` -/

private lemma rowParams_sqrt_le (row : Fin 6) :
    let (_, β100, _, sqB) := rowParams row
    Real.sqrt ((β100 : ℝ) / 100) ≤ fpR sqB := by
  fin_cases row <;>
  · simp only [rowParams, fpR, FP_S]
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

private lemma rpow_three_halves_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]
  by_cases h0 : x = 0
  · subst h0; simp
  · rw [← Real.rpow_one_add' hx (by norm_num)]; norm_num

private lemma ULo_sound_aux {β u : ℝ} {βS sqB rS : ℤ}
    (hβ_pos : 0 < β) (hβ_13 : β ≤ 13 / 10) (hu_pos : 0 < u) (hur : u ≤ fpR rS)
    (hrS_pos : 0 < rS) (hβS_eq : fpR βS = β) (hsqB : Real.sqrt β ≤ fpR sqB)
    (hβS_even : 2 ∣ (3 * βS)) (hdenomU_pos : 0 < 2465000000000 - (3 * βS) / 2) :
    let β32Hi := mulHi βS sqB
    let r2H := mulHi rS rS
    let β2H := mulHi βS βS
    let denomU_inner := 2465000000000 - (3 * βS) / 2
    let uArg1Hi := divHi (mulHi β2H r2H) denomU_inner
    let branch1Lo := divLo FP_S (FP_S + uArg1Hi)
    let uArg2Hi := divHi (4 * mulHi β2H r2H) 9860000000000
    let branch2Lo := expNegLo uArg2Hi
    let uMaxLo := max branch1Lo branch2Lo
    let uDenHi := mulHi β32Hi r2H
    fpR (divLo (mulLo 2340000000000 uMaxLo) uDenHi) ≤ U_func β u := by
  dsimp only
  refine le_trans ?_ (U_func_anti_x hβ_pos hβ_13 hu_pos hur)
  unfold U_func; dsimp only
  have hr_pos : 0 < fpR rS := div_pos (by exact_mod_cast hrS_pos) fpS_pos
  have hβ32_ge : β ^ ((3 : ℝ) / 2) ≤ fpR (mulHi βS sqB) := by
    rw [rpow_three_halves_eq_mul_sqrt hβ_pos.le]
    exact (mul_le_mul_of_nonneg_left hsqB hβ_pos.le).trans (by rw [← hβS_eq]; exact mulHi_ge)
  have hr2H_ge : (fpR rS) ^ 2 ≤ fpR (mulHi rS rS) := by rw [sq]; exact mulHi_ge
  have hβ2H_ge : β ^ 2 ≤ fpR (mulHi βS βS) := by rw [sq, ← hβS_eq]; exact mulHi_ge
  have hdenomU_eq : fpR (2465000000000 - (3 * βS) / 2) = (2465 / 1000 : ℝ) - (3 / 2 : ℝ) * β := by
    rcases hβS_even with ⟨q, hq⟩
    have hqdiv : (3 * βS) / 2 = q := by omega
    unfold fpR; rw [hqdiv]
    have hqr : 3 * (βS : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    have hSp : (FP_S : ℝ) ≠ 0 := fpS_pos.ne'
    have hSval : (FP_S : ℝ) = 1000000000000 := by norm_num [FP_S]
    have hβS' : (βS : ℝ) = β * (FP_S : ℝ) := by rw [← hβS_eq]; unfold fpR; field_simp [hSp]
    push_cast; field_simp [hSp]; linarith
  have huDen_ge : β ^ ((3 : ℝ) / 2) * (fpR rS) ^ 2 ≤ fpR (mulHi (mulHi βS sqB) (mulHi rS rS)) :=
    (mul_le_mul hβ32_ge hr2H_ge (sq_nonneg _) (le_trans (by positivity) hβ32_ge)).trans mulHi_ge
  have huDen_pos : 0 < mulHi (mulHi βS sqB) (mulHi rS rS) := by
    have h1 : 0 < β ^ ((3 : ℝ) / 2) * (fpR rS) ^ 2 := by positivity
    have h3 : 0 < fpR (mulHi (mulHi βS sqB) (mulHi rS rS)) := lt_of_lt_of_le h1 huDen_ge
    unfold fpR at h3
    have h4 : (0 : ℝ) < (mulHi (mulHi βS sqB) (mulHi rS rS) : ℝ) := (div_pos_iff_of_pos_right fpS_pos).mp h3
    exact_mod_cast h4
  have hB4_pos : 0 < (986 / 100 : ℝ) / β / 4 - 3 / 2 := by
    have hdiv : (986 / 100 : ℝ) / β / 4 = (986 / 100 : ℝ) / (4 * β) := by ring
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / (4 * β) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have huArg1_ge : β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2) ≤
      fpR (divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)) := by
    have hrew : β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2) =
        (β ^ 2 * (fpR rS) ^ 2) / ((2465 / 1000 : ℝ) - (3 / 2 : ℝ) * β) := by
      have h1 : (986 / 100 : ℝ) / β / 4 - 3 / 2 = ((2465 / 1000 : ℝ) - (3 / 2 : ℝ) * β) / β := by
        field_simp [hβ_pos.ne']; ring
      rw [h1, div_div_eq_mul_div]; ring
    rw [hrew, ← hdenomU_eq]
    have hnum : β ^ 2 * (fpR rS) ^ 2 ≤ fpR (mulHi (mulHi βS βS) (mulHi rS rS)) :=
      (mul_le_mul hβ2H_ge hr2H_ge (sq_nonneg _) (le_trans (sq_nonneg _) hβ2H_ge)).trans mulHi_ge
    exact (div_le_div_of_nonneg_right hnum (fpR_nonneg hdenomU_pos.le)).trans (divHi_ge hdenomU_pos)
  have hbr1_pos : 0 < FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2) := by
    have h1 : 0 ≤ fpR (divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)) :=
      le_trans (by positivity) huArg1_ge
    have h2r : (0 : ℝ) ≤ (divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2) : ℝ) := by
      unfold fpR at h1
      have := mul_nonneg h1 fpS_pos.le
      rwa [div_mul_cancel₀ _ fpS_pos.ne'] at this
    have h2 : 0 ≤ divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2) := by exact_mod_cast h2r
    have hSpos : (0 : ℤ) < FP_S := by norm_num [FP_S]
    exact add_pos_of_pos_of_nonneg hSpos h2
  have hbr1_le : fpR (divLo FP_S (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2))) ≤
      1 / (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)) := by
    have h1 := divLo_le (a := FP_S) hbr1_pos
    rw [fpR_scale, fpR_add, fpR_scale] at h1
    exact h1.trans (div_le_div_of_nonneg_left zero_le_one
      (add_pos zero_lt_one (div_pos (mul_pos hβ_pos (sq_pos_of_pos hr_pos)) hB4_pos)) (by linarith))
  have huArg2_ge : 4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β) ≤
      fpR (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000) := by
    have hrew : 4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β) =
        (4 * (β ^ 2 * (fpR rS) ^ 2)) / (986 / 100 : ℝ) := by field_simp [hβ_pos.ne']
    rw [hrew]
    have hnum : 4 * (β ^ 2 * (fpR rS) ^ 2) ≤ fpR (4 * mulHi (mulHi βS βS) (mulHi rS rS)) := by
      have h1 : β ^ 2 * (fpR rS) ^ 2 ≤ fpR (mulHi (mulHi βS βS) (mulHi rS rS)) :=
        (mul_le_mul hβ2H_ge hr2H_ge (sq_nonneg _) (le_trans (sq_nonneg _) hβ2H_ge)).trans mulHi_ge
      have h2 : fpR (4 * mulHi (mulHi βS βS) (mulHi rS rS)) = 4 * fpR (mulHi (mulHi βS βS) (mulHi rS rS)) := by
        unfold fpR; push_cast; ring
      linarith
    have hden_eq : fpR 9860000000000 = (986 / 100 : ℝ) := by norm_num [fpR, FP_S]
    have h986pos : (0 : ℤ) < 9860000000000 := by norm_num
    rw [← hden_eq]
    exact (div_le_div_of_nonneg_right hnum (by rw [hden_eq]; norm_num)).trans (divHi_ge h986pos)
  have hbr2_le : fpR (expNegLo (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000)) ≤
      Real.exp (-4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β)) := by
    have hneg : -4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β) = -(4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β)) := by ring
    rw [hneg]
    exact expNegLo_le huArg2_ge
  have hmax_le : fpR (max (divLo FP_S (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)))
      (expNegLo (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000))) ≤
      max (1 / (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)))
          (Real.exp (-4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β))) := by
    rcases le_total (divLo FP_S (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)))
        (expNegLo (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000)) with h | h
    · rw [max_eq_right h]; exact hbr2_le.trans (le_max_right _ _)
    · rw [max_eq_left h]; exact hbr1_le.trans (le_max_left _ _)
  have hnum_le : fpR (mulLo 2340000000000 (max (divLo FP_S (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)))
      (expNegLo (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000)))) ≤
      (234 / 100 : ℝ) * max (1 / (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)))
          (Real.exp (-4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β))) := by
    have h234 : fpR 2340000000000 = 234 / 100 := by norm_num [fpR, FP_S]
    exact mulLo_le.trans (by rw [h234]; exact mul_le_mul_of_nonneg_left hmax_le (by norm_num))
  have hRHS_nn : 0 ≤ (234 / 100 : ℝ) * max (1 / (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)))
      (Real.exp (-4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β))) :=
    mul_nonneg (by norm_num) (le_max_of_le_right (Real.exp_nonneg _))
  have hDen_pos : 0 < β ^ ((3 : ℝ) / 2) * (fpR rS) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hβ_pos _) (sq_pos_of_pos hr_pos)
  calc fpR (divLo (mulLo 2340000000000 (max (divLo FP_S (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)))
          (expNegLo (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000)))) (mulHi (mulHi βS sqB) (mulHi rS rS)))
      ≤ fpR (mulLo 2340000000000 (max (divLo FP_S (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (2465000000000 - (3 * βS) / 2)))
          (expNegLo (divHi (4 * mulHi (mulHi βS βS) (mulHi rS rS)) 9860000000000)))) / fpR (mulHi (mulHi βS sqB) (mulHi rS rS)) :=
        divLo_le huDen_pos
    _ ≤ ((234 / 100 : ℝ) * max (1 / (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β / 4 - 3 / 2)))
          (Real.exp (-4 * β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β)))) / (β ^ ((3 : ℝ) / 2) * (fpR rS) ^ 2) :=
        div_le_div₀ hRHS_nn hnum_le hDen_pos huDen_ge
    _ = _ := by ring

private lemma EHi_sound_aux {α u : ℝ} {αS lS : ℤ}
    (hα_pos : 0 < α) (hlS0 : 0 ≤ lS) (hlu : fpR lS ≤ u) (hαS_eq : fpR αS = α) (hαS0 : 0 ≤ αS) :
    Real.exp (-α * u ^ 2) ≤ fpR (expNegHi (mulLo αS (mulLo lS lS))) := by
  have hl2_le : fpR (mulLo lS lS) ≤ (fpR lS) ^ 2 := by rw [sq]; exact mulLo_le
  have hl2_nonneg : 0 ≤ mulLo lS lS := mulLo_nonneg hlS0 hlS0
  have harg_le : fpR (mulLo αS (mulLo lS lS)) ≤ α * u ^ 2 := by
    have h1 : fpR (mulLo αS (mulLo lS lS)) ≤ α * (fpR lS) ^ 2 :=
      mulLo_le.trans (by rw [hαS_eq]; exact mul_le_mul_of_nonneg_left hl2_le hα_pos.le)
    have h2 : (fpR lS) ^ 2 ≤ u ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (fpR_nonneg hlS0) hlu
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hα_pos.le)
  rw [show -α * u ^ 2 = -(α * u ^ 2) by ring]
  exact expNegHi_ge (mulLo_nonneg hαS0 hl2_nonneg) harg_le

private lemma VLo_sound_aux {β u : ℝ} {βS sqB rS : ℤ}
    (hβ_pos : 0 < β) (hβ_13 : β ≤ 13 / 10) (hu_pos : 0 < u) (hur : u ≤ fpR rS) (hrS_pos : 0 < rS)
    (hβS_eq : fpR βS = β) (hsqB : Real.sqrt β ≤ fpR sqB) (hβS_ev : 2 ∣ 3 * βS)
    (hdenomV_pos : 0 < 9860000000000 - (3 * βS) / 2) :
    let vDenHi := mulHi (mulHi βS sqB) (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2))
    0 ≤ divLo 5500000000000 vDenHi ∧ fpR (divLo 5500000000000 vDenHi) ≤ V_func β u := by
  dsimp only
  have hβ32_ge : β ^ ((3 : ℝ) / 2) ≤ fpR (mulHi βS sqB) := by
    rw [rpow_three_halves_eq_mul_sqrt hβ_pos.le]
    exact (mul_le_mul_of_nonneg_left hsqB hβ_pos.le).trans (by rw [← hβS_eq]; exact mulHi_ge)
  have hr2H_ge : (fpR rS) ^ 2 ≤ fpR (mulHi rS rS) := by rw [sq]; exact mulHi_ge
  have hβ2H_ge : β ^ 2 ≤ fpR (mulHi βS βS) := by rw [sq, ← hβS_eq]; exact mulHi_ge
  have hdenomV_eq : fpR (9860000000000 - (3 * βS) / 2) = (986 / 100 : ℝ) - (3 / 2 : ℝ) * β := by
    rcases hβS_ev with ⟨q, hq⟩
    have hqdiv : (3 * βS) / 2 = q := by omega
    unfold fpR; rw [hqdiv]
    have hqr : 3 * (βS : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    have hSp : (FP_S : ℝ) ≠ 0 := fpS_pos.ne'
    have hSval : (FP_S : ℝ) = 1000000000000 := by norm_num [FP_S]
    have hβS' : (βS : ℝ) = β * (FP_S : ℝ) := by rw [← hβS_eq]; unfold fpR; field_simp [hSp]
    push_cast; field_simp [hSp]; linarith
  have hB_pos : 0 < (986 / 100 : ℝ) / β - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / β := by rw [lt_div_iff₀ hβ_pos]; linarith
    linarith
  have hvArg_ge : β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β - 3 / 2) ≤
      fpR (divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2)) := by
    have hrew : β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β - 3 / 2) =
        (β ^ 2 * (fpR rS) ^ 2) / ((986 / 100 : ℝ) - (3 / 2 : ℝ) * β) := by
      have h1 : (986 / 100 : ℝ) / β - 3 / 2 = ((986 / 100 : ℝ) - (3 / 2 : ℝ) * β) / β := by
        field_simp [hβ_pos.ne']
      rw [h1, div_div_eq_mul_div]; ring
    rw [hrew, ← hdenomV_eq]
    have hnum : β ^ 2 * (fpR rS) ^ 2 ≤ fpR (mulHi (mulHi βS βS) (mulHi rS rS)) :=
      (mul_le_mul hβ2H_ge hr2H_ge (sq_nonneg _) (le_trans (sq_nonneg _) hβ2H_ge)).trans mulHi_ge
    exact (div_le_div_of_nonneg_right hnum (fpR_nonneg hdenomV_pos.le)).trans (divHi_ge hdenomV_pos)
  have hr_pos : 0 < fpR rS := div_pos (by exact_mod_cast hrS_pos) fpS_pos
  have hpos_den : 0 < β ^ ((3 : ℝ) / 2) * (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β - 3 / 2)) :=
    mul_pos (Real.rpow_pos_of_pos hβ_pos _) (add_pos zero_lt_one (div_pos (mul_pos hβ_pos (sq_pos_of_pos hr_pos)) hB_pos))
  have hvDen_ge : β ^ ((3 : ℝ) / 2) * (1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β - 3 / 2)) ≤
      fpR (mulHi (mulHi βS sqB) (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2))) := by
    have h1 : 1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β - 3 / 2) ≤
        fpR (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2)) := by
      rw [fpR_add, fpR_scale]; linarith
    have h2 : 0 ≤ 1 + β * (fpR rS) ^ 2 / ((986 / 100 : ℝ) / β - 3 / 2) :=
      (add_pos zero_lt_one (div_pos (mul_pos hβ_pos (sq_pos_of_pos hr_pos)) hB_pos)).le
    exact (mul_le_mul hβ32_ge h1 h2 (le_trans (Real.rpow_nonneg hβ_pos.le _) hβ32_ge)).trans mulHi_ge
  have hvDen_pos : 0 < mulHi (mulHi βS sqB) (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2)) := by
    have h3 : 0 < fpR (mulHi (mulHi βS sqB) (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2))) :=
      lt_of_lt_of_le hpos_den hvDen_ge
    unfold fpR at h3
    have h4 : (0 : ℝ) < (mulHi (mulHi βS sqB) (FP_S + divHi (mulHi (mulHi βS βS) (mulHi rS rS)) (9860000000000 - (3 * βS) / 2)) : ℝ) :=
      (div_pos_iff_of_pos_right fpS_pos).mp h3
    exact_mod_cast h4
  refine ⟨Int.ediv_nonneg (by decide) hvDen_pos.le, ?_⟩
  refine le_trans ?_ (V_func_anti hβ_pos le_rfl hβ_13 hu_pos.le hur)
  unfold V_func; dsimp only
  have h55 : fpR 5500000000000 = 55 / 10 := by norm_num [fpR, FP_S]
  exact (divLo_le hvDen_pos).trans (by rw [h55]; exact div_le_div_of_nonneg_left (by norm_num) hpos_den hvDen_ge)

/-- Pure 8-integer combination lemma: ZERO `let`s, ZERO `expNegLo`/`expNegHi`/`sincPiAbsEnc`/`cosPiEnc`! -/
private lemma checkRowInterval_combine (row : Fin 6) {α β γ u : ℝ}
    (hβ_pos : 0 < β) (hβ_13 : β ≤ 13 / 10) (hγ_pos : 0 < γ)
    (gLo gHi ULo EHi VLo cLo cHi sLo : ℤ)
    (hg_enc : 0 ≤ gLo ∧ fpR gLo ≤ G_aux γ 1 u ∧ G_aux γ 1 u ≤ fpR gHi)
    (hULo_le : fpR ULo ≤ U_func β u)
    (hEHi_ge : Real.exp (-α * u ^ 2) ≤ fpR EHi)
    (hVLo_le : row ≠ 0 → 0 ≤ VLo ∧ fpR VLo ≤ V_func β u)
    (hc_enc : row ≠ 0 → fpR cLo ≤ Real.cos (Real.pi * u) ∧ Real.cos (Real.pi * u) ≤ fpR cHi)
    (hs_enc : row ≠ 0 → 0 ≤ sLo ∧ fpR sLo ≤ |sincPi u|)
    (hcheck :
      (if row = 0 then decide (2 * gHi < ULo) && decide (EHi < gLo)
       else decide (2 * gHi < ULo) &&
         decide (EHi < mulLo VLo (mulLo sLo sLo) + mulLo ULo (divIntLo (max 0 (FP_S - cHi)) 2) +
           (if 0 ≤ cLo then mulLo cLo gLo else -mulHi (-cLo) gHi))) = true) :
    2 * G_aux γ 1 u < U_func β u ∧
    (if row = 0 then Real.exp (-α * u ^ 2) < G_aux γ 1 u
     else Real.exp (-α * u ^ 2) <
       V_func β u * sincPi u ^ 2 + U_func β u * Real.sin (Real.pi * u / 2) ^ 2 +
         G_aux γ 1 u * Real.cos (Real.pi * u)) := by
  by_cases h0 : row = 0
  · rw [if_pos h0, Bool.and_eq_true] at hcheck
    simp only [h0, ↓reduceIte]
    rcases hcheck with ⟨hc1, hc2⟩
    have hc1' : 2 * gHi < ULo := of_decide_eq_true hc1
    have hc2' : EHi < gLo := of_decide_eq_true hc2
    have hc1r : fpR (2 * gHi) < fpR ULo := by unfold fpR; exact div_lt_div_of_pos_right (by exact_mod_cast hc1') fpS_pos
    have hc2r : fpR EHi < fpR gLo := by unfold fpR; exact div_lt_div_of_pos_right (by exact_mod_cast hc2') fpS_pos
    have h2g : fpR (2 * gHi) = 2 * fpR gHi := by unfold fpR; push_cast; ring
    exact ⟨by linarith [hg_enc.2.2], by linarith [hg_enc.2.1]⟩
  · rw [if_neg h0, Bool.and_eq_true] at hcheck
    simp only [h0, ↓reduceIte]
    rcases hcheck with ⟨hc1, hc2⟩
    have hc1' : 2 * gHi < ULo := of_decide_eq_true hc1
    have hc2' : EHi < mulLo VLo (mulLo sLo sLo) + mulLo ULo (divIntLo (max 0 (FP_S - cHi)) 2) +
        (if 0 ≤ cLo then mulLo cLo gLo else -mulHi (-cLo) gHi) := of_decide_eq_true hc2
    have hc1r : fpR (2 * gHi) < fpR ULo := by unfold fpR; exact div_lt_div_of_pos_right (by exact_mod_cast hc1') fpS_pos
    have hc2r : fpR EHi < fpR (mulLo VLo (mulLo sLo sLo) + mulLo ULo (divIntLo (max 0 (FP_S - cHi)) 2) +
        (if 0 ≤ cLo then mulLo cLo gLo else -mulHi (-cLo) gHi)) := by
      unfold fpR; exact div_lt_div_of_pos_right (by exact_mod_cast hc2') fpS_pos
    have h2g : fpR (2 * gHi) = 2 * fpR gHi := by unfold fpR; push_cast; ring
    have hV := hVLo_le h0
    have hc := hc_enc h0
    have hs := hs_enc h0
    have hULo0 : 0 ≤ ULo := by
      have hgHi0 : 0 ≤ gHi := by
        have hfp : 0 ≤ fpR gHi := le_trans (fpR_nonneg hg_enc.1) (le_trans hg_enc.2.1 hg_enc.2.2)
        unfold fpR at hfp
        have hr : (0 : ℝ) ≤ (gHi : ℝ) := by have := mul_nonneg hfp fpS_pos.le; rwa [div_mul_cancel₀ _ fpS_pos.ne'] at this
        exact_mod_cast hr
      exact le_trans (mul_nonneg (by decide) hgHi0) hc1'.le
    have hsin2_le : 0 ≤ divIntLo (max 0 (FP_S - cHi)) 2 ∧
        fpR (divIntLo (max 0 (FP_S - cHi)) 2) ≤ Real.sin (Real.pi * u / 2) ^ 2 := by
      have htrig : Real.sin (Real.pi * u / 2) ^ 2 = (1 - Real.cos (Real.pi * u)) / 2 := by
        have := Real.cos_two_mul (Real.pi * u / 2)
        have hsc := Real.sin_sq_add_cos_sq (Real.pi * u / 2)
        have harg : 2 * (Real.pi * u / 2) = Real.pi * u := by ring
        rw [harg] at this; linarith
      rw [htrig]
      refine ⟨Int.ediv_nonneg (le_max_left 0 _) (by decide), ?_⟩
      have hd := divIntLo_le (a := max 0 (FP_S - cHi)) (d := 2) (by decide)
      push_cast at hd
      refine hd.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
      rcases le_total 0 (FP_S - cHi) with h | h
      · rw [max_eq_right h, fpR_sub, fpR_scale]; linarith [hc.2]
      · rw [max_eq_left h, fpR_zero]; linarith [Real.cos_le_one (Real.pi * u)]
    have hterm1 : fpR (mulLo VLo (mulLo sLo sLo)) ≤ V_func β u * sincPi u ^ 2 := by
      have hs2 : fpR (mulLo sLo sLo) ≤ sincPi u ^ 2 := by
        rw [← sq_abs (sincPi u), sq]
        exact mulLo_le.trans (mul_self_le_mul_self (fpR_nonneg hs.1) hs.2)
      exact mulLo_le.trans (mul_le_mul hV.2 hs2 (fpR_nonneg (mulLo_nonneg hs.1 hs.1)) (V_func_nonneg hβ_pos hβ_13))
    have hterm2 : fpR (mulLo ULo (divIntLo (max 0 (FP_S - cHi)) 2)) ≤ U_func β u * Real.sin (Real.pi * u / 2) ^ 2 :=
      mulLo_le.trans (mul_le_mul hULo_le hsin2_le.2 (fpR_nonneg hsin2_le.1) (le_trans (fpR_nonneg hULo0) hULo_le))
    have hterm3 : fpR (if 0 ≤ cLo then mulLo cLo gLo else -mulHi (-cLo) gHi) ≤ G_aux γ 1 u * Real.cos (Real.pi * u) := by
      split_ifs with hc0
      · have h1 := mulLo_le (a := cLo) (b := gLo)
        have h2 : fpR cLo * fpR gLo ≤ Real.cos (Real.pi * u) * G_aux γ 1 u :=
          mul_le_mul hc.1 hg_enc.2.1 (fpR_nonneg hg_enc.1) (le_trans (fpR_nonneg hc0) hc.1)
        linarith
      · push Not at hc0
        rw [fpR_neg]
        have h1 := mulHi_ge (a := -cLo) (b := gHi)
        rw [fpR_neg] at h1
        have hcos_ge : -Real.cos (Real.pi * u) ≤ -fpR cLo := by linarith [hc.1]
        have hG0 : 0 ≤ G_aux γ 1 u := by unfold G_aux; exact mul_nonneg hγ_pos.le (Pmix_nonneg _)
        have hnc0 : 0 ≤ -cLo := neg_nonneg.mpr hc0.le
        have hncR : 0 ≤ -fpR cLo := by have := fpR_nonneg hnc0; rw [fpR_neg] at this; exact this
        have h2 : -Real.cos (Real.pi * u) * G_aux γ 1 u ≤ (-fpR cLo) * fpR gHi := by
          rcases le_total 0 (Real.cos (Real.pi * u)) with hcpos | hcneg
          · have hL : -Real.cos (Real.pi * u) * G_aux γ 1 u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcpos) hG0
            have hR : 0 ≤ (-fpR cLo) * fpR gHi := mul_nonneg hncR (le_trans hG0 hg_enc.2.2)
            linarith
          · exact mul_le_mul hcos_ge hg_enc.2.2 hG0 hncR
        linarith
    rw [fpR_add, fpR_add] at hc2r
    exact ⟨by linarith [hg_enc.2.2], by linarith⟩

/-- Standalone enclosure for `gLo ≤ G_aux γ 1 u ≤ gHi` (zero `ULo`/`EHi`/`VLo`/`cosPiEnc` in context). -/
private lemma g_enc_sound_aux (row : Fin 6) (i : ℕ) {γ u : ℝ} {γS : ℤ}
    (hγ_pos : 0 < γ) (hγS_eq : fpR γS = γ) (hγS0 : 0 ≤ γS) (hu_pos : 0 < u)
    (hl : (if row = 0 then (i : ℝ) / 128 else (i : ℝ) / 64) ≤ u)
    (hr : u ≤ (if row = 0 then ((i : ℝ) + 1) / 128 else ((i : ℝ) + 1) / 64)) :
    let step : ℤ := if row = 0 then 7812500000 else 15625000000
    let half : ℤ := if row = 0 then 3906250000 else 7812500000
    let radP1 : ℤ := if row = 0 then 3067965000 else 6135925000
    let radP2 : ℤ := if row = 0 then 1533985000 else 3067965000
    let lS : ℤ := (i : ℤ) * step
    let rS : ℤ := ((i : ℤ) + 1) * step
    let mS : ℤ := lS + half
    let p1Lo := max 0 ((sincPiAbsEnc ((mS - FP_S) / 2)).1 - radP1)
    let p1Hi := (sincPiAbsEnc ((mS - FP_S) / 2)).2 + radP1
    let q1Lo := divLo (mulLo piLo p1Lo) (2 * (FP_S + rS))
    let q1Hi := divHi (mulHi piHi p1Hi) (2 * (FP_S + lS))
    let P1Lo := mulLo q1Lo q1Lo
    let P1Hi := mulHi q1Hi q1Hi
    let p2Lo := max 0 ((sincPiAbsEnc ((mS / 2 - FP_S) / 2)).1 - radP2)
    let p2Hi := (sincPiAbsEnc ((mS / 2 - FP_S) / 2)).2 + radP2
    let q2Lo := divLo (mulLo piLo p2Lo) (2 * (FP_S + rS / 2))
    let q2Hi := divHi (mulHi piHi p2Hi) (2 * (FP_S + lS / 2))
    let P2Lo := mulLo q2Lo q2Lo
    let P2Hi := mulHi q2Hi q2Hi
    let gLo := mulLo γS (P1Lo + divIntLo P2Lo 50)
    let gHi := mulHi γS (P1Hi + divIntHi P2Hi 50)
    0 ≤ gLo ∧ fpR gLo ≤ G_aux γ 1 u ∧ G_aux γ 1 u ≤ fpR gHi := by
  extract_lets step half radP1 radP2 lS rS mS
    p1Lo p1Hi q1Lo q1Hi P1Lo P1Hi
    p2Lo p2Hi q2Lo q2Hi P2Lo P2Hi gLo gHi
  have hl_eq : fpR lS = if row = 0 then (i : ℝ) / 128 else (i : ℝ) / 64 := by
    by_cases h0 : row = 0 <;> simp [h0, lS, step, fpR, FP_S] <;> ring
  have hr_eq : fpR rS = if row = 0 then ((i : ℝ) + 1) / 128 else ((i : ℝ) + 1) / 64 := by
    by_cases h0 : row = 0 <;> simp [h0, rS, step, fpR, FP_S] <;> ring
  have hlu : fpR lS ≤ u := by rwa [hl_eq]
  have hur : u ≤ fpR rS := by rwa [hr_eq]
  have hlS0 : 0 ≤ lS := mul_nonneg (Nat.cast_nonneg i) (by by_cases h0 : row = 0 <;> simp [step, h0])
  have hrS_pos : 0 < rS := mul_pos (by omega) (by by_cases h0 : row = 0 <;> simp [step, h0])
  have hu_mid : |u - fpR mS| ≤ fpR half := by
    have h1 : fpR rS - fpR mS = fpR half := by
      by_cases h0 : row = 0 <;> simp [h0, mS, lS, rS, step, half, fpR, FP_S] <;> ring
    have h2 : fpR mS - fpR lS = fpR half := by
      by_cases h0 : row = 0 <;> simp [h0, mS, lS, rS, step, half, fpR, FP_S] <;> ring
    rw [abs_le]; constructor <;> linarith
  have hm1_exact : fpR ((mS - FP_S) / 2) = (fpR mS - 1) / 2 := by
    have heven : 2 ∣ (mS - FP_S) := by
      by_cases h0 : row = 0 <;> simp only [mS, lS, step, half, h0, ↓reduceIte, FP_S] <;> omega
    rcases heven with ⟨q, hq⟩
    have hdiv : (mS - FP_S) / 2 = q := by omega
    rw [hdiv]; unfold fpR
    have hqr : (mS : ℝ) - (FP_S : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    have hSp : (FP_S : ℝ) ≠ 0 := fpS_pos.ne'
    field_simp [hSp]; linarith
  have hradP1_ge : (Real.pi / 2) * (fpR half / 2) ≤ fpR radP1 := by
    have hpi := pi_lt_piHi; unfold fpR piHi FP_S at hpi
    by_cases h0 : row = 0 <;> simp only [h0, ↓reduceIte, half, radP1, fpR, FP_S] <;> norm_num at hpi ⊢ <;> linarith
  have hp1_enc : 0 ≤ p1Lo ∧ fpR p1Lo ≤ |sincPi ((u - 1) / 2)| ∧ |sincPi ((u - 1) / 2)| ≤ fpR p1Hi := by
    have hs := sincPiAbsEnc_sound ((mS - FP_S) / 2); rw [hm1_exact] at hs
    have hlip : abs (|sincPi ((u - 1) / 2)| - |sincPi ((fpR mS - 1) / 2)|) ≤ fpR radP1 := by
      have h1 := (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_sincPi_sub_le ((u - 1) / 2) ((fpR mS - 1) / 2))
      have h2 : |(u - 1) / 2 - (fpR mS - 1) / 2| = |u - fpR mS| / 2 := by
        rw [show (u - 1) / 2 - (fpR mS - 1) / 2 = (u - fpR mS) / 2 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h2] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_mid (by norm_num)) (by positivity)).trans hradP1_ge)
    have hlip' := abs_le.mp hlip
    refine ⟨le_max_left 0 _, ?_, ?_⟩
    · dsimp [p1Lo]
      rcases le_total 0 ((sincPiAbsEnc ((mS - FP_S) / 2)).1 - radP1) with h | h
      · rw [max_eq_right h, fpR_sub]; linarith [hs.2.1]
      · rw [max_eq_left h, fpR_zero]; exact abs_nonneg _
    · dsimp [p1Hi]; rw [fpR_add]; linarith [hs.2.2]
  have hP1_enc : 0 ≤ P1Lo ∧ fpR P1Lo ≤ profileP u ∧ profileP u ≤ fpR P1Hi := by
    rw [profileP_eq_sincPi hu_pos.le]
    have hS_pos : (0 : ℤ) < FP_S := by norm_num [FP_S]
    have hq1Lo0 : 0 ≤ q1Lo := Int.ediv_nonneg (mul_nonneg (mulLo_nonneg (by decide) hp1_enc.1) hS_pos.le) (by omega)
    have hden_r_pos : 0 < 2 * (FP_S + rS) := by omega
    have hden_l_pos : 0 < 2 * (FP_S + lS) := by omega
    have hden_r_eq : fpR (2 * (FP_S + rS)) = 2 * (1 + fpR rS) := by unfold fpR; push_cast; field_simp [fpS_pos.ne']
    have hden_l_eq : fpR (2 * (FP_S + lS)) = 2 * (1 + fpR lS) := by unfold fpR; push_cast; field_simp [fpS_pos.ne']
    have hq_lo : fpR q1Lo ≤ Real.pi / (2 * (1 + u)) * |sincPi ((u - 1) / 2)| := by
      have h1 : fpR q1Lo ≤ fpR (mulLo piLo p1Lo) / (2 * (1 + fpR rS)) := by
        simpa [hden_r_eq] using divLo_le (a := mulLo piLo p1Lo) hden_r_pos
      have h2 : fpR (mulLo piLo p1Lo) ≤ Real.pi * |sincPi ((u - 1) / 2)| :=
        mulLo_le.trans (mul_le_mul piLo_lt_pi.le hp1_enc.2.1 (fpR_nonneg hp1_enc.1) Real.pi_pos.le)
      have h3 : Real.pi * |sincPi ((u - 1) / 2)| / (2 * (1 + fpR rS)) ≤ Real.pi * |sincPi ((u - 1) / 2)| / (2 * (1 + u)) :=
        div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (by linarith) (by linarith)
      have h4 : Real.pi * |sincPi ((u - 1) / 2)| / (2 * (1 + u)) = Real.pi / (2 * (1 + u)) * |sincPi ((u - 1) / 2)| := by ring
      linarith [div_le_div_of_nonneg_right h2 (by linarith [fpR_nonneg hrS_pos.le] : 0 ≤ 2 * (1 + fpR rS))]
    have hq_hi : Real.pi / (2 * (1 + u)) * |sincPi ((u - 1) / 2)| ≤ fpR q1Hi := by
      have h1 : fpR (mulHi piHi p1Hi) / (2 * (1 + fpR lS)) ≤ fpR q1Hi := by
        simpa [hden_l_eq] using divHi_ge (a := mulHi piHi p1Hi) hden_l_pos
      have h2 : Real.pi * |sincPi ((u - 1) / 2)| ≤ fpR (mulHi piHi p1Hi) :=
        (mul_le_mul pi_lt_piHi.le hp1_enc.2.2 (abs_nonneg _) (fpR_nonneg (by decide : (0 : ℤ) ≤ piHi))).trans mulHi_ge
      have h3 : Real.pi * |sincPi ((u - 1) / 2)| / (2 * (1 + u)) ≤ Real.pi * |sincPi ((u - 1) / 2)| / (2 * (1 + fpR lS)) :=
        div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (by linarith [fpR_nonneg hlS0]) (by linarith)
      have h4 : Real.pi / (2 * (1 + u)) * |sincPi ((u - 1) / 2)| = Real.pi * |sincPi ((u - 1) / 2)| / (2 * (1 + u)) := by ring
      linarith [div_le_div_of_nonneg_right h2 (by linarith [fpR_nonneg hlS0] : 0 ≤ 2 * (1 + fpR lS))]
    have hsq_eq : (Real.pi / (2 * (1 + u)) * sincPi ((u - 1) / 2)) ^ 2 = (Real.pi / (2 * (1 + u)) * |sincPi ((u - 1) / 2)|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [hsq_eq]
    refine ⟨mulLo_nonneg hq1Lo0 hq1Lo0, ?_, ?_⟩
    · exact mulLo_le.trans (by rw [sq]; exact mul_self_le_mul_self (fpR_nonneg hq1Lo0) hq_lo)
    · exact le_trans (by
        have hnn : 0 ≤ Real.pi / (2 * (1 + u)) * |sincPi ((u - 1) / 2)| := by positivity
        rw [sq]; exact mul_le_mul hq_hi hq_hi hnn (le_trans hnn hq_hi)) mulHi_ge
  have hm2_exact : fpR ((mS / 2 - FP_S) / 2) = (fpR mS / 2 - 1) / 2 := by
    have hdiv4 : 4 ∣ mS := by by_cases h0 : row = 0 <;> simp only [mS, lS, step, half, h0, ↓reduceIte] <;> omega
    rcases hdiv4 with ⟨q, hq⟩
    have h1 : (mS / 2 - FP_S) / 2 = q - FP_S / 2 := by have : FP_S = 1000000000000 := rfl; omega
    rw [h1]; unfold fpR
    have hqr : (mS : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hq
    have hS2 : ((FP_S / 2 : ℤ) : ℝ) = (FP_S : ℝ) / 2 := by norm_num [FP_S]
    have hSp : (FP_S : ℝ) ≠ 0 := fpS_pos.ne'
    push_cast; rw [hS2]; field_simp [hSp]; linarith
  have hl2_exact : fpR (lS / 2) = fpR lS / 2 := by
    have h2 : 2 ∣ lS := by by_cases h0 : row = 0 <;> simp only [lS, step, h0, ↓reduceIte] <;> omega
    rcases h2 with ⟨q, hq⟩; rw [show lS / 2 = q by omega]; unfold fpR
    have hqr : (lS : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [hqr]; ring
  have hr2_exact : fpR (rS / 2) = fpR rS / 2 := by
    have h2 : 2 ∣ rS := by by_cases h0 : row = 0 <;> simp only [rS, step, h0, ↓reduceIte] <;> omega
    rcases h2 with ⟨q, hq⟩; rw [show rS / 2 = q by omega]; unfold fpR
    have hqr : (rS : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hq
    rw [hqr]; ring
  have hradP2_ge : (Real.pi / 2) * (fpR half / 4) ≤ fpR radP2 := by
    have hpi := pi_lt_piHi; unfold fpR piHi FP_S at hpi
    by_cases h0 : row = 0 <;> simp only [h0, ↓reduceIte, half, radP2, fpR, FP_S] <;> norm_num at hpi ⊢ <;> linarith
  have hp2_enc : 0 ≤ p2Lo ∧ fpR p2Lo ≤ |sincPi ((u / 2 - 1) / 2)| ∧ |sincPi ((u / 2 - 1) / 2)| ≤ fpR p2Hi := by
    have hs := sincPiAbsEnc_sound ((mS / 2 - FP_S) / 2); rw [hm2_exact] at hs
    have hlip : abs (|sincPi ((u / 2 - 1) / 2)| - |sincPi ((fpR mS / 2 - 1) / 2)|) ≤ fpR radP2 := by
      have h1 := (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_sincPi_sub_le ((u / 2 - 1) / 2) ((fpR mS / 2 - 1) / 2))
      have h2 : |(u / 2 - 1) / 2 - (fpR mS / 2 - 1) / 2| = |u - fpR mS| / 4 := by
        rw [show (u / 2 - 1) / 2 - (fpR mS / 2 - 1) / 2 = (u - fpR mS) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      rw [h2] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_mid (by norm_num)) (by positivity)).trans hradP2_ge)
    have hlip' := abs_le.mp hlip
    refine ⟨le_max_left 0 _, ?_, ?_⟩
    · dsimp [p2Lo]
      rcases le_total 0 ((sincPiAbsEnc ((mS / 2 - FP_S) / 2)).1 - radP2) with h | h
      · rw [max_eq_right h, fpR_sub]; linarith [hs.2.1]
      · rw [max_eq_left h, fpR_zero]; exact abs_nonneg _
    · dsimp [p2Hi]; rw [fpR_add]; linarith [hs.2.2]
  have hP2_enc : 0 ≤ P2Lo ∧ fpR P2Lo ≤ profileP (u / 2) ∧ profileP (u / 2) ≤ fpR P2Hi := by
    rw [profileP_eq_sincPi (by linarith)]
    have hS_pos : (0 : ℤ) < FP_S := by norm_num [FP_S]
    have hq2Lo0 : 0 ≤ q2Lo := Int.ediv_nonneg (mul_nonneg (mulLo_nonneg (by decide) hp2_enc.1) hS_pos.le)
      (by have : 0 ≤ rS / 2 := Int.ediv_nonneg hrS_pos.le (by norm_num); omega)
    have hden_r_pos : 0 < 2 * (FP_S + rS / 2) := by have : 0 ≤ rS / 2 := Int.ediv_nonneg hrS_pos.le (by norm_num); omega
    have hden_l_pos : 0 < 2 * (FP_S + lS / 2) := by have : 0 ≤ lS / 2 := Int.ediv_nonneg hlS0 (by norm_num); omega
    have hden_r_eq : fpR (2 * (FP_S + rS / 2)) = 2 * (1 + fpR rS / 2) := by rw [← hr2_exact]; unfold fpR; push_cast; field_simp [fpS_pos.ne']
    have hden_l_eq : fpR (2 * (FP_S + lS / 2)) = 2 * (1 + fpR lS / 2) := by rw [← hl2_exact]; unfold fpR; push_cast; field_simp [fpS_pos.ne']
    have hq_lo : fpR q2Lo ≤ Real.pi / (2 * (1 + u / 2)) * |sincPi ((u / 2 - 1) / 2)| := by
      have h1 : fpR q2Lo ≤ fpR (mulLo piLo p2Lo) / (2 * (1 + fpR rS / 2)) := by
        simpa [hden_r_eq] using divLo_le (a := mulLo piLo p2Lo) hden_r_pos
      have h2 : fpR (mulLo piLo p2Lo) ≤ Real.pi * |sincPi ((u / 2 - 1) / 2)| :=
        mulLo_le.trans (mul_le_mul piLo_lt_pi.le hp2_enc.2.1 (fpR_nonneg hp2_enc.1) Real.pi_pos.le)
      have h3 : Real.pi * |sincPi ((u / 2 - 1) / 2)| / (2 * (1 + fpR rS / 2)) ≤ Real.pi * |sincPi ((u / 2 - 1) / 2)| / (2 * (1 + u / 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (by linarith) (by linarith)
      have h4 : Real.pi * |sincPi ((u / 2 - 1) / 2)| / (2 * (1 + u / 2)) = Real.pi / (2 * (1 + u / 2)) * |sincPi ((u / 2 - 1) / 2)| := by ring
      linarith [div_le_div_of_nonneg_right h2 (by linarith [fpR_nonneg hrS_pos.le] : 0 ≤ 2 * (1 + fpR rS / 2))]
    have hq_hi : Real.pi / (2 * (1 + u / 2)) * |sincPi ((u / 2 - 1) / 2)| ≤ fpR q2Hi := by
      have h1 : fpR (mulHi piHi p2Hi) / (2 * (1 + fpR lS / 2)) ≤ fpR q2Hi := by
        simpa [hden_l_eq] using divHi_ge (a := mulHi piHi p2Hi) hden_l_pos
      have h2 : Real.pi * |sincPi ((u / 2 - 1) / 2)| ≤ fpR (mulHi piHi p2Hi) :=
        (mul_le_mul pi_lt_piHi.le hp2_enc.2.2 (abs_nonneg _) (fpR_nonneg (by decide : (0 : ℤ) ≤ piHi))).trans mulHi_ge
      have h3 : Real.pi * |sincPi ((u / 2 - 1) / 2)| / (2 * (1 + u / 2)) ≤ Real.pi * |sincPi ((u / 2 - 1) / 2)| / (2 * (1 + fpR lS / 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg Real.pi_pos.le (abs_nonneg _)) (by linarith [fpR_nonneg hlS0]) (by linarith)
      have h4 : Real.pi / (2 * (1 + u / 2)) * |sincPi ((u / 2 - 1) / 2)| = Real.pi * |sincPi ((u / 2 - 1) / 2)| / (2 * (1 + u / 2)) := by ring
      linarith [div_le_div_of_nonneg_right h2 (by linarith [fpR_nonneg hlS0] : 0 ≤ 2 * (1 + fpR lS / 2))]
    have hsq_eq : (Real.pi / (2 * (1 + u / 2)) * sincPi ((u / 2 - 1) / 2)) ^ 2 = (Real.pi / (2 * (1 + u / 2)) * |sincPi ((u / 2 - 1) / 2)|) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [hsq_eq]
    refine ⟨mulLo_nonneg hq2Lo0 hq2Lo0, ?_, ?_⟩
    · exact mulLo_le.trans (by rw [sq]; exact mul_self_le_mul_self (fpR_nonneg hq2Lo0) hq_lo)
    · exact le_trans (by
        have hnn : 0 ≤ Real.pi / (2 * (1 + u / 2)) * |sincPi ((u / 2 - 1) / 2)| := by positivity
        rw [sq]; exact mul_le_mul hq_hi hq_hi hnn (le_trans hnn hq_hi)) mulHi_ge
  have hmixLo0 : 0 ≤ P1Lo + divIntLo P2Lo 50 := add_nonneg hP1_enc.1 (Int.ediv_nonneg hP2_enc.1 (by decide))
  have hmix_lo : fpR (P1Lo + divIntLo P2Lo 50) ≤ Pmix u := by
    unfold Pmix; rw [fpR_add]
    have hd := divIntLo_le (a := P2Lo) (d := 50) (by decide)
    push_cast at hd; linarith [hP1_enc.2.1, hP2_enc.2.1]
  have hmix_hi : Pmix u ≤ fpR (P1Hi + divIntHi P2Hi 50) := by
    unfold Pmix; rw [fpR_add]
    have hd := divIntHi_ge (a := P2Hi) (d := 50) (by decide)
    push_cast at hd; linarith [hP1_enc.2.2, hP2_enc.2.2]
  refine ⟨mulLo_nonneg hγS0 hmixLo0, ?_, ?_⟩
  · unfold G_aux; rw [one_mul]
    exact mulLo_le.trans (by rw [hγS_eq]; exact mul_le_mul_of_nonneg_left hmix_lo hγ_pos.le)
  · unfold G_aux; rw [one_mul]
    exact (mul_le_mul_of_nonneg_left hmix_hi hγ_pos.le).trans (by rw [← hγS_eq]; exact mulHi_ge)

private lemma cos_sinc_enc_aux (row : Fin 6) (h0 : row ≠ 0) (i : ℕ) {u : ℝ}
    (hl : (if row = 0 then (i : ℝ) / 128 else (i : ℝ) / 64) ≤ u)
    (hr : u ≤ (if row = 0 then ((i : ℝ) + 1) / 128 else ((i : ℝ) + 1) / 64)) :
    let step : ℤ := if row = 0 then 7812500000 else 15625000000
    let half : ℤ := if row = 0 then 3906250000 else 7812500000
    let mS : ℤ := (i : ℤ) * step + half
    (fpR ((cosPiEnc mS).1 - 24543700000) ≤ Real.cos (Real.pi * u) ∧
     Real.cos (Real.pi * u) ≤ fpR ((cosPiEnc mS).2 + 24543700000)) ∧
    (0 ≤ max 0 ((sincPiAbsEnc mS).1 - 12271850000) ∧
     fpR (max 0 ((sincPiAbsEnc mS).1 - 12271850000)) ≤ |sincPi u|) := by
  extract_lets step half mS
  have hl_eq : fpR ((i : ℤ) * step) = (i : ℝ) / 64 := by simp [h0, step, fpR, FP_S]; ring
  have hr_eq : fpR (((i : ℤ) + 1) * step) = ((i : ℝ) + 1) / 64 := by simp [h0, step, fpR, FP_S]; ring
  simp only [h0, ↓reduceIte] at hl hr
  have hlu : fpR ((i : ℤ) * step) ≤ u := by rwa [hl_eq]
  have hur : u ≤ fpR (((i : ℤ) + 1) * step) := by rwa [hr_eq]
  have hu_mid : |u - fpR mS| ≤ fpR half := by
    have h1 : fpR (((i : ℤ) + 1) * step) - fpR mS = fpR half := by simp [h0, mS, step, half, fpR, FP_S]; ring
    have h2 : fpR mS - fpR ((i : ℤ) * step) = fpR half := by simp [h0, mS, step, half, fpR, FP_S]; ring
    rw [abs_le]; constructor <;> linarith
  have hradCos_ge : Real.pi * fpR half ≤ fpR 24543700000 := by
    have hpi := pi_lt_piHi; unfold fpR piHi FP_S at hpi
    simp only [h0, ↓reduceIte, half, fpR, FP_S]; norm_num at hpi ⊢; linarith
  have hradSinc_ge : (Real.pi / 2) * fpR half ≤ fpR 12271850000 := by
    have hpi := pi_lt_piHi; unfold fpR piHi FP_S at hpi
    simp only [h0, ↓reduceIte, half, fpR, FP_S]; norm_num at hpi ⊢; linarith
  constructor
  · have hm := cosPiEnc_sound mS
    have hlip : |Real.cos (Real.pi * u) - Real.cos (Real.pi * fpR mS)| ≤ fpR 24543700000 := by
      have h1 := Real.abs_cos_sub_cos_le (Real.pi * u) (Real.pi * fpR mS)
      rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_left hu_mid Real.pi_pos.le).trans hradCos_ge)
    have hlip' := abs_le.mp hlip
    rw [fpR_sub, fpR_add]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  · have hm := sincPiAbsEnc_sound mS
    have hlip : abs (|sincPi u| - |sincPi (fpR mS)|) ≤ fpR 12271850000 := by
      have h1 := (abs_abs_sub_abs_le_abs_sub _ _).trans (abs_sincPi_sub_le u (fpR mS))
      exact h1.trans ((mul_le_mul_of_nonneg_left hu_mid (by positivity)).trans hradSinc_ge)
    have hlip' := abs_le.mp hlip
    refine ⟨le_max_left 0 _, ?_⟩
    rcases le_total 0 ((sincPiAbsEnc mS).1 - 12271850000) with h | h
    · rw [max_eq_right h, fpR_sub]; linarith [hm.2.1]
    · rw [max_eq_left h, fpR_zero]; exact abs_nonneg _

private lemma checkRowInterval_sound (row : Fin 6) (i : ℕ) (hcheck : checkRowInterval row i = true)
    {u : ℝ} (hu_pos : 0 < u)
    (hl : (if row = 0 then (i : ℝ) / 128 else (i : ℝ) / 64) ≤ u)
    (hr : u ≤ (if row = 0 then ((i : ℝ) + 1) / 128 else ((i : ℝ) + 1) / 64)) :
    let (α100, β100, γ100, _) := rowParams row
    let α := (α100 : ℝ) / 100
    let β := (β100 : ℝ) / 100
    let γ := (γ100 : ℝ) / 100
    2 * G_aux γ 1 u < U_func β u ∧
    (if row = 0 then Real.exp (-α * u ^ 2) < G_aux γ 1 u
     else Real.exp (-α * u ^ 2) <
       V_func β u * sincPi u ^ 2 + U_func β u * Real.sin (Real.pi * u / 2) ^ 2 +
         G_aux γ 1 u * Real.cos (Real.pi * u)) := by
  rcases hrow : rowParams row with ⟨α100, β100, γ100, sqB⟩
  have hrow_bounds : (65 : ℤ) ≤ α100 ∧ α100 ≤ β100 ∧ β100 ≤ 130 ∧ (9 : ℤ) ≤ γ100 ∧ 0 < sqB := by
    have h0 : let (a, b, c, d) := rowParams row; (65 : ℤ) ≤ a ∧ a ≤ b ∧ b ≤ 130 ∧ (9 : ℤ) ≤ c ∧ 0 < d := by
      fin_cases row <;> decide
    rw [hrow] at h0; exact h0
  rcases hrow_bounds with ⟨hα65, hαβ, hβ130, hγ9, _⟩
  have hα_pos : 0 < (α100 : ℝ) / 100 := by have : (65 : ℝ) ≤ (α100 : ℝ) := (by exact_mod_cast hα65); linarith
  have hβ_pos : 0 < (β100 : ℝ) / 100 := by have : (65 : ℝ) ≤ (β100 : ℝ) := (by exact_mod_cast (le_trans hα65 hαβ)); linarith
  have hβ_13 : (β100 : ℝ) / 100 ≤ 13 / 10 := by have : (β100 : ℝ) ≤ 130 := (by exact_mod_cast hβ130); linarith
  have hγ_pos : 0 < (γ100 : ℝ) / 100 := by have : (9 : ℝ) ≤ (γ100 : ℝ) := (by exact_mod_cast hγ9); linarith
  have hsqB : Real.sqrt ((β100 : ℝ) / 100) ≤ fpR sqB := by have h := rowParams_sqrt_le row; rw [hrow] at h; exact h
  unfold checkRowInterval at hcheck
  rw [hrow] at hcheck
  dsimp -zeta -zetaDelta only at hcheck
  extract_lets αS βS γS step half radP1 radP2 lS rS mS
    p1Lo p1Hi q1Lo q1Hi P1Lo P1Hi
    p2Lo p2Hi q2Lo q2Hi P2Lo P2Hi
    mixLo mixHi gLo gHi β32Hi r2H l2L β2H denomU_inner uArg1Hi branch1Lo
    uArg2Hi branch2Lo uMaxLo uDenHi ULo EHi cond1
    radCos cLo cHi radSinc sLo denomV_inner vArgHi vDenHi VLo sin2Lo cosTermLo lhsLo at hcheck
  have hαS_eq : fpR αS = (α100 : ℝ) / 100 := by unfold fpR αS FP_S; push_cast; ring
  have hβS_eq : fpR βS = (β100 : ℝ) / 100 := by unfold fpR βS FP_S; push_cast; ring
  have hγS_eq : fpR γS = (γ100 : ℝ) / 100 := by unfold fpR γS FP_S; push_cast; ring
  have hl_eq : fpR lS = if row = 0 then (i : ℝ) / 128 else (i : ℝ) / 64 := by
    by_cases h0 : row = 0 <;> simp [h0, lS, step, fpR, FP_S] <;> ring
  have hr_eq : fpR rS = if row = 0 then ((i : ℝ) + 1) / 128 else ((i : ℝ) + 1) / 64 := by
    by_cases h0 : row = 0 <;> simp [h0, rS, step, fpR, FP_S] <;> ring
  have hlu : fpR lS ≤ u := by rwa [hl_eq]
  have hur : u ≤ fpR rS := by rwa [hr_eq]
  have hlS0 : 0 ≤ lS := mul_nonneg (Nat.cast_nonneg i) (by by_cases h0 : row = 0 <;> simp [step, h0])
  have hrS_pos : 0 < rS := mul_pos (by omega) (by by_cases h0 : row = 0 <;> simp [step, h0])
  have hαS0 : 0 ≤ αS := mul_nonneg (le_trans (by decide : (0 : ℤ) ≤ 65) hα65) (by decide)
  have hγS0 : 0 ≤ γS := mul_nonneg (le_trans (by decide : (0 : ℤ) ≤ 9) hγ9) (by decide)
  have hβS_ev : 2 ∣ 3 * βS := by dsimp [βS]; omega
  have hdenomU_pos : 0 < denomU_inner := by dsimp [denomU_inner, βS]; omega
  have hdenomV_pos : 0 < denomV_inner := by dsimp [denomV_inner, βS]; omega
  exact checkRowInterval_combine row hβ_pos hβ_13 hγ_pos gLo gHi ULo EHi VLo cLo cHi sLo
    (g_enc_sound_aux row i hγ_pos hγS_eq hγS0 hu_pos hl hr)
    (ULo_sound_aux hβ_pos hβ_13 hu_pos hur hrS_pos hβS_eq hsqB hβS_ev hdenomU_pos)
    (EHi_sound_aux hα_pos hlS0 hlu hαS_eq hαS0)
    (fun _ => VLo_sound_aux hβ_pos hβ_13 hu_pos hur hrS_pos hβS_eq hsqB hβS_ev hdenomV_pos)
    (fun h0 => (cos_sinc_enc_aux row h0 i hl hr).1)
    (fun h0 => (cos_sinc_enc_aux row h0 i hl hr).2)
    hcheck

/-! ### Main Scalar Certificate Theorem (12) for all `a ∈ (0, 1.3]` and all `x > 0` -/

private lemma row_compact_sound (row : Fin 6) {u : ℝ} (hu0 : 0 < u) (hu4 : u < 4) :
    let (α100, β100, γ100, _) := rowParams row
    let α := (α100 : ℝ) / 100
    let β := (β100 : ℝ) / 100
    let γ := (γ100 : ℝ) / 100
    2 * G_aux γ 1 u < U_func β u ∧
    (if row = 0 then Real.exp (-α * u ^ 2) < G_aux γ 1 u
     else Real.exp (-α * u ^ 2) <
       V_func β u * sincPi u ^ 2 + U_func β u * Real.sin (Real.pi * u / 2) ^ 2 +
         G_aux γ 1 u * Real.cos (Real.pi * u)) := by
  by_cases h0 : row = 0
  · subst h0
    set i : ℕ := Nat.floor (128 * u)
    have hi_lt : i < 512 := by
      have : (i : ℝ) ≤ 128 * u := Nat.floor_le (by positivity)
      have h1 : (i : ℝ) < 512 := by linarith
      exact_mod_cast h1
    have hl : (i : ℝ) / 128 ≤ u := by
      have := Nat.floor_le (by positivity : 0 ≤ 128 * u)
      linarith
    have hr : u ≤ ((i : ℝ) + 1) / 128 := by
      have := Nat.lt_floor_add_one (128 * u)
      linarith
    exact checkRowInterval_sound 0 i (cert_row0_true hi_lt) hu0 (by simpa using hl) (by simpa using hr)
  · set i : ℕ := Nat.floor (64 * u)
    have hi_lt : i < 256 := by
      have : (i : ℝ) ≤ 64 * u := Nat.floor_le (by positivity)
      have h1 : (i : ℝ) < 256 := by linarith
      exact_mod_cast h1
    have hl : (i : ℝ) / 64 ≤ u := by
      have := Nat.floor_le (by positivity : 0 ≤ 64 * u)
      linarith
    have hr : u ≤ ((i : ℝ) + 1) / 64 := by
      have := Nat.lt_floor_add_one (64 * u)
      linarith
    exact checkRowInterval_sound row i (cert_other_rows_true row h0 hi_lt) hu0
      (by simpa [h0] using hl) (by simpa [h0] using hr)

private lemma row_tail_check (row : Fin 6) :
    let (_, β100, γ100, _) := rowParams row
    let β := (β100 : ℝ) / 100
    let γ := (γ100 : ℝ) / 100
    (2 * (171 / 100 : ℝ) * γ) * (β ^ ((3 : ℝ) / 2) * (1 / 16 + β / ((986 / 100 : ℝ) / (4 * β) - 3 / 2))) < 234 / 100 := by
  have hsq := rowParams_sqrt_le row
  fin_cases row <;>
  · simp only [rowParams, fpR, FP_S] at hsq ⊢
    rw [rpow_three_halves_eq_mul_sqrt (by norm_num)]
    nlinarith

private lemma scalar_cert_12_row_nonzero (row : Fin 6) (hrow : row ≠ 0) {a x : ℝ}
    (ha0 : 0 < a) (hx : 0 < x)
    (hα : ((rowParams row).1 : ℝ) / 100 ≤ a)
    (hβ : a ≤ ((rowParams row).2.1 : ℝ) / 100) :
    let γ := ((rowParams row).2.2.1 : ℝ) / 100
    2 * G_aux γ 1 x < U_func a x ∧
    Real.exp (-a * x ^ 2) <
      V_func a x * sincPi x ^ 2 + U_func a x * Real.sin (Real.pi * x / 2) ^ 2 +
        G_aux γ 1 x * Real.cos (Real.pi * x) := by
  dsimp only
  set α := ((rowParams row).1 : ℝ) / 100
  set β := ((rowParams row).2.1 : ℝ) / 100
  set γ := ((rowParams row).2.2.1 : ℝ) / 100
  have hrb : (65 / 100 : ℝ) ≤ α ∧ α ≤ β ∧ β ≤ 13 / 10 ∧ (9 / 100 : ℝ) ≤ γ := by
    fin_cases row
    · exact absurd rfl hrow
    all_goals simp only [α, β, γ, rowParams]; norm_num
  have hβ_pos : 0 < β := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hU_ge := U_func_anti_a ha0 hβ hrb.2.2.1 hx
  have hV_ge := V_func_anti ha0 hβ hrb.2.2.1 hx.le le_rfl
  have hE_le : Real.exp (-a * x ^ 2) ≤ Real.exp (-α * x ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x])
  rcases lt_or_ge x 4 with hx4 | hx4
  · have h := row_compact_sound row hx hx4
    simp only [hrow, ↓reduceIte] at h
    have hv : V_func β x * sincPi x ^ 2 ≤ V_func a x * sincPi x ^ 2 :=
      mul_le_mul_of_nonneg_right hV_ge (sq_nonneg _)
    have hu : U_func β x * Real.sin (Real.pi * x / 2) ^ 2 ≤ U_func a x * Real.sin (Real.pi * x / 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hU_ge (sq_nonneg _)
    exact ⟨lt_of_lt_of_le h.1 hU_ge, by linarith [h.2]⟩
  · have htc := row_tail_check row
    dsimp only at htc
    have hU := tail_U_gt_two_G hβ_pos hrb.2.2.1 hγ_pos hx4 htc
    have hE := tail_E_lt_G (le_trans hrb.1 hα) hrb.2.2.2 hx4
    exact ⟨lt_of_lt_of_le hU hU_ge,
      combine_strong_to_12 (V_func_nonneg ha0 (le_trans hβ hrb.2.2.1)) (lt_of_lt_of_le hU hU_ge) hE⟩

/-- **Complete Section 6.3 Scalar Certificate (12):** For every `a ∈ (0, 1.3]` and every `x > 0`,
with `(γ, δ) = rowGammaDelta a`:
1. `2 * G_aux γ δ x < U_func a x`
2. `exp(-a x²) < V_func a x * sincPi x ^ 2 + U_func a x * sin(π x / 2)² + G_aux γ δ x * cos(π x)`. -/
theorem scalar_cert_12 {a x : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (hx : 0 < x) :
    let (γ, δ) := rowGammaDelta a
    2 * G_aux γ δ x < U_func a x ∧
    Real.exp (-a * x ^ 2) <
      V_func a x * sincPi x ^ 2 + U_func a x * Real.sin (Real.pi * x / 2) ^ 2 +
        G_aux γ δ x * Real.cos (Real.pi * x) := by
  unfold rowGammaDelta
  split_ifs with h0 h1 h2 h3 h4
  · -- Row 0: `0 < a ≤ 0.65`, `γ = 1`, `δ = √(a / 0.65)`
    dsimp only
    set δ := Real.sqrt (a / (65 / 100))
    set u := δ * x
    have hu0 : 0 < u := mul_pos (Real.sqrt_pos.mpr (by positivity)) hx
    have hG_eq : G_aux 1 δ x = G_aux 1 1 u := by unfold G_aux; simp [u]
    have hE_eq : Real.exp (-a * x ^ 2) = Real.exp (-(65 / 100 : ℝ) * u ^ 2) := by
      congr 1; dsimp [u, δ]; rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp
    have hU_ge : U_func (65 / 100) u ≤ U_func a x := U_func_rescale_row0 ha0 h0 hx
    have hboth : 2 * G_aux 1 1 u < U_func (65 / 100) u ∧ Real.exp (-(65 / 100 : ℝ) * u ^ 2) < G_aux 1 1 u := by
      rcases lt_or_ge u 4 with hu4 | hu4
      · have h := row_compact_sound 0 hu0 hu4
        simp only [rowParams, ↓reduceIte] at h
        have h100 : ((100 : ℤ) : ℝ) / 100 = 1 := by norm_num
        have h65 : ((65 : ℤ) : ℝ) / 100 = 65 / 100 := by norm_num
        rw [h100, h65] at h
        exact h
      · have htc := row_tail_check 0
        simp only [rowParams] at htc
        have h100 : ((100 : ℤ) : ℝ) / 100 = 1 := by norm_num
        have h65 : ((65 : ℤ) : ℝ) / 100 = 65 / 100 := by norm_num
        rw [h100, h65] at htc
        exact ⟨tail_U_gt_two_G (by norm_num) (by norm_num) (by norm_num) hu4 htc,
               tail_E_lt_G le_rfl (by norm_num) hu4⟩
    rw [hG_eq, hE_eq]
    exact ⟨lt_of_lt_of_le hboth.1 hU_ge,
      combine_strong_to_12 (V_func_nonneg ha0 ha13) (lt_of_lt_of_le hboth.1 hU_ge) hboth.2⟩
  · simpa [rowParams] using scalar_cert_12_row_nonzero 1 (by decide) ha0 hx
      (by simp [rowParams]; linarith) (by simp [rowParams]; linarith)
  · simpa [rowParams] using scalar_cert_12_row_nonzero 2 (by decide) ha0 hx
      (by simp [rowParams]; linarith) (by simp [rowParams]; linarith)
  · simpa [rowParams] using scalar_cert_12_row_nonzero 3 (by decide) ha0 hx
      (by simp [rowParams]; linarith) (by simp [rowParams]; linarith)
  · simpa [rowParams] using scalar_cert_12_row_nonzero 4 (by decide) ha0 hx
      (by simp [rowParams]; linarith) (by simp [rowParams]; linarith)
  · simpa [rowParams] using scalar_cert_12_row_nonzero 5 (by decide) ha0 hx
      (by simp [rowParams]; linarith) (by simp [rowParams]; linarith)

end D4LayerOptimality

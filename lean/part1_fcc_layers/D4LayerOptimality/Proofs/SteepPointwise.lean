-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.HorizontalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

open scoped Real
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Section 5 parameters `(B, L, U, R, γ, K)` for `a ≥ 1.3` -/

/-- Reference half-integer shell weight `B(a) = (1/2) (π/a)^(3/2) · 8 exp(-(3/4) π² / a)`. -/
noncomputable def steepB (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2) *
    (8 * Real.exp (-(3 / 4 : ℝ) * (Real.pi ^ 2 / a)))

/-- Section 5 lower-bound constant `L(a)` for `a ≥ 1.3`. -/
noncomputable def steepL (a : ℝ) : ℝ :=
  if a ≤ 2 then (36 / 100 : ℝ) * steepB a
  else if a ≤ 26 / 10 then (18 / 100 : ℝ) * steepB a
  else (13 / 100 : ℝ) * Real.exp (-a)

/-- Section 5 upper-bound constant `U(a)` for `a ≥ 1.3`. -/
noncomputable def steepU (a : ℝ) : ℝ :=
  if a ≤ 2 then (152 / 100 : ℝ) * steepB a
  else if a ≤ 26 / 10 then (168 / 100 : ℝ) * steepB a
  else (81 / 100 : ℝ) * a

/-- Section 5 ratio bound `R(a)` for `F(a, 0) / F(a, h)` at `a ≥ 1.3`. -/
noncomputable def steepR (a : ℝ) : ℝ :=
  if a ≤ 2 then (155 / 100 : ℝ)
  else if a ≤ 26 / 10 then (3 : ℝ)
  else (18 / 100 : ℝ) * Real.exp a

/-- Section 5 vertical tangent gain factor `γ(a)` at `n = 1`. -/
noncomputable def steepGamma (a : ℝ) : ℝ :=
  if a ≤ 2 then (65 / 100 : ℝ)
  else if a ≤ 26 / 10 then (65 / 100 : ℝ)
  else (9 / 10 : ℝ)

/-- Section 5 vertical tangent loss factor `K(a) = 4 log R / (3 (1 - 1 / R))` for even `n ≥ 2`. -/
noncomputable def steepK (a : ℝ) : ℝ :=
  (4 * Real.log (steepR a)) / (3 * (1 - 1 / steepR a))

lemma steepB_pos {a : ℝ} (ha : 0 < a) : 0 < steepB a := by
  unfold steepB
  positivity

lemma steepL_pos {a : ℝ} (ha : 13 / 10 ≤ a) : 0 < steepL a := by
  have ha0 : 0 < a := by linarith
  unfold steepL
  split_ifs
  · exact mul_pos (by norm_num) (steepB_pos ha0)
  · exact mul_pos (by norm_num) (steepB_pos ha0)
  · positivity

lemma steepU_pos {a : ℝ} (ha : 13 / 10 ≤ a) : 0 < steepU a := by
  have ha0 : 0 < a := by linarith
  unfold steepU
  split_ifs
  · exact mul_pos (by norm_num) (steepB_pos ha0)
  · exact mul_pos (by norm_num) (steepB_pos ha0)
  · positivity

lemma steepGamma_pos (a : ℝ) : 0 < steepGamma a := by
  unfold steepGamma
  split_ifs <;> norm_num

private lemma exp_13_10_ge : (366 / 100 : ℝ) ≤ Real.exp (13 / 10) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_26_10_ge : (1339 / 100 : ℝ) ≤ Real.exp (26 / 10) := by
  have hpow : ((366 / 100 : ℝ) ^ 2) ≤ (Real.exp (13 / 10)) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) exp_13_10_ge 2
  rw [← Real.exp_natCast_mul] at hpow
  have harg : ((2 : ℕ) : ℝ) * (13 / 10 : ℝ) = 26 / 10 := by norm_num
  rw [harg] at hpow
  norm_num at hpow
  linarith

private lemma exp_neg_26_10_le : Real.exp (-(26 / 10)) ≤ 75 / 1000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith [exp_26_10_ge]

lemma steepR_gt_one {a : ℝ} (_ha : 13 / 10 ≤ a) : 1 < steepR a := by
  unfold steepR
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · have h26 : (26 / 10 : ℝ) < a := not_le.mp h2
    have hexp : (1339 / 100 : ℝ) ≤ Real.exp a :=
      le_trans exp_26_10_ge (Real.exp_le_exp.mpr h26.le)
    linarith

lemma steepK_ge_four_thirds {a : ℝ} (ha : 13 / 10 ≤ a) : (4 / 3 : ℝ) ≤ steepK a := by
  unfold steepK
  set R := steepR a
  have hR : 1 < R := steepR_gt_one ha
  have hR0 : 0 < R := by linarith
  have h1m : 0 < 1 - 1 / R := by
    rw [sub_pos, div_lt_one hR0]
    exact hR
  have hlog_ge : 1 - 1 / R ≤ Real.log R := by
    have h1 := Real.add_one_le_exp (-Real.log R)
    rw [Real.exp_neg, Real.exp_log hR0, ← one_div] at h1
    linarith
  have hden : 0 < 3 * (1 - 1 / R) := by positivity
  rw [le_div_iff₀ hden]
  linarith

lemma steepK_pos {a : ℝ} (ha : 13 / 10 ≤ a) : 0 < steepK a := by
  linarith [steepK_ge_four_thirds ha]

/-! ### Elementary calculus, trigonometric, hyperbolic, and series helpers -/

lemma abs_phi_fcc_le_one (y : EuclideanSpace ℝ (Fin 3)) : |phi_fcc y| ≤ 1 := by
  unfold phi_fcc
  rw [abs_mul, abs_mul]
  have h0 := Real.abs_cos_le_one (Real.pi * y 0)
  have h1 := Real.abs_cos_le_one (Real.pi * y 1)
  have h2 := Real.abs_cos_le_one (Real.pi * y 2)
  have h01 : |Real.cos (Real.pi * y 0)| * |Real.cos (Real.pi * y 1)| ≤ 1 := by
    nlinarith [abs_nonneg (Real.cos (Real.pi * y 0)), abs_nonneg (Real.cos (Real.pi * y 1))]
  nlinarith [abs_nonneg (Real.cos (Real.pi * y 0)), abs_nonneg (Real.cos (Real.pi * y 1)),
    abs_nonneg (Real.cos (Real.pi * y 2))]

lemma one_add_phi_fcc_nonneg (y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ 1 + phi_fcc y := by
  have h := (abs_le.mp (abs_phi_fcc_le_one y)).1
  linarith

lemma one_sub_phi_fcc_nonneg (y : EuclideanSpace ℝ (Fin 3)) : 0 ≤ 1 - phi_fcc y := by
  have h := (abs_le.mp (abs_phi_fcc_le_one y)).2
  linarith

private lemma one_le_cosh' (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {f' g' x : ℝ} (h : HasDerivAt f f' x) (heq : f' = g') :
    HasDerivAt f g' x := heq ▸ h

private lemma hasDerivAt_sq (t : ℝ) : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
  convert hasDerivAt_pow 2 t using 1; norm_num

private lemma hasDerivAt_cube (t : ℝ) : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
  simpa using hasDerivAt_pow 3 t

private lemma abs_sub_round_le_half (t : ℝ) : |t - (⌊t + 1 / 2⌋ : ℝ)| ≤ 1 / 2 := by
  rw [abs_le]
  constructor
  · linarith [Int.floor_le (t + 1 / 2)]
  · linarith [Int.lt_floor_add_one (t + 1 / 2)]

private lemma tsum_eq_finset_sum_add_ite {α : Type*} [DecidableEq α] {f : α → ℝ}
    (hf : Summable f) (S : Finset α) :
    (∑' x : α, f x) = (∑ x ∈ S, f x) + ∑' x : α, if x ∈ S then 0 else f x := by
  have hfS : Summable (fun x : α => if x ∈ S then f x else 0) :=
    summable_of_ne_finset_zero (s := S) fun x hx => if_neg hx
  have hfC : Summable (fun x : α => if x ∈ S then 0 else f x) := by
    have heq : (fun x : α => if x ∈ S then 0 else f x) =
        fun x => f x - (if x ∈ S then f x else 0) := by
      ext x; by_cases hx : x ∈ S <;> simp [hx]
    rw [heq]
    exact hf.sub hfS
  have hsplit : f = fun x => (if x ∈ S then f x else 0) + (if x ∈ S then 0 else f x) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  conv_lhs => rw [hsplit]
  rw [Summable.tsum_add hfS hfC]
  congr 1
  rw [tsum_eq_sum (s := S) (fun x hx => if_neg hx)]
  exact Finset.sum_congr rfl fun x hx => if_pos hx

private lemma le_of_deriv_nonneg_on {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hf x (by rw [Set.uIcc_of_le hab] at hx; exact hx))
    ((hc.mono (fun x hx => by rw [Set.uIcc_of_le hab] at hx; exact hx)).intervalIntegrable)
  have hnn : 0 ≤ ∫ x in a..b, f' x :=
    intervalIntegral.integral_nonneg hab (fun x hx => hd x hx)
  linarith

private lemma ge_of_deriv_nonpos_on {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Icc a b, f' x ≤ 0) : f b ≤ f a := by
  have h := le_of_deriv_nonneg_on (f := fun x => -f x) (f' := fun x => -f' x) hab
    (fun x hx => (hf x hx).neg) hc.neg (fun x hx => by linarith [hd x hx])
  linarith

private lemma ge_min_of_antitone_deriv {f f' : ℝ → ℝ} {a b : ℝ} (_hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hc : ContinuousOn f' (Set.Icc a b))
    (hant : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, x ≤ y → f' y ≤ f' x)
    {x : ℝ} (hx : x ∈ Set.Icc a b) : min (f a) (f b) ≤ f x := by
  rcases le_total 0 (f' x) with hfx | hfx
  · have hle : f a ≤ f x := le_of_deriv_nonneg_on hx.1
      (fun t ht => hf t ⟨ht.1, ht.2.trans hx.2⟩)
      (hc.mono fun t ht => ⟨ht.1, ht.2.trans hx.2⟩)
      (fun t ht => le_trans hfx (hant t ⟨ht.1, ht.2.trans hx.2⟩ x hx ht.2))
    exact (min_le_left _ _).trans hle
  · have hle : f b ≤ f x := ge_of_deriv_nonpos_on hx.2
      (fun t ht => hf t ⟨hx.1.trans ht.1, ht.2⟩)
      (hc.mono fun t ht => ⟨hx.1.trans ht.1, ht.2⟩)
      (fun t ht => le_trans (hant x hx t ⟨hx.1.trans ht.1, ht.2⟩ ht.1) hfx)
    exact (min_le_right _ _).trans hle

private lemma cos_ge_one_sub_sq_div_two (t : ℝ) : 1 - t ^ 2 / 2 ≤ Real.cos t := by
  wlog ht : 0 ≤ t generalizing t
  · have h := this (-t) (by linarith)
    simpa [Real.cos_neg] using h
  have hsin : ∀ u : ℝ, 0 ≤ u → Real.sin u ≤ u := fun u hu => by
    have := le_of_deriv_nonneg_on (f := fun x => x - Real.sin x) (f' := fun x => 1 - Real.cos x) hu
      (fun x _ => (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
      (by fun_prop) (fun x _ => by linarith [Real.cos_le_one x])
    simp at this
    linarith
  have := le_of_deriv_nonneg_on (f := fun x => Real.cos x - (1 - x ^ 2 / 2))
    (f' := fun x => -Real.sin x + x) ht
    (fun x _ => by
      have h1 := Real.hasDerivAt_cos x
      have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2 / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).div_const 2).const_sub 1
        convert this using 1; ring
      convert h1.sub h2 using 1; ring)
    (by fun_prop) (fun x hx => by linarith [hsin x hx.1])
  simp at this
  linarith

private lemma sin_pi_div_four_eq : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := by
  have hcos : Real.cos (Real.pi / 2) = 0 := Real.cos_pi_div_two
  have hdbl := Real.cos_two_mul (Real.pi / 4)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi / 4)
  have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
  rw [harg, hcos] at hdbl
  have hsq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by linarith
  have hnn : 0 ≤ Real.sin (Real.pi / 4) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma cos_pi_le_one_sub_four_sq {t : ℝ} (ht : |t| ≤ 1 / 2) :
    Real.cos (Real.pi * t) ≤ 1 - 4 * t ^ 2 := by
  have habs : Real.cos (Real.pi * t) = Real.cos (Real.pi * |t|) := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
  rw [habs]
  have hu0 : 0 ≤ Real.pi * |t| / 2 := by positivity
  have hu1 : Real.pi * |t| / 2 ≤ Real.pi / 4 := by nlinarith [Real.pi_pos]
  let c : ℝ := 2 * Real.sqrt 2 / Real.pi
  have hsin_ge : c * (Real.pi * |t| / 2) ≤ Real.sin (Real.pi * |t| / 2) := by
    have hmin := ge_min_of_antitone_deriv (f := fun u => Real.sin u - c * u)
      (f' := fun u => Real.cos u - c) (a := 0) (b := Real.pi / 4) (by positivity)
      (fun x _ => by
        have h1 := Real.hasDerivAt_sin x
        have h2 : HasDerivAt (fun y : ℝ => c * y) c x := by
          simpa using (hasDerivAt_id x).const_mul c
        exact h1.sub h2)
      (by fun_prop)
      (fun x hx y hy hxy => by
        have hcos_dec := ge_of_deriv_nonpos_on (f := Real.cos) (f' := fun z => -Real.sin z) hxy
          (fun z _ => Real.hasDerivAt_cos z) (by fun_prop)
          (fun z hz => by
            have h0 : 0 ≤ z := le_trans hx.1 hz.1
            have hpi : z ≤ Real.pi := le_trans hz.2 (le_trans hy.2 (by linarith [Real.pi_pos]))
            linarith [Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi])
        linarith)
      ⟨hu0, hu1⟩
    have hf0 : Real.sin 0 - c * 0 = 0 := by simp
    have hfb : Real.sin (Real.pi / 4) - c * (Real.pi / 4) = 0 := by
      rw [sin_pi_div_four_eq]
      dsimp [c]
      field_simp [Real.pi_ne_zero]
      ring
    rw [hf0, hfb, min_self] at hmin
    linarith
  have hmul : c * (Real.pi * |t| / 2) = Real.sqrt 2 * |t| := by
    dsimp [c]
    field_simp [Real.pi_ne_zero]
  rw [hmul] at hsin_ge
  have hsq : 2 * t ^ 2 ≤ Real.sin (Real.pi * |t| / 2) ^ 2 := by
    have h1 := mul_self_le_mul_self (by positivity) hsin_ge
    have hl : (Real.sqrt 2 * |t|) * (Real.sqrt 2 * |t|) = 2 * t ^ 2 := by
      calc (Real.sqrt 2 * |t|) * (Real.sqrt 2 * |t|)
          = (Real.sqrt 2) ^ 2 * |t| ^ 2 := by ring
        _ = 2 * t ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    linarith
  have hdbl := Real.cos_two_mul (Real.pi * |t| / 2)
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * |t| / 2)
  have harg : 2 * (Real.pi * |t| / 2) = Real.pi * |t| := by ring
  rw [harg] at hdbl
  linarith

private lemma exp_neg_ge_poly3 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have h1 : ∀ u : ℝ, 0 ≤ u → 1 - u ≤ Real.exp (-u) := fun u _ => by
    linarith [Real.add_one_le_exp (-u)]
  have h2 : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := fun u hu => by
    have := le_of_deriv_nonneg_on (f := fun r => (1 - r + r ^ 2 / 2) - Real.exp (-r))
      (f' := fun r => Real.exp (-r) - (1 - r)) hu
      (fun r _ => by
        have ha : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + r) r :=
          hasDerivAt_of_eq (((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).add ((hasDerivAt_sq r).div_const 2))
            (by ring)
        have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-r)) r :=
          hasDerivAt_of_eq (hasDerivAt_neg r).exp (by ring)
        exact hasDerivAt_of_eq (ha.sub hb) (by ring))
      (by fun_prop) (fun r hr => by linarith [h1 r hr.1])
    simp at this
    linarith
  have h3 := le_of_deriv_nonneg_on (f := fun r => Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6))
    (f' := fun r => (1 - r + r ^ 2 / 2) - Real.exp (-r)) ht
    (fun r _ => by
      have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-r)) r :=
        hasDerivAt_of_eq (hasDerivAt_neg r).exp (by ring)
      have hb : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + r - r ^ 2 / 2) r :=
        hasDerivAt_of_eq ((((hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)).add
          ((hasDerivAt_sq r).div_const 2)).sub ((hasDerivAt_cube r).div_const 6)) (by ring)
      exact hasDerivAt_of_eq (ha.sub hb) (by ring))
    (by fun_prop) (fun r hr => by linarith [h2 r hr.1])
  simp at h3
  linarith

private lemma sinh_ge_id {z : ℝ} (hz : 0 ≤ z) : z ≤ Real.sinh z := by
  have h := le_of_deriv_nonneg_on (f := fun t => Real.sinh t - t) (f' := fun t => Real.cosh t - 1) hz
    (fun t _ => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
    (by fun_prop) (fun t _ => by linarith [one_le_cosh' t])
  simp only [Real.sinh_zero, sub_zero] at h
  linarith

private lemma sinh_div_id_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh x / x ≤ Real.sinh y / y := by
  have hnum : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := fun z hz => by
    have h := le_of_deriv_nonneg_on (f := fun t => t * Real.cosh t - Real.sinh t)
      (f' := fun t => t * Real.sinh t) hz
      (fun t _ => by
        have h1 := (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
        have h2 := Real.hasDerivAt_sinh t
        exact hasDerivAt_of_eq (h1.sub h2) (by dsimp; ring))
      (by fun_prop) (fun t ht => mul_nonneg ht.1 (le_trans ht.1 (sinh_ge_id ht.1)))
    simp only [zero_mul, Real.sinh_zero, sub_self] at h
    linarith
  exact le_of_deriv_nonneg_on (f := fun t => Real.sinh t / t)
    (f' := fun t => (t * Real.cosh t - Real.sinh t) / t ^ 2) hxy
    (fun t ht => by
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
      exact hasDerivAt_of_eq ((Real.hasDerivAt_sinh t).div (hasDerivAt_id t) ht0) (by field_simp [ht0]))
    (ContinuousOn.div
      ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      (continuous_pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (lt_of_lt_of_le hx ht.1).ne'))
    (fun t ht => div_nonneg (by linarith [hnum t (le_trans hx.le ht.1)]) (sq_nonneg t))

private lemma cosh_ge_tangent_sq {c w : ℝ} (hc : 0 < c) (hw : 0 < w) (v : ℝ) :
    Real.cosh (c * w) + (c * Real.sinh (c * w) / (2 * w)) * (v ^ 2 - w ^ 2) ≤ Real.cosh (c * v) := by
  wlog hv : 0 ≤ v generalizing v
  · have h := this (-v) (by linarith)
    simpa [mul_neg, Real.cosh_neg] using h
  let h : ℝ → ℝ := fun t =>
    Real.cosh (c * t) - Real.cosh (c * w) - (c * Real.sinh (c * w) / (2 * w)) * (t ^ 2 - w ^ 2)
  let h' : ℝ → ℝ := fun t => c * Real.sinh (c * t) - (c * Real.sinh (c * w) / w) * t
  have hderiv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Real.cosh (c * x)) (c * Real.sinh (c * t)) t := by
      have hm : HasDerivAt (fun x : ℝ => c * x) c t := by simpa using (hasDerivAt_id t).const_mul c
      convert hm.cosh using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => (c * Real.sinh (c * w) / (2 * w)) * (x ^ 2 - w ^ 2))
        ((c * Real.sinh (c * w) / w) * t) t := by
      have := ((hasDerivAt_sq t).sub_const (w ^ 2)).const_mul (c * Real.sinh (c * w) / (2 * w))
      convert this using 1
      field_simp [hw.ne'] <;> ring
    exact (h1.sub_const (Real.cosh (c * w))).sub h2
  have hw_eq : h w = 0 := by dsimp [h]; ring
  rcases le_total w v with hle | hle
  · have hge := le_of_deriv_nonneg_on hle (fun t _ => hderiv t) (by fun_prop) fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hw ht.1
      have hmono := sinh_div_id_mono (mul_pos hc hw) (mul_le_mul_of_nonneg_left ht.1 hc.le)
      dsimp [h']
      have h1 : Real.sinh (c * w) / w ≤ Real.sinh (c * t) / t := by
        have hcw : Real.sinh (c * w) / (c * w) = (Real.sinh (c * w) / w) / c := by field_simp [hc.ne', hw.ne']
        have hct : Real.sinh (c * t) / (c * t) = (Real.sinh (c * t) / t) / c := by field_simp [hc.ne', ht0.ne']
        rw [hcw, hct, div_le_div_iff_of_pos_right hc] at hmono
        exact hmono
      have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
      rw [div_mul_cancel₀ _ ht0.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hc.le
      have heq : c * (Real.sinh (c * w) / w * t) = c * Real.sinh (c * w) / w * t := by ring
      linarith
    linarith [hge, hw_eq]
  · have hge := ge_of_deriv_nonpos_on hle (fun t _ => hderiv t) (by fun_prop) fun t ht => by
      dsimp [h']
      rcases eq_or_lt_of_le (le_trans hv ht.1) with rfl | ht0
      · simp
      · have hmono := sinh_div_id_mono (mul_pos hc ht0) (mul_le_mul_of_nonneg_left ht.2 hc.le)
        have h1 : Real.sinh (c * t) / t ≤ Real.sinh (c * w) / w := by
          have hcw : Real.sinh (c * w) / (c * w) = (Real.sinh (c * w) / w) / c := by field_simp [hc.ne', hw.ne']
          have hct : Real.sinh (c * t) / (c * t) = (Real.sinh (c * t) / t) / c := by field_simp [hc.ne', ht0.ne']
          rw [hcw, hct, div_le_div_iff_of_pos_right hc] at hmono
          exact hmono
        have h2 := mul_le_mul_of_nonneg_right h1 ht0.le
        rw [div_mul_cancel₀ _ ht0.ne'] at h2
        have h3 := mul_le_mul_of_nonneg_left h2 hc.le
        have heq : c * (Real.sinh (c * w) / w * t) = c * Real.sinh (c * w) / w * t := by ring
        linarith
    linarith [hge, hw_eq]

private lemma cosh_sqrt_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {c : ℝ} (hc : 0 < c) (z : ι → ℝ) :
    Real.cosh (c * Real.sqrt ((∑ i ∈ s, (z i) ^ 2) / (s.card : ℝ))) ≤
      (∑ i ∈ s, Real.cosh (c * z i)) / (s.card : ℝ) := by
  have hcard : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  set u := (∑ i ∈ s, (z i) ^ 2) / (s.card : ℝ)
  have hu0 : 0 ≤ u := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) hcard.le
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · rw [← hu_eq, Real.sqrt_zero, mul_zero, Real.cosh_zero, le_div_iff₀ hcard, one_mul]
    calc (s.card : ℝ) = ∑ _i ∈ s, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ s, Real.cosh (c * z i) := Finset.sum_le_sum fun i _ => one_le_cosh' _
  · set w := Real.sqrt u
    have hw : 0 < w := Real.sqrt_pos.mpr hu_pos
    have hw2 : w ^ 2 = u := Real.sq_sqrt hu0
    have hsum : ∑ i ∈ s, (Real.cosh (c * w) + (c * Real.sinh (c * w) / (2 * w)) * ((z i) ^ 2 - w ^ 2)) ≤
        ∑ i ∈ s, Real.cosh (c * z i) :=
      Finset.sum_le_sum fun i _ => cosh_ge_tangent_sq hc hw (z i)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hw2] at hsum
    have hzero : (∑ i ∈ s, (z i) ^ 2) - (s.card : ℝ) * u = 0 := by
      dsimp [u]; field_simp [hcard.ne']; ring
    rw [hzero, mul_zero, add_zero] at hsum
    rw [le_div_iff₀ hcard]
    linarith

private lemma tanh_div_id_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.sinh y / (y * Real.cosh y) ≤ Real.sinh x / (x * Real.cosh x) := by
  have hden_pos : ∀ t : ℝ, 0 < t → 0 < t * Real.cosh t := fun t ht =>
    mul_pos ht (lt_of_lt_of_le zero_lt_one (one_le_cosh' t))
  have hcs : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t * Real.cosh t := fun t ht => by
    have h2 := sinh_ge_id (by linarith : 0 ≤ 2 * t)
    have hdbl : Real.sinh (2 * t) = 2 * Real.sinh t * Real.cosh t := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq,
        show (2 * t : ℝ) = t + t by ring, show -(t + t) = (-t) + (-t) by ring,
        Real.exp_add, Real.exp_add]
      ring
    linarith
  exact ge_of_deriv_nonpos_on (f := fun t => Real.sinh t / (t * Real.cosh t))
    (f' := fun t => (t - Real.sinh t * Real.cosh t) / (t * Real.cosh t) ^ 2) hxy
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
      have hd0 : t * Real.cosh t ≠ 0 := (hden_pos t ht0).ne'
      have hden_d : HasDerivAt (fun u : ℝ => u * Real.cosh u) (Real.cosh t + t * Real.sinh t) t :=
        hasDerivAt_of_eq ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)) (by dsimp; ring)
      have hq := (Real.hasDerivAt_sinh t).div hden_d hd0
      have hid : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := by
        rw [Real.cosh_eq, Real.sinh_eq]
        have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith
      convert hq using 1
      field_simp [hd0]
      nlinarith)
    (ContinuousOn.div
      (continuous_id.sub (Real.continuous_sinh.mul Real.continuous_cosh)).continuousOn
      ((continuous_id.mul Real.continuous_cosh).pow 2).continuousOn
      (fun t ht => pow_ne_zero 2 (hden_pos t (lt_of_lt_of_le hx ht.1)).ne'))
    (fun t ht => div_nonpos_of_nonpos_of_nonneg (by linarith [hcs t (le_trans hx.le ht.1)]) (sq_nonneg _))

private lemma cosh_mul_exp_neg_sq_ge_one {c α B : ℝ} (hc : 0 < c) (_hB : 0 ≤ B)
    (hKB : 1 ≤ Real.cosh (c * B) * Real.exp (-α * B ^ 2)) {u : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) :
    1 ≤ Real.cosh (c * u) * Real.exp (-α * u ^ 2) := by
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  rcases eq_or_lt_of_le huB with rfl | hu_lt
  · exact hKB
  let K : ℝ → ℝ := fun v => Real.cosh (c * v) * Real.exp (-α * v ^ 2)
  let K' : ℝ → ℝ := fun v =>
    (c * Real.sinh (c * v) - 2 * α * v * Real.cosh (c * v)) * Real.exp (-α * v ^ 2)
  have hderiv : ∀ v : ℝ, HasDerivAt K (K' v) v := fun v => by
    have h1 : HasDerivAt (fun x : ℝ => Real.cosh (c * x)) (c * Real.sinh (c * v)) v := by
      have hm : HasDerivAt (fun x : ℝ => c * x) c v := by simpa using (hasDerivAt_id v).const_mul c
      convert hm.cosh using 1; ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-α * x ^ 2))
        ((-2 * α * v) * Real.exp (-α * v ^ 2)) v := by
      have hi : HasDerivAt (fun x : ℝ => -α * x ^ 2) (-2 * α * v) v := by
        convert (hasDerivAt_sq v).const_mul (-α) using 1; ring
      convert hi.exp using 1; ring
    convert h1.mul h2 using 1; dsimp [K']; ring
  let q : ℝ → ℝ := fun z => Real.sinh z / (z * Real.cosh z)
  have hfactor : ∀ v : ℝ, 0 < v →
      K' v = (c ^ 2 * v * Real.cosh (c * v) * Real.exp (-α * v ^ 2)) * (q (c * v) - 2 * α / c ^ 2) := by
    intro v hv
    have hcosh : Real.cosh (c * v) ≠ 0 := (lt_of_lt_of_le zero_lt_one (one_le_cosh' _)).ne'
    dsimp [K', q]
    field_simp [hc.ne', hv.ne', hcosh]
  rcases le_total (2 * α / c ^ 2) (q (c * u)) with hq | hq
  · have hge := le_of_deriv_nonneg_on (a := 0) (b := u) hu0 (fun v _ => hderiv v) (by fun_prop)
      fun v hv => by
        rcases eq_or_lt_of_le hv.1 with rfl | hv_pos
        · dsimp [K']; simp
        · rw [hfactor v hv_pos]
          have hq_ge : 2 * α / c ^ 2 ≤ q (c * v) :=
            le_trans hq (tanh_div_id_antitone (mul_pos hc hv_pos) (mul_le_mul_of_nonneg_left hv.2 hc.le))
          have hpos_f : 0 ≤ c ^ 2 * v * Real.cosh (c * v) * Real.exp (-α * v ^ 2) := by
            have := one_le_cosh' (c * v); positivity
          exact mul_nonneg hpos_f (by linarith)
    have hK0 : K 0 = 1 := by dsimp [K]; simp
    dsimp [K] at hge
    linarith
  · have hge := ge_of_deriv_nonpos_on (a := u) (b := B) huB (fun v _ => hderiv v) (by fun_prop)
      fun v hv => by
        have hv_pos : 0 < v := lt_of_lt_of_le hu_pos hv.1
        rw [hfactor v hv_pos]
        have hq_le : q (c * v) ≤ 2 * α / c ^ 2 :=
          le_trans (tanh_div_id_antitone (mul_pos hc hu_pos) (mul_le_mul_of_nonneg_left hv.1 hc.le)) hq
        have hpos_f : 0 ≤ c ^ 2 * v * Real.cosh (c * v) * Real.exp (-α * v ^ 2) := by
          have := one_le_cosh' (c * v); positivity
        exact mul_nonpos_of_nonneg_of_nonpos hpos_f (by linarith)
    dsimp [K] at hge
    linarith

/-! ### Numerical `exp` bounds for Rows 1 & 2 -/

private lemma exp_neg_pi_sq_div_le_row1 {a : ℝ} (ha0 : 0 < a) (ha2 : a ≤ 2) :
    Real.exp (-(Real.pi ^ 2 / a)) ≤ 73 / 10000 := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hβ : (4934 / 1000 : ℝ) ≤ Real.pi ^ 2 / a := by
    rw [le_div_iff₀ ha0]
    nlinarith
  have hexp1 : (3427 / 1000 : ℝ) ≤ Real.exp (4934 / 4000) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4934 / 4000) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp4 : (137 : ℝ) ≤ Real.exp (4934 / 1000) := by
    have h4 : (137 : ℝ) ≤ (3427 / 1000 : ℝ) ^ 4 := by norm_num
    have hpow : (3427 / 1000 : ℝ) ^ 4 ≤ Real.exp (4934 / 4000) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp1 4
    rw [← Real.exp_natCast_mul] at hpow
    have harg : ((4 : ℕ) : ℝ) * (4934 / 4000 : ℝ) = 4934 / 1000 := by norm_num
    rw [harg] at hpow
    linarith
  have h1 : Real.exp (-(Real.pi ^ 2 / a)) ≤ Real.exp (-(4934 / 1000)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(4934 / 1000)) ≤ 73 / 10000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

private lemma exp_neg_pi_sq_div_le_row2 {a : ℝ} (ha0 : 0 < a) (ha26 : a ≤ 26 / 10) :
    Real.exp (-(Real.pi ^ 2 / a)) ≤ 23 / 1000 := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hβ : (3795 / 1000 : ℝ) ≤ Real.pi ^ 2 / a := by
    rw [le_div_iff₀ ha0]
    nlinarith
  have hexp1 : (258 / 100 : ℝ) ≤ Real.exp (3795 / 4000) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3795 / 4000) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp4 : (44 : ℝ) ≤ Real.exp (3795 / 1000) := by
    have h4 : (44 : ℝ) ≤ (258 / 100 : ℝ) ^ 4 := by norm_num
    have hpow : (258 / 100 : ℝ) ^ 4 ≤ Real.exp (3795 / 4000) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp1 4
    rw [← Real.exp_natCast_mul] at hpow
    have harg : ((4 : ℕ) : ℝ) * (3795 / 4000 : ℝ) = 3795 / 1000 := by norm_num
    rw [harg] at hpow
    linarith
  have h1 : Real.exp (-(Real.pi ^ 2 / a)) ≤ Real.exp (-(3795 / 1000)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(3795 / 1000)) ≤ 23 / 1000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-! ### Dual-space horizontal bounds for Rows 1 & 2 (`1.3 ≤ a ≤ 2.6`) -/

private lemma summable_dualInt_exp {β : ℝ} (hβ : 0 < β) :
    Summable (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
  have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
      ∏ i : Fin 3, Real.exp (-β * (m i : ℝ) ^ 2) := by
    intro m; rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [hrew]
  exact summable_fin3_prod (f := fun _ n => Real.exp (-β * (n : ℝ) ^ 2))
    fun _ => (summable_exp_neg_int_sq hβ).congr fun _ => by
      simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]

private lemma summable_dualHalf_exp {β : ℝ} (hβ : 0 < β) :
    Summable (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := by
  have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
      ∏ i : Fin 3, Real.exp (-β * ((m i : ℝ) + 1 / 2) ^ 2) := by
    intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => by simp
  simp_rw [hrew]
  have hs_half : Summable (fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
    (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
  exact summable_fin3_prod (f := fun _ n => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2))
    fun _ => hs_half.congr fun _ => by
      simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]

private lemma int_modes_coeff_factor {β : ℝ} (hβ : 0 < β) :
    2 * (∑' m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) =
      6 * (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) *
        (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2 := by
  have hnorm_sum : ∀ m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 = ∑ i : Fin 3, (m i : ℝ) ^ 2 := by
    intro m; rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp
  have h1d_sq : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) := by
    have h1 := summable_exp_neg_int_sq (by linarith : 0 < β / 2)
    refine (h1.mul_left (2 / β)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hexp : 1 + (β / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((β / 2) * (n : ℝ) ^ 2)]
    have hpos : 0 < Real.exp ((β / 2) * (n : ℝ) ^ 2) := Real.exp_pos _
    have hmul : (n : ℝ) ^ 2 * Real.exp (-(β / 2) * (n : ℝ) ^ 2) ≤ 2 / β := by
      rw [show -(β / 2) * (n : ℝ) ^ 2 = -((β / 2) * (n : ℝ) ^ 2) by ring, Real.exp_neg, le_div_iff₀ hβ]
      have h1' : (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ ≤ 1 := by
        calc (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      nlinarith
    have hsplit : Real.exp (-β * (n : ℝ) ^ 2) =
        Real.exp (-(β / 2) * (n : ℝ) ^ 2) * Real.exp (-(β / 2) * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]; nlinarith [Real.exp_nonneg (-(β / 2) * (n : ℝ) ^ 2)]
  have hprod_eq : ∀ (i : Fin 3) (m : Fin 3 → ℤ),
      (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
        ∏ j : Fin 3, (if j = i then (m j : ℝ) ^ 2 else 1) * Real.exp (-β * (m j : ℝ) ^ 2) := by
    intro i m
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
      hnorm_sum, Finset.mul_sum, Real.exp_sum]
  have hcoord : ∀ i : Fin 3,
      ∑' m : Fin 3 → ℤ, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
        (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) *
          (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2 := by
    intro i
    simp_rw [hprod_eq i]
    have htp := tsum_fin3_prod (f := fun j n => (if j = i then (n : ℝ) ^ 2 else 1) * Real.exp (-β * (n : ℝ) ^ 2)) fun j => by
      by_cases hj : j = i
      · subst hj; exact h1d_sq.congr fun n => by
          simp [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      · exact (summable_exp_neg_int_sq hβ).congr fun n => by
          simp [hj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [← htp, Fin.prod_univ_three]
    fin_cases i <;> simp <;> ring
  have hsum_m2 : ∀ i : Fin 3, Summable (fun m : Fin 3 → ℤ => (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
    intro i
    simp_rw [hprod_eq i]
    exact summable_fin3_prod (f := fun j n => (if j = i then (n : ℝ) ^ 2 else 1) * Real.exp (-β * (n : ℝ) ^ 2)) fun j => by
      by_cases hj : j = i
      · subst hj; exact h1d_sq.congr fun n => by
          simp [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      · exact (summable_exp_neg_int_sq hβ).congr fun n => by
          simp [hj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hrew : (fun m : Fin 3 → ℤ => ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) =
      fun m => ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) := by
    ext m; rw [hnorm_sum, Finset.sum_mul]
  rw [hrew, Summable.tsum_finsetSum (fun i _ => hsum_m2 i)]
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num; ring

private lemma tsum_half_sq_le {β : ℝ} (hβ : 0 < β) (hq4 : 3 * Real.exp (-β) ^ 4 < 1) :
    let q := Real.exp (-β)
    (∑' n : ℤ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ≤
      2 * Real.exp (-β / 4) * (1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) := by
  intro q
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hsumZ : Summable (fun n : ℤ => (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) := by
    have h1 := summable_exp_neg_int_sq_shift (by linarith : 0 < β / 2) (-1 / 2)
    refine (h1.mul_left (8 / β)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hexp : 1 + (β / 2) * ((n : ℝ) + 1 / 2) ^ 2 ≤ Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) := by
      linarith [Real.add_one_le_exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2)]
    have hpos : 0 < Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) := Real.exp_pos _
    have hmul : (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2) ≤ 8 / β := by
      rw [show -(β / 2) * ((n : ℝ) + 1 / 2) ^ 2 = -((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) by ring,
        Real.exp_neg, le_div_iff₀ hβ]
      have h1' : (β / 2) * ((n : ℝ) + 1 / 2) ^ 2 * (Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2))⁻¹ ≤ 1 := by
        calc (β / 2) * ((n : ℝ) + 1 / 2) ^ 2 * (Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) * (Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      have hsq : (2 * (n : ℝ) + 1) ^ 2 = 4 * ((n : ℝ) + 1 / 2) ^ 2 := by ring
      rw [hsq]; nlinarith
    have harg : ((n : ℝ) - (-1 / 2)) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by ring
    rw [harg]
    have hsplit : Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) =
        Real.exp (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2) * Real.exp (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]; nlinarith [Real.exp_nonneg (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2)]
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2))
    (hsumZ.comp_injective Int.ofNat_injective)
    (hsumZ.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from fun a b h => by dsimp at h; omega))
  rw [hsplit]
  have hneg : ∑' n : ℕ, (2 * ((-((n : ℤ) + 1) : ℤ) : ℝ) + 1) ^ 2 *
        Real.exp (-β * (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) ^ 2) =
      ∑' n : ℕ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) := by
    refine tsum_congr fun n => ?_; push_cast; congr 1 <;> [ring; (congr 1; ring)]
  have hpos_cast : ∑' n : ℕ, (2 * ((n : ℤ) : ℝ) + 1) ^ 2 *
        Real.exp (-β * (((n : ℤ) : ℝ) + 1 / 2) ^ 2) =
      ∑' n : ℕ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) := by
    refine tsum_congr fun n => by simp
  rw [hneg, hpos_cast]
  have hs_nat : Summable (fun n : ℕ => (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
    (hsumZ.comp_injective Int.ofNat_injective).congr fun n => by simp
  have hzero_add := hs_nat.tsum_eq_zero_add
  have h0_term : (2 * ((0 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-β * (((0 : ℕ) : ℝ) + 1 / 2) ^ 2) =
      Real.exp (-β / 4) := by
    simp; congr 1; ring
  rw [h0_term] at hzero_add
  have hgeom : Summable (fun k : ℕ => Real.exp (-β / 4) * (9 * q ^ 2) * (3 * q ^ 4) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hq4).mul_left _
  have hle : ∀ k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-β * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) ≤
      Real.exp (-β / 4) * (9 * q ^ 2) * (3 * q ^ 4) ^ k := by
    intro k
    have hpoly : (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 9 * (3 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep : (2 * ((k + 2 : ℕ) : ℝ) + 1) ^ 2 ≤ 3 * (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [pow_succ (3 : ℝ) k]; linarith
    have hexp : Real.exp (-β * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) ≤ Real.exp (-β / 4) * q ^ 2 * (q ^ 4) ^ k := by
      have hpow : Real.exp (-β / 4) * q ^ 2 * (q ^ 4) ^ k = Real.exp (-β * (1 / 4 + 2 + 4 * (k : ℝ))) := by
        dsimp [q]
        rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
        congr 1; push_cast; ring
      rw [hpow]
      apply Real.exp_le_exp.mpr
      have hsq : 1 / 4 + 2 + 4 * (k : ℝ) ≤ (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
        rcases k with _ | k
        · norm_num
        · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          push_cast at hk1 ⊢; nlinarith
      nlinarith
    calc (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 * Real.exp (-β * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)
        ≤ (9 * (3 : ℝ) ^ k) * (Real.exp (-β / 4) * q ^ 2 * (q ^ 4) ^ k) :=
          mul_le_mul hpoly hexp (Real.exp_nonneg _) (by positivity)
      _ = Real.exp (-β / 4) * (9 * q ^ 2) * (3 * q ^ 4) ^ k := by rw [mul_pow]; ring
  have hs_shift : Summable (fun k : ℕ => (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
      Real.exp (-β * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)) :=
    hgeom.of_nonneg_of_le (fun _ => by positivity) hle
  have htail : ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
        Real.exp (-β * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) ≤
      Real.exp (-β / 4) * (9 * q ^ 2 / (1 - 3 * q ^ 4)) := by
    calc ∑' k : ℕ, (2 * ((k + 1 : ℕ) : ℝ) + 1) ^ 2 *
          Real.exp (-β * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2)
        ≤ ∑' k : ℕ, Real.exp (-β / 4) * (9 * q ^ 2) * (3 * q ^ 4) ^ k :=
          hs_shift.tsum_le_tsum hle hgeom
      _ = Real.exp (-β / 4) * (9 * q ^ 2) * (1 - 3 * q ^ 4)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq4]
      _ = Real.exp (-β / 4) * (9 * q ^ 2 / (1 - 3 * q ^ 4)) := by rw [div_eq_mul_inv]; ring
  rw [hzero_add]
  linarith

private lemma one_sub_prod_cos_half_le {m : Fin 3 → ℤ} (hm : m ∉ shellHalf 3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i) ≤
      4 * ‖dualHalfVec m‖ ^ 2 * (1 - phi_fcc y) := by
  have h4ge : (11 : ℝ) ≤ 4 * ‖dualHalfVec m‖ ^ 2 := by
    rw [dualHalfVec_norm_sq]
    have hne : fourNormHalf m ≠ 3 := fun h => hm ((mem_shellHalf_iff 3 m).mpr h)
    have hodd : ∀ z : ℤ, (2 * z + 1).natAbs ^ 2 = 1 ∨ 9 ≤ (2 * z + 1).natAbs ^ 2 := by
      intro z
      have h1 : 1 ≤ (2 * z + 1).natAbs := by omega
      have h2 : (2 * z + 1).natAbs % 2 = 1 := by omega
      by_cases h3 : (2 * z + 1).natAbs = 1
      · left; rw [h3]; norm_num
      · right; have : 3 ≤ (2 * z + 1).natAbs := by omega
        nlinarith
    have h11 : 11 ≤ fourNormHalf m := by
      unfold fourNormHalf at hne ⊢
      rcases hodd (m 0) with h0 | h0 <;> rcases hodd (m 1) with h1 | h1 <;> rcases hodd (m 2) with h2 | h2
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
    have hcast : (11 : ℝ) ≤ (fourNormHalf m : ℝ) := by exact_mod_cast h11
    linarith
  rcases le_or_gt (phi_fcc y) 0 with hphi | hphi
  · have hprod_ge : -1 ≤ ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i) := by
      rw [Fin.prod_univ_three]
      have h0 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0))
      have h1 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1))
      have h2 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ((m 2 : ℝ) + 1 / 2) * y 2))
      have h01 : |Real.cos (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0) *
          Real.cos (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1)| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (Real.cos (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0)),
          abs_nonneg (Real.cos (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1)),
          Real.abs_cos_le_one (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0),
          Real.abs_cos_le_one (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1)]
      have h01' := abs_le.mp h01
      nlinarith
    nlinarith
  · -- `phi_fcc y > 0`: shift `y` by `l i = ⌊y i + 1/2⌋` so `|x i| ≤ 1/2`
    let l : Fin 3 → ℤ := fun i => ⌊y i + 1 / 2⌋
    let x : Fin 3 → ℝ := fun i => y i - (l i : ℝ)
    have hx : ∀ i : Fin 3, |x i| ≤ 1 / 2 := fun i => abs_sub_round_le_half (y i)
    have hcos_x_nn : ∀ i : Fin 3, 0 ≤ Real.cos (Real.pi * x i) := fun i => by
      apply Real.cos_nonneg_of_mem_Icc
      have hxi := abs_le.mp (hx i)
      constructor <;> nlinarith [Real.pi_pos]
    have hcos_shift : ∀ (k : ℤ) (i : Fin 3),
        Real.cos (Real.pi * ((2 * k + 1 : ℤ) : ℝ) * y i) =
          (-1 : ℝ) ^ (l i) * Real.cos (((2 * k + 1 : ℤ) : ℝ) * (Real.pi * x i)) := by
      intro k i
      have harg : Real.pi * ((2 * k + 1 : ℤ) : ℝ) * y i =
          ((2 * k + 1 : ℤ) : ℝ) * (Real.pi * x i) + (((2 * k + 1) * l i : ℤ) : ℝ) * Real.pi := by
        dsimp [x]; push_cast; ring
      rw [harg, Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi, mul_zero, sub_zero]
      have hsign : (-1 : ℝ) ^ ((2 * k + 1) * l i) = (-1 : ℝ) ^ (l i) := by
        rw [show (2 * k + 1) * l i = 2 * (k * l i) + l i by ring,
          zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
      rw [hsign]; ring
    have hphi_eq : phi_fcc y =
        (-1 : ℝ) ^ (l 0 + l 1 + l 2) * (Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)) := by
      unfold phi_fcc
      have h0 := hcos_shift 0 0; have h1 := hcos_shift 0 1; have h2 := hcos_shift 0 2
      simp only [mul_zero, zero_add, Int.cast_one, mul_one, one_mul] at h0 h1 h2
      rw [h0, h1, h2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
      ring
    have hsign_one : (-1 : ℝ) ^ (l 0 + l 1 + l 2) = 1 := by
      have hPnn : 0 ≤ Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2) :=
        mul_nonneg (mul_nonneg (hcos_x_nn 0) (hcos_x_nn 1)) (hcos_x_nn 2)
      rcases Int.even_or_odd (l 0 + l 1 + l 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show k + k = 2 * k by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      · have hm1 : (-1 : ℝ) ^ (l 0 + l 1 + l 2) = -1 := by
          rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; norm_num
        rw [hm1] at hphi_eq
        nlinarith
    have hphi_P : phi_fcc y = Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2) := by
      rw [hphi_eq, hsign_one, one_mul]
    have hprod_eq : ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i) =
        ∏ i : Fin 3, Real.cos (((2 * m i + 1 : ℤ) : ℝ) * (Real.pi * x i)) := by
      rw [Fin.prod_univ_three, Fin.prod_univ_three]
      have ha : ∀ i : Fin 3, 2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i =
          Real.pi * ((2 * m i + 1 : ℤ) : ℝ) * y i := fun i => by push_cast; ring
      rw [ha 0, ha 1, ha 2, hcos_shift (m 0) 0, hcos_shift (m 1) 1, hcos_shift (m 2) 2]
      have hs : (-1 : ℝ) ^ (l 0) * (-1 : ℝ) ^ (l 1) * (-1 : ℝ) ^ (l 2) = 1 := by
        rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
        exact hsign_one
      calc (-1 : ℝ) ^ (l 0) * Real.cos (((2 * m 0 + 1 : ℤ) : ℝ) * (Real.pi * x 0)) *
            ((-1 : ℝ) ^ (l 1) * Real.cos (((2 * m 1 + 1 : ℤ) : ℝ) * (Real.pi * x 1))) *
            ((-1 : ℝ) ^ (l 2) * Real.cos (((2 * m 2 + 1 : ℤ) : ℝ) * (Real.pi * x 2)))
          = ((-1 : ℝ) ^ (l 0) * (-1 : ℝ) ^ (l 1) * (-1 : ℝ) ^ (l 2)) *
            (Real.cos (((2 * m 0 + 1 : ℤ) : ℝ) * (Real.pi * x 0)) *
             Real.cos (((2 * m 1 + 1 : ℤ) : ℝ) * (Real.pi * x 1)) *
             Real.cos (((2 * m 2 + 1 : ℤ) : ℝ) * (Real.pi * x 2))) := by ring
        _ = Real.cos (((2 * m 0 + 1 : ℤ) : ℝ) * (Real.pi * x 0)) *
            Real.cos (((2 * m 1 + 1 : ℤ) : ℝ) * (Real.pi * x 1)) *
            Real.cos (((2 * m 2 + 1 : ℤ) : ℝ) * (Real.pi * x 2)) := by rw [hs, one_mul]
    rw [hprod_eq, Fin.prod_univ_three]
    have h1 := one_sub_prod_three_le
      (Real.abs_cos_le_one (((2 * m 0 + 1 : ℤ) : ℝ) * (Real.pi * x 0)))
      (Real.abs_cos_le_one (((2 * m 1 + 1 : ℤ) : ℝ) * (Real.pi * x 1)))
      (Real.abs_cos_le_one (((2 * m 2 + 1 : ℤ) : ℝ) * (Real.pi * x 2)))
    have h2 : ∀ i : Fin 3,
        1 - Real.cos (((2 * m i + 1 : ℤ) : ℝ) * (Real.pi * x i)) ≤
          ((2 * m i + 1 : ℤ) : ℝ) ^ 2 * (1 - phi_fcc y) := by
      intro i
      have hci := one_sub_cos_int_mul_le (2 * m i + 1) (Real.pi * x i)
      have hle_phi : 1 - Real.cos (Real.pi * x i) ≤ 1 - phi_fcc y := by
        rw [hphi_P]
        have hc0 := hcos_x_nn 0; have hc1 := hcos_x_nn 1; have hc2 := hcos_x_nn 2
        have hb0 := Real.cos_le_one (Real.pi * x 0)
        have hb1 := Real.cos_le_one (Real.pi * x 1)
        have hb2 := Real.cos_le_one (Real.pi * x 2)
        fin_cases i
        · change 1 - Real.cos (Real.pi * x 0) ≤ 1 - Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)
          have : Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2) ≤ 1 := by nlinarith
          nlinarith
        · change 1 - Real.cos (Real.pi * x 1) ≤ 1 - Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)
          have : Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 2) ≤ 1 := by nlinarith
          nlinarith
        · change 1 - Real.cos (Real.pi * x 2) ≤ 1 - Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) * Real.cos (Real.pi * x 2)
          have : Real.cos (Real.pi * x 0) * Real.cos (Real.pi * x 1) ≤ 1 := by nlinarith
          nlinarith
      exact hci.trans (mul_le_mul_of_nonneg_left hle_phi (sq_nonneg _))
    have hnorm : 4 * ‖dualHalfVec m‖ ^ 2 =
        ((2 * m 0 + 1 : ℤ) : ℝ) ^ 2 + ((2 * m 1 + 1 : ℤ) : ℝ) ^ 2 + ((2 * m 2 + 1 : ℤ) : ℝ) ^ 2 := by
      rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
      push_cast; ring
    rw [hnorm]
    linarith [h2 0, h2 1, h2 2]

private lemma half_modes_tail_cost_bound {β : ℝ} (hβ : 0 < β) (hq4 : 3 * Real.exp (-β) ^ 4 < 1)
    (y : EuclideanSpace ℝ (Fin 3)) :
    let q := Real.exp (-β)
    (∑' m : Fin 3 → ℤ,
      if m ∈ shellHalf 3 then (0 : ℝ)
      else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) ≤
    (24 * Real.exp (-(3 / 4 : ℝ) * β) *
      ((1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2 - 1)) * (1 - phi_fcc y) := by
  intro q
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq2lt : q ^ 2 < 1 := by nlinarith
  have hsum_half := summable_dualHalf_exp hβ
  have hsum_tail_lhs : Summable (fun m : Fin 3 → ℤ =>
      if m ∈ shellHalf 3 then (0 : ℝ)
      else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) := by
    refine (hsum_half.mul_left 2).of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    · by_cases hm : m ∈ shellHalf 3
      · simp [hm]
      · simp only [if_neg hm]
        exact mul_nonneg (Real.exp_nonneg _) (by linarith [Real.cos_le_one (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)])
    · by_cases hm : m ∈ shellHalf 3
      · simp only [if_pos hm]; positivity
      · simp only [if_neg hm]
        have : 1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) ≤ 2 := by
          linarith [Real.neg_one_le_cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)]
        nlinarith [Real.exp_nonneg (-β * ‖dualHalfVec m‖ ^ 2)]
  -- Average over the 8 half-integer sign flips `s : Fin 3 → Bool`
  let flipH (s : Fin 3 → Bool) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun m i => if s i then m i else -1 - m i
      invFun := fun m i => if s i then m i else -1 - m i
      left_inv := fun m => by ext i; dsimp; cases s i <;> simp <;> omega
      right_inv := fun m => by ext i; dsimp; cases s i <;> simp <;> omega }
  have hflip_coord : ∀ (s : Fin 3 → Bool) (m : Fin 3 → ℤ) (i : Fin 3),
      ((flipH s m i : ℝ) + 1 / 2) = if s i then ((m i : ℝ) + 1 / 2) else -((m i : ℝ) + 1 / 2) := by
    intro s m i
    simp only [flipH, Equiv.coe_fn_mk]
    cases s i <;> simp <;> push_cast <;> ring
  have hflip_norm : ∀ (s : Fin 3 → Bool) (m : Fin 3 → ℤ),
      ‖dualHalfVec (flipH s m)‖ ^ 2 = ‖dualHalfVec m‖ ^ 2 := by
    intro s m
    rw [dualHalfVec, dualHalfVec, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Real.norm_eq_abs, sq_abs, hflip_coord]
    cases s i <;> simp <;> ring
  have hflip_mem : ∀ (s : Fin 3 → Bool) (m : Fin 3 → ℤ),
      flipH s m ∈ shellHalf 3 ↔ m ∈ shellHalf 3 := by
    intro s m
    rw [mem_shellHalf_iff, mem_shellHalf_iff]
    have h1 := dualHalfVec_norm_sq (flipH s m)
    have h2 := dualHalfVec_norm_sq m
    rw [hflip_norm s m] at h1
    have hcast : (fourNormHalf (flipH s m) : ℝ) = (fourNormHalf m : ℝ) := by linarith
    have heq : fourNormHalf (flipH s m) = fourNormHalf m := Nat.cast_injective hcast
    rw [heq]
  have havg_eq :
      (∑' m : Fin 3 → ℤ,
        if m ∈ shellHalf 3 then (0 : ℝ)
        else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
      ∑' m : Fin 3 → ℤ,
        if m ∈ shellHalf 3 then (0 : ℝ)
        else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i)) := by
    have h8 : ∀ s : Fin 3 → Bool,
        (∑' m : Fin 3 → ℤ,
          if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
        ∑' m : Fin 3 → ℤ,
          if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec (flipH s m)) y)) := by
      intro s
      conv_lhs => rw [← (flipH s).tsum_eq]
      refine tsum_congr fun m => by simp only [hflip_mem, hflip_norm]
    have hsum8 :
        8 * (∑' m : Fin 3 → ℤ,
          if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
        ∑' m : Fin 3 → ℤ,
          if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            ∑ s : Fin 3 → Bool, (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec (flipH s m)) y)) := by
      have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by simp
      rw [← hcard]
      have hcongr : ∑ s : Fin 3 → Bool,
          (∑' m : Fin 3 → ℤ,
            if m ∈ shellHalf 3 then (0 : ℝ)
            else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
              (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
          ∑ s : Fin 3 → Bool,
          (∑' m : Fin 3 → ℤ,
            if m ∈ shellHalf 3 then (0 : ℝ)
            else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
              (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec (flipH s m)) y))) :=
        Finset.sum_congr rfl fun s _ => h8 s
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hcongr
      rw [hcongr, ← Summable.tsum_finsetSum (fun s _ => by
        have hcomp := ((flipH s).summable_iff).mpr hsum_tail_lhs
        exact hcomp.congr fun m => by simp [hflip_mem, hflip_norm])]
      refine tsum_congr fun m => ?_
      by_cases hm : m ∈ shellHalf 3
      · simp [hm]
      · simp only [if_neg hm, Finset.mul_sum]
    have htrig8 : ∀ m : Fin 3 → ℤ,
        ∑ s : Fin 3 → Bool, (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec (flipH s m)) y)) =
        8 * (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i)) := by
      intro m
      let u0 := 2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0
      let u1 := 2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1
      let u2 := 2 * Real.pi * ((m 2 : ℝ) + 1 / 2) * y 2
      have hinner : ∀ s : Fin 3 → Bool,
          2 * Real.pi * @inner ℝ _ _ (dualHalfVec (flipH s m)) y =
            (if s 0 then u0 else -u0) + (if s 1 then u1 else -u1) + (if s 2 then u2 else -u2) := by
        intro s
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [dualHalfVec, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp, hflip_coord,
          u0, u1, u2]
        cases s 0 <;> cases s 1 <;> cases s 2 <;> simp <;> ring
      simp_rw [hinner, Fin.prod_univ_three]
      let eB : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
        { toFun := fun ⟨b0, b1, b2⟩ i => match i with | 0 => b0 | 1 => b1 | 2 => b2
          invFun := fun s => (s 0, s 1, s 2)
          left_inv := fun ⟨_, _, _⟩ => rfl
          right_inv := fun s => by ext i; fin_cases i <;> rfl }
      rw [← eB.sum_comp]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, eB, Equiv.coe_fn_mk, ite_true,
        Bool.false_eq_true, ↓reduceIte]
      simp only [Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg]
      dsimp [u0, u1, u2]
      ring
    simp_rw [htrig8] at hsum8
    have hmul8 :
        8 * (∑' m : Fin 3 → ℤ,
          if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
        8 * (∑' m : Fin 3 → ℤ,
          if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i))) := by
      rw [hsum8, ← tsum_mul_left]
      refine tsum_congr fun m => by by_cases hm : m ∈ shellHalf 3 <;> simp [hm]; ring
    linarith
  rw [havg_eq]
  -- Bound the tail by `(∑_{m ∉ shellHalf 3} 4 ‖m+1/2‖² exp(-β ‖m+1/2‖²)) * (1 - phi_fcc y)`
  have h1d_0 : Summable (fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
    (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
  have h1d_2 : Summable (fun n : ℤ => (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) := by
    have h1 := summable_exp_neg_int_sq_shift (by linarith : 0 < β / 2) (-1 / 2)
    refine (h1.mul_left (8 / β)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hexp : 1 + (β / 2) * ((n : ℝ) + 1 / 2) ^ 2 ≤ Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) := by
      linarith [Real.add_one_le_exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2)]
    have hpos : 0 < Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) := Real.exp_pos _
    have hmul : (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2) ≤ 8 / β := by
      rw [show -(β / 2) * ((n : ℝ) + 1 / 2) ^ 2 = -((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) by ring,
        Real.exp_neg, le_div_iff₀ hβ]
      have h1' : (β / 2) * ((n : ℝ) + 1 / 2) ^ 2 * (Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2))⁻¹ ≤ 1 := by
        calc (β / 2) * ((n : ℝ) + 1 / 2) ^ 2 * (Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2) * (Real.exp ((β / 2) * ((n : ℝ) + 1 / 2) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      have hsq : (2 * (n : ℝ) + 1) ^ 2 = 4 * ((n : ℝ) + 1 / 2) ^ 2 := by ring
      rw [hsq]; nlinarith
    have harg : ((n : ℝ) - (-1 / 2)) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by ring
    rw [harg]
    have hsplit : Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) =
        Real.exp (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2) * Real.exp (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]; nlinarith [Real.exp_nonneg (-(β / 2) * ((n : ℝ) + 1 / 2) ^ 2)]
  have hnorm_half : ∀ m : Fin 3 → ℤ, 4 * ‖dualHalfVec m‖ ^ 2 = ∑ i : Fin 3, (2 * (m i : ℝ) + 1) ^ 2 := by
    intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; ring
  have hprod_i : ∀ (i : Fin 3) (m : Fin 3 → ℤ),
      (2 * (m i : ℝ) + 1) ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
        ∏ j : Fin 3, (if j = i then (2 * (m j : ℝ) + 1) ^ 2 else 1) * Real.exp (-β * ((m j : ℝ) + 1 / 2) ^ 2) := by
    intro i m
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
      dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun j _ => by simp
  have hsum_i : ∀ i : Fin 3, Summable (fun m : Fin 3 → ℤ =>
      (2 * (m i : ℝ) + 1) ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := by
    intro i; simp_rw [hprod_i i]
    exact summable_fin3_prod (f := fun j n => (if j = i then (2 * (n : ℝ) + 1) ^ 2 else 1) *
      Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) fun j => by
      by_cases hj : j = i
      · subst hj; exact h1d_2.congr fun n => by
          simp [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      · exact h1d_0.congr fun n => by
          simp [hj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsum_4norm : Summable (fun m : Fin 3 → ℤ =>
      4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := by
    have hrew : (fun m : Fin 3 → ℤ => 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) =
        fun m => ∑ i : Fin 3, (2 * (m i : ℝ) + 1) ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) := by
      ext m; rw [hnorm_half, Finset.sum_mul]
    rw [hrew]; exact summable_sum fun i _ => hsum_i i
  have hsum_4norm_tail : Summable (fun m : Fin 3 → ℤ =>
      if m ∈ shellHalf 3 then (0 : ℝ)
      else 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) :=
    hsum_4norm.of_nonneg_of_le (fun m => by by_cases hm : m ∈ shellHalf 3 <;> simp [hm]; positivity)
      (fun m => by by_cases hm : m ∈ shellHalf 3 <;> simp [hm]; positivity)
  have hsum_mid : Summable (fun m : Fin 3 → ℤ =>
      if m ∈ shellHalf 3 then (0 : ℝ)
      else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
        (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i))) := by
    refine (hsum_4norm_tail.mul_right (1 - phi_fcc y)).of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    · by_cases hm : m ∈ shellHalf 3
      · simp [hm]
      · simp only [if_neg hm]
        apply mul_nonneg (Real.exp_nonneg _)
        rw [Fin.prod_univ_three]
        have h0 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0))
        have h1 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1))
        have h2 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * ((m 2 : ℝ) + 1 / 2) * y 2))
        have h01 : |Real.cos (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0) *
            Real.cos (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (Real.cos (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0)),
            abs_nonneg (Real.cos (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1)),
            Real.abs_cos_le_one (2 * Real.pi * ((m 0 : ℝ) + 1 / 2) * y 0),
            Real.abs_cos_le_one (2 * Real.pi * ((m 1 : ℝ) + 1 / 2) * y 1)]
        have h01' := abs_le.mp h01
        nlinarith
    · by_cases hm : m ∈ shellHalf 3
      · simp [hm]
      · simp only [if_neg hm]
        have hpt := one_sub_prod_cos_half_le hm y
        calc Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
              (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i))
            ≤ Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * (4 * ‖dualHalfVec m‖ ^ 2 * (1 - phi_fcc y)) :=
              mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg _)
          _ = 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * (1 - phi_fcc y) := by ring
  have hle_tail :
      (∑' m : Fin 3 → ℤ,
        if m ∈ shellHalf 3 then (0 : ℝ)
        else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i))) ≤
      (∑' m : Fin 3 → ℤ,
        if m ∈ shellHalf 3 then (0 : ℝ)
        else 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) * (1 - phi_fcc y) := by
    rw [← tsum_mul_right]
    refine hsum_mid.tsum_le_tsum (fun m => ?_) (hsum_4norm_tail.mul_right _)
    by_cases hm : m ∈ shellHalf 3
    · simp [hm]
    · simp only [if_neg hm]
      have hpt := one_sub_prod_cos_half_le hm y
      calc Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * ((m i : ℝ) + 1 / 2) * y i))
          ≤ Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * (4 * ‖dualHalfVec m‖ ^ 2 * (1 - phi_fcc y)) :=
            mul_le_mul_of_nonneg_left hpt (Real.exp_nonneg _)
        _ = 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * (1 - phi_fcc y) := by ring
  -- Evaluate the total `∑' m, 4 ‖m+1/2‖² exp(-β ‖m+1/2‖²)` minus the `shellHalf 3` part
  have hsplit := tsum_eq_finset_sum_add_ite hsum_4norm (shellHalf 3)
  have hhead : ∑ m ∈ shellHalf 3, 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
      24 * Real.exp (-(3 / 4 : ℝ) * β) := by
    have hterm : ∀ m ∈ shellHalf 3,
        4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) = 3 * Real.exp (-(3 / 4 : ℝ) * β) := by
      intro m hm
      rw [dualHalfVec_norm_sq, (mem_shellHalf_iff 3 m).mp hm]
      have h1 : (4 : ℝ) * (((3 : ℕ) : ℝ) / 4) = 3 := by norm_num
      have h2 : -β * (((3 : ℕ) : ℝ) / 4) = -(3 / 4 : ℝ) * β := by norm_num; ring
      rw [h1, h2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, shellHalf_three_card, nsmul_eq_mul]
    ring
  have htotal : ∑' m : Fin 3 → ℤ, 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
      3 * (∑' n : ℤ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) *
        (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2 := by
    have hcoord : ∀ i : Fin 3,
        ∑' m : Fin 3 → ℤ, (2 * (m i : ℝ) + 1) ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
          (∑' n : ℤ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) *
            (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2 := by
      intro i; simp_rw [hprod_i i]
      have htp := tsum_fin3_prod (f := fun j n => (if j = i then (2 * (n : ℝ) + 1) ^ 2 else 1) *
        Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) fun j => by
        by_cases hj : j = i
        · subst hj; exact h1d_2.congr fun n => by
            simp [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        · exact h1d_0.congr fun n => by
            simp [hj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
      rw [← htp, Fin.prod_univ_three]
      fin_cases i <;> simp <;> ring
    have hrew : (fun m : Fin 3 → ℤ => 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) =
        fun m => ∑ i : Fin 3, (2 * (m i : ℝ) + 1) ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) := by
      ext m; rw [hnorm_half, Finset.sum_mul]
    rw [hrew, Summable.tsum_finsetSum (fun i _ => hsum_i i)]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num; ring
  have hb0 := tsum_exp_neg_half_sq_le hβ
  have hb2 := tsum_half_sq_le hβ hq4
  have hS0_nn : 0 ≤ ∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) := tsum_nonneg fun _ => Real.exp_nonneg _
  have hS2_nn : 0 ≤ ∑' n : ℤ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) :=
    tsum_nonneg fun _ => by positivity
  have hS0_sq : (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2 ≤
      (2 * Real.exp (-β / 4) / (1 - q ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hS0_nn hb0 2
  have hcube : Real.exp (-β / 4) * Real.exp (-β / 4) ^ 2 = Real.exp (-(3 / 4 : ℝ) * β) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have htotal_le : ∑' m : Fin 3 → ℤ, 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2) ≤
      24 * Real.exp (-(3 / 4 : ℝ) * β) *
        ((1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2) := by
    rw [htotal]
    have hprod := mul_le_mul hb2 hS0_sq (sq_nonneg _) (by positivity)
    calc 3 * (∑' n : ℤ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) *
          (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2
        = 3 * ((∑' n : ℤ, (2 * (n : ℝ) + 1) ^ 2 * Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) *
          (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 2) := by ring
      _ ≤ 3 * (2 * Real.exp (-β / 4) * (1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) *
          (2 * Real.exp (-β / 4) / (1 - q ^ 2)) ^ 2) := by linarith
      _ = 24 * (Real.exp (-β / 4) * Real.exp (-β / 4) ^ 2) *
          ((1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2) := by ring
      _ = 24 * Real.exp (-(3 / 4 : ℝ) * β) *
          ((1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2) := by rw [hcube]
  have htail_coeff : (∑' m : Fin 3 → ℤ,
      if m ∈ shellHalf 3 then (0 : ℝ)
      else 4 * ‖dualHalfVec m‖ ^ 2 * Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) ≤
      24 * Real.exp (-(3 / 4 : ℝ) * β) *
        ((1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2 - 1) := by
    linarith [hsplit, hhead, htotal_le]
  exact hle_tail.trans (mul_le_mul_of_nonneg_right htail_coeff (one_sub_phi_fcc_nonneg y))

private lemma dual_bounds_common {a qHi q14Hi : ℝ} (ha : 0 < a)
    (hqHi_pos : 0 < qHi) (hqHi_lt : qHi ≤ 23 / 1000)
    (hq_le : Real.exp (-(Real.pi ^ 2 / a)) ≤ qHi)
    (hq14_le : Real.exp (-(Real.pi ^ 2 / a) / 4) ≤ q14Hi) (hq14_nn : 0 ≤ q14Hi) :
    let β := Real.pi ^ 2 / a
    let Bw := 8 * Real.exp (-(3 / 4 : ℝ) * β)
    let cInt := (6 * (2 / (1 - 4 * qHi ^ 3)) * (1 + 2 * qHi / (1 - qHi)) ^ 2 / 8) * q14Hi
    let cTail := 3 * ((1 + 9 * qHi ^ 2 / (1 - 3 * qHi ^ 4)) * (1 / (1 - qHi ^ 2)) ^ 2 - 1)
    let H := ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)
    let I := ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)
    (1 : ℝ) ≤ I ∧
    H ≤ 8 * q14Hi ^ 3 / (1 - qHi ^ 2) ^ 3 ∧
    Bw ≤ H ∧
    (∀ y : EuclideanSpace ℝ (Fin 3),
      W_minus a + (1 - cInt) * Bw * (1 + phi_fcc y) ≤ W_fcc a y) ∧
    (∀ y : EuclideanSpace ℝ (Fin 3),
      W_fcc a 0 - W_fcc a y ≤ (1 + cInt + cTail) * Bw * (1 - phi_fcc y)) := by
  intro β Bw cInt cTail H I
  have hβ : 0 < β := by positivity
  set q := Real.exp (-β)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hq4 : 4 * q ^ 3 < 1 := by
    have h3 : q ^ 3 ≤ qHi ^ 3 := pow_le_pow_left₀ hq0 hq_le 3
    have : qHi ^ 3 ≤ (23 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hqHi_pos.le hqHi_lt 3
    norm_num at this; linarith
  have hq4' : 3 * q ^ 4 < 1 := by
    have h4 : q ^ 4 ≤ qHi ^ 4 := pow_le_pow_left₀ hq0 hq_le 4
    have : qHi ^ 4 ≤ (23 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hqHi_pos.le hqHi_lt 4
    norm_num at this; linarith
  have hsum_int := summable_dualInt_exp hβ
  have hsum_half := summable_dualHalf_exp hβ
  -- 1. `1 ≤ I`
  have hI1 : (1 : ℝ) ≤ I := by
    have h0 := hsum_int.le_tsum (0 : Fin 3 → ℤ) (fun _ _ => Real.exp_nonneg _)
    have hzero : ‖dualIntVec (0 : Fin 3 → ℤ)‖ = 0 := by
      have : dualIntVec (0 : Fin 3 → ℤ) = 0 := by ext i; simp [dualIntVec, toEuclid3]
      simp [this]
    simpa [I, hzero] using h0
  -- 2. `H ≤ 8 * q14Hi ^ 3 / (1 - qHi ^ 2) ^ 3`
  have hH_eq : H = (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 3 := by
    dsimp [H]
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-β * ((m i : ℝ) + 1 / 2) ^ 2) := by
      intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have hs_half : Summable (fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
      (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
    have h1 := tsum_fin3_prod (f := fun _ n => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2))
      fun _ => hs_half.congr fun _ => by simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [← h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hH_ub : H ≤ 8 * q14Hi ^ 3 / (1 - qHi ^ 2) ^ 3 := by
    rw [hH_eq]
    have h1d := tsum_exp_neg_half_sq_le hβ
    have hden : 0 < 1 - qHi ^ 2 := by nlinarith
    have hden_le : 1 - qHi ^ 2 ≤ 1 - q ^ 2 := by nlinarith
    have h1d' : ∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) ≤ 2 * q14Hi / (1 - qHi ^ 2) :=
      h1d.trans (div_le_div₀ (by positivity) (by linarith) hden hden_le)
    have hcube := pow_le_pow_left₀ (tsum_nonneg fun _ => Real.exp_nonneg _) h1d' 3
    calc (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 3
        ≤ (2 * q14Hi / (1 - qHi ^ 2)) ^ 3 := hcube
      _ = 8 * q14Hi ^ 3 / (1 - qHi ^ 2) ^ 3 := by rw [div_pow]; ring
  -- 3. `Bw ≤ H`
  have hBw_le_H : Bw ≤ H := by
    have hsplit := tsum_eq_finset_sum_add_ite hsum_half (shellHalf 3)
    have hhead : ∑ m ∈ shellHalf 3, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) = Bw := by
      have hterm : ∀ m ∈ shellHalf 3, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) = Real.exp (-(3 / 4 : ℝ) * β) := by
        intro m hm; rw [dualHalfVec_norm_sq, (mem_shellHalf_iff 3 m).mp hm]; congr 1; norm_num; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, shellHalf_three_card, nsmul_eq_mul]
      simp [Bw]
    have hnn : 0 ≤ ∑' m : Fin 3 → ℤ, if m ∈ shellHalf 3 then (0 : ℝ) else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) :=
      tsum_nonneg fun m => by by_cases hm : m ∈ shellHalf 3 <;> simp [hm]; exact Real.exp_nonneg _
    dsimp [H]; linarith
  -- Bound the integer-mode cost coefficient by `cInt * Bw`
  have hint_coeff : 2 * (∑' m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) ≤
      cInt * Bw := by
    rw [int_modes_coeff_factor hβ]
    have hb1 := tsum_exp_neg_int_sq_le hβ
    have hb2 := tsum_sq_exp_neg_int_sq_le hβ hq4
    have h1m : 0 < 1 - qHi := by linarith
    have h1m4 : 0 < 1 - 4 * qHi ^ 3 := by
      have : qHi ^ 3 ≤ (23 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hqHi_pos.le hqHi_lt 3
      norm_num at this; linarith
    have hS1 : ∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2) ≤ 1 + 2 * qHi / (1 - qHi) := by
      have hdiv : 2 * q / (1 - q) ≤ 2 * qHi / (1 - qHi) :=
        div_le_div₀ (by positivity) (by linarith) h1m (by linarith)
      linarith
    have hS2 : ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2) ≤ (2 / (1 - 4 * qHi ^ 3)) * q := by
      have h3 : q ^ 3 ≤ qHi ^ 3 := pow_le_pow_left₀ hq0 hq_le 3
      have hdiv : 2 * q / (1 - 4 * q ^ 3) ≤ 2 * q / (1 - 4 * qHi ^ 3) :=
        div_le_div_of_nonneg_left (by positivity) h1m4 (by linarith)
      have heq : 2 * q / (1 - 4 * qHi ^ 3) = (2 / (1 - 4 * qHi ^ 3)) * q := by ring
      linarith
    have hS1_nn : 0 ≤ ∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2) := tsum_nonneg fun _ => Real.exp_nonneg _
    have hS2_nn : 0 ≤ ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2) := tsum_nonneg fun _ => by positivity
    have hS1_sq : (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2 ≤ (1 + 2 * qHi / (1 - qHi)) ^ 2 :=
      pow_le_pow_left₀ hS1_nn hS1 2
    have hq_split : q = Real.exp (-β / 4) * Real.exp (-(3 / 4 : ℝ) * β) := by
      dsimp [q]; rw [← Real.exp_add]; congr 1; ring
    have hq_le_Bw : q ≤ q14Hi * (Bw / 8) := by
      rw [hq_split]; dsimp [Bw]
      have : 8 * Real.exp (-(3 / 4 : ℝ) * β) / 8 = Real.exp (-(3 / 4 : ℝ) * β) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hq14_le (Real.exp_nonneg _)
    have hprod := mul_le_mul hS2 hS1_sq (sq_nonneg _) (by positivity)
    calc 6 * (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) *
          (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2
        = 6 * ((∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) *
          (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2) := by ring
      _ ≤ 6 * ((2 / (1 - 4 * qHi ^ 3)) * q * (1 + 2 * qHi / (1 - qHi)) ^ 2) := by linarith
      _ = (6 * (2 / (1 - 4 * qHi ^ 3)) * (1 + 2 * qHi / (1 - qHi)) ^ 2) * q := by ring
      _ ≤ (6 * (2 / (1 - 4 * qHi ^ 3)) * (1 + 2 * qHi / (1 - qHi)) ^ 2) * (q14Hi * (Bw / 8)) := by
          apply mul_le_mul_of_nonneg_left hq_le_Bw (by positivity)
      _ = cInt * Bw := by dsimp [cInt]; ring
  refine ⟨hI1, hH_ub, hBw_le_H, ?_, ?_⟩
  · -- 4. Lower bound `W(y) - W_- ≥ (1 - cInt) * Bw * (1 + φ(y))`
    intro y
    have hsum_int_cos : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualIntVec m‖ ^ 2) * Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) :=
      hsum_int.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    have hsum_half_cos : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
      hsum_half.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    have hdiff : W_fcc a y - W_minus a =
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) -
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) := by
      rw [W_fcc_poisson ha y, W_minus_poisson ha]
      have h1 : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) +
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
        rw [← Summable.tsum_add hsum_half hsum_half_cos]; refine tsum_congr fun m => by ring
      have h2 : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) =
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) -
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) := by
        rw [← Summable.tsum_sub hsum_int hsum_int_cos]; refine tsum_congr fun m => by ring
      rw [h1, h2]; ring
    have hsum_hp : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) := by
      have heq : (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
          fun m => Real.exp (-β * ‖dualHalfVec m‖ ^ 2) +
            Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) := by
        ext m; ring
      rw [heq]; exact hsum_half.add hsum_half_cos
    have hhalf_ge : Bw * (1 + phi_fcc y) ≤
        ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
      rw [tsum_eq_finset_sum_add_ite hsum_hp (shellHalf 3)]
      have hhead : ∑ m ∈ shellHalf 3, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) =
          Bw * (1 + phi_fcc y) := by
        have hterm : ∀ m ∈ shellHalf 3,
            Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
              (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) =
            Real.exp (-(3 / 4 : ℝ) * β) *
              (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
          intro m hm; rw [dualHalfVec_norm_sq, (mem_shellHalf_iff 3 m).mp hm]; congr 2; norm_num; ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_one]
        have hphi3 := phiShellHalf_three_eq y
        unfold phiShellHalf at hphi3
        rw [shellHalf_three_card] at hphi3 ⊢
        have hcs : ∑ m ∈ shellHalf 3, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) = 8 * phi_fcc y := by
          norm_num at hphi3; linarith
        rw [hcs]; dsimp [Bw]; norm_num; ring
      have htail_nn : 0 ≤ ∑' m : Fin 3 → ℤ, if m ∈ shellHalf 3 then (0 : ℝ)
          else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
        tsum_nonneg fun m => by
          by_cases hm : m ∈ shellHalf 3
          · simp [hm]
          · simp only [if_neg hm]
            exact mul_nonneg (Real.exp_nonneg _) (by linarith [Real.neg_one_le_cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)])
      linarith
    have hint_le : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) ≤
        cInt * Bw * (1 + phi_fcc y) := by
      have h1 := int_modes_cost_bound ha y
      have hphi_nn : 0 ≤ 1 - |phi_fcc y| := by linarith [abs_phi_fcc_le_one y]
      have hphi_le : 1 - |phi_fcc y| ≤ 1 + phi_fcc y := by linarith [neg_le_abs (phi_fcc y)]
      have hcBw_nn : 0 ≤ cInt * Bw := by
        have h1m : 0 < 1 - qHi := by linarith
        have h1m4 : 0 < 1 - 4 * qHi ^ 3 := by
          have : qHi ^ 3 ≤ (23 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hqHi_pos.le hqHi_lt 3
          norm_num at this; linarith
        dsimp [cInt, Bw]; positivity
      exact h1.trans ((mul_le_mul_of_nonneg_right hint_coeff hphi_nn).trans
        (mul_le_mul_of_nonneg_left hphi_le hcBw_nn))
    linarith
  · -- 5. Upper bound `W(0) - W(y) ≤ (1 + cInt + cTail) * Bw * (1 - φ(y))`
    intro y
    have hsum_int_cos : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualIntVec m‖ ^ 2) * Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) :=
      hsum_int.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    have hsum_half_cos : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
      hsum_half.of_norm_bounded fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    have hdiff : W_fcc a 0 - W_fcc a y =
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) +
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) := by
      rw [W_fcc_poisson ha 0, W_fcc_poisson ha y]
      simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
      have h1 : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) =
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) -
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) := by
        rw [← Summable.tsum_sub hsum_int hsum_int_cos]; refine tsum_congr fun m => by ring
      have h2 : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) -
          (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
        rw [← Summable.tsum_sub hsum_half hsum_half_cos]; refine tsum_congr fun m => by ring
      rw [h1, h2]; ring
    have hint_le : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) ≤
        cInt * Bw * (1 - phi_fcc y) := by
      have h1 := int_modes_cost_bound ha y
      have hphi_nn : 0 ≤ 1 - |phi_fcc y| := by linarith [abs_phi_fcc_le_one y]
      have hphi_le : 1 - |phi_fcc y| ≤ 1 - phi_fcc y := by linarith [le_abs_self (phi_fcc y)]
      have hcBw_nn : 0 ≤ cInt * Bw := by
        have h1m : 0 < 1 - qHi := by linarith
        have h1m4 : 0 < 1 - 4 * qHi ^ 3 := by
          have : qHi ^ 3 ≤ (23 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ hqHi_pos.le hqHi_lt 3
          norm_num at this; linarith
        dsimp [cInt, Bw]; positivity
      exact h1.trans ((mul_le_mul_of_nonneg_right hint_coeff hphi_nn).trans
        (mul_le_mul_of_nonneg_left hphi_le hcBw_nn))
    have hsum_hm : Summable (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) := by
      have heq : (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
          fun m => Real.exp (-β * ‖dualHalfVec m‖ ^ 2) -
            Real.exp (-β * ‖dualHalfVec m‖ ^ 2) * Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) := by
        ext m; ring
      rw [heq]; exact hsum_half.sub hsum_half_cos
    have hhalf_split := tsum_eq_finset_sum_add_ite hsum_hm (shellHalf 3)
    have hhalf_head : ∑ m ∈ shellHalf 3, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) =
        Bw * (1 - phi_fcc y) := by
      have hterm : ∀ m ∈ shellHalf 3,
          Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) =
          Real.exp (-(3 / 4 : ℝ) * β) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
        intro m hm; rw [dualHalfVec_norm_sq, (mem_shellHalf_iff 3 m).mp hm]; congr 2; norm_num; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, mul_one]
      have hphi3 := phiShellHalf_three_eq y
      unfold phiShellHalf at hphi3
      rw [shellHalf_three_card] at hphi3 ⊢
      have hcs : ∑ m ∈ shellHalf 3, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) = 8 * phi_fcc y := by
        norm_num at hphi3; linarith
      rw [hcs]; dsimp [Bw]; norm_num; ring
    have hhalf_tail := half_modes_tail_cost_bound hβ hq4' y
    have htail_mono :
        24 * Real.exp (-(3 / 4 : ℝ) * β) *
          ((1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2 - 1) ≤
        cTail * Bw := by
      have hq2_le : q ^ 2 ≤ qHi ^ 2 := pow_le_pow_left₀ hq0 hq_le 2
      have hq4_le : q ^ 4 ≤ qHi ^ 4 := pow_le_pow_left₀ hq0 hq_le 4
      have hden4 : 0 < 1 - 3 * qHi ^ 4 := by
        have : qHi ^ 4 ≤ (23 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hqHi_pos.le hqHi_lt 4
        norm_num at this; linarith
      have hden2 : 0 < 1 - qHi ^ 2 := by nlinarith
      have h1 : 9 * q ^ 2 / (1 - 3 * q ^ 4) ≤ 9 * qHi ^ 2 / (1 - 3 * qHi ^ 4) :=
        div_le_div₀ (by positivity) (by linarith) hden4 (by linarith)
      have h2 : 1 / (1 - q ^ 2) ≤ 1 / (1 - qHi ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one hden2 (by linarith)
      have h2sq : (1 / (1 - q ^ 2)) ^ 2 ≤ (1 / (1 - qHi ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith)) h2 2
      have hprod : (1 + 9 * q ^ 2 / (1 - 3 * q ^ 4)) * (1 / (1 - q ^ 2)) ^ 2 ≤
          (1 + 9 * qHi ^ 2 / (1 - 3 * qHi ^ 4)) * (1 / (1 - qHi ^ 2)) ^ 2 :=
        mul_le_mul (by linarith) h2sq (sq_nonneg _) (by positivity)
      have heq : cTail * Bw = 24 * Real.exp (-(3 / 4 : ℝ) * β) *
          ((1 + 9 * qHi ^ 2 / (1 - 3 * qHi ^ 4)) * (1 / (1 - qHi ^ 2)) ^ 2 - 1) := by
        dsimp [cTail, Bw]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hhalf_tail' : (∑' m : Fin 3 → ℤ,
        if m ∈ shellHalf 3 then (0 : ℝ)
        else Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) ≤
        cTail * Bw * (1 - phi_fcc y) :=
      hhalf_tail.trans (mul_le_mul_of_nonneg_right htail_mono (one_sub_phi_fcc_nonneg y))
    linarith

private lemma row1_all_bounds {a : ℝ} (ha13 : 13 / 10 ≤ a) (ha2 : a ≤ 2) :
    0 < F_fcc a hShift ∧
    (∀ y : EuclideanSpace ℝ (Fin 3), F_fcc a hShift + (36 / 100 : ℝ) * steepB a * (1 + phi_fcc y) ≤ F_fcc a y) ∧
    (∀ y : EuclideanSpace ℝ (Fin 3), F_fcc a 0 - F_fcc a y ≤ (152 / 100 : ℝ) * steepB a * (1 - phi_fcc y)) ∧
    F_fcc a 0 ≤ (155 / 100 : ℝ) * F_fcc a hShift ∧
    1 + 2 * ((36 / 100 : ℝ) * steepB a) / F_fcc a hShift ≤ 119 / 100 := by
  have ha0 : 0 < a := by linarith
  have hq := exp_neg_pi_sq_div_le_row1 ha0 ha2
  have hq14 : Real.exp (-(Real.pi ^ 2 / a) / 4) ≤ 293 / 1000 := by
    have hpow4 : Real.exp (-(Real.pi ^ 2 / a) / 4) ^ 4 = Real.exp (-(Real.pi ^ 2 / a)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rcases le_or_gt (Real.exp (-(Real.pi ^ 2 / a) / 4)) (293 / 1000) with h | h
    · exact h
    · have : (293 / 1000 : ℝ) ^ 4 < Real.exp (-(Real.pi ^ 2 / a) / 4) ^ 4 :=
        pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      rw [hpow4] at this; norm_num at this; linarith
  obtain ⟨hI1, hH_ub, hBw_le_H, hWlow, hWup⟩ := dual_bounds_common ha0 (by norm_num) (by norm_num) hq hq14 (by norm_num)
  set C : ℝ := (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2)
  have hC : 0 < C := by positivity
  set β := Real.pi ^ 2 / a
  set Bw := 8 * Real.exp (-(3 / 4 : ℝ) * β)
  have hBw_nn : 0 ≤ Bw := by positivity
  have hF_eq : ∀ y, F_fcc a y = C * W_fcc a y := fun y => by
    unfold W_fcc; rw [mul_div_cancel₀ _ hC.ne']
  have hFm_eq : F_fcc a hShift = C * W_minus a := hF_eq hShift
  have hB_eq : steepB a = C * Bw := by unfold steepB; dsimp [C, Bw, β]
  have hH_num : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) ≤ 202 / 1000 := by
    have : 8 * (293 / 1000 : ℝ) ^ 3 / (1 - (73 / 10000 : ℝ) ^ 2) ^ 3 ≤ 202 / 1000 := by norm_num
    linarith
  have hWm_ge : (798 / 1000 : ℝ) ≤ W_minus a := by
    rw [W_minus_poisson ha0]; dsimp only [β] at hH_num; linarith
  have hFm_pos : 0 < F_fcc a hShift := by rw [hFm_eq]; nlinarith
  have hcInt_le : (6 * (2 / (1 - 4 * (73 / 10000 : ℝ) ^ 3)) *
      (1 + 2 * (73 / 10000 : ℝ) / (1 - 73 / 10000 : ℝ)) ^ 2 / 8) * (293 / 1000 : ℝ) ≤ 46 / 100 := by norm_num
  have hcTail_le : 3 * ((1 + 9 * (73 / 10000 : ℝ) ^ 2 / (1 - 3 * (73 / 10000 : ℝ) ^ 4)) *
      (1 / (1 - (73 / 10000 : ℝ) ^ 2)) ^ 2 - 1) ≤ 2 / 100 := by norm_num
  refine ⟨hFm_pos, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [hF_eq y, hFm_eq, hB_eq]
    have h1 := hWlow y
    have h2 : (36 / 100 : ℝ) * Bw * (1 + phi_fcc y) ≤
        (1 - (6 * (2 / (1 - 4 * (73 / 10000 : ℝ) ^ 3)) *
          (1 + 2 * (73 / 10000 : ℝ) / (1 - 73 / 10000 : ℝ)) ^ 2 / 8) * (293 / 1000 : ℝ)) *
        Bw * (1 + phi_fcc y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hBw_nn) (one_add_phi_fcc_nonneg y)
    have hW : W_minus a + (36 / 100 : ℝ) * Bw * (1 + phi_fcc y) ≤ W_fcc a y := by
      dsimp only [Bw, β] at h2 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hW hC.le
    have hlhs : C * W_minus a + (36 / 100 : ℝ) * (C * Bw) * (1 + phi_fcc y) =
        C * (W_minus a + (36 / 100 : ℝ) * Bw * (1 + phi_fcc y)) := by ring
    rw [hlhs]; exact hmul
  · intro y
    rw [hF_eq 0, hF_eq y, hB_eq]
    have h1 := hWup y
    have h2 : (1 + (6 * (2 / (1 - 4 * (73 / 10000 : ℝ) ^ 3)) *
          (1 + 2 * (73 / 10000 : ℝ) / (1 - 73 / 10000 : ℝ)) ^ 2 / 8) * (293 / 1000 : ℝ) +
        3 * ((1 + 9 * (73 / 10000 : ℝ) ^ 2 / (1 - 3 * (73 / 10000 : ℝ) ^ 4)) *
          (1 / (1 - (73 / 10000 : ℝ) ^ 2)) ^ 2 - 1)) * Bw * (1 - phi_fcc y) ≤
        (152 / 100 : ℝ) * Bw * (1 - phi_fcc y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hBw_nn) (one_sub_phi_fcc_nonneg y)
    have hW : W_fcc a 0 - W_fcc a y ≤ (152 / 100 : ℝ) * Bw * (1 - phi_fcc y) := by
      dsimp only [Bw, β] at h2 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hW hC.le
    have hlhs : C * W_fcc a 0 - C * W_fcc a y = C * (W_fcc a 0 - W_fcc a y) := by ring
    have hrhs : C * ((152 / 100 : ℝ) * Bw * (1 - phi_fcc y)) =
        (152 / 100 : ℝ) * (C * Bw) * (1 - phi_fcc y) := by ring
    rw [hlhs, ← hrhs]; exact hmul
  · rw [hF_eq 0, hFm_eq]
    have hW0 : W_fcc a 0 = (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) +
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := by
      rw [W_fcc_poisson ha0 0]; simp [β]
    have hWm := W_minus_poisson ha0
    have hrat : W_fcc a 0 ≤ (155 / 100 : ℝ) * W_minus a := by
      rw [hW0, hWm]; dsimp only [β] at hH_num ⊢; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hrat hC.le
    have hrhs : C * ((155 / 100 : ℝ) * W_minus a) = (155 / 100 : ℝ) * (C * W_minus a) := by ring
    rw [← hrhs]; exact hmul
  · rw [hB_eq, hFm_eq]
    have hdiv : 2 * ((36 / 100 : ℝ) * (C * Bw)) / (C * W_minus a) =
        2 * ((36 / 100 : ℝ) * Bw) / W_minus a := by
      field_simp [hC.ne']
    rw [hdiv]
    have hBw_num : Bw ≤ 202 / 1000 := le_trans hBw_le_H hH_num
    have hfrac : 2 * ((36 / 100 : ℝ) * Bw) / W_minus a ≤ 19 / 100 := by
      rw [div_le_iff₀ (by linarith : 0 < W_minus a)]
      nlinarith
    linarith

private lemma row2_all_bounds {a : ℝ} (ha2 : 2 ≤ a) (ha26 : a ≤ 26 / 10) :
    0 < F_fcc a hShift ∧
    (∀ y : EuclideanSpace ℝ (Fin 3), F_fcc a hShift + (18 / 100 : ℝ) * steepB a * (1 + phi_fcc y) ≤ F_fcc a y) ∧
    (∀ y : EuclideanSpace ℝ (Fin 3), F_fcc a 0 - F_fcc a y ≤ (168 / 100 : ℝ) * steepB a * (1 - phi_fcc y)) ∧
    F_fcc a 0 ≤ (3 : ℝ) * F_fcc a hShift ∧
    1 + 2 * ((18 / 100 : ℝ) * steepB a) / F_fcc a hShift ≤ 133 / 100 := by
  have ha0 : 0 < a := by linarith
  have hq := exp_neg_pi_sq_div_le_row2 ha0 ha26
  have hq14 : Real.exp (-(Real.pi ^ 2 / a) / 4) ≤ 39 / 100 := by
    have hpow4 : Real.exp (-(Real.pi ^ 2 / a) / 4) ^ 4 = Real.exp (-(Real.pi ^ 2 / a)) := by
      rw [← Real.exp_natCast_mul]; congr 1; ring
    rcases le_or_gt (Real.exp (-(Real.pi ^ 2 / a) / 4)) (39 / 100) with h | h
    · exact h
    · have : (39 / 100 : ℝ) ^ 4 < Real.exp (-(Real.pi ^ 2 / a) / 4) ^ 4 :=
        pow_lt_pow_left₀ h (by norm_num) (by norm_num)
      rw [hpow4] at this; norm_num at this; linarith
  obtain ⟨hI1, hH_ub, hBw_le_H, hWlow, hWup⟩ := dual_bounds_common ha0 (by norm_num) (by norm_num) hq hq14 (by norm_num)
  set C : ℝ := (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2)
  have hC : 0 < C := by positivity
  set β := Real.pi ^ 2 / a
  set Bw := 8 * Real.exp (-(3 / 4 : ℝ) * β)
  have hBw_nn : 0 ≤ Bw := by positivity
  have hF_eq : ∀ y, F_fcc a y = C * W_fcc a y := fun y => by
    unfold W_fcc; rw [mul_div_cancel₀ _ hC.ne']
  have hFm_eq : F_fcc a hShift = C * W_minus a := hF_eq hShift
  have hB_eq : steepB a = C * Bw := by unfold steepB; dsimp [C, Bw, β]
  have hH_num : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) ≤ 476 / 1000 := by
    have : 8 * (39 / 100 : ℝ) ^ 3 / (1 - (23 / 1000 : ℝ) ^ 2) ^ 3 ≤ 476 / 1000 := by norm_num
    linarith
  have hWm_ge : (524 / 1000 : ℝ) ≤ W_minus a := by
    rw [W_minus_poisson ha0]; dsimp only [β] at hH_num; linarith
  have hFm_pos : 0 < F_fcc a hShift := by rw [hFm_eq]; nlinarith
  have hcInt_le : (6 * (2 / (1 - 4 * (23 / 1000 : ℝ) ^ 3)) *
      (1 + 2 * (23 / 1000 : ℝ) / (1 - 23 / 1000 : ℝ)) ^ 2 / 8) * (39 / 100 : ℝ) ≤ 65 / 100 := by norm_num
  have hcTail_le : 3 * ((1 + 9 * (23 / 1000 : ℝ) ^ 2 / (1 - 3 * (23 / 1000 : ℝ) ^ 4)) *
      (1 / (1 - (23 / 1000 : ℝ) ^ 2)) ^ 2 - 1) ≤ 2 / 100 := by norm_num
  refine ⟨hFm_pos, ?_, ?_, ?_, ?_⟩
  · intro y
    rw [hF_eq y, hFm_eq, hB_eq]
    have h1 := hWlow y
    have h2 : (18 / 100 : ℝ) * Bw * (1 + phi_fcc y) ≤
        (1 - (6 * (2 / (1 - 4 * (23 / 1000 : ℝ) ^ 3)) *
          (1 + 2 * (23 / 1000 : ℝ) / (1 - 23 / 1000 : ℝ)) ^ 2 / 8) * (39 / 100 : ℝ)) *
        Bw * (1 + phi_fcc y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hBw_nn) (one_add_phi_fcc_nonneg y)
    have hW : W_minus a + (18 / 100 : ℝ) * Bw * (1 + phi_fcc y) ≤ W_fcc a y := by
      dsimp only [Bw, β] at h2 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hW hC.le
    have hlhs : C * W_minus a + (18 / 100 : ℝ) * (C * Bw) * (1 + phi_fcc y) =
        C * (W_minus a + (18 / 100 : ℝ) * Bw * (1 + phi_fcc y)) := by ring
    rw [hlhs]; exact hmul
  · intro y
    rw [hF_eq 0, hF_eq y, hB_eq]
    have h1 := hWup y
    have h2 : (1 + (6 * (2 / (1 - 4 * (23 / 1000 : ℝ) ^ 3)) *
          (1 + 2 * (23 / 1000 : ℝ) / (1 - 23 / 1000 : ℝ)) ^ 2 / 8) * (39 / 100 : ℝ) +
        3 * ((1 + 9 * (23 / 1000 : ℝ) ^ 2 / (1 - 3 * (23 / 1000 : ℝ) ^ 4)) *
          (1 / (1 - (23 / 1000 : ℝ) ^ 2)) ^ 2 - 1)) * Bw * (1 - phi_fcc y) ≤
        (168 / 100 : ℝ) * Bw * (1 - phi_fcc y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hBw_nn) (one_sub_phi_fcc_nonneg y)
    have hW : W_fcc a 0 - W_fcc a y ≤ (168 / 100 : ℝ) * Bw * (1 - phi_fcc y) := by
      dsimp only [Bw, β] at h2 ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left hW hC.le
    have hlhs : C * W_fcc a 0 - C * W_fcc a y = C * (W_fcc a 0 - W_fcc a y) := by ring
    have hrhs : C * ((168 / 100 : ℝ) * Bw * (1 - phi_fcc y)) =
        (168 / 100 : ℝ) * (C * Bw) * (1 - phi_fcc y) := by ring
    rw [hlhs, ← hrhs]; exact hmul
  · rw [hF_eq 0, hFm_eq]
    have hW0 : W_fcc a 0 = (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) +
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := by
      rw [W_fcc_poisson ha0 0]; simp [β]
    have hWm := W_minus_poisson ha0
    have hrat : W_fcc a 0 ≤ (3 : ℝ) * W_minus a := by
      rw [hW0, hWm]; dsimp only [β] at hH_num ⊢; nlinarith
    have hmul := mul_le_mul_of_nonneg_left hrat hC.le
    have hrhs : C * ((3 : ℝ) * W_minus a) = (3 : ℝ) * (C * W_minus a) := by ring
    rw [← hrhs]; exact hmul
  · rw [hB_eq, hFm_eq]
    have hdiv : 2 * ((18 / 100 : ℝ) * (C * Bw)) / (C * W_minus a) =
        2 * ((18 / 100 : ℝ) * Bw) / W_minus a := by
      field_simp [hC.ne']
    rw [hdiv]
    have hBw_num : Bw ≤ 476 / 1000 := le_trans hBw_le_H hH_num
    have hfrac : 2 * ((18 / 100 : ℝ) * Bw) / W_minus a ≤ 33 / 100 := by
      rw [div_le_iff₀ (by linarith : 0 < W_minus a)]
      nlinarith
    linarith

/-! ### Direct-space horizontal bounds for Row 3 (`a ≥ 2.6`) -/

private lemma F_fcc_shift_D3 (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 3 → ℤ) (hl : l ∈ D3) :
    F_fcc a (y + toEuclid3 l) = F_fcc a y := by
  unfold F_fcc
  let e : { n : Fin 3 → ℤ // n ∈ D3 } ≃ { n : Fin 3 → ℤ // n ∈ D3 } :=
    { toFun := fun v => ⟨v.1 + l, by
        rcases v.2 with ⟨k1, hk1⟩; rcases hl with ⟨k2, hk2⟩
        refine ⟨k1 + k2, ?_⟩
        change (v.1 0 + l 0) + (v.1 1 + l 1) + (v.1 2 + l 2) = (k1 + k2) + (k1 + k2)
        linarith⟩
      invFun := fun v => ⟨v.1 - l, by
        rcases v.2 with ⟨k1, hk1⟩; rcases hl with ⟨k2, hk2⟩
        refine ⟨k1 - k2, ?_⟩
        change (v.1 0 - l 0) + (v.1 1 - l 1) + (v.1 2 - l 2) = (k1 - k2) + (k1 - k2)
        linarith⟩
      left_inv := fun v => Subtype.ext (by ext i; simp)
      right_inv := fun v => Subtype.ext (by ext i; simp) }
  conv_lhs => rw [← e.tsum_eq]
  refine tsum_congr fun v => ?_
  congr 2
  have hsub : y + toEuclid3 l - toEuclid3 (v.1 + l) = y - toEuclid3 v.1 := by
    ext i; simp [toEuclid3]
  dsimp only [e, Equiv.coe_fn_mk]
  rw [hsub]

private lemma F_fcc_shift_odd (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 3 → ℤ) (hl : l ∉ D3) :
    F_fcc a (y + toEuclid3 l) = F_fcc a (hShift + y) := by
  let l' : Fin 3 → ℤ := fun i => l i - (if i = 0 then 1 else 0)
  have hl' : l' ∈ D3 := by
    have hodd : Odd (l 0 + l 1 + l 2) := Int.not_even_iff_odd.mp hl
    rcases hodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp [l']; omega
  have heq : y + toEuclid3 l = (hShift + y) + toEuclid3 l' := by
    ext i; fin_cases i <;> simp [toEuclid3, hShift, l'] <;> ring
  rw [heq, F_fcc_shift_D3 a (hShift + y) l' hl']

private lemma phi_fcc_shift_int (y : EuclideanSpace ℝ (Fin 3)) (l : Fin 3 → ℤ) :
    phi_fcc (y + toEuclid3 l) = (-1 : ℝ) ^ (l 0 + l 1 + l 2) * phi_fcc y := by
  unfold phi_fcc
  have hcoord : ∀ i : Fin 3, Real.cos (Real.pi * (y + toEuclid3 l) i) =
      (-1 : ℝ) ^ (l i) * Real.cos (Real.pi * y i) := fun i => by
    have harg : Real.pi * (y + toEuclid3 l) i = Real.pi * y i + (l i : ℝ) * Real.pi := by
      simp [toEuclid3]; ring
    rw [harg, Real.cos_add, Real.cos_int_mul_pi, Real.sin_int_mul_pi, mul_zero, sub_zero, mul_comm]
  rw [hcoord 0, hcoord 1, hcoord 2, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
    zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  ring

private lemma F_fcc_hShift_add_le {a : ℝ} (ha : 13 / 10 ≤ a) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ i : Fin 3, |x i| ≤ 1 / 2) :
    F_fcc a (hShift + x) ≤ F_fcc a x := by
  have ha0 : 0 < a := by linarith
  rw [F_fcc_eq_half_sum_prod ha0 (hShift + x), F_fcc_eq_half_sum_prod ha0 x]
  have h1_eq : (∏ i : Fin 3, ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - (hShift + x) i) ^ 2)) =
      ∏ i : Fin 3, ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - x i) ^ 2) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have h0 : (∑' n : ℤ, Real.exp (-a * ((n : ℝ) - (hShift + x) 0) ^ 2)) =
        ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - x 0) ^ 2) := by
      conv_lhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun n => ?_
      congr 2
      simp only [Equiv.coe_addRight, PiLp.add_apply, hShift, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      push_cast; ring
    have h1 : (hShift + x) 1 = x 1 := by simp [hShift]
    have h2 : (hShift + x) 2 = x 2 := by simp [hShift]
    rw [h0, h1, h2]
  have h2_eq : (∏ i : Fin 3, ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - (hShift + x) i) ^ 2)) =
      -(∏ i : Fin 3, ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x i) ^ 2)) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three]
    have h0 : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - (hShift + x) 0) ^ 2)) =
        -(∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x 0) ^ 2)) := by
      rw [← tsum_neg]
      conv_lhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun n => ?_
      simp only [Equiv.coe_addRight, PiLp.add_apply, hShift, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      have hs : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
      have harg : ((n + 1 : ℤ) : ℝ) - (1 + x 0) = (n : ℝ) - x 0 := by push_cast; ring
      rw [hs, harg]; ring
    have h1 : (hShift + x) 1 = x 1 := by simp [hShift]
    have h2 : (hShift + x) 2 = x 2 := by simp [hShift]
    rw [h0, h1, h2]; ring
  rw [h1_eq, h2_eq]
  have hprod_nn : 0 ≤ ∏ i : Fin 3, ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x i) ^ 2) :=
    Finset.prod_nonneg fun i _ => alt_gaussian_sum_nonneg ha (hx i)
  linarith

private lemma F_fcc_zero_hShift_bounds_row3 {a : ℝ} (ha : 26 / 10 ≤ a) :
    1 ≤ F_fcc a 0 ∧ F_fcc a 0 ≤ 108 / 100 ∧
    6 * Real.exp (-a) ≤ F_fcc a hShift ∧ F_fcc a hShift ≤ (61 / 10) * Real.exp (-a) := by
  have ha0 : 0 < a := by linarith
  set p := Real.exp (-a)
  have hp0 : 0 ≤ p := Real.exp_nonneg _
  have hp_le : p ≤ 75 / 1000 := le_trans (Real.exp_le_exp.mpr (by linarith)) exp_neg_26_10_le
  -- Split 1D Gaussian sums into even and odd integers
  let A : ℝ := ∑' k : ℤ, Real.exp (-a * (2 * (k : ℝ)) ^ 2)
  let B : ℝ := ∑' k : ℤ, Real.exp (-a * (2 * (k : ℝ) + 1) ^ 2)
  have hsumA : Summable (fun k : ℤ => Real.exp (-a * (2 * (k : ℝ)) ^ 2)) := by
    have h := summable_exp_neg_int_sq (by linarith : 0 < 4 * a)
    exact h.congr fun k => by congr 1; ring
  have hsumB : Summable (fun k : ℤ => Real.exp (-a * (2 * (k : ℝ) + 1) ^ 2)) := by
    have h := summable_exp_neg_int_sq_shift (by linarith : 0 < 4 * a) (-1 / 2)
    exact h.congr fun k => by congr 1; ring
  let eEO : ℤ × Bool ≃ ℤ :=
    { toFun := fun ⟨k, b⟩ => if b then 2 * k else 2 * k + 1
      invFun := fun n => (n / 2, decide (n % 2 = 0))
      left_inv := fun ⟨k, b⟩ => by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
          exact ⟨by omega, by simp [show ¬((2 * k + 1) % 2 = 0) by omega]⟩
        · simp only [↓reduceIte, Prod.mk.injEq]
          exact ⟨by omega, by simp [show (2 * k) % 2 = 0 by omega]⟩
      right_inv := fun n => by
        by_cases h : n % 2 = 0
        · simp only [decide_eq_true h, ↓reduceIte]; omega
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; omega }
  have hS_plus : (∑' n : ℤ, Real.exp (-a * (n : ℝ) ^ 2)) = A + B := by
    rw [← eEO.tsum_eq]
    have hprod : (∑' p : ℤ × Bool, Real.exp (-a * ((eEO p : ℤ) : ℝ) ^ 2)) =
        ∑' k : ℤ, ∑' b : Bool, Real.exp (-a * ((eEO (k, b) : ℤ) : ℝ) ^ 2) :=
      Summable.tsum_prod (eEO.summable_iff.mpr (summable_exp_neg_int_sq ha0))
    rw [hprod]
    have hinner : ∀ k : ℤ,
        (∑' b : Bool, Real.exp (-a * ((eEO (k, b) : ℤ) : ℝ) ^ 2)) =
          Real.exp (-a * (2 * (k : ℝ)) ^ 2) + Real.exp (-a * (2 * (k : ℝ) + 1) ^ 2) := fun k => by
      rw [tsum_bool]
      simp only [eEO, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_one]
      ring
    simp_rw [hinner]
    exact Summable.tsum_add hsumA hsumB
  have hS_minus : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * (n : ℝ) ^ 2)) = A - B := by
    have hsumm : Summable (fun n : ℤ => (-1 : ℝ) ^ n * Real.exp (-a * (n : ℝ) ^ 2)) :=
      (summable_exp_neg_int_sq ha0).of_norm_bounded fun n => by
        simp [abs_mul, Real.exp_nonneg]
    rw [← eEO.tsum_eq]
    have hprod : (∑' p : ℤ × Bool, (-1 : ℝ) ^ (eEO p) * Real.exp (-a * ((eEO p : ℤ) : ℝ) ^ 2)) =
        ∑' k : ℤ, ∑' b : Bool, (-1 : ℝ) ^ (eEO (k, b)) * Real.exp (-a * ((eEO (k, b) : ℤ) : ℝ) ^ 2) :=
      Summable.tsum_prod (eEO.summable_iff.mpr hsumm)
    rw [hprod]
    have hinner : ∀ k : ℤ,
        (∑' b : Bool, (-1 : ℝ) ^ (eEO (k, b)) * Real.exp (-a * ((eEO (k, b) : ℤ) : ℝ) ^ 2)) =
          Real.exp (-a * (2 * (k : ℝ)) ^ 2) - Real.exp (-a * (2 * (k : ℝ) + 1) ^ 2) := fun k => by
      rw [tsum_bool]
      simp only [eEO, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, Int.cast_one]
      have h1 : (-1 : ℝ) ^ (2 * k) = 1 := by
        rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      have h2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), h1, zpow_one]; norm_num
      rw [h1, h2]; ring
    simp_rw [hinner]
    exact Summable.tsum_sub hsumA hsumB
  have hF0_eq : F_fcc a 0 = A ^ 3 + 3 * A * B ^ 2 := by
    rw [F_fcc_eq_half_sum_prod ha0 0]
    simp only [PiLp.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hS_plus, hS_minus]; ring
  have hFh_eq : F_fcc a hShift = 3 * A ^ 2 * B + B ^ 3 := by
    rw [F_fcc_eq_half_sum_prod ha0 hShift, Fin.prod_univ_three, Fin.prod_univ_three]
    have hsh1 : (∑' n : ℤ, Real.exp (-a * ((n : ℝ) - hShift 0) ^ 2)) = A + B := by
      rw [← hS_plus]; conv_lhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun n => by simp [hShift]
    have hsh2 : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - hShift 0) ^ 2)) = -(A - B) := by
      rw [← hS_minus, ← tsum_neg]; conv_lhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
      refine tsum_congr fun n => ?_
      simp only [Equiv.coe_addRight, hShift, WithLp.ofLp_toLp, Matrix.cons_val_zero]
      have hs : (-1 : ℝ) ^ (n + 1) = -((-1 : ℝ) ^ n) := by
        rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
      have harg : ((n + 1 : ℤ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
      rw [hs, harg]; ring
    have h1 : hShift 1 = 0 := by simp [hShift]
    have h2 : hShift 2 = 0 := by simp [hShift]
    rw [hsh1, hsh2, h1, h2]
    simp only [sub_zero, hS_plus, hS_minus]
    ring
  -- Bounds on `A` and `B`
  have hA_lo : 1 ≤ A := by
    have := hsumA.le_tsum (0 : ℤ) (fun _ _ => Real.exp_nonneg _)
    simpa [A] using this
  have hA_hi : A ≤ 1001 / 1000 := by
    have h1 := tsum_exp_neg_int_sq_le (by linarith : 0 < 4 * a)
    have hA_eq : A = ∑' k : ℤ, Real.exp (-(4 * a) * (k : ℝ) ^ 2) := by
      dsimp [A]; refine tsum_congr fun k => by congr 1; ring
    rw [hA_eq]
    have hp4 : Real.exp (-(4 * a)) = p ^ 4 := by
      dsimp [p]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [hp4] at h1
    have hp4_le : p ^ 4 ≤ (75 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ hp0 hp_le 4
    have hdiv : 2 * p ^ 4 / (1 - p ^ 4) ≤ 2 * (75 / 1000 : ℝ) ^ 4 / (1 - (75 / 1000 : ℝ) ^ 4) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) (by linarith)
    norm_num at hdiv; linarith
  have hB_lo : 2 * p ≤ B := by
    have hsplit := tsum_eq_finset_sum_add_ite hsumB ({-1, 0} : Finset ℤ)
    have hhead : ∑ k ∈ ({-1, 0} : Finset ℤ), Real.exp (-a * (2 * (k : ℝ) + 1) ^ 2) = 2 * p := by
      rw [Finset.sum_pair (by norm_num : (-1 : ℤ) ≠ 0)]
      have h1 : -a * (2 * ((-1 : ℤ) : ℝ) + 1) ^ 2 = -a := by push_cast; ring
      have h2 : -a * (2 * ((0 : ℤ) : ℝ) + 1) ^ 2 = -a := by push_cast; ring
      rw [h1, h2]; dsimp [p]; ring
    have hnn : 0 ≤ ∑' k : ℤ, if k ∈ ({-1, 0} : Finset ℤ) then (0 : ℝ) else Real.exp (-a * (2 * (k : ℝ) + 1) ^ 2) :=
      tsum_nonneg fun k => by by_cases hk : k ∈ ({-1, 0} : Finset ℤ) <;> simp [hk]; exact Real.exp_nonneg _
    dsimp [B]; linarith
  have hB_hi : B ≤ (2001 / 1000 : ℝ) * p := by
    have h1 := tsum_exp_neg_half_sq_le (by linarith : 0 < 4 * a)
    have hB_eq : B = ∑' k : ℤ, Real.exp (-(4 * a) * ((k : ℝ) + 1 / 2) ^ 2) := by
      dsimp [B]; refine tsum_congr fun k => by congr 1; ring
    rw [hB_eq]
    have h4a : -(4 * a) / 4 = -a := by ring
    have hp4 : Real.exp (-(4 * a)) = p ^ 4 := by
      dsimp [p]; rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [h4a, hp4] at h1
    have hp8_le : (p ^ 4) ^ 2 ≤ ((75 / 1000 : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hp0 hp_le 4) 2
    have hdiv : 2 * p / (1 - (p ^ 4) ^ 2) ≤ 2 * p / (1 - ((75 / 1000 : ℝ) ^ 4) ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    have hnum : 2 * p / (1 - ((75 / 1000 : ℝ) ^ 4) ^ 2) ≤ (2001 / 1000 : ℝ) * p := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    dsimp [p] at hdiv hnum ⊢; linarith
  have hB_nn : 0 ≤ B := le_trans (by positivity) hB_lo
  have hB_num : B ≤ 151 / 1000 := by nlinarith
  rw [hF0_eq, hFh_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg B]
  · nlinarith [sq_nonneg A, sq_nonneg B]
  · have hA2 : 1 ≤ A ^ 2 := by nlinarith
    have hB3 : 0 ≤ B ^ 3 := pow_nonneg hB_nn 3
    nlinarith
  · have hA2 : A ^ 2 ≤ (1001 / 1000 : ℝ) ^ 2 := by nlinarith
    have hB2 : B ^ 2 ≤ (151 / 1000 : ℝ) ^ 2 := by nlinarith
    have h1 : 3 * A ^ 2 * B + B ^ 3 = (3 * A ^ 2 + B ^ 2) * B := by ring
    rw [h1]
    have h2 : 3 * A ^ 2 + B ^ 2 ≤ 3 * (1001 / 1000 : ℝ) ^ 2 + (151 / 1000 : ℝ) ^ 2 := by linarith
    nlinarith

private lemma F_fcc_ge_exp_mul_zero {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    Real.exp (-a * ‖x‖ ^ 2) * F_fcc a 0 ≤ F_fcc a x := by
  unfold F_fcc
  have hsum0 : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-a * ‖0 - toEuclid3 v.1‖ ^ 2)) := by
    have hall : Summable (fun n : Fin 3 → ℤ => Real.exp (-a * ‖toEuclid3 n‖ ^ 2)) :=
      (summable_dualInt_exp ha).congr fun n => rfl
    exact (hall.subtype (· ∈ D3)).congr fun v => by simp
  have hsumx : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-a * ‖x - toEuclid3 v.1‖ ^ 2)) := by
    have hnorm : ∀ n : Fin 3 → ℤ, Real.exp (-a * ‖x - toEuclid3 n‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-a * ((n i : ℝ) - x i) ^ 2) := by
      intro n; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by
        simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]; congr 2; ring
    have hall : Summable (fun n : Fin 3 → ℤ => Real.exp (-a * ‖x - toEuclid3 n‖ ^ 2)) := by
      simp_rw [hnorm]
      exact summable_fin3_prod (f := fun i n => Real.exp (-a * ((n : ℝ) - x i) ^ 2)) fun i =>
        (summable_exp_neg_int_sq_shift ha (x i)).congr fun _ => by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact hall.subtype (· ∈ D3)
  let negD3 : { n : Fin 3 → ℤ // n ∈ D3 } ≃ { n : Fin 3 → ℤ // n ∈ D3 } :=
    { toFun := fun v => ⟨-v.1, by
        rcases v.2 with ⟨k, hk⟩; refine ⟨-k, ?_⟩
        change -v.1 0 + -v.1 1 + -v.1 2 = -k + -k; omega⟩
      invFun := fun v => ⟨-v.1, by
        rcases v.2 with ⟨k, hk⟩; refine ⟨-k, ?_⟩
        change -v.1 0 + -v.1 1 + -v.1 2 = -k + -k; omega⟩
      left_inv := fun v => Subtype.ext (by ext i; simp)
      right_inv := fun v => Subtype.ext (by ext i; simp) }
  have hsum_plus : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-a * ‖x + toEuclid3 v.1‖ ^ 2)) := by
    refine (negD3.summable_iff.mpr hsumx).congr fun v => ?_
    have harg : x - toEuclid3 (-v.1) = x + toEuclid3 v.1 := by ext i; simp [toEuclid3]
    dsimp only [Function.comp_apply, negD3, Equiv.coe_fn_mk]
    rw [harg]
  have hsym : (∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, Real.exp (-a * ‖x - toEuclid3 v.1‖ ^ 2)) =
      ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
        (1 / 2 : ℝ) * (Real.exp (-a * ‖x - toEuclid3 v.1‖ ^ 2) + Real.exp (-a * ‖x + toEuclid3 v.1‖ ^ 2)) := by
    have hneg_eq : (∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, Real.exp (-a * ‖x - toEuclid3 v.1‖ ^ 2)) =
        ∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, Real.exp (-a * ‖x + toEuclid3 v.1‖ ^ 2) := by
      conv_lhs => rw [← negD3.tsum_eq]
      refine tsum_congr fun v => ?_
      have harg : x - toEuclid3 (-v.1) = x + toEuclid3 v.1 := by ext i; simp [toEuclid3]
      dsimp only [negD3, Equiv.coe_fn_mk]
      rw [harg]
    rw [tsum_mul_left, Summable.tsum_add hsumx hsum_plus, ← hneg_eq]
    ring
  rw [hsym, ← tsum_mul_left]
  refine (hsum0.mul_left _).tsum_le_tsum (fun v => ?_) ((hsumx.add hsum_plus).mul_left _)
  have h1 : ‖x - toEuclid3 v.1‖ ^ 2 = ‖x‖ ^ 2 + ‖toEuclid3 v.1‖ ^ 2 - 2 * @inner ℝ _ _ x (toEuclid3 v.1) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring
  have h2 : ‖x + toEuclid3 v.1‖ ^ 2 = ‖x‖ ^ 2 + ‖toEuclid3 v.1‖ ^ 2 + 2 * @inner ℝ _ _ x (toEuclid3 v.1) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [PiLp.add_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring
  rw [zero_sub, norm_neg, h1, h2]
  have hfact : (1 / 2 : ℝ) * (Real.exp (-a * (‖x‖ ^ 2 + ‖toEuclid3 v.1‖ ^ 2 - 2 * @inner ℝ _ _ x (toEuclid3 v.1))) +
        Real.exp (-a * (‖x‖ ^ 2 + ‖toEuclid3 v.1‖ ^ 2 + 2 * @inner ℝ _ _ x (toEuclid3 v.1)))) =
      Real.exp (-a * ‖x‖ ^ 2) * Real.exp (-a * ‖toEuclid3 v.1‖ ^ 2) *
        Real.cosh (2 * a * @inner ℝ _ _ x (toEuclid3 v.1)) := by
    rw [Real.cosh_eq, ← Real.exp_add]
    have e1 : Real.exp (-a * (‖x‖ ^ 2 + ‖toEuclid3 v.1‖ ^ 2 - 2 * @inner ℝ _ _ x (toEuclid3 v.1))) =
        Real.exp (-a * ‖x‖ ^ 2 + -a * ‖toEuclid3 v.1‖ ^ 2) * Real.exp (2 * a * @inner ℝ _ _ x (toEuclid3 v.1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-a * (‖x‖ ^ 2 + ‖toEuclid3 v.1‖ ^ 2 + 2 * @inner ℝ _ _ x (toEuclid3 v.1))) =
        Real.exp (-a * ‖x‖ ^ 2 + -a * ‖toEuclid3 v.1‖ ^ 2) * Real.exp (-(2 * a * @inner ℝ _ _ x (toEuclid3 v.1))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [hfact]
  exact le_mul_of_one_le_right (by positivity) (one_le_cosh' _)

private lemma prod_cos_bounds {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x i| ≤ 1 / 2) :
    let u := ‖x‖ ^ 2
    0 ≤ u ∧ u ≤ 3 / 4 ∧
    0 ≤ phi_fcc x ∧
    1 - Real.pi ^ 2 * u / 2 ≤ phi_fcc x ∧
    phi_fcc x ≤ (1 - 4 * u / 3) ^ 3 := by
  intro u
  have hu_eq : u = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    dsimp [u]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hxsq : ∀ i : Fin 3, (x i) ^ 2 ≤ 1 / 4 := fun i => by
    have h := abs_le.mp (hx i); nlinarith
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hu34 : u ≤ 3 / 4 := by linarith [hu_eq, hxsq 0, hxsq 1, hxsq 2]
  have hc_nn : ∀ i : Fin 3, 0 ≤ Real.cos (Real.pi * x i) := fun i => by
    apply Real.cos_nonneg_of_mem_Icc
    have h := abs_le.mp (hx i); constructor <;> nlinarith [Real.pi_pos]
  have hP_nn : 0 ≤ phi_fcc x := by
    unfold phi_fcc; exact mul_nonneg (mul_nonneg (hc_nn 0) (hc_nn 1)) (hc_nn 2)
  have hP_lo : 1 - Real.pi ^ 2 * u / 2 ≤ phi_fcc x := by
    unfold phi_fcc
    have h1 := one_sub_prod_three_le (Real.abs_cos_le_one (Real.pi * x 0))
      (Real.abs_cos_le_one (Real.pi * x 1)) (Real.abs_cos_le_one (Real.pi * x 2))
    have hc0 := cos_ge_one_sub_sq_div_two (Real.pi * x 0)
    have hc1 := cos_ge_one_sub_sq_div_two (Real.pi * x 1)
    have hc2 := cos_ge_one_sub_sq_div_two (Real.pi * x 2)
    rw [hu_eq]; nlinarith
  have hP_hi : phi_fcc x ≤ (1 - 4 * u / 3) ^ 3 := by
    unfold phi_fcc
    have ham := am_gm_three (hc_nn 0) (hc_nn 1) (hc_nn 2)
    have hc0 := cos_pi_le_one_sub_four_sq (hx 0)
    have hc1 := cos_pi_le_one_sub_four_sq (hx 1)
    have hc2 := cos_pi_le_one_sub_four_sq (hx 2)
    have hsum_le : Real.cos (Real.pi * x 0) + Real.cos (Real.pi * x 1) + Real.cos (Real.pi * x 2) ≤
        3 * (1 - 4 * u / 3) := by
      rw [hu_eq]; linarith
    have hsum_nn : 0 ≤ Real.cos (Real.pi * x 0) + Real.cos (Real.pi * x 1) + Real.cos (Real.pi * x 2) := by
      linarith [hc_nn 0, hc_nn 1, hc_nn 2]
    have hcube := pow_le_pow_left₀ hsum_nn hsum_le 3
    have hrhs : (3 * (1 - 4 * u / 3)) ^ 3 = 27 * (1 - 4 * u / 3) ^ 3 := by ring
    rw [hrhs] at hcube
    linarith
  exact ⟨hu0, hu34, hP_nn, hP_lo, hP_hi⟩

private lemma F_fcc_upper_row3 {a : ℝ} (ha : 26 / 10 ≤ a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a 0 - F_fcc a y ≤ (81 / 100 : ℝ) * a * (1 - phi_fcc y) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨_, hF0_hi, _, _⟩ := F_fcc_zero_hShift_bounds_row3 ha
  let l : Fin 3 → ℤ := fun i => ⌊y i + 1 / 2⌋
  let x : EuclideanSpace ℝ (Fin 3) := y - toEuclid3 l
  have hy_eq : y = x + toEuclid3 l := by ext i; simp [x]
  have hx : ∀ i : Fin 3, |x i| ≤ 1 / 2 := fun i => by
    have hxi : x i = y i - (⌊y i + 1 / 2⌋ : ℝ) := by simp [x, l, toEuclid3]
    rw [hxi]; exact abs_sub_round_le_half (y i)
  obtain ⟨hu0, hu34, hP_nn, _, hP_hi⟩ := prod_cos_bounds hx
  by_cases hl : l ∈ D3
  · have hFy : F_fcc a y = F_fcc a x := by rw [hy_eq, F_fcc_shift_D3 a x l hl]
    have hphi : phi_fcc y = phi_fcc x := by
      rw [hy_eq, phi_fcc_shift_int]
      rcases hl with ⟨k, hk⟩
      rw [hk, show k + k = 2 * k by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
    rw [hFy, hphi]
    have hge := F_fcc_ge_exp_mul_zero ha0 x
    have hexp : 1 - a * ‖x‖ ^ 2 ≤ Real.exp (-a * ‖x‖ ^ 2) := by
      linarith [Real.add_one_le_exp (-a * ‖x‖ ^ 2)]
    have hF0_nn : 0 ≤ F_fcc a 0 := tsum_nonneg fun _ => Real.exp_nonneg _
    have h1mP : 4 * ‖x‖ ^ 2 / 3 ≤ 1 - phi_fcc x := by
      have hs0 : 0 ≤ 1 - 4 * ‖x‖ ^ 2 / 3 := by linarith
      have hs1 : 1 - 4 * ‖x‖ ^ 2 / 3 ≤ 1 := by linarith
      have hsq : (1 - 4 * ‖x‖ ^ 2 / 3) ^ 2 ≤ 1 - 4 * ‖x‖ ^ 2 / 3 := by nlinarith
      have hcube : (1 - 4 * ‖x‖ ^ 2 / 3) ^ 3 ≤ 1 - 4 * ‖x‖ ^ 2 / 3 := by nlinarith
      linarith
    have hstep1 : F_fcc a 0 - F_fcc a x ≤ a * ‖x‖ ^ 2 * F_fcc a 0 := by nlinarith
    have hstep2 : a * ‖x‖ ^ 2 * F_fcc a 0 ≤ (108 / 100 : ℝ) * a * ‖x‖ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hF0_hi (show 0 ≤ a * ‖x‖ ^ 2 by positivity)
      linarith
    nlinarith
  · have hphi : phi_fcc y = -phi_fcc x := by
      rw [hy_eq, phi_fcc_shift_int]
      rcases Int.not_even_iff_odd.mp hl with ⟨k, hk⟩
      rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; ring
    have hFy_nn : 0 ≤ F_fcc a y := tsum_nonneg fun _ => Real.exp_nonneg _
    have h1m : 1 ≤ 1 - phi_fcc y := by linarith
    nlinarith

/-- Odd-sum vectors of norm² = 1 (`±e₀, ±e₁, ±e₂`). -/
private def oddShell1 : Finset (Fin 3 → ℤ) :=
  { ![1, 0, 0], ![-1, 0, 0], ![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1] }

/-- Odd-sum vectors of norm² = 3 (`(±1, ±1, ±1)`). -/
private def oddShell3 : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 3 => ({-1, 1} : Finset ℤ))

private lemma oddShell1_disjoint_oddShell3 : Disjoint oddShell1 oddShell3 := by
  rw [Finset.disjoint_left]
  intro w hw1 hw3
  rw [oddShell3, Fintype.mem_piFinset] at hw3
  simp only [oddShell1, Finset.mem_insert, Finset.mem_singleton] at hw1
  rcases hw1 with rfl | rfl | rfl | rfl | rfl | rfl
  · have := hw3 1; simp at this
  · have := hw3 1; simp at this
  · have := hw3 0; simp at this
  · have := hw3 0; simp at this
  · have := hw3 0; simp at this
  · have := hw3 0; simp at this

private lemma mem_oddShell1_not_D3 {w : Fin 3 → ℤ} (hw : w ∈ oddShell1) : w ∉ D3 := by
  simp only [oddShell1, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold D3; simp)

private lemma vec_ne_of_apply_ne {u v : Fin 3 → ℤ} {i : Fin 3} (h : u i ≠ v i) : u ≠ v :=
  fun heq => h (congr_fun heq i)

private lemma mem_oddShell3_not_D3 {w : Fin 3 → ℤ} (hw : w ∈ oddShell3) : w ∉ D3 := by
  rw [oddShell3, Fintype.mem_piFinset] at hw
  have h0 := hw 0; have h1 := hw 1; have h2 := hw 2
  simp only [Finset.mem_insert, Finset.mem_singleton] at h0 h1 h2
  unfold D3; simp only [Set.mem_setOf_eq, Int.even_iff]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    (rw [h0, h1, h2]; omega)

private lemma mem_oddShell1_iff (z : Fin 3 → ℤ) :
    z ∈ oddShell1 ↔ (z 0).natAbs ^ 2 + (z 1).natAbs ^ 2 + (z 2).natAbs ^ 2 = 1 := by
  constructor
  · intro hz
    simp only [oddShell1, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro hnat
    have h0 : (z 0).natAbs ≤ 1 := by nlinarith
    have h1 : (z 1).natAbs ≤ 1 := by nlinarith
    have h2 : (z 2).natAbs ≤ 1 := by nlinarith
    simp only [oddShell1, Finset.mem_insert, Finset.mem_singleton]
    by_cases c0 : (z 0).natAbs = 1
    · have hz1 : z 1 = 0 := by
        have : (z 1).natAbs ^ 2 = 0 := by rw [c0] at hnat; omega
        have : (z 1).natAbs = 0 := by nlinarith
        omega
      have hz2 : z 2 = 0 := by
        have : (z 2).natAbs ^ 2 = 0 := by rw [c0] at hnat; omega
        have : (z 2).natAbs = 0 := by nlinarith
        omega
      have hz0 : z 0 = 1 ∨ z 0 = -1 := by omega
      rcases hz0 with hz0 | hz0
      · left; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
      · right; left; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
    · have hz0 : z 0 = 0 := by omega
      by_cases c1 : (z 1).natAbs = 1
      · have hz2 : z 2 = 0 := by
          rw [hz0, c1] at hnat; simp at hnat; omega
        have hz1 : z 1 = 1 ∨ z 1 = -1 := by omega
        rcases hz1 with hz1 | hz1
        · right; right; left; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
        · right; right; right; left; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
      · have hz1 : z 1 = 0 := by omega
        have c2 : (z 2).natAbs = 1 := by
          rw [hz0, hz1] at hnat; simp at hnat; exact hnat
        have hz2 : z 2 = 1 ∨ z 2 = -1 := by omega
        rcases hz2 with hz2 | hz2
        · right; right; right; right; left; ext i; fin_cases i <;> simp [hz0, hz1, hz2]
        · right; right; right; right; right; ext i; fin_cases i <;> simp [hz0, hz1, hz2]

private lemma oddShell1_card : oddShell1.card = 6 := by
  unfold oddShell1
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp only [Finset.mem_singleton]
    exact vec_ne_of_apply_ne (i := 2) (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨vec_ne_of_apply_ne (i := 1) (by norm_num), vec_ne_of_apply_ne (i := 1) (by norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨vec_ne_of_apply_ne (i := 1) (by norm_num),
      vec_ne_of_apply_ne (i := 1) (by norm_num), vec_ne_of_apply_ne (i := 1) (by norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num),
      vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num)⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num),
      vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num),
      vec_ne_of_apply_ne (i := 0) (by norm_num)⟩

private lemma norm_sq_ge_five_of_not_shells {w : Fin 3 → ℤ} (hodd : w ∉ D3)
    (h1 : w ∉ oddShell1) (h3 : w ∉ oddShell3) : (5 : ℝ) ≤ ‖toEuclid3 w‖ ^ 2 := by
  have hsq_nat : 5 ≤ (w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 + (w 2).natAbs ^ 2 := by
    have hpar : (w 0 + w 1 + w 2) % 2 ≠ 0 := by
      intro he; apply hodd; exact ⟨(w 0 + w 1 + w 2) / 2, by omega⟩
    have hsum_odd : ((w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 + (w 2).natAbs ^ 2) % 2 = 1 := by
      have hmod : ∀ z : ℤ, ((z.natAbs ^ 2 : ℕ) : ℤ) % 2 = z % 2 := fun z => by
        have h1 : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
          push_cast; rw [← sq_abs z, Int.abs_eq_natAbs]
        rw [h1]; rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
          omega
        · have : (2 * k + 1) ^ 2 = 2 * (2 * k ^ 2 + 2 * k) + 1 := by ring
          omega
      have h0 := hmod (w 0); have h1' := hmod (w 1); have h2 := hmod (w 2)
      have hz : (((w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 + (w 2).natAbs ^ 2 : ℕ) : ℤ) % 2 = 1 := by
        push_cast at h0 h1' h2 ⊢; omega
      omega
    have hne1 : (w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 + (w 2).natAbs ^ 2 ≠ 1 :=
      fun heq => h1 ((mem_oddShell1_iff w).mpr heq)
    have hne3 : (w 0).natAbs ^ 2 + (w 1).natAbs ^ 2 + (w 2).natAbs ^ 2 ≠ 3 := by
      intro heq
      apply h3
      rw [oddShell3, Fintype.mem_piFinset]
      have h0 : (w 0).natAbs ^ 2 = 1 ∧ (w 1).natAbs ^ 2 = 1 ∧ (w 2).natAbs ^ 2 = 1 := by
        have hle : ∀ z : ℤ, z.natAbs ^ 2 = 0 ∨ z.natAbs ^ 2 = 1 ∨ 4 ≤ z.natAbs ^ 2 := fun z => by
          by_cases hz : z.natAbs ≤ 1
          · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hz with h | h <;> simp [h]
          · right; right
            have h2 : 2 ≤ z.natAbs := by omega
            have h4 : 2 * 2 ≤ z.natAbs * z.natAbs := Nat.mul_le_mul h2 h2
            simpa [sq] using h4
        rcases hle (w 0) with a0 | a0 | a0 <;> rcases hle (w 1) with a1 | a1 | a1 <;>
          rcases hle (w 2) with a2 | a2 | a2 <;> omega
      intro i
      simp only [Finset.mem_insert, Finset.mem_singleton]
      fin_cases i
      · change w 0 = -1 ∨ w 0 = 1
        have : (w 0).natAbs = 1 := by simpa [sq] using h0.1
        omega
      · change w 1 = -1 ∨ w 1 = 1
        have : (w 1).natAbs = 1 := by simpa [sq] using h0.2.1
        omega
      · change w 2 = -1 ∨ w 2 = 1
        have : (w 2).natAbs = 1 := by simpa [sq] using h0.2.2
        omega
    omega
  rw [toEuclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
  have hcast : ∀ z : ℤ, (z : ℝ) ^ 2 = (z.natAbs : ℝ) ^ 2 := fun z => by
    rw [← sq_abs (z : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [hcast (w 0), hcast (w 1), hcast (w 2)]
  exact_mod_cast hsq_nat

private lemma F_fcc_hShift_diff_decomp {a : ℝ} (ha : 26 / 10 ≤ a)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x i| ≤ 1 / 2) :
    6 * Real.exp (-a) * (Real.exp (-a * ‖x‖ ^ 2) * Real.cosh (2 * a * Real.sqrt (‖x‖ ^ 2 / 3)) - 1) +
    8 * Real.exp (-3 * a) * (Real.exp (-a * ‖x‖ ^ 2) *
      (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1) ≤
      F_fcc a (hShift + x) - F_fcc a hShift := by
  classical
  have ha0 : 0 < a := by linarith
  set u := ‖x‖ ^ 2
  obtain ⟨hu0, hu34, _, _, _⟩ := prod_cos_bounds hx
  -- Rewrite `F_fcc a (hShift + x)` and `F_fcc a hShift` as sums over `w : Fin 3 → ℤ` with `w ∉ D3`
  let e0 : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
  let eShift : { n : Fin 3 → ℤ // n ∈ D3 } ≃ { w : Fin 3 → ℤ // w ∈ D3ᶜ } :=
    { toFun := fun v => ⟨v.1 - e0, by
        rcases v.2 with ⟨k, hk⟩; intro ⟨m, hm⟩
        change (v.1 0 - e0 0) + (v.1 1 - e0 1) + (v.1 2 - e0 2) = m + m at hm
        simp only [e0, ↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide] at hm
        omega⟩
      invFun := fun w => ⟨w.1 + e0, by
        rcases Int.not_even_iff_odd.mp w.2 with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        change (w.1 0 + e0 0) + (w.1 1 + e0 1) + (w.1 2 + e0 2) = (k + 1) + (k + 1)
        simp only [e0, ↓reduceIte, Fin.isValue, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide]
        omega⟩
      left_inv := fun v => Subtype.ext (by ext i; simp)
      right_inv := fun w => Subtype.ext (by ext i; simp) }
  have hFhx : F_fcc a (hShift + x) =
      ∑' w : Fin 3 → ℤ, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2) := by
    unfold F_fcc
    rw [← eShift.symm.tsum_eq]
    have harg : ∀ w : { w : Fin 3 → ℤ // w ∈ D3ᶜ },
        hShift + x - toEuclid3 (eShift.symm w).1 = x - toEuclid3 w.1 := fun w => by
      ext i; fin_cases i <;> (simp [eShift, e0, hShift, toEuclid3]; try ring)
    simp_rw [harg]
    rw [tsum_subtype (D3ᶜ) (fun w : Fin 3 → ℤ => Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2))]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ D3
    · rw [if_pos hw, Set.indicator_of_notMem (by simpa using hw)]
    · rw [if_neg hw, Set.indicator_of_mem (by simpa using hw)]
  have hFh0 : F_fcc a hShift =
      ∑' w : Fin 3 → ℤ, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2) := by
    unfold F_fcc
    rw [← eShift.symm.tsum_eq]
    have harg : ∀ w : { w : Fin 3 → ℤ // w ∈ D3ᶜ },
        ‖hShift - toEuclid3 (eShift.symm w).1‖ = ‖toEuclid3 w.1‖ := fun w => by
      have : hShift - toEuclid3 (eShift.symm w).1 = -toEuclid3 w.1 := by
        ext i; fin_cases i <;> simp [eShift, e0, hShift, toEuclid3]
      rw [this, norm_neg]
    simp_rw [harg]
    rw [tsum_subtype (D3ᶜ) (fun w : Fin 3 → ℤ => Real.exp (-a * ‖toEuclid3 w‖ ^ 2))]
    refine tsum_congr fun w => ?_
    by_cases hw : w ∈ D3
    · rw [if_pos hw, Set.indicator_of_notMem (by simpa using hw)]
    · rw [if_neg hw, Set.indicator_of_mem (by simpa using hw)]
  -- Summability of both sums
  have hsum_x : Summable (fun w : Fin 3 → ℤ => if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) := by
    have hall : Summable (fun w : Fin 3 → ℤ => Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) := by
      have hnorm : ∀ w : Fin 3 → ℤ, Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2) =
          ∏ i : Fin 3, Real.exp (-a * ((w i : ℝ) - x i) ^ 2) := by
        intro w; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by
          simp only [PiLp.sub_apply, toEuclid3, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]; congr 2; ring
      simp_rw [hnorm]
      exact summable_fin3_prod (f := fun i n => Real.exp (-a * ((n : ℝ) - x i) ^ 2)) fun i =>
        (summable_exp_neg_int_sq_shift ha0 (x i)).congr fun _ => by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact hall.of_nonneg_of_le (fun w => by by_cases hw : w ∈ D3 <;> simp [hw]; exact Real.exp_nonneg _)
      (fun w => by by_cases hw : w ∈ D3 <;> simp [hw]; exact Real.exp_nonneg _)
  have hsum_0 : Summable (fun w : Fin 3 → ℤ => if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) := by
    have hall : Summable (fun w : Fin 3 → ℤ => Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) :=
      (summable_dualInt_exp ha0).congr fun _ => rfl
    exact hall.of_nonneg_of_le (fun w => by by_cases hw : w ∈ D3 <;> simp [hw]; exact Real.exp_nonneg _)
      (fun w => by by_cases hw : w ∈ D3 <;> simp [hw]; exact Real.exp_nonneg _)
  -- Split off `S = oddShell1 ∪ oddShell3`
  let S : Finset (Fin 3 → ℤ) := oddShell1 ∪ oddShell3
  rw [hFhx, hFh0, tsum_eq_finset_sum_add_ite hsum_x S, tsum_eq_finset_sum_add_ite hsum_0 S]
  -- Evaluate the `oddShell1` contribution
  have hs1_x : ∑ w ∈ oddShell1, (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
      2 * Real.exp (-a) * Real.exp (-a * u) *
        (Real.cosh (2 * a * x 0) + Real.cosh (2 * a * x 1) + Real.cosh (2 * a * x 2)) := by
    have hcongr : ∀ w ∈ oddShell1,
        (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
        Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2) := fun w hw => if_neg (mem_oddShell1_not_D3 hw)
    rw [Finset.sum_congr rfl hcongr]
    have hu_eq : u = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      dsimp [u]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have hpair : ∀ (v1 v2 : Fin 3 → ℤ) (c : ℝ),
        ‖x - toEuclid3 v1‖ ^ 2 = u + 1 - 2 * c →
        ‖x - toEuclid3 v2‖ ^ 2 = u + 1 + 2 * c →
        Real.exp (-a * ‖x - toEuclid3 v1‖ ^ 2) + Real.exp (-a * ‖x - toEuclid3 v2‖ ^ 2) =
          2 * Real.exp (-a) * Real.exp (-a * u) * Real.cosh (2 * a * c) := by
      intro v1 v2 c h1 h2
      rw [h1, h2, Real.cosh_eq]
      have e1 : Real.exp (-a * (u + 1 - 2 * c)) =
          Real.exp (-a) * Real.exp (-a * u) * Real.exp (2 * a * c) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have e2 : Real.exp (-a * (u + 1 + 2 * c)) =
          Real.exp (-a) * Real.exp (-a * u) * Real.exp (-(2 * a * c)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [e1, e2]; ring
    unfold oddShell1
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_insert, Finset.sum_singleton]
    · have hp0 := hpair ![1, 0, 0] ![-1, 0, 0] (x 0)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]; simp [toEuclid3]; ring)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]; simp [toEuclid3]; ring)
      have hp1 := hpair ![0, 1, 0] ![0, -1, 0] (x 1)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]; simp [toEuclid3]; ring)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]; simp [toEuclid3]; ring)
      have hp2 := hpair ![0, 0, 1] ![0, 0, -1] (x 2)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]; simp [toEuclid3]; ring)
        (by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]; simp [toEuclid3]; ring)
      linarith
    · simp only [Finset.mem_singleton]
      exact vec_ne_of_apply_ne (i := 2) (by norm_num)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨vec_ne_of_apply_ne (i := 1) (by norm_num), vec_ne_of_apply_ne (i := 1) (by norm_num)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨vec_ne_of_apply_ne (i := 1) (by norm_num),
        vec_ne_of_apply_ne (i := 1) (by norm_num), vec_ne_of_apply_ne (i := 1) (by norm_num)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num),
        vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num),
        vec_ne_of_apply_ne (i := 0) (by norm_num), vec_ne_of_apply_ne (i := 0) (by norm_num),
        vec_ne_of_apply_ne (i := 0) (by norm_num)⟩
  have hs1_0 : ∑ w ∈ oddShell1, (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) =
      6 * Real.exp (-a) := by
    have hterm : ∀ w ∈ oddShell1,
        (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) = Real.exp (-a) := by
      intro w hw
      rw [if_neg (mem_oddShell1_not_D3 hw)]
      simp only [oddShell1, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [toEuclid3])
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, oddShell1_card, nsmul_eq_mul]
    norm_num
  have hs1_ge : 6 * Real.exp (-a) * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1) ≤
      (∑ w ∈ oddShell1, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) -
      (∑ w ∈ oddShell1, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) := by
    rw [hs1_x, hs1_0]
    have havg := cosh_sqrt_avg_le (Finset.univ : Finset (Fin 3)) Finset.univ_nonempty (by linarith : 0 < 2 * a) (fun i => x i)
    have hcard : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by simp
    have hsumsq : ∑ i : Fin 3, (x i) ^ 2 = u := by
      dsimp [u]; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by simp
    rw [hcard, hsumsq, Fin.sum_univ_three] at havg
    have hmul : 3 * Real.cosh (2 * a * Real.sqrt (u / 3)) ≤
        Real.cosh (2 * a * x 0) + Real.cosh (2 * a * x 1) + Real.cosh (2 * a * x 2) := by linarith
    have hpos : 0 ≤ 2 * Real.exp (-a) * Real.exp (-a * u) := by positivity
    nlinarith
  -- Evaluate the `oddShell3` contribution
  have hs3_x : ∑ w ∈ oddShell3, (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
      8 * Real.exp (-3 * a) * Real.exp (-a * u) *
        (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) := by
    have hcongr : ∀ w ∈ oddShell3,
        (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
        Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2) := fun w hw => if_neg (mem_oddShell3_not_D3 hw)
    rw [Finset.sum_congr rfl hcongr]
    let S2 : Finset ℤ := {-1, 1}
    have hbij : ∑ w ∈ oddShell3, Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2) =
        ∑ s0 ∈ S2, ∑ s1 ∈ S2, ∑ s2 ∈ S2, Real.exp (-a * ‖x - toEuclid3 ![s0, s1, s2]‖ ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij (fun w _ => ((w 0, w 1), w 2)) ?_ ?_ ?_ ?_
      · intro w hw
        rw [oddShell3, Fintype.mem_piFinset] at hw
        simp only [Finset.mem_product]
        exact ⟨⟨hw 0, hw 1⟩, hw 2⟩
      · intro w₁ _ w₂ _ h
        ext i; fin_cases i
        · exact congr_arg (fun t => t.1.1) h
        · exact congr_arg (fun t => t.1.2) h
        · exact congr_arg (fun t => t.2) h
      · rintro ⟨⟨s0, s1⟩, s2⟩ h
        simp only [Finset.mem_product, S2, Finset.mem_insert, Finset.mem_singleton] at h
        refine ⟨![s0, s1, s2], ?_, by simp⟩
        rw [oddShell3, Fintype.mem_piFinset]
        intro i; fin_cases i <;> simp [h]
      · intro w _
        have hw : w = ![w 0, w 1, w 2] := by ext i; fin_cases i <;> rfl
        rw [← hw]
    rw [hbij]
    simp only [S2, Finset.sum_pair (by norm_num : (-1 : ℤ) ≠ 1)]
    have hu_eq : u = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
      dsimp [u]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have hterm : ∀ (s0 s1 s2 : ℤ), s0 ^ 2 = 1 → s1 ^ 2 = 1 → s2 ^ 2 = 1 →
        Real.exp (-a * ‖x - toEuclid3 ![s0, s1, s2]‖ ^ 2) =
        Real.exp (-3 * a) * Real.exp (-a * u) *
          (Real.exp (2 * a * (s0 : ℝ) * x 0) * Real.exp (2 * a * (s1 : ℝ) * x 1) * Real.exp (2 * a * (s2 : ℝ) * x 2)) := by
      intro s0 s1 s2 hs0 hs1 hs2
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hu_eq]
      simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have h0 : (s0 : ℝ) ^ 2 = 1 := by exact_mod_cast hs0
      have h1 : (s1 : ℝ) ^ 2 = 1 := by exact_mod_cast hs1
      have h2 : (s2 : ℝ) ^ 2 = 1 := by exact_mod_cast hs2
      nlinarith
    rw [hterm 1 1 1 rfl rfl rfl, hterm 1 1 (-1) rfl rfl rfl, hterm 1 (-1) 1 rfl rfl rfl,
      hterm 1 (-1) (-1) rfl rfl rfl, hterm (-1) 1 1 rfl rfl rfl, hterm (-1) 1 (-1) rfl rfl rfl,
      hterm (-1) (-1) 1 rfl rfl rfl, hterm (-1) (-1) (-1) rfl rfl rfl]
    simp only [Real.cosh_eq, Int.cast_one, Int.cast_neg, mul_one, mul_neg, neg_mul]
    ring
  have hs3_0 : ∑ w ∈ oddShell3, (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) =
      8 * Real.exp (-3 * a) := by
    have hterm : ∀ w ∈ oddShell3,
        (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) = Real.exp (-3 * a) := by
      intro w hw
      rw [if_neg (mem_oddShell3_not_D3 hw)]
      rw [oddShell3, Fintype.mem_piFinset] at hw
      have hsq : ∀ i : Fin 3, (w i : ℝ) ^ 2 = 1 := fun i => by
        have h := hw i; simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> (rw [h]; norm_num)
      rw [toEuclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, hsq 0, hsq 1, hsq 2]
      congr 1; ring
    have hcard : oddShell3.card = 8 := by
      rw [oddShell3, Fintype.card_piFinset]
      simp [Finset.card_pair (by norm_num : (-1 : ℤ) ≠ 1)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  -- Prove the tail (`w ∉ S`, `w ∉ D3`) has nonnegative excess via 24-element cyclic-sign averaging!
  have htail_ge :
      (∑' w : Fin 3 → ℤ, if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) ≤
      (∑' w : Fin 3 → ℤ, if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) := by
    let act (g : Fin 3 × (Fin 3 → Bool)) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
      { toFun := fun w i => if g.2 i then w (i + g.1) else -w (i + g.1)
        invFun := fun w i => if g.2 (i - g.1) then w (i - g.1) else -w (i - g.1)
        left_inv := fun w => by
          ext i; dsimp
          have h1 : (i - g.1) + g.1 = i := sub_add_cancel i g.1
          rw [h1]; cases g.2 (i - g.1) <;> simp
        right_inv := fun w => by
          ext i; dsimp
          have h1 : (i + g.1) - g.1 = i := add_sub_cancel_right i g.1
          rw [h1]; cases g.2 i <;> simp }
    have hact_norm : ∀ (g : Fin 3 × (Fin 3 → Bool)) (w : Fin 3 → ℤ),
        ‖toEuclid3 (act g w)‖ ^ 2 = ‖toEuclid3 w‖ ^ 2 := by
      intro g w
      rw [toEuclid3, toEuclid3, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have h1 : ∑ i : Fin 3, ‖(act g w i : ℝ)‖ ^ 2 = ∑ i : Fin 3, ‖(w (i + g.1) : ℝ)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [act, Equiv.coe_fn_mk, Real.norm_eq_abs, sq_abs]
        cases g.2 i <;> simp
      rw [h1]
      exact Equiv.sum_comp (Equiv.addRight g.1) (fun i => ‖(w i : ℝ)‖ ^ 2)
    have hact_D3 : ∀ (g : Fin 3 × (Fin 3 → Bool)) (w : Fin 3 → ℤ), act g w ∈ D3 ↔ w ∈ D3 := by
      rintro ⟨k, s⟩ w
      have hsum_sign : ∀ (s : Fin 3 → Bool) (z : Fin 3 → ℤ),
          Even ((if s 0 then z 0 else -z 0) + (if s 1 then z 1 else -z 1) + (if s 2 then z 2 else -z 2)) ↔
          Even (z 0 + z 1 + z 2) := fun s z => by
        simp only [Int.even_iff]
        cases s 0 <;> cases s 1 <;> cases s 2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
      unfold D3; simp only [Set.mem_setOf_eq, act, Equiv.coe_fn_mk]
      rw [hsum_sign s (fun i => w (i + k))]
      have hcyc : w (0 + k) + w (1 + k) + w (2 + k) = w 0 + w 1 + w 2 := by
        fin_cases k <;> simp <;> ring
      rw [hcyc]
    have hact_S : ∀ (g : Fin 3 × (Fin 3 → Bool)) (w : Fin 3 → ℤ), act g w ∈ S ↔ w ∈ S := by
      intro g w
      have h1 : act g w ∈ oddShell1 ↔ w ∈ oddShell1 := by
        have hmem1 : ∀ z : Fin 3 → ℤ, z ∈ oddShell1 ↔ ‖toEuclid3 z‖ ^ 2 = 1 := fun z => by
          rw [mem_oddShell1_iff, toEuclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
          have hcast : ∀ n : ℤ, (n : ℝ) ^ 2 = (n.natAbs : ℝ) ^ 2 := fun n => by
            rw [← sq_abs (n : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [hcast, hcast, hcast]
          constructor
          · intro h; exact_mod_cast h
          · intro h; exact_mod_cast h
        rw [hmem1, hmem1, hact_norm]
      have h3 : act g w ∈ oddShell3 ↔ w ∈ oddShell3 := by
        simp only [oddShell3, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, act, Equiv.coe_fn_mk]
        constructor
        · intro h i
          have := h (i - g.1)
          rw [sub_add_cancel] at this
          cases hgi : g.2 (i - g.1) <;> simp only [hgi, ↓reduceIte, Bool.false_eq_true] at this <;> omega
        · intro h i
          have := h (i + g.1)
          cases hgi : g.2 i <;> simp only [hgi, ↓reduceIte, Bool.false_eq_true] <;> omega
      simp only [S, Finset.mem_union, h1, h3]
    have hsum_tx : Summable (fun w : Fin 3 → ℤ =>
        if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) :=
      hsum_x.of_nonneg_of_le (fun w => by by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]; exact Real.exp_nonneg _)
        (fun w => by by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]; exact Real.exp_nonneg _)
    have hsum_t0 : Summable (fun w : Fin 3 → ℤ =>
        if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) :=
      hsum_0.of_nonneg_of_le (fun w => by by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]; exact Real.exp_nonneg _)
        (fun w => by by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]; exact Real.exp_nonneg _)
    have hcardG : (Fintype.card (Fin 3 × (Fin 3 → Bool)) : ℝ) = 24 := by simp
    have h24 : 24 * (∑' w : Fin 3 → ℤ,
          if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
        ∑' w : Fin 3 → ℤ,
          if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0
          else ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2) := by
      rw [← hcardG]
      have hcongr : ∑ g : Fin 3 × (Fin 3 → Bool),
          (∑' w : Fin 3 → ℤ, if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
          ∑ g : Fin 3 × (Fin 3 → Bool),
          (∑' w : Fin 3 → ℤ, if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2)) := by
        refine Finset.sum_congr rfl fun g _ => ?_
        conv_lhs => rw [← (act g).tsum_eq]
        refine tsum_congr fun w => by simp only [hact_S, hact_D3]
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hcongr
      rw [hcongr, ← Summable.tsum_finsetSum (fun g _ => by
        have hcomp := ((act g).summable_iff).mpr hsum_tx
        exact hcomp.congr fun w => by simp [hact_S, hact_D3])]
      refine tsum_congr fun w => ?_
      by_cases h1 : w ∈ S
      · simp [h1]
      · by_cases h2 : w ∈ D3 <;> simp [h1, h2]
    have hpt : ∀ w : Fin 3 → ℤ,
        (if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else 24 * Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) ≤
        (if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0
          else ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2)) := by
      intro w
      by_cases hwS : w ∈ S
      · simp [hwS]
      by_cases hwD : w ∈ D3
      · simp [hwS, hwD]
      simp only [if_neg hwS, if_neg hwD]
      have hd5 : (5 : ℝ) ≤ ‖toEuclid3 w‖ ^ 2 :=
        norm_sq_ge_five_of_not_shells hwD (fun h => hwS (Finset.mem_union_left _ h))
          (fun h => hwS (Finset.mem_union_right _ h))
      -- Pair `g = (k, s)` with `(k, !s)` so `∑_g exp(2a ⟨act g w, x⟩) = ∑_g cosh(2a ⟨act g w, x⟩)`
      let negG : (Fin 3 × (Fin 3 → Bool)) ≃ (Fin 3 × (Fin 3 → Bool)) :=
        { toFun := fun ⟨k, s⟩ => (k, fun i => !(s i))
          invFun := fun ⟨k, s⟩ => (k, fun i => !(s i))
          left_inv := fun ⟨k, s⟩ => by ext <;> simp
          right_inv := fun ⟨k, s⟩ => by ext <;> simp }
      have hneg_inner : ∀ g : Fin 3 × (Fin 3 → Bool),
          @inner ℝ _ _ (toEuclid3 (act (negG g) w)) x = -@inner ℝ _ _ (toEuclid3 (act g w)) x := by
        intro ⟨k, s⟩
        rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [negG, act, Equiv.coe_fn_mk, toEuclid3, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]
        cases s i <;> simp
      have hcosh_sum : ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2) =
          Real.exp (-a * ‖toEuclid3 w‖ ^ 2) * Real.exp (-a * u) *
            ∑ g : Fin 3 × (Fin 3 → Bool), Real.cosh (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x) := by
        have hterm : ∀ g : Fin 3 × (Fin 3 → Bool),
            Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2) =
            Real.exp (-a * ‖toEuclid3 w‖ ^ 2) * Real.exp (-a * u) *
              Real.exp (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x) := fun g => by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          have hsub : ‖x - toEuclid3 (act g w)‖ ^ 2 =
              u + ‖toEuclid3 (act g w)‖ ^ 2 - 2 * @inner ℝ _ _ (toEuclid3 (act g w)) x := by
            dsimp [u]
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
              PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
            simp only [PiLp.sub_apply, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
            ring
          rw [hsub, hact_norm]; ring
        simp_rw [hterm, ← Finset.mul_sum]
        congr 1
        have h1 : ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x) =
            ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-(2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x)) := by
          conv_lhs => rw [← negG.sum_comp]
          refine Finset.sum_congr rfl fun g _ => by rw [hneg_inner g]; ring_nf
        have h2 : ∑ g : Fin 3 × (Fin 3 → Bool), Real.cosh (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x) =
            (1 / 2 : ℝ) * ((∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x)) +
              (∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-(2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x)))) := by
          simp_rw [Real.cosh_eq, ← Finset.sum_div, Finset.sum_add_distrib]; ring
        linarith
      rw [hcosh_sum]
      -- Compute the mean square `(1/24) ∑_g ⟨act g w, x⟩² = ‖w‖² u / 3`
      have hmsq : ∑ g : Fin 3 × (Fin 3 → Bool), (@inner ℝ _ _ (toEuclid3 (act g w)) x) ^ 2 =
          8 * ‖toEuclid3 w‖ ^ 2 * u := by
        rw [Fintype.sum_prod_type]
        have hinner_s : ∀ k : Fin 3,
            ∑ s : Fin 3 → Bool, (@inner ℝ _ _ (toEuclid3 (act (k, s) w)) x) ^ 2 =
              8 * ((w (0 + k) : ℝ) ^ 2 * (x 0) ^ 2 + (w (1 + k) : ℝ) ^ 2 * (x 1) ^ 2 +
                (w (2 + k) : ℝ) ^ 2 * (x 2) ^ 2) := by
          intro k
          let eB : (Bool × Bool × Bool) ≃ (Fin 3 → Bool) :=
            { toFun := fun ⟨b0, b1, b2⟩ i => match i with | 0 => b0 | 1 => b1 | 2 => b2
              invFun := fun s => (s 0, s 1, s 2)
              left_inv := fun ⟨_, _, _⟩ => rfl
              right_inv := fun s => by ext i; fin_cases i <;> rfl }
          rw [← eB.sum_comp]
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, eB, Equiv.coe_fn_mk,
            PiLp.inner_apply, Fin.sum_univ_three, act, toEuclid3, RCLike.inner_apply, conj_trivial,
            WithLp.ofLp_toLp, ite_true, Bool.false_eq_true, ↓reduceIte, Int.cast_neg]
          ring
        simp_rw [hinner_s, Fin.sum_univ_three]
        have hu_eq : u = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
          dsimp [u]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [Real.norm_eq_abs, sq_abs]
        have hw_eq : ‖toEuclid3 w‖ ^ 2 = (w 0 : ℝ) ^ 2 + (w 1 : ℝ) ^ 2 + (w 2 : ℝ) ^ 2 := by
          rw [toEuclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs]
        rw [hu_eq, hw_eq]
        simp only [Fin.isValue, zero_add, add_zero]
        have h11 : (1 : Fin 3) + 1 = 2 := by decide
        have h12 : (1 : Fin 3) + 2 = 0 := by decide
        have h21 : (2 : Fin 3) + 1 = 0 := by decide
        have h22 : (2 : Fin 3) + 2 = 1 := by decide
        rw [h11, h12, h21, h22]; ring
      have havg := cosh_sqrt_avg_le (Finset.univ : Finset (Fin 3 × (Fin 3 → Bool)))
        Finset.univ_nonempty (by linarith : 0 < 2 * a) (fun g => @inner ℝ _ _ (toEuclid3 (act g w)) x)
      rw [hmsq, show ((Finset.univ : Finset (Fin 3 × (Fin 3 → Bool))).card : ℝ) = 24 by simp] at havg
      have harg_eq : 8 * ‖toEuclid3 w‖ ^ 2 * u / 24 = ‖toEuclid3 w‖ ^ 2 / 3 * u := by ring
      rw [harg_eq] at havg
      have hcosh_ge : 1 ≤ Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3 * u)) := by
        have hsqrt_split : Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3 * u) = Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3) * Real.sqrt u :=
          Real.sqrt_mul (by positivity) u
        rw [hsqrt_split, ← mul_assoc]
        have hKB : 1 ≤ Real.cosh ((2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3)) * Real.sqrt (3 / 4)) *
            Real.exp (-a * (Real.sqrt (3 / 4)) ^ 2) := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          have harg_ge : (173 / 100 : ℝ) * a ≤ 2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3) * Real.sqrt (3 / 4) := by
            rw [mul_assoc (2 * a), ← Real.sqrt_mul (by positivity)]
            have h1 : (173 / 100 : ℝ) / 2 ≤ Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3 * (3 / 4)) := by
              apply Real.le_sqrt_of_sq_le; nlinarith
            nlinarith
          have hcosh_lb : Real.exp ((173 / 100 : ℝ) * a) / 2 ≤
              Real.cosh (2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3) * Real.sqrt (3 / 4)) := by
            rw [Real.cosh_eq]
            have h1 := Real.exp_le_exp.mpr harg_ge
            have h2 := Real.exp_nonneg (-(2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3) * Real.sqrt (3 / 4)))
            linarith
          have hprod : Real.exp ((173 / 100 : ℝ) * a) / 2 * Real.exp (-a * (3 / 4)) =
              Real.exp ((98 / 100 : ℝ) * a) / 2 := by
            have hadd : (173 / 100 : ℝ) * a + -a * (3 / 4) = (98 / 100 : ℝ) * a := by ring
            rw [← hadd, Real.exp_add]; ring
          have hexp_ge : 2 ≤ Real.exp ((98 / 100 : ℝ) * a) := by
            have h1 : (2 : ℝ) ≤ 1 + (98 / 100 : ℝ) * a := by linarith
            linarith [Real.add_one_le_exp ((98 / 100 : ℝ) * a)]
          have h2 := mul_le_mul_of_nonneg_right hcosh_lb (Real.exp_nonneg (-a * (3 / 4)))
          rw [hprod] at h2; linarith
        have hstep := cosh_mul_exp_neg_sq_ge_one (c := 2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3))
          (α := a) (B := Real.sqrt (3 / 4)) (by positivity) (Real.sqrt_nonneg _) hKB
          (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt hu34)
        rw [Real.sq_sqrt hu0, mul_comm] at hstep
        exact hstep
      have h24cosh : 24 * Real.cosh (2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3 * u)) ≤
          ∑ g : Fin 3 × (Fin 3 → Bool), Real.cosh (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x) := by
        linarith
      calc 24 * Real.exp (-a * ‖toEuclid3 w‖ ^ 2)
          ≤ 24 * Real.exp (-a * ‖toEuclid3 w‖ ^ 2) *
              (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3 * u))) :=
            le_mul_of_one_le_right (by positivity) hcosh_ge
        _ = Real.exp (-a * ‖toEuclid3 w‖ ^ 2) * Real.exp (-a * u) *
              (24 * Real.cosh (2 * a * Real.sqrt (‖toEuclid3 w‖ ^ 2 / 3 * u))) := by ring
        _ ≤ Real.exp (-a * ‖toEuclid3 w‖ ^ 2) * Real.exp (-a * u) *
              ∑ g : Fin 3 × (Fin 3 → Bool), Real.cosh (2 * a * @inner ℝ _ _ (toEuclid3 (act g w)) x) :=
            mul_le_mul_of_nonneg_left h24cosh (by positivity)
    have hsum_rhs : Summable (fun w : Fin 3 → ℤ =>
        if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0
        else ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2)) := by
      have hrew : (fun w : Fin 3 → ℤ =>
          if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0
          else ∑ g : Fin 3 × (Fin 3 → Bool), Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2)) =
          fun w => ∑ g : Fin 3 × (Fin 3 → Bool),
            if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖x - toEuclid3 (act g w)‖ ^ 2) := by
        ext w; by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]
      rw [hrew]
      exact summable_sum fun g _ => ((act g).summable_iff.mpr hsum_tx).congr fun w => by simp [hact_S, hact_D3]
    have hsum_lhs24 : Summable (fun w : Fin 3 → ℤ =>
        if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else 24 * Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) := by
      refine (hsum_t0.mul_left 24).congr fun w => ?_
      by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]
    have htsum_le := hsum_lhs24.tsum_le_tsum hpt hsum_rhs
    have hlhs24_eq : (∑' w : Fin 3 → ℤ, if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else 24 * Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) =
        24 * ∑' w : Fin 3 → ℤ, if w ∈ S then (0 : ℝ) else if w ∈ D3 then 0 else Real.exp (-a * ‖toEuclid3 w‖ ^ 2) := by
      rw [← tsum_mul_left]; refine tsum_congr fun w => by by_cases h1 : w ∈ S <;> by_cases h2 : w ∈ D3 <;> simp [h1, h2]
    linarith
  have hS_x : ∑ w ∈ S, (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) =
      (∑ w ∈ oddShell1, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) +
      (∑ w ∈ oddShell3, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) :=
    Finset.sum_union oddShell1_disjoint_oddShell3
  have hS_0 : ∑ w ∈ S, (if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) =
      (∑ w ∈ oddShell1, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) +
      (∑ w ∈ oddShell3, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) :=
    Finset.sum_union oddShell1_disjoint_oddShell3
  rw [hS_x, hS_0]
  have hs3_eq : (∑ w ∈ oddShell3, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖x - toEuclid3 w‖ ^ 2)) -
      (∑ w ∈ oddShell3, if w ∈ D3 then (0 : ℝ) else Real.exp (-a * ‖toEuclid3 w‖ ^ 2)) =
      8 * Real.exp (-3 * a) * (Real.exp (-a * u) *
        (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1) := by
    rw [hs3_x, hs3_0]; ring
  linarith

private lemma oddShell3_prod_cosh_ge {a : ℝ} (ha : 26 / 10 ≤ a)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x i| ≤ 1 / 2) :
    Real.exp ((3 * a - 28 / 10) * ‖x‖ ^ 2) ≤
      Real.exp (-a * ‖x‖ ^ 2) *
        (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) := by
  have ha0 : 0 < a := by linarith
  have hexp07 : (2 : ℝ) ≤ Real.exp (7 / 10) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 5
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h; linarith
  have h1d : ∀ i : Fin 3, Real.exp ((4 * a - 28 / 10) * (x i) ^ 2) ≤ Real.cosh (2 * a * x i) := by
    intro i
    have habs : Real.cosh (2 * a * x i) = Real.cosh (2 * a * |x i|) := by
      rcases le_total 0 (x i) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cosh_neg]
    rw [habs]
    have hKB : 1 ≤ Real.cosh (2 * a * (1 / 2)) * Real.exp (-(4 * a - 28 / 10) * (1 / 2) ^ 2) := by
      have harg : 2 * a * (1 / 2 : ℝ) = a := by ring
      rw [harg]
      have hcosh : Real.exp a / 2 ≤ Real.cosh a := by
        rw [Real.cosh_eq]; linarith [Real.exp_nonneg (-a)]
      have hprod : Real.exp a / 2 * Real.exp (-(4 * a - 28 / 10) * (1 / 2) ^ 2) =
          Real.exp (7 / 10) / 2 := by
        have hadd : a + -(4 * a - 28 / 10) * (1 / 2) ^ 2 = 7 / 10 := by ring
        rw [← hadd, Real.exp_add]; ring
      have h2 := mul_le_mul_of_nonneg_right hcosh (Real.exp_nonneg (-(4 * a - 28 / 10) * (1 / 2) ^ 2))
      rw [hprod] at h2; linarith
    have hstep := cosh_mul_exp_neg_sq_ge_one (c := 2 * a) (α := 4 * a - 28 / 10) (B := 1 / 2)
      (by linarith) (by norm_num) hKB (abs_nonneg (x i)) (hx i)
    rw [sq_abs] at hstep
    have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg ((4 * a - 28 / 10) * (x i) ^ 2))
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    have hzero : -(4 * a - 28 / 10) * (x i) ^ 2 + (4 * a - 28 / 10) * (x i) ^ 2 = 0 := by ring
    rw [hzero, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hu_eq : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hprod : Real.exp ((4 * a - 28 / 10) * ‖x‖ ^ 2) ≤
      Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2) := by
    have h01 := mul_le_mul (h1d 0) (h1d 1) (Real.exp_nonneg _) (lt_of_lt_of_le zero_lt_one (one_le_cosh' _)).le
    have h012 := mul_le_mul h01 (h1d 2) (Real.exp_nonneg _) (mul_nonneg (lt_of_lt_of_le zero_lt_one (one_le_cosh' _)).le (lt_of_lt_of_le zero_lt_one (one_le_cosh' _)).le)
    rw [← Real.exp_add, ← Real.exp_add] at h012
    have harg : (4 * a - 28 / 10) * (x 0) ^ 2 + (4 * a - 28 / 10) * (x 1) ^ 2 + (4 * a - 28 / 10) * (x 2) ^ 2 =
        (4 * a - 28 / 10) * ‖x‖ ^ 2 := by rw [hu_eq]; ring
    rw [harg] at h012
    exact h012
  have hmul := mul_le_mul_of_nonneg_left hprod (Real.exp_nonneg (-a * ‖x‖ ^ 2))
  rw [← Real.exp_add] at hmul
  have harg : -a * ‖x‖ ^ 2 + (4 * a - 28 / 10) * ‖x‖ ^ 2 = (3 * a - 28 / 10) * ‖x‖ ^ 2 := by ring
  rw [harg] at hmul
  exact hmul

private lemma F_fcc_hShift_diff_large {a : ℝ} (ha : 26 / 10 ≤ a)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i : Fin 3, |x i| ≤ 1 / 2)
    (hu60 : (60 / 100 : ℝ) < ‖x‖ ^ 2) :
    (14 / 100 : ℝ) * Real.exp (-a) ≤ F_fcc a (hShift + x) - F_fcc a hShift := by
  set u := ‖x‖ ^ 2
  obtain ⟨hu0, hu34, _, _, _⟩ := prod_cos_bounds hx
  have hdecomp := F_fcc_hShift_diff_decomp ha hx
  have hs3_ge := oddShell3_prod_cosh_ge ha hx
  have hs3_nn : 0 ≤ 8 * Real.exp (-3 * a) * (Real.exp (-a * u) *
      (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1) := by
    have h1 : (1 : ℝ) ≤ Real.exp ((3 * a - 28 / 10) * u) :=
      Real.one_le_exp (mul_nonneg (by linarith) hu0)
    have h2 : 0 ≤ Real.exp (-a * u) * (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1 := by
      linarith
    positivity
  have hd1_ratio : Real.exp (a / 4) / 2 ≤ Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) := by
    have h2sqrt : u + 1 / 4 ≤ 2 * Real.sqrt (u / 3) := by
      have hsq : (u + 1 / 4) ^ 2 ≤ 4 * (u / 3) := by nlinarith
      have h1 : u + 1 / 4 ≤ Real.sqrt (4 * (u / 3)) := Real.le_sqrt_of_sq_le hsq
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    have hcosh : Real.exp (2 * a * Real.sqrt (u / 3)) / 2 ≤ Real.cosh (2 * a * Real.sqrt (u / 3)) := by
      rw [Real.cosh_eq]; linarith [Real.exp_nonneg (-(2 * a * Real.sqrt (u / 3)))]
    have hmul := mul_le_mul_of_nonneg_left hcosh (Real.exp_nonneg (-a * u))
    have hmul_eq : Real.exp (-a * u) * (Real.exp (2 * a * Real.sqrt (u / 3)) / 2) =
        Real.exp (-a * u + 2 * a * Real.sqrt (u / 3)) / 2 := by
      rw [Real.exp_add]; ring
    rw [hmul_eq] at hmul
    have harg : a / 4 ≤ -a * u + 2 * a * Real.sqrt (u / 3) := by nlinarith
    exact (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr harg) (by norm_num)).trans hmul
  rcases le_or_gt 3 a with ha3 | ha3
  · have hexp75 : (211 / 100 : ℝ) ≤ Real.exp (3 / 4) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    have hrat : (211 / 200 : ℝ) ≤ Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) := by
      have h1 : Real.exp (3 / 4) / 2 ≤ Real.exp (a / 4) / 2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      linarith
    have h1 : (14 / 100 : ℝ) ≤ 6 * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
    have hr' : Real.exp (-a) * (6 * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1)) =
        6 * Real.exp (-a) * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1) := by ring
    rw [hr'] at h2
    linarith only [hdecomp, hs3_nn, h2]
  · have hexp65 : (191 / 100 : ℝ) ≤ Real.exp (65 / 100) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 65 / 100) 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h; linarith
    have hd1_ge' : (191 / 200 : ℝ) ≤ Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) := by
      have h1 : Real.exp (65 / 100) / 2 ≤ Real.exp (a / 4) / 2 :=
        div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      linarith
    have hloss1 : -(27 / 100 : ℝ) * Real.exp (-a) ≤
        6 * Real.exp (-a) * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1) := by
      have h1 : -(27 / 100 : ℝ) ≤ 6 * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
      have hr' : Real.exp (-a) * (6 * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1)) =
          6 * Real.exp (-a) * (Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1) := by ring
      rw [hr'] at h2; linarith
    have hexp_m228 : (68 / 1000 : ℝ) ≤ Real.exp (-(228 / 100)) := by
      have h1 : (56 / 100 : ℝ) ≤ Real.exp (-(57 / 100)) := by
        have h := exp_neg_ge_poly3 (by norm_num : (0 : ℝ) ≤ 57 / 100)
        norm_num at h; linarith
      have hpow := pow_le_pow_left₀ (by norm_num) h1 4
      rw [← Real.exp_natCast_mul] at hpow
      have harg : ((4 : ℕ) : ℝ) * (-(57 / 100 : ℝ)) = -(228 / 100) := by norm_num
      rw [harg] at hpow
      norm_num at hpow; linarith
    have hexp_m52 : Real.exp (-(52 / 10)) ≤ 6 / 1000 := by
      have hpow := pow_le_pow_left₀ (by norm_num) exp_26_10_ge 2
      rw [← Real.exp_natCast_mul] at hpow
      have harg : ((2 : ℕ) : ℝ) * (26 / 10 : ℝ) = 52 / 10 := by norm_num
      rw [harg] at hpow
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      norm_num at hpow; norm_num; linarith
    have hgain3 : (45 / 100 : ℝ) * Real.exp (-a) ≤
        8 * Real.exp (-3 * a) * (Real.exp (-a * u) *
          (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1) := by
      have hstep1 : 8 * Real.exp (-3 * a) * (Real.exp ((3 * a - 28 / 10) * u) - 1) ≤
          8 * Real.exp (-3 * a) * (Real.exp (-a * u) *
            (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hs3_ge 1) (by positivity)
      have hrew : 8 * Real.exp (-3 * a) * (Real.exp ((3 * a - 28 / 10) * u) - 1) =
          8 * Real.exp (-a) * (Real.exp ((3 * a - 28 / 10) * u - 2 * a) - Real.exp (-2 * a)) := by
        have he1 : Real.exp (-3 * a) = Real.exp (-a) * Real.exp (-2 * a) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (-2 * a) * Real.exp ((3 * a - 28 / 10) * u) =
            Real.exp ((3 * a - 28 / 10) * u - 2 * a) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1]
        calc 8 * (Real.exp (-a) * Real.exp (-2 * a)) * (Real.exp ((3 * a - 28 / 10) * u) - 1)
            = 8 * Real.exp (-a) * (Real.exp (-2 * a) * Real.exp ((3 * a - 28 / 10) * u) - Real.exp (-2 * a)) := by ring
          _ = 8 * Real.exp (-a) * (Real.exp ((3 * a - 28 / 10) * u - 2 * a) - Real.exp (-2 * a)) := by rw [he2]
      have hexp_hi : Real.exp (-2 * a) ≤ Real.exp (-(52 / 10)) := Real.exp_le_exp.mpr (by linarith only [ha])
      have hexp_lo : Real.exp (-(228 / 100)) ≤ Real.exp ((3 * a - 28 / 10) * u - 2 * a) := by
        apply Real.exp_le_exp.mpr
        have h1 : (3 * a - 28 / 10) * (60 / 100) ≤ (3 * a - 28 / 10) * u := by nlinarith only [ha, hu60]
        linarith only [h1, ha3]
      have h1 : (45 / 100 : ℝ) ≤ 8 * (Real.exp ((3 * a - 28 / 10) * u - 2 * a) - Real.exp (-2 * a)) := by
        linarith only [hexp_m228, hexp_m52, hexp_hi, hexp_lo]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
      have hr' : Real.exp (-a) * (8 * (Real.exp ((3 * a - 28 / 10) * u - 2 * a) - Real.exp (-2 * a))) =
          8 * Real.exp (-a) * (Real.exp ((3 * a - 28 / 10) * u - 2 * a) - Real.exp (-2 * a)) := by ring
      rw [hr'] at h2; rw [hrew] at hstep1; linarith only [h2, hstep1]
    dsimp only [u] at hloss1 hgain3
    linarith only [hdecomp, hloss1, hgain3, Real.exp_pos (-a)]

private lemma F_fcc_lower_row3 {a : ℝ} (ha : 26 / 10 ≤ a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a hShift + (13 / 100 : ℝ) * Real.exp (-a) * (1 + phi_fcc y) ≤ F_fcc a y := by
  have ha0 : 0 < a := by linarith
  obtain ⟨_, _, hFh_lo, hFh_hi⟩ := F_fcc_zero_hShift_bounds_row3 ha
  let l : Fin 3 → ℤ := fun i => ⌊y i + 1 / 2⌋
  let x : EuclideanSpace ℝ (Fin 3) := y - toEuclid3 l
  have hy_eq : y = x + toEuclid3 l := by ext i; simp [x]
  have hx : ∀ i : Fin 3, |x i| ≤ 1 / 2 := fun i => by
    have hxi : x i = y i - (⌊y i + 1 / 2⌋ : ℝ) := by simp [x, l, toEuclid3]
    rw [hxi]; exact abs_sub_round_le_half (y i)
  set u := ‖x‖ ^ 2
  obtain ⟨hu0, hu34, hP_nn, hP_lo, hP_hi⟩ := prod_cos_bounds hx
  have hFy_ge_hx : F_fcc a (hShift + x) ≤ F_fcc a y := by
    by_cases hl : l ∈ D3
    · rw [hy_eq, F_fcc_shift_D3 a x l hl]
      exact F_fcc_hShift_add_le (by linarith) hx
    · rw [hy_eq, F_fcc_shift_odd a x l hl]
  have hdecomp := F_fcc_hShift_diff_decomp ha hx
  have hs3_ge := oddShell3_prod_cosh_ge ha hx
  have hs3_nn : 0 ≤ 8 * Real.exp (-3 * a) * (Real.exp (-a * u) *
      (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1) := by
    have h1 : (1 : ℝ) ≤ Real.exp ((3 * a - 28 / 10) * u) :=
      Real.one_le_exp (mul_nonneg (by linarith) hu0)
    have h2 : 0 ≤ Real.exp (-a * u) * (Real.cosh (2 * a * x 0) * Real.cosh (2 * a * x 1) * Real.cosh (2 * a * x 2)) - 1 := by
      linarith
    positivity
  -- Split into `u ≤ 60/100` vs `60/100 < u`
  rcases le_or_gt u (60 / 100) with hu60 | hu60
  · -- Case `u ≤ 0.60`: `F(h + x) - F(h) ≥ 0.69 * exp(-a) * u`
    have hd1_ge : Real.exp ((115 / 1000 : ℝ) * u) ≤
        Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) := by
      have hsqrt_eq : Real.sqrt (u / 3) = Real.sqrt (1 / 3) * Real.sqrt u := by
        rw [show u / 3 = (1 / 3) * u by ring, Real.sqrt_mul (by norm_num)]
      rw [hsqrt_eq, ← mul_assoc]
      have hKB : 1 ≤ Real.cosh ((2 * a * Real.sqrt (1 / 3)) * Real.sqrt (60 / 100)) *
          Real.exp (-(a + 115 / 1000) * (Real.sqrt (60 / 100)) ^ 2) := by
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 60 / 100)]
        have hsqrt02 : (4472 / 10000 : ℝ) ≤ Real.sqrt (1 / 3) * Real.sqrt (60 / 100) := by
          rw [← Real.sqrt_mul (by norm_num)]
          apply Real.le_sqrt_of_sq_le; norm_num
        have harg_ge : 2 * a * (4472 / 10000 : ℝ) ≤ 2 * a * Real.sqrt (1 / 3) * Real.sqrt (60 / 100) := by
          nlinarith
        have hcosh_lb : Real.exp (2 * a * (4472 / 10000 : ℝ)) / 2 ≤
            Real.cosh (2 * a * Real.sqrt (1 / 3) * Real.sqrt (60 / 100)) := by
          rw [Real.cosh_eq]
          have h1 := Real.exp_le_exp.mpr harg_ge
          linarith [Real.exp_nonneg (-(2 * a * Real.sqrt (1 / 3) * Real.sqrt (60 / 100)))]
        have hprod : Real.exp (2 * a * (4472 / 10000 : ℝ)) / 2 * Real.exp (-(a + 115 / 1000) * (60 / 100)) =
            Real.exp ((2944 / 10000 : ℝ) * a - 69 / 1000) / 2 := by
          have hadd : 2 * a * (4472 / 10000 : ℝ) + -(a + 115 / 1000) * (60 / 100) =
              (2944 / 10000 : ℝ) * a - 69 / 1000 := by ring
          rw [← hadd, Real.exp_add]; ring
        have hexp696 : (2 : ℝ) ≤ Real.exp (696 / 1000) := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 696 / 1000) 6
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          norm_num at h; linarith
        have hexp_ge : 2 ≤ Real.exp ((2944 / 10000 : ℝ) * a - 69 / 1000) :=
          le_trans hexp696 (Real.exp_le_exp.mpr (by linarith))
        have h2 := mul_le_mul_of_nonneg_right hcosh_lb (Real.exp_nonneg (-(a + 115 / 1000) * (60 / 100)))
        rw [hprod] at h2; linarith
      have hstep := cosh_mul_exp_neg_sq_ge_one (c := 2 * a * Real.sqrt (1 / 3))
        (α := a + 115 / 1000) (B := Real.sqrt (60 / 100)) (by positivity) (Real.sqrt_nonneg _) hKB
        (Real.sqrt_nonneg u) (Real.sqrt_le_sqrt hu60)
      rw [Real.sq_sqrt hu0] at hstep
      have hmul := mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg ((115 / 1000 : ℝ) * u))
      rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
      have harg : -(a + 115 / 1000) * u + (115 / 1000 : ℝ) * u = -a * u := by ring
      rw [harg] at hmul
      exact hmul.trans_eq (mul_comm _ _)
    have hgain_u : (69 / 100 : ℝ) * Real.exp (-a) * u ≤ F_fcc a (hShift + x) - F_fcc a hShift := by
      have hlin : (115 / 1000 : ℝ) * u ≤ Real.exp (-a * u) * Real.cosh (2 * a * Real.sqrt (u / 3)) - 1 := by
        linarith [Real.add_one_le_exp ((115 / 1000 : ℝ) * u)]
      have h6 := mul_le_mul_of_nonneg_left hlin (show 0 ≤ 6 * Real.exp (-a) by positivity)
      have heq : 6 * Real.exp (-a) * ((115 / 1000 : ℝ) * u) = (69 / 100 : ℝ) * Real.exp (-a) * u := by ring
      rw [heq] at h6
      linarith
    by_cases hl : l ∈ D3
    · have hFy : F_fcc a y = F_fcc a x := by rw [hy_eq, F_fcc_shift_D3 a x l hl]
      have hphi : phi_fcc y = phi_fcc x := by
        rw [hy_eq, phi_fcc_shift_int]
        rcases hl with ⟨k, hk⟩
        rw [hk, show k + k = 2 * k by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
      rcases le_or_gt (1 / 4 : ℝ) u with hu14 | hu14
      · -- Even `l`, `u ≥ 1/4`: `phi_fcc x ≤ (2/3)³ = 8/27`
        have hP_le : phi_fcc x ≤ 8 / 27 := by
          have h1 : 1 - 4 * u / 3 ≤ 2 / 3 := by linarith
          have h0 : 0 ≤ 1 - 4 * u / 3 := by linarith
          have hcube : (1 - 4 * u / 3) ^ 3 ≤ (2 / 3 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1 3
          norm_num at hcube; linarith
        have h1 : (13 / 100 : ℝ) * (1 + phi_fcc x) ≤ (69 / 100 : ℝ) * u := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
        have hl' : Real.exp (-a) * ((13 / 100 : ℝ) * (1 + phi_fcc x)) =
            (13 / 100 : ℝ) * Real.exp (-a) * (1 + phi_fcc x) := by ring
        have hr' : Real.exp (-a) * ((69 / 100 : ℝ) * u) = (69 / 100 : ℝ) * Real.exp (-a) * u := by ring
        rw [hl', hr'] at h2
        rw [hphi]; linarith
      · -- Even `l`, `u < 1/4`: direct bound `F(x) ≥ exp(-a u) ≥ exp(-a/4) = exp(-a) * exp(3a/4) > 7 exp(-a)`
        have hFx_ge : Real.exp (-a * u) ≤ F_fcc a x := by
          have h0 := F_fcc_ge_exp_mul_zero ha0 x
          obtain ⟨hF0_lo, _, _, _⟩ := F_fcc_zero_hShift_bounds_row3 ha
          nlinarith [Real.exp_nonneg (-a * u)]
        have hexp34 : (7 : ℝ) ≤ Real.exp ((3 / 4 : ℝ) * a) := by
          have h1 : (7 : ℝ) ≤ Real.exp (195 / 100) := by
            have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 195 / 100) 7
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
            norm_num at h; linarith
          exact h1.trans (Real.exp_le_exp.mpr (by linarith))
        have hFx_ge7 : 7 * Real.exp (-a) ≤ F_fcc a x := by
          have h1 : Real.exp (-a * (1 / 4)) ≤ Real.exp (-a * u) := Real.exp_le_exp.mpr (by nlinarith)
          have h2 : Real.exp (-a * (1 / 4)) = Real.exp (-a) * Real.exp ((3 / 4 : ℝ) * a) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [h2] at h1
          have h3 := mul_le_mul_of_nonneg_left hexp34 (Real.exp_nonneg (-a))
          linarith
        have hP1 : phi_fcc x ≤ 1 := by linarith [(abs_le.mp (abs_phi_fcc_le_one x)).2]
        have h1 : (13 / 100 : ℝ) * (1 + phi_fcc x) ≤ 26 / 100 := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
        have hl' : Real.exp (-a) * ((13 / 100 : ℝ) * (1 + phi_fcc x)) =
            (13 / 100 : ℝ) * Real.exp (-a) * (1 + phi_fcc x) := by ring
        rw [hl'] at h2
        rw [hFy, hphi]; linarith
    · -- Odd `l`: `1 + phi_fcc y = 1 - P ≤ (π²/2) u`
      have hphi : phi_fcc y = -phi_fcc x := by
        rw [hy_eq, phi_fcc_shift_int]
        rcases Int.not_even_iff_odd.mp hl with ⟨k, hk⟩
        rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; ring
      have hpi_ub : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      have hpi_sq : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_pos]
      have h1p : 1 + phi_fcc y ≤ 5 * u := by rw [hphi]; nlinarith
      have h1 : (13 / 100 : ℝ) * (1 + phi_fcc y) ≤ (69 / 100 : ℝ) * u := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
      have hl' : Real.exp (-a) * ((13 / 100 : ℝ) * (1 + phi_fcc y)) =
          (13 / 100 : ℝ) * Real.exp (-a) * (1 + phi_fcc y) := by ring
      have hr' : Real.exp (-a) * ((69 / 100 : ℝ) * u) = (69 / 100 : ℝ) * Real.exp (-a) * u := by ring
      rw [hl', hr'] at h2
      linarith
  · -- Case `0.60 < u ≤ 0.75`: prove `F(h + x) - F(h) ≥ 0.14 * exp(-a)` and `1 + phi_fcc y ≤ 1.01`
    have hphi_ub : 1 + phi_fcc y ≤ 101 / 100 := by
      have h1 : 1 - 4 * u / 3 ≤ 1 / 5 := by linarith
      have h0 : 0 ≤ 1 - 4 * u / 3 := by linarith
      have hP_le : phi_fcc x ≤ 1 / 100 := by
        have hcube : (1 - 4 * u / 3) ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1 3
        norm_num at hcube; linarith
      by_cases hl : l ∈ D3
      · have hphi : phi_fcc y = phi_fcc x := by
          rw [hy_eq, phi_fcc_shift_int]
          rcases hl with ⟨k, hk⟩
          rw [hk, show k + k = 2 * k by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, one_mul]
        linarith
      · have hphi : phi_fcc y = -phi_fcc x := by
          rw [hy_eq, phi_fcc_shift_int]
          rcases Int.not_even_iff_odd.mp hl with ⟨k, hk⟩
          rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
            show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]; ring
        linarith
    have hgain_14 : (14 / 100 : ℝ) * Real.exp (-a) ≤ F_fcc a (hShift + x) - F_fcc a hShift :=
      F_fcc_hShift_diff_large ha hx hu60
    have h1 : (13 / 100 : ℝ) * (1 + phi_fcc y) ≤ 14 / 100 := by linarith only [hphi_ub]
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-a))
    have hl' : Real.exp (-a) * ((13 / 100 : ℝ) * (1 + phi_fcc y)) =
        (13 / 100 : ℝ) * Real.exp (-a) * (1 + phi_fcc y) := by ring
    rw [hl'] at h2
    linarith only [h2, hgain_14, hFy_ge_hx]

private lemma F_fcc_ratio_row3 {a : ℝ} (ha : 26 / 10 ≤ a) :
    F_fcc a 0 ≤ (18 / 100 : ℝ) * Real.exp a * F_fcc a hShift := by
  obtain ⟨_, hF0_hi, hFh_lo, _⟩ := F_fcc_zero_hShift_bounds_row3 ha
  have hprod : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : (108 / 100 : ℝ) = (18 / 100 : ℝ) * Real.exp a * (6 * Real.exp (-a)) := by
    calc (108 / 100 : ℝ) = (108 / 100 : ℝ) * 1 := by ring
      _ = (108 / 100 : ℝ) * (Real.exp a * Real.exp (-a)) := by rw [hprod]
      _ = (18 / 100 : ℝ) * Real.exp a * (6 * Real.exp (-a)) := by ring
  have h2 : (18 / 100 : ℝ) * Real.exp a * (6 * Real.exp (-a)) ≤
      (18 / 100 : ℝ) * Real.exp a * F_fcc a hShift :=
    mul_le_mul_of_nonneg_left hFh_lo (by positivity)
  linarith

/-! ### Unified Section 5 Horizontal Table Theorems (`a ≥ 1.3`) -/

theorem F_fcc_hShift_pos {a : ℝ} (ha : 13 / 10 ≤ a) : 0 < F_fcc a hShift := by
  by_cases h1 : a ≤ 2
  · exact (row1_all_bounds ha h1).1
  · by_cases h2 : a ≤ 26 / 10
    · exact (row2_all_bounds (le_of_not_ge h1) h2).1
    · obtain ⟨_, _, hFh_lo, _⟩ := F_fcc_zero_hShift_bounds_row3 (le_of_not_ge h2)
      have : 0 < 6 * Real.exp (-a) := by positivity
      linarith

theorem F_fcc_zero_pos {a : ℝ} (ha : 13 / 10 ≤ a) : 0 < F_fcc a 0 :=
  lt_of_lt_of_le (F_fcc_hShift_pos ha) (F_fcc_le_zero (by linarith) hShift)

/-- Section 5 horizontal lower bound: `F(a, h) + L(a) (1 + φ(y)) ≤ F(a, y)` for all `a ≥ 1.3`. -/
theorem steep_horiz_lower {a : ℝ} (ha : 13 / 10 ≤ a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a hShift + steepL a * (1 + phi_fcc y) ≤ F_fcc a y := by
  unfold steepL
  split_ifs with h1 h2
  · exact (row1_all_bounds ha h1).2.1 y
  · exact (row2_all_bounds (le_of_not_ge h1) h2).2.1 y
  · exact F_fcc_lower_row3 (le_of_not_ge h2) y

/-- Corollary: `F(a, h) ≤ F(a, y)` for all `a ≥ 1.3` and `y ∈ ℝ³`. -/
theorem F_fcc_hShift_le {a : ℝ} (ha : 13 / 10 ≤ a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a hShift ≤ F_fcc a y := by
  have h := steep_horiz_lower ha y
  have hnn : 0 ≤ steepL a * (1 + phi_fcc y) :=
    mul_nonneg (steepL_pos ha).le (one_add_phi_fcc_nonneg y)
  linarith

/-- Section 5 horizontal upper bound: `F(a, 0) - F(a, y) ≤ U(a) (1 - φ(y))` for all `a ≥ 1.3`. -/
theorem steep_horiz_upper {a : ℝ} (ha : 13 / 10 ≤ a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a 0 - F_fcc a y ≤ steepU a * (1 - phi_fcc y) := by
  unfold steepU
  split_ifs with h1 h2
  · exact (row1_all_bounds ha h1).2.2.1 y
  · exact (row2_all_bounds (le_of_not_ge h1) h2).2.2.1 y
  · exact F_fcc_upper_row3 (le_of_not_ge h2) y

/-- Section 5 horizontal ratio bound: `F(a, 0) ≤ R(a) F(a, h)` for all `a ≥ 1.3`. -/
theorem steep_horiz_ratio {a : ℝ} (ha : 13 / 10 ≤ a) :
    F_fcc a 0 ≤ steepR a * F_fcc a hShift := by
  unfold steepR
  split_ifs with h1 h2
  · exact (row1_all_bounds ha h1).2.2.2.1
  · exact (row2_all_bounds (le_of_not_ge h1) h2).2.2.2.1
  · exact F_fcc_ratio_row3 (le_of_not_ge h2)

/-! ### Section 5 Vertical Tangents (`vertV` and `vertT`) -/

/-- Vertical Gaussian `V(a, s) = exp(-a s²)`. -/
noncomputable def vertV (a s : ℝ) : ℝ :=
  Real.exp (-a * s ^ 2)

/-- Tangent to `V(a, ·)` at `n : ℕ`: `T_n(a, s) = V(a, n) (1 + 2 a n (n - s))`. -/
noncomputable def vertT (a : ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  vertV a (n : ℝ) * (1 + 2 * a * (n : ℝ) * ((n : ℝ) - s))

private lemma exp_gt_one_add_two_mul {x : ℝ} (hx : 13 / 10 ≤ x) :
    1 + 2 * x < Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ x) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
    pow_zero, pow_one, div_one, zero_add, Nat.cast_one, Nat.cast_ofNat] at h
  have hpoly : 1 + 2 * x < 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    have h2 : (13 / 10 : ℝ) ^ 2 ≤ x ^ 2 := by nlinarith
    have h3 : (13 / 10 : ℝ) ^ 3 ≤ x ^ 3 := by nlinarith
    have h0 : (0 : ℝ) < x ^ 3 / 24 + x ^ 2 / 6 + x / 2 - 1 := by linarith
    have hmul : 0 < x * (x ^ 3 / 24 + x ^ 2 / 6 + x / 2 - 1) := mul_pos (by linarith) h0
    have hid : x * (x ^ 3 / 24 + x ^ 2 / 6 + x / 2 - 1) =
        (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24) - (1 + 2 * x) := by ring
    linarith
  linarith

private lemma vert_g_strictAnti {a x y : ℝ} (ha : 0 < a)
    (hx : 1 / Real.sqrt (2 * a) ≤ x) (hxy : x < y) :
    y * Real.exp (-a * y ^ 2) < x * Real.exp (-a * x ^ 2) := by
  let g : ℝ → ℝ := fun t => t * Real.exp (-a * t ^ 2)
  let g' : ℝ → ℝ := fun t => (1 - 2 * a * t ^ 2) * Real.exp (-a * t ^ 2)
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 := hasDerivAt_id t
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-a * u ^ 2)) ((-2 * a * t) * Real.exp (-a * t ^ 2)) t := by
      have hi : HasDerivAt (fun u : ℝ => -a * u ^ 2) (-2 * a * t) t := by
        convert (hasDerivAt_sq t).const_mul (-a) using 1; ring
      convert hi.exp using 1; ring
    exact hasDerivAt_of_eq (h1.mul h2) (by dsimp [g']; ring)
  set m := (x + y) / 2
  have hxm : x < m := by dsimp [m]; linarith
  have hmy : m < y := by dsimp [m]; linarith
  have h1m : g m ≤ g x := ge_of_deriv_nonpos_on hxm.le (fun t _ => hderiv t) (by fun_prop) fun t ht => by
    have hsq : 1 / (2 * a) ≤ t ^ 2 := by
      have ht_ge : 1 / Real.sqrt (2 * a) ≤ t := le_trans hx ht.1
      have hsq' := pow_le_pow_left₀ (by positivity) ht_ge 2
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)] at hsq'
      exact hsq'
    have h2a : 1 ≤ 2 * a * t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 * a)
      have h2 : 2 * a * (1 / (2 * a)) = 1 := by field_simp [ha.ne']
      linarith
    dsimp [g']; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  have hm_sq : 1 / (2 * a) < m ^ 2 := by
    have hm_gt : 1 / Real.sqrt (2 * a) < m := lt_of_le_of_lt hx hxm
    have hsq' := pow_lt_pow_left₀ hm_gt (by positivity) (by norm_num : 2 ≠ 0)
    rw [div_pow, one_pow, Real.sq_sqrt (by linarith)] at hsq'
    exact hsq'
  have h2am : 1 < 2 * a * m ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hm_sq (by linarith : 0 < 2 * a)
    have h2 : 2 * a * (1 / (2 * a)) = 1 := by field_simp [ha.ne']
    linarith
  have hbound : ∀ t ∈ Set.Icc m y, g' t ≤ (1 - 2 * a * m ^ 2) * Real.exp (-a * y ^ 2) := fun t ht => by
    have hmt : m ≤ t := ht.1
    have hty : t ≤ y := ht.2
    have hm0 : 0 < m := lt_of_le_of_lt (by positivity) (lt_of_le_of_lt hx hxm)
    have ht0 : 0 ≤ t := le_trans hm0.le hmt
    have hmt2 : m ^ 2 ≤ t ^ 2 := by nlinarith
    have hty2 : t ^ 2 ≤ y ^ 2 := by nlinarith
    have h1 : 1 - 2 * a * t ^ 2 ≤ 1 - 2 * a * m ^ 2 := by nlinarith
    have h2 : Real.exp (-a * y ^ 2) ≤ Real.exp (-a * t ^ 2) := Real.exp_le_exp.mpr (by nlinarith)
    dsimp [g']
    have hneg : 1 - 2 * a * m ^ 2 ≤ 0 := by linarith
    calc (1 - 2 * a * t ^ 2) * Real.exp (-a * t ^ 2)
        ≤ (1 - 2 * a * m ^ 2) * Real.exp (-a * t ^ 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ ≤ (1 - 2 * a * m ^ 2) * Real.exp (-a * y ^ 2) := mul_le_mul_of_nonpos_left h2 hneg
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (f' := g')
    (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) m y)
  have hint_le : (∫ t in m..y, g' t) ≤ ∫ _t in m..y, (1 - 2 * a * m ^ 2) * Real.exp (-a * y ^ 2) :=
    intervalIntegral.integral_mono_on hmy.le (Continuous.intervalIntegrable (by fun_prop) m y)
      intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hstrict : (y - m) * ((1 - 2 * a * m ^ 2) * Real.exp (-a * y ^ 2)) < 0 :=
    mul_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (by linarith) (Real.exp_pos _))
  dsimp [g] at h1m hint
  linarith

/-- Strict vertical tangent inequality for `a ≥ 1.3`, `n ≥ 1`, `s ≥ 0`, `s ≠ n`:
`vertT a n s < vertV a s`. -/
theorem vertT_lt_vertV {a : ℝ} (ha : 13 / 10 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 ≤ s) (hne : s ≠ (n : ℝ)) :
    vertT a n s < vertV a s := by
  have ha0 : 0 < a := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  set x0 := 1 / Real.sqrt (2 * a)
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt1 : x0 < 1 := by
    dsimp [x0]
    rw [div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    have h1 : (1 : ℝ) < Real.sqrt (2 * a) := by
      have : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    exact h1
  have hx0_lt_n : x0 < (n : ℝ) := lt_of_lt_of_le hx0_lt1 hn1
  let f : ℝ → ℝ := fun t => vertV a t - vertT a n t
  let f' : ℝ → ℝ := fun t => 2 * a * ((n : ℝ) * Real.exp (-a * (n : ℝ) ^ 2) - t * Real.exp (-a * t ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t => by
    have h1 : HasDerivAt (fun u : ℝ => vertV a u) ((-2 * a * t) * Real.exp (-a * t ^ 2)) t := by
      unfold vertV
      have hi : HasDerivAt (fun u : ℝ => -a * u ^ 2) (-2 * a * t) t :=
        hasDerivAt_of_eq ((hasDerivAt_sq t).const_mul (-a)) (by ring)
      exact hasDerivAt_of_eq hi.exp (by ring)
    have h2 : HasDerivAt (fun u : ℝ => vertT a n u) (-2 * a * (n : ℝ) * Real.exp (-a * (n : ℝ) ^ 2)) t := by
      unfold vertT vertV
      have hlin : HasDerivAt (fun u : ℝ => 1 + 2 * a * (n : ℝ) * ((n : ℝ) - u)) (-2 * a * (n : ℝ)) t :=
        hasDerivAt_of_eq ((((hasDerivAt_const t (n : ℝ)).sub (hasDerivAt_id t)).const_mul (2 * a * (n : ℝ))).const_add 1)
          (by ring)
      exact hasDerivAt_of_eq (hlin.const_mul (Real.exp (-a * (n : ℝ) ^ 2))) (by ring)
    exact hasDerivAt_of_eq (h1.sub h2) (by dsimp [f']; ring)
  have hfn : f (n : ℝ) = 0 := by dsimp [f]; unfold vertT vertV; ring
  -- Helper: strict positivity on `[x0, n)` and `(n, ∞)`
  have hpos_ge_x0 : ∀ u : ℝ, x0 ≤ u → u ≠ (n : ℝ) → 0 < f u := by
    intro u hu hune
    rcases lt_or_gt_of_ne hune with hlt | hgt
    · -- `x0 ≤ u < n`: `f'` is strictly negative on `[u, (u+n)/2]` and `≤ 0` on `[(u+n)/2, n]`
      set m := (u + (n : ℝ)) / 2
      have hum : u < m := by dsimp [m]; linarith
      have hmn : m < (n : ℝ) := by dsimp [m]; linarith
      have hfm : f (n : ℝ) ≤ f m := ge_of_deriv_nonpos_on hmn.le (fun t _ => hderiv t) (by fun_prop) fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | htn
        · dsimp [f']; ring_nf; exact le_rfl
        · have hg := vert_g_strictAnti ha0 (le_trans hu (le_trans hum.le ht.1)) htn
          dsimp [f']; nlinarith
      have hstrict_m : f' m < 0 := by
        have hg := vert_g_strictAnti ha0 (le_trans hu hum.le) hmn
        dsimp [f']; nlinarith
      have hbound : ∀ t ∈ Set.Icc u m, f' t ≤ f' m := fun t ht => by
        rcases eq_or_lt_of_le ht.2 with rfl | htm
        · exact le_rfl
        · have hg := vert_g_strictAnti ha0 (le_trans hu ht.1) htm
          dsimp [f']; nlinarith
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f')
        (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) u m)
      have hint_le : (∫ t in u..m, f' t) ≤ ∫ _t in u..m, f' m :=
        intervalIntegral.integral_mono_on hum.le (Continuous.intervalIntegrable (by fun_prop) u m)
          intervalIntegrable_const hbound
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
      have hneg : (m - u) * f' m < 0 := mul_neg_of_pos_of_neg (by linarith) hstrict_m
      linarith
    · -- `n < u`: `f'` is `≥ 0` on `[n, (n+u)/2]` and `≥ f'(m) > 0` on `[(n+u)/2, u]`
      set m := ((n : ℝ) + u) / 2
      have hnm : (n : ℝ) < m := by dsimp [m]; linarith
      have hmu : m < u := by dsimp [m]; linarith
      have hfm : f (n : ℝ) ≤ f m := le_of_deriv_nonneg_on hnm.le (fun t _ => hderiv t) (by fun_prop) fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hnt
        · dsimp [f']; ring_nf; exact le_rfl
        · have hg := vert_g_strictAnti ha0 hx0_lt_n.le hnt
          dsimp [f']; nlinarith
      have hstrict_m : 0 < f' m := by
        have hg := vert_g_strictAnti ha0 hx0_lt_n.le hnm
        dsimp [f']; nlinarith
      have hbound : ∀ t ∈ Set.Icc m u, f' m ≤ f' t := fun t ht => by
        rcases eq_or_lt_of_le ht.1 with rfl | hmt
        · exact le_rfl
        · have hg := vert_g_strictAnti ha0 (le_trans hx0_lt_n.le hnm.le) hmt
          dsimp [f']; nlinarith
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := f')
        (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) m u)
      have hint_ge : (∫ _t in m..u, f' m) ≤ ∫ t in m..u, f' t :=
        intervalIntegral.integral_mono_on hmu.le intervalIntegrable_const
          (Continuous.intervalIntegrable (by fun_prop) m u) hbound
      rw [intervalIntegral.integral_const, smul_eq_mul] at hint_ge
      have hpos : 0 < (u - m) * f' m := mul_pos (by linarith) hstrict_m
      linarith
  rcases le_or_gt x0 s with hs_ge | hs_lt
  · have := hpos_ge_x0 s hs_ge hne
    dsimp [f] at this; linarith
  · -- `0 ≤ s < x0`: `f'` is antitone on `[0, x0]`, `f 0 > 0`, and `f x0 > 0`
    have hf0_pos : 0 < f 0 := by
      dsimp [f]; unfold vertT vertV
      simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, sub_zero]
      have han2 : 13 / 10 ≤ a * (n : ℝ) ^ 2 := by nlinarith
      have hexp := exp_gt_one_add_two_mul han2
      have hmul : Real.exp (-a * (n : ℝ) ^ 2) * (1 + 2 * a * (n : ℝ) * (n : ℝ)) < 1 := by
        rw [show -a * (n : ℝ) ^ 2 = -(a * (n : ℝ) ^ 2) by ring, Real.exp_neg]
        have hpos := Real.exp_pos (a * (n : ℝ) ^ 2)
        have h1 := mul_lt_mul_of_pos_left hexp (inv_pos.mpr hpos)
        rw [inv_mul_cancel₀ hpos.ne'] at h1
        have heq : 1 + 2 * a * (n : ℝ) * (n : ℝ) = 1 + 2 * (a * (n : ℝ) ^ 2) := by ring
        rw [heq]; exact h1
      linarith
    have hfx0_pos : 0 < f x0 := hpos_ge_x0 x0 le_rfl hx0_lt_n.ne
    have hant : ∀ u ∈ Set.Icc 0 x0, ∀ v ∈ Set.Icc 0 x0, u ≤ v → f' v ≤ f' u := by
      intro u hu v hv huv
      -- `t ↦ t * exp(-a t²)` is increasing on `[0, x0]`, so `f'` is antitone
      have hg_mono : u * Real.exp (-a * u ^ 2) ≤ v * Real.exp (-a * v ^ 2) :=
        le_of_deriv_nonneg_on (f := fun t => t * Real.exp (-a * t ^ 2))
          (f' := fun t => (1 - 2 * a * t ^ 2) * Real.exp (-a * t ^ 2)) huv
          (fun t _ => by
            have h1 := hasDerivAt_id t
            have h2 : HasDerivAt (fun w : ℝ => Real.exp (-a * w ^ 2)) ((-2 * a * t) * Real.exp (-a * t ^ 2)) t := by
              have hi : HasDerivAt (fun w : ℝ => -a * w ^ 2) (-2 * a * t) t :=
                hasDerivAt_of_eq ((hasDerivAt_sq t).const_mul (-a)) (by ring)
              exact hasDerivAt_of_eq hi.exp (by ring)
            exact hasDerivAt_of_eq (h1.mul h2) (by dsimp; ring))
          (by fun_prop) fun t ht => by
            have ht0 : 0 ≤ t := le_trans hu.1 ht.1
            have htx : t ≤ x0 := le_trans ht.2 hv.2
            have hsq : t ^ 2 ≤ 1 / (2 * a) := by
              have h1 := pow_le_pow_left₀ ht0 htx 2
              dsimp [x0] at h1
              rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h1
            have h2a : 2 * a * t ^ 2 ≤ 1 := by
              have h1 := mul_le_mul_of_nonneg_left hsq (by linarith : 0 ≤ 2 * a)
              have h2 : 2 * a * (1 / (2 * a)) = 1 := by field_simp [ha0.ne']
              linarith
            exact mul_nonneg (by linarith) (Real.exp_nonneg _)
      dsimp [f']; nlinarith
    have hmin := ge_min_of_antitone_deriv hx0_pos.le (fun t _ => hderiv t) (by fun_prop) hant ⟨hs, hs_lt.le⟩
    have hpos : 0 < min (f 0) (f x0) := lt_min hf0_pos hfx0_pos
    dsimp [f] at hmin
    linarith

/-- Non-strict vertical tangent inequality: `vertT a n s ≤ vertV a s` for `a ≥ 1.3`, `n ≥ 1`, `s ≥ 0`. -/
theorem vertT_le_vertV {a : ℝ} (ha : 13 / 10 ≤ a) {n : ℕ} (hn : 1 ≤ n)
    {s : ℝ} (hs : 0 ≤ s) :
    vertT a n s ≤ vertV a s := by
  by_cases hne : s = (n : ℝ)
  · subst hne; unfold vertT; ring_nf; exact le_rfl
  · exact (vertT_lt_vertV ha hn hs hne).le

/-! ### Section 5 Strengthened Vertical Tangent at `n = 1` -/

private lemma vert_one_core {a r rMax gam : ℝ} (ha : 13 / 10 ≤ a)
    (hr1 : 1 ≤ r) (hrMax : r ≤ rMax) (hgam0 : 0 < gam) (hgam1 : gam ≤ 1)
    (hs1_gt1 : 1 < 1 / (rMax * gam))
    (hcond : 1 / gam ≤ Real.exp (a * ((1 / (rMax * gam)) ^ 2 - 1)))
    {s : ℝ} (hs : 0 ≤ s) :
    (1 + 2 * a * (1 - s)) + gam * (r - 1) ≤ r * Real.exp (-a * (s ^ 2 - 1)) := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < r := by linarith
  have hrMax0 : 0 < rMax := by linarith
  have hbase : ∀ t : ℝ, 0 ≤ t → 1 + 2 * a * (1 - t) ≤ Real.exp (-a * (t ^ 2 - 1)) := fun t ht => by
    have h := vertT_le_vertV ha (n := 1) (le_refl 1) ht
    unfold vertT vertV at h
    simp only [Nat.cast_one, one_pow, mul_one] at h
    have hrew : Real.exp (-a * t ^ 2) = Real.exp (-a) * Real.exp (-a * (t ^ 2 - 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hrew] at h
    exact le_of_mul_le_mul_left h (Real.exp_pos (-a))
  rcases le_or_gt s 1 with hs1 | hs1
  · -- `0 ≤ s ≤ 1`: `exp(-a(s² - 1)) ≥ 1 ≥ gam`
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have hexp1 : 1 ≤ Real.exp (-a * (s ^ 2 - 1)) := Real.one_le_exp (by nlinarith)
    have hb := hbase s hs
    nlinarith
  · -- `1 < s`: use the unique root `s* ∈ [1, s₁]` of `g(t) = r t exp(-a(t² - 1)) = 1`
    set s1 := 1 / (rMax * gam)
    let g : ℝ → ℝ := fun t => r * t * Real.exp (-a * (t ^ 2 - 1))
    have hg1 : 1 ≤ g 1 := by dsimp [g]; simp; exact hr1
    have hgs1 : g s1 ≤ 1 := by
      dsimp [g]
      have hmul : r * s1 ≤ 1 / gam := by
        dsimp [s1]
        have h1 : r * (1 / (rMax * gam)) ≤ rMax * (1 / (rMax * gam)) :=
          mul_le_mul_of_nonneg_right hrMax (by positivity)
        have h2 : rMax * (1 / (rMax * gam)) = 1 / gam := by field_simp [hrMax0.ne', hgam0.ne']
        linarith
      have hexp_le : Real.exp (-a * (s1 ^ 2 - 1)) ≤ gam := by
        rw [show -a * (s1 ^ 2 - 1) = -(a * (s1 ^ 2 - 1)) by ring, Real.exp_neg,
          inv_le_comm₀ (Real.exp_pos _) hgam0, ← one_div]
        exact hcond
      calc r * s1 * Real.exp (-a * (s1 ^ 2 - 1))
          ≤ (1 / gam) * gam := mul_le_mul hmul hexp_le (Real.exp_nonneg _) (by positivity)
        _ = 1 := by field_simp [hgam0.ne']
    have hg_anti : ∀ u v : ℝ, 1 ≤ u → u ≤ v → g v ≤ g u := by
      intro u v hu huv
      exact ge_of_deriv_nonpos_on (f := g)
        (f' := fun t => r * (1 - 2 * a * t ^ 2) * Real.exp (-a * (t ^ 2 - 1))) huv
        (fun t _ => by
          have h1 : HasDerivAt (fun w : ℝ => r * w) r t := by simpa using (hasDerivAt_id t).const_mul r
          have h2 : HasDerivAt (fun w : ℝ => Real.exp (-a * (w ^ 2 - 1)))
              ((-2 * a * t) * Real.exp (-a * (t ^ 2 - 1))) t := by
            have hi : HasDerivAt (fun w : ℝ => -a * (w ^ 2 - 1)) (-2 * a * t) t := by
              convert ((hasDerivAt_sq t).sub_const 1).const_mul (-a) using 1; ring
            convert hi.exp using 1; ring
          convert h1.mul h2 using 1; ring)
        (by fun_prop) fun t ht => by
          have ht1 : 1 ≤ t := le_trans hu ht.1
          have h2a : 1 ≤ 2 * a * t ^ 2 := by nlinarith
          exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)) (Real.exp_nonneg _)
    -- IVT on `-g` over `[1, s1]` gives `sStar ∈ [1, s1]` with `g sStar = 1`
    have hivt := intermediate_value_Icc hs1_gt1.le (f := fun t => -g t) (by fun_prop : ContinuousOn (fun t => -g t) (Set.Icc 1 s1))
    have hmem : (-1 : ℝ) ∈ Set.Icc (-g 1) (-g s1) := ⟨by linarith, by linarith⟩
    obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ := hivt hmem
    have hgStar : g sStar = 1 := by linarith
    have hexp_at : ∀ t : ℝ, 1 ≤ t → t ≤ sStar → gam ≤ Real.exp (-a * (t ^ 2 - 1)) := by
      intro t ht1 hts
      have hgt : 1 ≤ g t := by rw [← hgStar]; exact hg_anti t sStar ht1 hts
      have hrt : r * t ≤ 1 / gam := by
        have h1 : r * t ≤ rMax * s1 := mul_le_mul hrMax (le_trans hts hsStar_mem.2) (by linarith) hrMax0.le
        have h2 : rMax * s1 = 1 / gam := by dsimp [s1]; field_simp [hrMax0.ne', hgam0.ne']
        linarith
      have hrt_pos : 0 < r * t := by positivity
      dsimp [g] at hgt
      have h1 : 1 / (r * t) ≤ Real.exp (-a * (t ^ 2 - 1)) := by
        rw [div_le_iff₀ hrt_pos]; linarith
      have h2 : gam ≤ 1 / (r * t) := by
        rw [le_div_iff₀ hrt_pos]
        have hmul := mul_le_mul_of_nonneg_left hrt hgam0.le
        have h1' : gam * (1 / gam) = 1 := by field_simp [hgam0.ne']
        linarith
      linarith
    let h : ℝ → ℝ := fun t => r * Real.exp (-a * (t ^ 2 - 1)) - (1 + 2 * a * (1 - t))
    have hh_star : gam * (r - 1) ≤ h sStar := by
      have hexp := hexp_at sStar hsStar_mem.1 le_rfl
      have hb := hbase sStar (by linarith [hsStar_mem.1])
      dsimp [h]; nlinarith
    rcases le_or_gt s sStar with hle | hgt
    · have hexp := hexp_at s hs1.le hle
      have hb := hbase s hs
      nlinarith
    · have hh_mono : h sStar ≤ h s :=
        le_of_deriv_nonneg_on (f := h) (f' := fun t => 2 * a * (1 - g t)) hgt.le
          (fun t _ => by
            have h1 : HasDerivAt (fun w : ℝ => r * Real.exp (-a * (w ^ 2 - 1)))
                ((-2 * a * r * t) * Real.exp (-a * (t ^ 2 - 1))) t := by
              have hi : HasDerivAt (fun w : ℝ => -a * (w ^ 2 - 1)) (-2 * a * t) t := by
                convert ((hasDerivAt_sq t).sub_const 1).const_mul (-a) using 1; ring
              convert hi.exp.const_mul r using 1; ring
            have h2 : HasDerivAt (fun w : ℝ => 1 + 2 * a * (1 - w)) (-2 * a) t :=
              hasDerivAt_of_eq ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (2 * a)).const_add 1)
                (by ring)
            exact hasDerivAt_of_eq (h1.sub h2) (by dsimp [g]; ring))
          (by fun_prop) fun t ht => by
            have hgt_le : g t ≤ 1 := by rw [← hgStar]; exact hg_anti sStar t hsStar_mem.1 ht.1
            nlinarith
      dsimp [h] at hh_mono hh_star
      linarith

/-- Section 5 strengthened vertical tangent at `n = 1`:
`F(a, h) T_1(a, s) + γ(a) L(a) V(a, 1) (1 + φ(y)) ≤ F(a, y) V(a, s)` for `a ≥ 1.3`, `s ≥ 0`. -/
theorem steep_vert_one {a : ℝ} (ha : 13 / 10 ≤ a) {s : ℝ} (hs : 0 ≤ s)
    (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a hShift * vertT a 1 s + steepGamma a * steepL a * vertV a 1 * (1 + phi_fcc y) ≤
      F_fcc a y * vertV a s := by
  have hFm_pos : 0 < F_fcc a hShift := F_fcc_hShift_pos ha
  have hV1_pos : 0 < vertV a 1 := Real.exp_pos _
  set r := 1 + steepL a * (1 + phi_fcc y) / F_fcc a hShift
  have hr1 : 1 ≤ r := by
    dsimp [r]; linarith [div_nonneg (mul_nonneg (steepL_pos ha).le (one_add_phi_fcc_nonneg y)) hFm_pos.le]
  have hFy_ge : r * F_fcc a hShift ≤ F_fcc a y := by
    have hlow := steep_horiz_lower ha y
    dsimp [r]
    have heq : (1 + steepL a * (1 + phi_fcc y) / F_fcc a hShift) * F_fcc a hShift =
        F_fcc a hShift + steepL a * (1 + phi_fcc y) := by
      field_simp [hFm_pos.ne']
    linarith
  have hcore : (1 + 2 * a * (1 - s)) + steepGamma a * (r - 1) ≤ r * Real.exp (-a * (s ^ 2 - 1)) := by
    have hphi2 : 1 + phi_fcc y ≤ 2 := by linarith [(abs_le.mp (abs_phi_fcc_le_one y)).2]
    have hr_ub : r ≤ 1 + 2 * steepL a / F_fcc a hShift := by
      dsimp [r]
      have h1 : steepL a * (1 + phi_fcc y) / F_fcc a hShift ≤ 2 * steepL a / F_fcc a hShift :=
        div_le_div_of_nonneg_right (by nlinarith [steepL_pos ha]) hFm_pos.le
      linarith
    by_cases h1 : a ≤ 2
    · have hL : steepL a = (36 / 100 : ℝ) * steepB a := by unfold steepL; rw [if_pos h1]
      have hG : steepGamma a = 65 / 100 := by unfold steepGamma; rw [if_pos h1]
      rw [hG]
      have hrMax : r ≤ 119 / 100 := by
        have hrb := (row1_all_bounds ha h1).2.2.2.2
        rw [hL] at hr_ub; linarith
      refine vert_one_core ha hr1 hrMax (by norm_num) (by norm_num) (by norm_num) ?_ hs
      have hlin : (1 / (65 / 100 : ℝ)) ≤ 1 + a * ((1 / ((119 / 100 : ℝ) * (65 / 100 : ℝ))) ^ 2 - 1) := by
        have hpos : (0 : ℝ) ≤ (1 / ((119 / 100 : ℝ) * (65 / 100 : ℝ))) ^ 2 - 1 := by norm_num
        nlinarith
      linarith [Real.add_one_le_exp (a * ((1 / ((119 / 100 : ℝ) * (65 / 100 : ℝ))) ^ 2 - 1))]
    · by_cases h2 : a ≤ 26 / 10
      · have ha2 : 2 ≤ a := le_of_not_ge h1
        have hL : steepL a = (18 / 100 : ℝ) * steepB a := by unfold steepL; rw [if_neg h1, if_pos h2]
        have hG : steepGamma a = 65 / 100 := by unfold steepGamma; rw [if_neg h1, if_pos h2]
        rw [hG]
        have hrMax : r ≤ 133 / 100 := by
          have hrb := (row2_all_bounds ha2 h2).2.2.2.2
          rw [hL] at hr_ub; linarith
        refine vert_one_core ha hr1 hrMax (by norm_num) (by norm_num) (by norm_num) ?_ hs
        have hlin : (1 / (65 / 100 : ℝ)) ≤ 1 + a * ((1 / ((133 / 100 : ℝ) * (65 / 100 : ℝ))) ^ 2 - 1) := by
          have hpos : (0 : ℝ) ≤ (1 / ((133 / 100 : ℝ) * (65 / 100 : ℝ))) ^ 2 - 1 := by norm_num
          nlinarith
        linarith [Real.add_one_le_exp (a * ((1 / ((133 / 100 : ℝ) * (65 / 100 : ℝ))) ^ 2 - 1))]
      · have ha26 : 26 / 10 ≤ a := le_of_not_ge h2
        have hL : steepL a = (13 / 100 : ℝ) * Real.exp (-a) := by unfold steepL; rw [if_neg h1, if_neg h2]
        have hG : steepGamma a = 9 / 10 := by unfold steepGamma; rw [if_neg h1, if_neg h2]
        rw [hG]
        have hrMax : r ≤ 1044 / 1000 := by
          obtain ⟨_, _, hFh_lo, _⟩ := F_fcc_zero_hShift_bounds_row3 ha26
          rw [hL] at hr_ub
          have hfrac : 2 * ((13 / 100 : ℝ) * Real.exp (-a)) / F_fcc a hShift ≤ 44 / 1000 := by
            rw [div_le_iff₀ hFm_pos]; nlinarith [Real.exp_nonneg (-a)]
          linarith
        refine vert_one_core ha hr1 hrMax (by norm_num) (by norm_num) (by norm_num) ?_ hs
        have hlin : (1 / (9 / 10 : ℝ)) ≤ 1 + a * ((1 / ((1044 / 1000 : ℝ) * (9 / 10 : ℝ))) ^ 2 - 1) := by
          have hpos : (0 : ℝ) ≤ (1 / ((1044 / 1000 : ℝ) * (9 / 10 : ℝ))) ^ 2 - 1 := by norm_num
          nlinarith
        linarith [Real.add_one_le_exp (a * ((1 / ((1044 / 1000 : ℝ) * (9 / 10 : ℝ))) ^ 2 - 1))]
  have hmul := mul_le_mul_of_nonneg_left hcore (mul_nonneg hFm_pos.le hV1_pos.le)
  have hlhs : F_fcc a hShift * vertV a 1 * ((1 + 2 * a * (1 - s)) + steepGamma a * (r - 1)) =
      F_fcc a hShift * vertT a 1 s + steepGamma a * steepL a * vertV a 1 * (1 + phi_fcc y) := by
    unfold vertT
    have hrm1 : r - 1 = steepL a * (1 + phi_fcc y) / F_fcc a hShift := by dsimp [r]; ring
    rw [hrm1]
    simp only [Nat.cast_one, mul_one]
    field_simp [hFm_pos.ne']
  have hrhs : F_fcc a hShift * vertV a 1 * (r * Real.exp (-a * (s ^ 2 - 1))) =
      (r * F_fcc a hShift) * vertV a s := by
    unfold vertV
    have hexp : Real.exp (-a * (1 : ℝ) ^ 2) * Real.exp (-a * (s ^ 2 - 1)) = Real.exp (-a * s ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc F_fcc a hShift * Real.exp (-a * (1 : ℝ) ^ 2) * (r * Real.exp (-a * (s ^ 2 - 1)))
        = (r * F_fcc a hShift) * (Real.exp (-a * (1 : ℝ) ^ 2) * Real.exp (-a * (s ^ 2 - 1))) := by ring
      _ = (r * F_fcc a hShift) * Real.exp (-a * s ^ 2) := by rw [hexp]
  rw [hlhs, hrhs] at hmul
  exact hmul.trans (mul_le_mul_of_nonneg_right hFy_ge (Real.exp_nonneg _))

/-! ### Section 5 Strengthened Vertical Tangent for `n ≥ 2` (including even `n ≥ 2`) -/

private lemma two_mul_log_le_sub_inv {w : ℝ} (hw : 1 ≤ w) :
    2 * Real.log w ≤ w - 1 / w := by
  have hw0 : 0 < w := by linarith
  have hf_le : w ^ 2 * Real.exp (1 / w - w) ≤ 1 := by
    have h := ge_of_deriv_nonpos_on (f := fun t => t ^ 2 * Real.exp (1 / t - t))
      (f' := fun t => -(t - 1) ^ 2 * Real.exp (1 / t - t)) hw
      (fun t ht => by
        have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
        have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := hasDerivAt_sq t
        have h2 : HasDerivAt (fun u : ℝ => Real.exp (1 / u - u))
            ((-(1 / t ^ 2) - 1) * Real.exp (1 / t - t)) t := by
          have hi : HasDerivAt (fun u : ℝ => 1 / u - u) (-(1 / t ^ 2) - 1) t := by
            have hinv : HasDerivAt (fun u : ℝ => 1 / u) (-(1 / t ^ 2)) t :=
              hasDerivAt_of_eq ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0) (by ring)
            exact hinv.sub (hasDerivAt_id t)
          exact hasDerivAt_of_eq hi.exp (by ring)
        exact hasDerivAt_of_eq (h1.mul h2) (by field_simp [ht0] <;> ring))
      (ContinuousOn.mul
        ((continuous_id.sub continuous_const).pow 2).neg.continuousOn
        (Real.continuous_exp.comp_continuousOn ((continuousOn_const.div continuousOn_id
          (fun t (ht : t ∈ Set.Icc 1 w) => (lt_of_lt_of_le zero_lt_one ht.1).ne')).sub continuousOn_id)))
      (fun t _ => mul_nonpos_of_nonpos_of_nonneg (by linarith [sq_nonneg (t - 1)]) (Real.exp_nonneg _))
    have h1 : (1 : ℝ) ^ 2 * Real.exp (1 / 1 - 1) = 1 := by norm_num
    linarith
  have hsq : w ^ 2 ≤ Real.exp (w - 1 / w) := by
    have hmul := mul_le_mul_of_nonneg_right hf_le (Real.exp_nonneg (w - 1 / w))
    rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
    have h0 : 1 / w - w + (w - 1 / w) = 0 := by ring
    rw [h0, Real.exp_zero, mul_one] at hmul
    exact hmul
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  exact hlog

private lemma log_inv_le_ratio_mul_one_sub {R r : ℝ} (hR : 1 < R) (hr_lo : 1 / R ≤ r) (hr_hi : r ≤ 1) :
    Real.log (1 / r) ≤ (Real.log R / (1 - 1 / R)) * (1 - r) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  set c := Real.log R / (1 - 1 / R)
  have hc0 : 0 < c := div_pos (Real.log_pos hR) (by rw [sub_pos, div_lt_one hR0]; exact hR)
  -- Show `r ≥ exp(-c (1 - r))` on `[1/R, 1]` via antitone derivative of `g(t) = t - exp(-c (1 - t))`
  let g : ℝ → ℝ := fun t => t - Real.exp (-c * (1 - t))
  let g' : ℝ → ℝ := fun t => 1 - c * Real.exp (-c * (1 - t))
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
    have h1 := hasDerivAt_id t
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-c * (1 - u))) (c * Real.exp (-c * (1 - t))) t := by
      have hi : HasDerivAt (fun u : ℝ => -c * (1 - u)) c t :=
        hasDerivAt_of_eq (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).const_mul (-c)) (by ring)
      exact hasDerivAt_of_eq hi.exp (by ring)
    exact h1.sub h2
  have hant : ∀ u ∈ Set.Icc (1 / R) 1, ∀ v ∈ Set.Icc (1 / R) 1, u ≤ v → g' v ≤ g' u := by
    intro u _ v _ huv
    dsimp [g']
    have hexp : Real.exp (-c * (1 - u)) ≤ Real.exp (-c * (1 - v)) := Real.exp_le_exp.mpr (by nlinarith)
    nlinarith
  have hmin := ge_min_of_antitone_deriv (by rw [div_le_one hR0]; exact hR.le)
    (fun t _ => hderiv t) (by fun_prop) hant ⟨hr_lo, hr_hi⟩
  have hg1 : g 1 = 0 := by dsimp [g]; simp
  have hgR : g (1 / R) = 0 := by
    dsimp [g, c]
    have h1m : 1 - 1 / R ≠ 0 := (sub_pos.mpr ((div_lt_one hR0).mpr hR)).ne'
    have harg : -(Real.log R / (1 - 1 / R)) * (1 - 1 / R) = -Real.log R := by
      field_simp [h1m]
    rw [harg, Real.exp_neg, Real.exp_log hR0, one_div, sub_self]
  rw [hgR, hg1, min_self] at hmin
  dsimp [g] at hmin
  have hr_ge : Real.exp (-c * (1 - r)) ≤ r := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hr_ge
  rw [Real.log_exp] at hlog
  rw [one_div, Real.log_inv]
  linarith

private lemma exp_ge_R_mul_linear {a : ℝ} (ha : 13 / 10 ≤ a) {n : ℕ} (hn : 2 ≤ n) :
    steepR a * (1 + 2 * a * (n : ℝ) ^ 2) ≤ Real.exp (a * (2 * (n : ℝ) - 1)) := by
  have ha0 : 0 < a := by linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction m with
  | zero =>
    simp only [add_zero, Nat.cast_ofNat]
    have harg : a * (2 * (2 : ℝ) - 1) = 3 * a := by ring
    rw [harg]
    unfold steepR
    split_ifs with h1 h2
    · -- Row 1: `1.3 ≤ a ≤ 2`, `R = 1.55`, `exp(3a) ≥ exp(3.9) ≥ 48 > 1.55 * 17`
      have hexp39 : (48 : ℝ) ≤ Real.exp (39 / 10) := by
        have hpow := pow_le_pow_left₀ (by norm_num) exp_13_10_ge 3
        rw [← Real.exp_natCast_mul] at hpow
        have harg' : ((3 : ℕ) : ℝ) * (13 / 10 : ℝ) = 39 / 10 := by norm_num
        rw [harg'] at hpow
        norm_num at hpow; linarith
      have hexp3a : (48 : ℝ) ≤ Real.exp (3 * a) :=
        hexp39.trans (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    · -- Row 2: `2 < a ≤ 2.6`, `R = 3`, `exp(3a) ≥ exp(6) ≥ 390 > 3 * 22`
      have ha2 : 2 ≤ a := le_of_not_ge h1
      have hexp15 : (446 / 100 : ℝ) ≤ Real.exp (3 / 2) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 6
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h; linarith
      have hexp6 : (390 : ℝ) ≤ Real.exp 6 := by
        have hpow := pow_le_pow_left₀ (by norm_num) hexp15 4
        rw [← Real.exp_natCast_mul] at hpow
        have harg' : ((4 : ℕ) : ℝ) * (3 / 2 : ℝ) = 6 := by norm_num
        rw [harg'] at hpow
        norm_num at hpow; linarith
      have hexp3a : (390 : ℝ) ≤ Real.exp (3 * a) :=
        hexp6.trans (Real.exp_le_exp.mpr (by linarith))
      nlinarith
    · -- Row 3: `a > 2.6`, `R = 0.18 exp a`, need `0.18 (1 + 8a) ≤ exp(2a)`
      have hexp2a : 1 + 2 * a + 2 * a ^ 2 ≤ Real.exp (2 * a) := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * a) 3
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, div_one, zero_add, Nat.cast_one, Nat.cast_ofNat] at h
        have heq : 1 + 2 * a + (2 * a) ^ 2 / 2 = 1 + 2 * a + 2 * a ^ 2 := by ring
        linarith
      have hpoly : (18 / 100 : ℝ) * (1 + 2 * a * 2 ^ 2) ≤ Real.exp (2 * a) := by nlinarith
      have hmul := mul_le_mul_of_nonneg_left hpoly (Real.exp_nonneg a)
      have heq : Real.exp a * Real.exp (2 * a) = Real.exp (3 * a) := by rw [← Real.exp_add]; congr 1; ring
      have hlhs : (18 / 100 : ℝ) * Real.exp a * (1 + 2 * a * 2 ^ 2) =
          Real.exp a * ((18 / 100 : ℝ) * (1 + 2 * a * 2 ^ 2)) := by ring
      rw [heq] at hmul
      rw [hlhs]; exact hmul
  | succ m ih =>
    have hk2 : (2 : ℝ) ≤ ((2 + m : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right 2 m
    have hR0 : 0 ≤ steepR a := (lt_trans zero_lt_one (steepR_gt_one ha)).le
    have h3le : (3 : ℝ) ≤ Real.exp (2 * a) := by
      linarith [Real.add_one_le_exp (2 * a)]
    have hstep_poly : 1 + 2 * a * ((2 + (m + 1) : ℕ) : ℝ) ^ 2 ≤ 3 * (1 + 2 * a * ((2 + m : ℕ) : ℝ) ^ 2) := by
      have hcast : ((2 + (m + 1) : ℕ) : ℝ) = ((2 + m : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      have hsq : (((2 + m : ℕ) : ℝ) + 1) ^ 2 ≤ 3 * ((2 + m : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hexp_split : Real.exp (a * (2 * ((2 + (m + 1) : ℕ) : ℝ) - 1)) =
        Real.exp (2 * a) * Real.exp (a * (2 * ((2 + m : ℕ) : ℝ) - 1)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [hexp_split]
    calc steepR a * (1 + 2 * a * ((2 + (m + 1) : ℕ) : ℝ) ^ 2)
        ≤ steepR a * (3 * (1 + 2 * a * ((2 + m : ℕ) : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hstep_poly hR0
      _ = 3 * (steepR a * (1 + 2 * a * ((2 + m : ℕ) : ℝ) ^ 2)) := by ring
      _ ≤ Real.exp (2 * a) * Real.exp (a * (2 * ((2 + m : ℕ) : ℝ) - 1)) :=
          mul_le_mul h3le (ih (Nat.le_add_right 2 m)) (by positivity) (Real.exp_nonneg _)

/-- Section 5 strengthened vertical tangent for all `n ≥ 2` (in particular even `n ≥ 2`):
`F(a, 0) T_n(a, s) - K(a) U(a) V(a, n) (1 - φ(y)) ≤ F(a, y) V(a, s)` for `a ≥ 1.3`, `s ≥ 0`. -/
theorem steep_vert_ge_two {a : ℝ} (ha : 13 / 10 ≤ a) {n : ℕ} (hn : 2 ≤ n)
    {s : ℝ} (hs : 0 ≤ s) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a 0 * vertT a n s - steepK a * steepU a * vertV a n * (1 - phi_fcc y) ≤
      F_fcc a y * vertV a s := by
  have ha0 : 0 < a := by linarith
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hF0_pos : 0 < F_fcc a 0 := F_fcc_zero_pos ha
  have hVn_pos : 0 < vertV a (n : ℝ) := Real.exp_pos _
  have hR_gt1 : 1 < steepR a := steepR_gt_one ha
  have hK_ge : (4 / 3 : ℝ) ≤ steepK a := steepK_ge_four_thirds ha
  have hK_pos : 0 < steepK a := by linarith
  set r := F_fcc a y / F_fcc a 0
  have hr_hi : r ≤ 1 := (div_le_one hF0_pos).mpr (F_fcc_le_zero ha0 y)
  have hr_lo : 1 / steepR a ≤ r := by
    have h1 : F_fcc a hShift ≤ F_fcc a y := F_fcc_hShift_le ha y
    have h2 : F_fcc a 0 ≤ steepR a * F_fcc a hShift := steep_horiz_ratio ha
    have hR0 : 0 < steepR a := by linarith
    dsimp [r]
    rw [div_le_div_iff₀ hR0 hF0_pos, one_mul]
    nlinarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr_lo
  have h1mr : F_fcc a 0 * (1 - r) ≤ steepU a * (1 - phi_fcc y) := by
    have hup := steep_horiz_upper ha y
    have heq : F_fcc a 0 * (1 - r) = F_fcc a 0 - F_fcc a y := by dsimp [r]; field_simp [hF0_pos.ne']
    linarith
  -- It suffices to prove `(1 + 2 a n (n - s)) - r * exp(a (n² - s²)) ≤ steepK a * (1 - r)`
  suffices hcore : (1 + 2 * a * (n : ℝ) * ((n : ℝ) - s)) - r * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) ≤
      steepK a * (1 - r) by
    have hmul := mul_le_mul_of_nonneg_left hcore (mul_nonneg hF0_pos.le hVn_pos.le)
    have hV_prod : vertV a (n : ℝ) * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) = vertV a s := by
      unfold vertV; rw [← Real.exp_add]; congr 1; ring
    have hlhs : F_fcc a 0 * vertV a (n : ℝ) *
          ((1 + 2 * a * (n : ℝ) * ((n : ℝ) - s)) - r * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2))) =
        F_fcc a 0 * vertT a n s - F_fcc a y * vertV a s := by
      unfold vertT
      have hFy : F_fcc a 0 * r = F_fcc a y := by dsimp [r]; exact mul_div_cancel₀ _ hF0_pos.ne'
      calc F_fcc a 0 * vertV a (n : ℝ) *
            ((1 + 2 * a * (n : ℝ) * ((n : ℝ) - s)) - r * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)))
          = F_fcc a 0 * (vertV a (n : ℝ) * (1 + 2 * a * (n : ℝ) * ((n : ℝ) - s))) -
            (F_fcc a 0 * r) * (vertV a (n : ℝ) * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2))) := by ring
        _ = F_fcc a 0 * (vertV a (n : ℝ) * (1 + 2 * a * (n : ℝ) * ((n : ℝ) - s))) -
            F_fcc a y * vertV a s := by rw [hFy, hV_prod]
    have hrhs : F_fcc a 0 * vertV a (n : ℝ) * (steepK a * (1 - r)) ≤
        steepK a * steepU a * vertV a (n : ℝ) * (1 - phi_fcc y) := by
      calc F_fcc a 0 * vertV a (n : ℝ) * (steepK a * (1 - r))
          = steepK a * vertV a (n : ℝ) * (F_fcc a 0 * (1 - r)) := by ring
        _ ≤ steepK a * vertV a (n : ℝ) * (steepU a * (1 - phi_fcc y)) :=
            mul_le_mul_of_nonneg_left h1mr (by positivity)
        _ = steepK a * steepU a * vertV a (n : ℝ) * (1 - phi_fcc y) := by ring
    rw [hlhs] at hmul
    linarith
  -- Case split on `s`: `s ≥ n`, `0 ≤ s ≤ n - 1`, or `n - 1 < s < n`
  rcases le_or_gt (n : ℝ) s with hsn | hsn
  · -- Case 1: `s ≥ n`
    have htan := vertT_le_vertV ha (by omega : 1 ≤ n) hs
    unfold vertT vertV at htan
    have hbase : 1 + 2 * a * (n : ℝ) * ((n : ℝ) - s) ≤ Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) := by
      have hrew : Real.exp (-a * s ^ 2) = Real.exp (-a * (n : ℝ) ^ 2) * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew] at htan
      exact le_of_mul_le_mul_left htan (Real.exp_pos _)
    have hns2 : (n : ℝ) ^ 2 ≤ s ^ 2 := by nlinarith
    have hexp_le1 : Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith
  · rcases le_or_gt s ((n : ℝ) - 1) with hsm | hsm
    · -- Case 2: `0 ≤ s ≤ n - 1`: show LHS ≤ 0 ≤ K (1 - r)
      have hexpR := exp_ge_R_mul_linear ha hn
      have hsq : 2 * (n : ℝ) - 1 ≤ (n : ℝ) ^ 2 - s ^ 2 := by nlinarith
      have h1 : 1 + 2 * a * (n : ℝ) * ((n : ℝ) - s) ≤ 1 + 2 * a * (n : ℝ) ^ 2 := by
        have hnn : 0 ≤ 2 * a * (n : ℝ) * s := by positivity
        linarith
      have h2 : Real.exp (a * (2 * (n : ℝ) - 1)) ≤ Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have hR0 : 0 < steepR a := by linarith
      have h3 : 1 + 2 * a * (n : ℝ) ^ 2 ≤ (1 / steepR a) * Real.exp (a * (2 * (n : ℝ) - 1)) := by
        have hmul := mul_le_mul_of_nonneg_left hexpR (div_nonneg zero_le_one hR0.le)
        have hcancel : (1 / steepR a) * (steepR a * (1 + 2 * a * (n : ℝ) ^ 2)) = 1 + 2 * a * (n : ℝ) ^ 2 := by
          field_simp [hR0.ne']
        rwa [hcancel] at hmul
      have h4 : (1 / steepR a) * Real.exp (a * (2 * (n : ℝ) - 1)) ≤
          r * Real.exp (a * ((n : ℝ) ^ 2 - s ^ 2)) :=
        mul_le_mul hr_lo h2 (Real.exp_nonneg _) hr0.le
      have hK_nn : 0 ≤ steepK a * (1 - r) := mul_nonneg hK_pos.le (by linarith)
      linarith
    · -- Case 3: `n - 1 < s < n`: maximize `h(t) = (1 + 2 a n (n - t)) - r exp(a (n² - t²))` on `[n - 1, n]`
      let h : ℝ → ℝ := fun t => (1 + 2 * a * (n : ℝ) * ((n : ℝ) - t)) - r * Real.exp (a * ((n : ℝ) ^ 2 - t ^ 2))
      let q : ℝ → ℝ := fun t => r * t * Real.exp (a * ((n : ℝ) ^ 2 - t ^ 2))
      have hq_anti : ∀ u v : ℝ, (n : ℝ) - 1 ≤ u → u ≤ v → q v ≤ q u := by
        intro u v hu huv
        exact ge_of_deriv_nonpos_on (f := q)
          (f' := fun t => r * (1 - 2 * a * t ^ 2) * Real.exp (a * ((n : ℝ) ^ 2 - t ^ 2))) huv
          (fun t _ => by
            have h1 : HasDerivAt (fun w : ℝ => r * w) r t := by simpa using (hasDerivAt_id t).const_mul r
            have h2 : HasDerivAt (fun w : ℝ => Real.exp (a * ((n : ℝ) ^ 2 - w ^ 2)))
                ((-2 * a * t) * Real.exp (a * ((n : ℝ) ^ 2 - t ^ 2))) t := by
              have hi : HasDerivAt (fun w : ℝ => a * ((n : ℝ) ^ 2 - w ^ 2)) (-2 * a * t) t := by
                have := ((hasDerivAt_const t ((n : ℝ) ^ 2)).sub (hasDerivAt_sq t)).const_mul a
                convert this using 1; ring
              convert hi.exp using 1; ring
            convert h1.mul h2 using 1; ring)
          (by fun_prop) fun t ht => by
            have ht1 : 1 ≤ t := by linarith [ht.1]
            have h2a : 1 ≤ 2 * a * t ^ 2 := by nlinarith
            exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr0.le (by linarith)) (Real.exp_nonneg _)
      have hqn : q (n : ℝ) ≤ (n : ℝ) := by dsimp [q]; simp; nlinarith
      have hqm : (n : ℝ) ≤ q ((n : ℝ) - 1) := by
        dsimp [q]
        have harg : (n : ℝ) ^ 2 - ((n : ℝ) - 1) ^ 2 = 2 * (n : ℝ) - 1 := by ring
        rw [harg]
        have hexpR := exp_ge_R_mul_linear ha hn
        have hR0 : 0 < steepR a := by linarith
        have h1 : 1 + 2 * a * (n : ℝ) ^ 2 ≤ r * Real.exp (a * (2 * (n : ℝ) - 1)) := by
          have hlo : 1 + 2 * a * (n : ℝ) ^ 2 ≤ (1 / steepR a) * Real.exp (a * (2 * (n : ℝ) - 1)) := by
            have hmul := mul_le_mul_of_nonneg_left hexpR (div_nonneg zero_le_one hR0.le)
            have hcancel : (1 / steepR a) * (steepR a * (1 + 2 * a * (n : ℝ) ^ 2)) = 1 + 2 * a * (n : ℝ) ^ 2 := by
              field_simp [hR0.ne']
            rwa [hcancel] at hmul
          exact hlo.trans (mul_le_mul_of_nonneg_right hr_lo (Real.exp_nonneg _))
        have hnm1 : (1 : ℝ) ≤ (n : ℝ) - 1 := by linarith
        have h2 : (n : ℝ) ≤ ((n : ℝ) - 1) * (1 + 2 * a * (n : ℝ) ^ 2) := by
          have hna : (n : ℝ) ≤ 1 + 2 * a * (n : ℝ) ^ 2 := by
            have hnsq : 2 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
            nlinarith
          nlinarith
        calc (n : ℝ) ≤ ((n : ℝ) - 1) * (1 + 2 * a * (n : ℝ) ^ 2) := h2
          _ ≤ ((n : ℝ) - 1) * (r * Real.exp (a * (2 * (n : ℝ) - 1))) :=
              mul_le_mul_of_nonneg_left h1 (by linarith)
          _ = r * ((n : ℝ) - 1) * Real.exp (a * (2 * (n : ℝ) - 1)) := by ring
      -- IVT on `-q` over `[n - 1, n]` gives `sStar ∈ [n - 1, n]` with `q sStar = n`
      have hivt := intermediate_value_Icc (by linarith : (n : ℝ) - 1 ≤ (n : ℝ))
        (f := fun t => -q t) (by fun_prop : ContinuousOn (fun t => -q t) (Set.Icc ((n : ℝ) - 1) (n : ℝ)))
      have hmem : -(n : ℝ) ∈ Set.Icc (-q ((n : ℝ) - 1)) (-q (n : ℝ)) := ⟨by linarith, by linarith⟩
      obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ := hivt hmem
      have hqStar : q sStar = (n : ℝ) := by linarith
      have hh_deriv : ∀ t : ℝ, HasDerivAt h (2 * a * (q t - (n : ℝ))) t := fun t => by
        have h1 : HasDerivAt (fun w : ℝ => 1 + 2 * a * (n : ℝ) * ((n : ℝ) - w)) (-2 * a * (n : ℝ)) t :=
          hasDerivAt_of_eq ((((hasDerivAt_const t (n : ℝ)).sub (hasDerivAt_id t)).const_mul (2 * a * (n : ℝ))).const_add 1)
            (by ring)
        have h2 : HasDerivAt (fun w : ℝ => r * Real.exp (a * ((n : ℝ) ^ 2 - w ^ 2)))
            ((-2 * a * r * t) * Real.exp (a * ((n : ℝ) ^ 2 - t ^ 2))) t := by
          have hi : HasDerivAt (fun w : ℝ => a * ((n : ℝ) ^ 2 - w ^ 2)) (-2 * a * t) t :=
            hasDerivAt_of_eq (((hasDerivAt_const t ((n : ℝ) ^ 2)).sub (hasDerivAt_sq t)).const_mul a) (by ring)
          exact hasDerivAt_of_eq (hi.exp.const_mul r) (by ring)
        exact hasDerivAt_of_eq (h1.sub h2) (by dsimp [q]; ring)
      have hhs_le : h s ≤ h sStar := by
        rcases le_total s sStar with hle | hle
        · exact le_of_deriv_nonneg_on hle (fun t _ => hh_deriv t) (by fun_prop) fun t ht => by
            have := hq_anti t sStar (le_trans hsm.le ht.1) ht.2
            rw [hqStar] at this; nlinarith
        · exact ge_of_deriv_nonpos_on hle (fun t _ => hh_deriv t) (by fun_prop) fun t ht => by
            have := hq_anti sStar t hsStar_mem.1 ht.1
            rw [hqStar] at this; nlinarith
      -- Evaluate `h sStar` using `w = n / sStar ≥ 1`
      have hsStar_pos : 0 < sStar := by linarith [hsStar_mem.1]
      set w := (n : ℝ) / sStar
      have hw1 : 1 ≤ w := (one_le_div hsStar_pos).mpr hsStar_mem.2
      have hw_eq : r * Real.exp (a * ((n : ℝ) ^ 2 - sStar ^ 2)) = w := by
        dsimp [q] at hqStar; dsimp [w]
        rw [eq_div_iff hsStar_pos.ne']; linarith
      have hexp_eq : Real.exp (a * ((n : ℝ) ^ 2 - sStar ^ 2)) = w / r := by
        rw [eq_div_iff hr0.ne']; linarith
      have hlog_eq : a * ((n : ℝ) ^ 2 - sStar ^ 2) = Real.log (1 / r) + Real.log w := by
        have h1 := congr_arg Real.log hexp_eq
        have hw0 : (0 : ℝ) < w := by linarith
        rw [Real.log_exp, Real.log_div hw0.ne' hr0.ne'] at h1
        rw [one_div, Real.log_inv]
        linarith
      have hns_pos : 0 < (n : ℝ) + sStar := by linarith
      have h2an : 2 * a * (n : ℝ) * ((n : ℝ) - sStar) =
          (2 * (n : ℝ) / ((n : ℝ) + sStar)) * (Real.log (1 / r) + Real.log w) := by
        rw [← hlog_eq]
        field_simp [hns_pos.ne']; ring
      have hfrac_w : 2 * (n : ℝ) / ((n : ℝ) + sStar) = 2 * w / (w + 1) := by
        dsimp [w]; field_simp [hsStar_pos.ne', hns_pos.ne'] <;> ring
      have hw_term : 1 - w + (2 * w / (w + 1)) * Real.log w ≤ 0 := by
        have hlog2 := two_mul_log_le_sub_inv hw1
        have hw0 : 0 < w := by linarith
        have hwp : 0 < w + 1 := by linarith
        have hmul : 2 * w * Real.log w ≤ w ^ 2 - 1 := by
          have h1 := mul_le_mul_of_nonneg_left hlog2 hw0.le
          have h2 : w * (w - 1 / w) = w ^ 2 - 1 := by field_simp [hw0.ne'] <;> ring
          linarith
        have hdiv : (2 * w / (w + 1)) * Real.log w ≤ w - 1 := by
          rw [show (2 * w / (w + 1)) * Real.log w = (2 * w * Real.log w) / (w + 1) by ring, div_le_iff₀ hwp]
          nlinarith
        linarith
      have hfrac_43 : 2 * (n : ℝ) / ((n : ℝ) + sStar) ≤ 4 / 3 := by
        rw [div_le_iff₀ hns_pos]
        linarith [hsStar_mem.1]
      have hlogr_nn : 0 ≤ Real.log (1 / r) := Real.log_nonneg ((one_le_div hr0).mpr hr_hi)
      have hlogr_le : (4 / 3 : ℝ) * Real.log (1 / r) ≤ steepK a * (1 - r) := by
        have h1 := log_inv_le_ratio_mul_one_sub hR_gt1 hr_lo hr_hi
        unfold steepK
        have h1m : 1 - 1 / steepR a ≠ 0 :=
          (sub_pos.mpr ((div_lt_one (by linarith : 0 < steepR a)).mpr hR_gt1)).ne'
        have heq : (4 * Real.log (steepR a)) / (3 * (1 - 1 / steepR a)) * (1 - r) =
            (4 / 3 : ℝ) * ((Real.log (steepR a) / (1 - 1 / steepR a)) * (1 - r)) := by
          field_simp [h1m] <;> ring
        rw [heq]; linarith
      have hhStar_le : h sStar ≤ steepK a * (1 - r) := by
        dsimp [h]
        rw [hw_eq, h2an]
        have hsplit : 1 + 2 * (n : ℝ) / ((n : ℝ) + sStar) * (Real.log (1 / r) + Real.log w) - w =
            (1 - w + (2 * w / (w + 1)) * Real.log w) +
            (2 * (n : ℝ) / ((n : ℝ) + sStar)) * Real.log (1 / r) := by
          rw [← hfrac_w]; ring
        rw [hsplit]
        have h2 := mul_le_mul_of_nonneg_right hfrac_43 hlogr_nn
        linarith
      exact hhs_le.trans hhStar_le

/-! ### Section 5 Even-`n` Tail Summability and Strict Excess Positivity (`a ≥ 1.3`) -/

/-- Summability of the Section 5 even-`n` vertical tail `∑_{k ≥ 0} (2(k+1))² exp(-a ((2(k+1))² - 1))`. -/
theorem steepEvenTail_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun k : ℕ =>
      ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))) := by
  have hgeom : Summable (fun k : ℕ => (Real.exp (-(2 * a))) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
  refine (hgeom.mul_left (4 / a + 4)).of_nonneg_of_le (fun _ => by positivity) fun k => ?_
  rw [← Real.exp_natCast_mul]
  have hexp_split : Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) ≤
      Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 / 2)) * Real.exp (-(2 * a) * (k : ℝ)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have h1 : (((2 * (k + 1) : ℕ) : ℝ) ^ 2 / 2) + 2 * (k : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1 := by
      push_cast; nlinarith
    nlinarith
  have hquad : ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 / 2)) ≤ 2 / a := by
    set z := (a / 2) * ((2 * (k + 1) : ℕ) : ℝ) ^ 2
    have hz_pos : 0 < Real.exp z := Real.exp_pos z
    have hz_le : z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
    have h1 : z * (Real.exp z)⁻¹ ≤ 1 := by
      calc z * (Real.exp z)⁻¹ ≤ Real.exp z * (Real.exp z)⁻¹ :=
            mul_le_mul_of_nonneg_right hz_le (inv_nonneg.mpr hz_pos.le)
        _ = 1 := mul_inv_cancel₀ hz_pos.ne'
    have harg : -a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 / 2) = -z := by dsimp [z]; ring
    rw [harg, Real.exp_neg, le_div_iff₀ ha]
    dsimp [z] at h1; nlinarith
  have h1 : ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) ≤
      (2 / a) * Real.exp (-(2 * a) * (k : ℝ)) := by
    calc ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
        ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 *
            (Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 / 2)) * Real.exp (-(2 * a) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_split (sq_nonneg _)
      _ = (((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 / 2))) *
            Real.exp (-(2 * a) * (k : ℝ)) := by ring
      _ ≤ (2 / a) * Real.exp (-(2 * a) * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hquad (Real.exp_nonneg _)
  have h2 : (2 / a) * Real.exp (-(2 * a) * (k : ℝ)) ≤ (4 / a + 4) * Real.exp ((k : ℝ) * -(2 * a)) := by
    rw [mul_comm (k : ℝ)]
    have hcoeff : 2 / a ≤ 4 / a + 4 := by
      have h1a : 0 < 1 / a := div_pos one_pos ha
      have h2a : 2 / a = 2 * (1 / a) := by ring
      have h4a : 4 / a = 4 * (1 / a) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_nonneg _)
  exact h1.trans h2

/-- Geometric tail bound for `a ≥ 1.3`:
`∑_{k ≥ 0} (2(k+1))² exp(-a ((2(k+1))² - 1)) ≤ 4.001 exp(-3 a)`. -/
theorem steepEvenTail_le {a : ℝ} (ha : 13 / 10 ≤ a) :
    (∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))) ≤
      (4001 / 1000 : ℝ) * Real.exp (-3 * a) := by
  have ha0 : 0 < a := by linarith
  have hexp156 : (16000 : ℝ) ≤ Real.exp (156 / 10) := by
    have h3 : (48 : ℝ) ≤ Real.exp (39 / 10) := by
      have hpow := pow_le_pow_left₀ (by norm_num) exp_13_10_ge 3
      rw [← Real.exp_natCast_mul] at hpow
      have harg : ((3 : ℕ) : ℝ) * (13 / 10 : ℝ) = 39 / 10 := by norm_num
      rw [harg] at hpow; norm_num at hpow; linarith
    have h12 := pow_le_pow_left₀ (by norm_num) h3 4
    rw [← Real.exp_natCast_mul] at h12
    have harg : ((4 : ℕ) : ℝ) * (39 / 10 : ℝ) = 156 / 10 := by norm_num
    rw [harg] at h12; norm_num at h12; linarith
  have hexp156_20 : (20000 : ℝ) ≤ Real.exp (156 / 10) := by
    have h4 : (1 + (39 / 10 : ℝ) + (39 / 10 : ℝ) ^ 2 / 2 + (39 / 10 : ℝ) ^ 3 / 6) ≤ Real.exp (39 / 10) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 39 / 10) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, div_one, zero_add, Nat.cast_one] at h
      norm_num at h ⊢; linarith
    have h12 : (1 + (39 / 10 : ℝ) + (39 / 10 : ℝ) ^ 2 / 2 + (39 / 10 : ℝ) ^ 3 / 6) ^ 4 ≤ Real.exp ((4 : ℕ) * (39 / 10)) := by
      rw [Real.exp_natCast_mul]; exact pow_le_pow_left₀ (by norm_num) h4 4
    have harg : ((4 : ℕ) : ℝ) * (39 / 10 : ℝ) = 156 / 10 := by norm_num
    rw [harg] at h12; norm_num at h12; linarith
  have hr_le : 4 * Real.exp (-12 * a) ≤ 1 / 5000 := by
    have h1 : Real.exp (-12 * a) ≤ Real.exp (-(156 / 10)) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-(156 / 10)) ≤ 1 / 20000 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 20000 : ℝ)⁻¹ = 20000 by norm_num]
      exact hexp156_20
    linarith
  have hr_lt1 : 4 * Real.exp (-12 * a) < 1 := by linarith
  have hgeom : Summable (fun k : ℕ => 4 * Real.exp (-3 * a) * (4 * Real.exp (-12 * a)) ^ k) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt1).mul_left _
  have hle : ∀ k : ℕ,
      ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) ≤
      4 * Real.exp (-3 * a) * (4 * Real.exp (-12 * a)) ^ k := by
    intro k
    have h4 : ((2 * (k + 1) : ℕ) : ℝ) ^ 2 ≤ 4 * (4 : ℝ) ^ k := by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have hstep : ((2 * (k + 2) : ℕ) : ℝ) ^ 2 ≤ 4 * ((2 * (k + 1) : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
        rw [pow_succ (4 : ℝ) k]; linarith
    have hexp : Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) ≤
        Real.exp (-3 * a) * (Real.exp (-12 * a)) ^ k := by
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : 3 + 12 * (k : ℝ) ≤ ((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1 := by
        rcases k with _ | k
        · norm_num
        · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          push_cast at hk1 ⊢; nlinarith
      nlinarith
    calc ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
        ≤ (4 * (4 : ℝ) ^ k) * (Real.exp (-3 * a) * (Real.exp (-12 * a)) ^ k) :=
          mul_le_mul h4 hexp (Real.exp_nonneg _) (by positivity)
      _ = 4 * Real.exp (-3 * a) * (4 * Real.exp (-12 * a)) ^ k := by rw [mul_pow]; ring
  calc (∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)))
      ≤ ∑' k : ℕ, 4 * Real.exp (-3 * a) * (4 * Real.exp (-12 * a)) ^ k :=
        (steepEvenTail_summable ha0).tsum_le_tsum hle hgeom
    _ = 4 * Real.exp (-3 * a) * (1 - 4 * Real.exp (-12 * a))⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr_lt1]
    _ = 4 * Real.exp (-3 * a) / (1 - 4 * Real.exp (-12 * a)) := by rw [div_eq_mul_inv]
    _ ≤ 4 * Real.exp (-3 * a) / (4999 / 5000) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
    _ ≤ (4001 / 1000 : ℝ) * Real.exp (-3 * a) := by
        rw [div_le_iff₀ (by norm_num)]
        have h1 : (4 : ℝ) ≤ (4001 / 1000 : ℝ) * (4999 / 5000) := by norm_num
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg (-3 * a))
        linarith

/-- **Section 5 Strict Excess Positivity:** For every `a ≥ 1.3`,
`0 < γ(a) L(a) - K(a) U(a) ∑_{k ≥ 0} (2(k+1))² exp(-a ((2(k+1))² - 1))`. -/
theorem steep_excess_pos {a : ℝ} (ha : 13 / 10 ≤ a) :
    0 < steepGamma a * steepL a -
      steepK a * steepU a *
        ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) := by
  have ha0 : 0 < a := by linarith
  have htail := steepEvenTail_le ha
  have hKU_nn : 0 ≤ steepK a * steepU a := mul_nonneg (steepK_pos ha).le (steepU_pos ha).le
  suffices h : steepK a * steepU a * ((4001 / 1000 : ℝ) * Real.exp (-3 * a)) < steepGamma a * steepL a by
    have hmul := mul_le_mul_of_nonneg_left htail hKU_nn
    linarith
  by_cases h1 : a ≤ 2
  · -- Row 1 (`1.3 ≤ a ≤ 2`): `K ≤ 1.66`, `exp(-3a) ≤ 1/48`, `1.66 * 1.52 * 4.001 / 48 < 0.234 = 0.65 * 0.36`
    have hL : steepL a = (36 / 100 : ℝ) * steepB a := by unfold steepL; rw [if_pos h1]
    have hU : steepU a = (152 / 100 : ℝ) * steepB a := by unfold steepU; rw [if_pos h1]
    have hR : steepR a = 155 / 100 := by unfold steepR; rw [if_pos h1]
    have hG : steepGamma a = 65 / 100 := by unfold steepGamma; rw [if_pos h1]
    have hK_le : steepK a ≤ 166 / 100 := by
      unfold steepK; rw [hR]
      have hlog : Real.log (155 / 100) ≤ 44 / 100 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 44 / 100) 4
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h
        have hle := Real.log_le_log (by norm_num) (by linarith : (155 / 100 : ℝ) ≤ Real.exp (44 / 100))
        rwa [Real.log_exp] at hle
      rw [div_le_iff₀ (by norm_num)]; linarith
    have hexp_le : Real.exp (-3 * a) ≤ 1 / 48 := by
      have h39 : (48 : ℝ) ≤ Real.exp (39 / 10) := by
        have hpow := pow_le_pow_left₀ (by norm_num) exp_13_10_ge 3
        rw [← Real.exp_natCast_mul] at hpow
        have harg : ((3 : ℕ) : ℝ) * (13 / 10 : ℝ) = 39 / 10 := by norm_num
        rw [harg] at hpow; norm_num at hpow; linarith
      have h1' : Real.exp (-3 * a) ≤ Real.exp (-(39 / 10)) := Real.exp_le_exp.mpr (by linarith)
      have h2' : Real.exp (-(39 / 10)) ≤ 1 / 48 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact h39
      linarith
    have hB_pos : 0 < steepB a := steepB_pos ha0
    rw [hL, hU, hG]
    have hprod : steepK a * ((4001 / 1000 : ℝ) * Real.exp (-3 * a)) ≤
        (166 / 100 : ℝ) * ((4001 / 1000 : ℝ) * (1 / 48)) :=
      mul_le_mul hK_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) (by norm_num)
    have hnum : (152 / 100 : ℝ) * ((166 / 100 : ℝ) * ((4001 / 1000 : ℝ) * (1 / 48))) <
        (65 / 100 : ℝ) * (36 / 100) := by norm_num
    calc steepK a * ((152 / 100 : ℝ) * steepB a) * ((4001 / 1000 : ℝ) * Real.exp (-3 * a))
        = (152 / 100 : ℝ) * (steepK a * ((4001 / 1000 : ℝ) * Real.exp (-3 * a))) * steepB a := by ring
      _ ≤ (152 / 100 : ℝ) * ((166 / 100 : ℝ) * ((4001 / 1000 : ℝ) * (1 / 48))) * steepB a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hB_pos.le
      _ < ((65 / 100 : ℝ) * (36 / 100)) * steepB a := mul_lt_mul_of_pos_right hnum hB_pos
      _ = (65 / 100 : ℝ) * ((36 / 100 : ℝ) * steepB a) := by ring
  · by_cases h2 : a ≤ 26 / 10
    · -- Row 2 (`2 < a ≤ 2.6`): `K ≤ 2.2`, `exp(-3a) ≤ 1/390`, `2.2 * 1.68 * 4.001 / 390 < 0.117 = 0.65 * 0.18`
      have ha2 : 2 ≤ a := le_of_not_ge h1
      have hL : steepL a = (18 / 100 : ℝ) * steepB a := by unfold steepL; rw [if_neg h1, if_pos h2]
      have hU : steepU a = (168 / 100 : ℝ) * steepB a := by unfold steepU; rw [if_neg h1, if_pos h2]
      have hR : steepR a = 3 := by unfold steepR; rw [if_neg h1, if_pos h2]
      have hG : steepGamma a = 65 / 100 := by unfold steepGamma; rw [if_neg h1, if_pos h2]
      have hK_le : steepK a ≤ 22 / 10 := by
        unfold steepK; rw [hR]
        have hlog : Real.log 3 ≤ 11 / 10 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 11 / 10) 6
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          norm_num at h
          have hle := Real.log_le_log (by norm_num) (by linarith : (3 : ℝ) ≤ Real.exp (11 / 10))
          rwa [Real.log_exp] at hle
        rw [div_le_iff₀ (by norm_num)]; linarith
      have hexp_le : Real.exp (-3 * a) ≤ 1 / 390 := by
        have h15 : (446 / 100 : ℝ) ≤ Real.exp (3 / 2) := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) 6
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
          norm_num at h; linarith
        have h6 : (390 : ℝ) ≤ Real.exp 6 := by
          have hpow := pow_le_pow_left₀ (by norm_num) h15 4
          rw [← Real.exp_natCast_mul] at hpow
          have harg : ((4 : ℕ) : ℝ) * (3 / 2 : ℝ) = 6 := by norm_num
          rw [harg] at hpow; norm_num at hpow; linarith
        have h1' : Real.exp (-3 * a) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by linarith)
        have h2' : Real.exp (-6) ≤ 1 / 390 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact h6
        linarith
      have hB_pos : 0 < steepB a := steepB_pos ha0
      rw [hL, hU, hG]
      have hprod : steepK a * ((4001 / 1000 : ℝ) * Real.exp (-3 * a)) ≤
          (22 / 10 : ℝ) * ((4001 / 1000 : ℝ) * (1 / 390)) :=
        mul_le_mul hK_le (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) (by positivity) (by norm_num)
      have hnum : (168 / 100 : ℝ) * ((22 / 10 : ℝ) * ((4001 / 1000 : ℝ) * (1 / 390))) <
          (65 / 100 : ℝ) * (18 / 100) := by norm_num
      calc steepK a * ((168 / 100 : ℝ) * steepB a) * ((4001 / 1000 : ℝ) * Real.exp (-3 * a))
          = (168 / 100 : ℝ) * (steepK a * ((4001 / 1000 : ℝ) * Real.exp (-3 * a))) * steepB a := by ring
        _ ≤ (168 / 100 : ℝ) * ((22 / 10 : ℝ) * ((4001 / 1000 : ℝ) * (1 / 390))) * steepB a :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (by norm_num)) hB_pos.le
        _ < ((65 / 100 : ℝ) * (18 / 100)) * steepB a := mul_lt_mul_of_pos_right hnum hB_pos
        _ = (65 / 100 : ℝ) * ((18 / 100 : ℝ) * steepB a) := by ring
    · -- Row 3 (`2.6 < a`): `K ≤ 2.28 (a - 1.7)`, `a (a - 1.7) exp(-2a)` decreases on `[2.6, ∞)`
      have ha26 : 26 / 10 ≤ a := le_of_not_ge h2
      have hL : steepL a = (13 / 100 : ℝ) * Real.exp (-a) := by unfold steepL; rw [if_neg h1, if_neg h2]
      have hU : steepU a = (81 / 100 : ℝ) * a := by unfold steepU; rw [if_neg h1, if_neg h2]
      have hR : steepR a = (18 / 100 : ℝ) * Real.exp a := by unfold steepR; rw [if_neg h1, if_neg h2]
      have hG : steepGamma a = 9 / 10 := by unfold steepGamma; rw [if_neg h1, if_neg h2]
      have hlogR_le : Real.log (steepR a) ≤ a - 17 / 10 := by
        rw [hR]
        have hexp_m17 : (18 / 100 : ℝ) ≤ Real.exp (-(17 / 10)) := by
          have h1 := exp_neg_ge_poly3 (by norm_num : (0 : ℝ) ≤ 17 / 40)
          have hpow := pow_le_pow_left₀ (by norm_num) h1 4
          rw [← Real.exp_natCast_mul] at hpow
          have harg : ((4 : ℕ) : ℝ) * (-(17 / 40 : ℝ)) = -(17 / 10) := by norm_num
          rw [harg] at hpow; norm_num at hpow; linarith
        have hmul := mul_le_mul_of_nonneg_right hexp_m17 (Real.exp_nonneg a)
        rw [← Real.exp_add] at hmul
        have harg : -(17 / 10 : ℝ) + a = a - 17 / 10 := by ring
        rw [harg] at hmul
        have hle := Real.log_le_log (by positivity) hmul
        rwa [Real.log_exp] at hle
      have hR_ge : (241 / 100 : ℝ) ≤ steepR a := by
        rw [hR]
        have hexp := exp_26_10_ge.trans (Real.exp_le_exp.mpr ha26)
        linarith
      have h1mR : (585 / 1000 : ℝ) ≤ 1 - 1 / steepR a := by
        have h1 : 1 / steepR a ≤ 1 / (241 / 100) :=
          div_le_div_of_nonneg_left zero_le_one (by norm_num) hR_ge
        linarith
      have hK_le : steepK a ≤ (228 / 100 : ℝ) * (a - 17 / 10) := by
        unfold steepK
        have h1 : (4 * Real.log (steepR a)) / (3 * (1 - 1 / steepR a)) ≤
            (4 * (a - 17 / 10)) / (3 * (585 / 1000)) :=
          div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
        have h2 : (4 * (a - 17 / 10)) / (3 * (585 / 1000)) ≤ (228 / 100 : ℝ) * (a - 17 / 10) := by
          rw [div_le_iff₀ (by norm_num)]; linarith
        exact h1.trans h2
      -- `f(t) = t (t - 1.7) exp(-2 t)` is antitone on `[2.6, ∞)`
      have hf_le : a * (a - 17 / 10) * Real.exp (-2 * a) ≤
          (26 / 10 : ℝ) * (9 / 10) * Real.exp (-(52 / 10)) := by
        have h := ge_of_deriv_nonpos_on (f := fun t => t * (t - 17 / 10) * Real.exp (-2 * t))
          (f' := fun t => (-2 * t ^ 2 + 54 / 10 * t - 17 / 10) * Real.exp (-2 * t)) ha26
          (fun t _ => by
            have h1 : HasDerivAt (fun w : ℝ => w * (w - 17 / 10)) (2 * t - 17 / 10) t :=
              hasDerivAt_of_eq ((hasDerivAt_id t).mul ((hasDerivAt_id t).sub_const (17 / 10))) (by dsimp; ring)
            have h2 : HasDerivAt (fun w : ℝ => Real.exp (-2 * w)) ((-2) * Real.exp (-2 * t)) t := by
              have hi : HasDerivAt (fun w : ℝ => -2 * w) (-2) t := by
                simpa using (hasDerivAt_id t).const_mul (-2 : ℝ)
              exact hasDerivAt_of_eq hi.exp (by ring)
            exact hasDerivAt_of_eq (h1.mul h2) (by ring))
          (by fun_prop) fun t ht => by
            have ht26 : 26 / 10 ≤ t := ht.1
            have hquad : -2 * t ^ 2 + 54 / 10 * t - 17 / 10 ≤ 0 := by nlinarith
            exact mul_nonpos_of_nonpos_of_nonneg hquad (Real.exp_nonneg _)
        have h1' : (26 / 10 : ℝ) * (26 / 10 - 17 / 10) = (26 / 10 : ℝ) * (9 / 10) := by norm_num
        have h2' : -2 * (26 / 10 : ℝ) = -(52 / 10) := by norm_num
        rwa [h1', h2'] at h
      have hexp52 : Real.exp (-(52 / 10)) ≤ 1 / 179 := by
        have hpow := pow_le_pow_left₀ (by norm_num) exp_26_10_ge 2
        rw [← Real.exp_natCast_mul] at hpow
        have harg : ((2 : ℕ) : ℝ) * (26 / 10 : ℝ) = 52 / 10 := by norm_num
        rw [harg] at hpow
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        norm_num at hpow; linarith
      have hexp3 : Real.exp (-3 * a) = Real.exp (-a) * Real.exp (-2 * a) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hL, hU, hG, hexp3]
      have hK_prod : steepK a * ((81 / 100 : ℝ) * a) * ((4001 / 1000 : ℝ) * (Real.exp (-a) * Real.exp (-2 * a))) ≤
          ((228 / 100 : ℝ) * (81 / 100) * (4001 / 1000) * (a * (a - 17 / 10) * Real.exp (-2 * a))) * Real.exp (-a) := by
        have h1 := mul_le_mul_of_nonneg_right hK_le
          (show 0 ≤ (81 / 100 : ℝ) * a * ((4001 / 1000 : ℝ) * (Real.exp (-a) * Real.exp (-2 * a))) by positivity)
        have hl : steepK a * ((81 / 100 : ℝ) * a) * ((4001 / 1000 : ℝ) * (Real.exp (-a) * Real.exp (-2 * a))) =
            steepK a * ((81 / 100 : ℝ) * a * ((4001 / 1000 : ℝ) * (Real.exp (-a) * Real.exp (-2 * a)))) := by ring
        have hr : (228 / 100 : ℝ) * (a - 17 / 10) *
              ((81 / 100 : ℝ) * a * ((4001 / 1000 : ℝ) * (Real.exp (-a) * Real.exp (-2 * a)))) =
            ((228 / 100 : ℝ) * (81 / 100) * (4001 / 1000) * (a * (a - 17 / 10) * Real.exp (-2 * a))) * Real.exp (-a) := by ring
        rw [hl, ← hr]; exact h1
      have hnum : (228 / 100 : ℝ) * (81 / 100) * (4001 / 1000) * ((26 / 10 : ℝ) * (9 / 10) * (1 / 179)) <
          (9 / 10 : ℝ) * (13 / 100) := by norm_num
      have hbound : a * (a - 17 / 10) * Real.exp (-2 * a) ≤ (26 / 10 : ℝ) * (9 / 10) * (1 / 179) :=
        hf_le.trans (mul_le_mul_of_nonneg_left hexp52 (by norm_num))
      have hp : 0 < Real.exp (-a) := Real.exp_pos (-a)
      calc steepK a * ((81 / 100 : ℝ) * a) * ((4001 / 1000 : ℝ) * (Real.exp (-a) * Real.exp (-2 * a)))
          ≤ ((228 / 100 : ℝ) * (81 / 100) * (4001 / 1000) * (a * (a - 17 / 10) * Real.exp (-2 * a))) * Real.exp (-a) := hK_prod
        _ ≤ ((228 / 100 : ℝ) * (81 / 100) * (4001 / 1000) * ((26 / 10 : ℝ) * (9 / 10) * (1 / 179))) * Real.exp (-a) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbound (by norm_num)) hp.le
        _ < ((9 / 10 : ℝ) * (13 / 100)) * Real.exp (-a) := mul_lt_mul_of_pos_right hnum hp
        _ = (9 / 10 : ℝ) * ((13 / 100 : ℝ) * Real.exp (-a)) := by ring

end D4LayerOptimality

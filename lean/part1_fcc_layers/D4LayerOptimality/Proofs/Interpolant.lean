-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.ScalarCertSound
public import D4LayerOptimality.Proofs.HhatCertCompute
public import D4LayerOptimality.Proofs.HorizontalBounds
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open scoped Real
open MeasureTheory Filter

namespace D4LayerOptimality

private lemma one_le_cosh' (x : ℝ) : 1 ≤ Real.cosh x := by
  rw [Real.cosh_eq]
  linarith [Real.add_one_le_exp x, Real.add_one_le_exp (-x)]

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {f' g' x : ℝ}
    (h : HasDerivAt f f' x) (heq : f' = g') : HasDerivAt f g' x :=
  heq ▸ h

private lemma hasDerivAt_sq' (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x :=
  hasDerivAt_of_eq (hasDerivAt_pow 2 x) (by norm_num)

private lemma hasDerivAt_cube' (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x :=
  hasDerivAt_of_eq (hasDerivAt_pow 3 x) (by norm_num)

private lemma abs_sincPi_le_one' (x : ℝ) : |sincPi x| ≤ 1 := by
  by_cases hx : x = 0
  · subst hx; simp [sincPi]
  · unfold sincPi; rw [if_neg hx, abs_div]
    have hpos : 0 < |Real.pi * x| := abs_pos.mpr (mul_ne_zero Real.pi_ne_zero hx)
    rw [div_le_one hpos]
    exact Real.abs_sin_le_abs

private lemma exp_neg_ge_poly3 {t : ℝ} (ht : 0 ≤ t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := by
  have h1 : ∀ u : ℝ, 0 ≤ u → 1 - u ≤ Real.exp (-u) := fun u _ => by
    linarith [Real.add_one_le_exp (-u)]
  have h2 : ∀ u : ℝ, 0 ≤ u → Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
    intro u hu
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) u,
        HasDerivAt (fun r : ℝ => (1 - r + r ^ 2 / 2) - Real.exp (-r)) (Real.exp (-s) - (1 - s)) s := by
      intro s _
      have ha : HasDerivAt (fun r : ℝ => 1 - r + r ^ 2 / 2) (-1 + s) s :=
        hasDerivAt_of_eq (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
          ((hasDerivAt_sq' s).div_const 2)) (by ring)
      have hb : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-s)) s :=
        hasDerivAt_of_eq (hasDerivAt_neg s).exp (by ring)
      exact hasDerivAt_of_eq (ha.sub hb) (by ring)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ => Real.exp (-s) - (1 - s)).intervalIntegrable 0 u)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..u, (Real.exp (-s) - (1 - s)) :=
      intervalIntegral.integral_nonneg hu fun s hs => by linarith [h1 s hs.1]
    simp only [sub_zero, zero_pow two_ne_zero, zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at hint
    linarith
  have hd3 : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6))
        ((1 - s + s ^ 2 / 2) - Real.exp (-s)) s := by
    intro s _
    have ha : HasDerivAt (fun r : ℝ => Real.exp (-r)) (-Real.exp (-s)) s :=
      hasDerivAt_of_eq (hasDerivAt_neg s).exp (by ring)
    have hb : HasDerivAt (fun r : ℝ => 1 - r + r ^ 2 / 2 - r ^ 3 / 6) (-1 + s - s ^ 2 / 2) s :=
      hasDerivAt_of_eq ((((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).add
        ((hasDerivAt_sq' s).div_const 2)).sub ((hasDerivAt_cube' s).div_const 6)) (by ring)
    exact hasDerivAt_of_eq (ha.sub hb) (by ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd3
    ((by fun_prop : Continuous fun s : ℝ => (1 - s + s ^ 2 / 2) - Real.exp (-s)).intervalIntegrable 0 t)
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..t, ((1 - s + s ^ 2 / 2) - Real.exp (-s)) :=
    intervalIntegral.integral_nonneg ht fun s hs => by linarith [h2 s hs.1]
  simp only [sub_zero, zero_pow two_ne_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero,
    neg_zero, Real.exp_zero, sub_self] at hint
  linarith

/-! ### Section 6.1: Cohn–Kumar Prop 9.6 auxiliary functions `c(A)`, `R_A(x)`, `h_A(x)`, `ĥ_A(ξ)` -/

/-- Dual-space series for Cohn–Kumar's coefficient `c(A) = 4 β √(β/π) ∑_{j ≥ 1} j² exp(-β j²)`
where `β = π² / A`. -/
noncomputable def c_func (A : ℝ) : ℝ :=
  let β := Real.pi ^ 2 / A
  4 * β * Real.sqrt (β / Real.pi) *
    ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)

/-- Explicit derivative `c'(A) = 4 β √(β/π) ∑_{j ≥ 1} j² ((β j² - 3/2) / A) exp(-β j²)`. -/
noncomputable def c_deriv (A : ℝ) : ℝ :=
  let β := Real.pi ^ 2 / A
  4 * β * Real.sqrt (β / Real.pi) *
    ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / A) *
      Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)

/-- Defect function `R_A(x) = s(x)² ∫_0^A exp(-(A - u) x²) c'(u) du` from (7). -/
noncomputable def R_func (A x : ℝ) : ℝ :=
  sincPi x ^ 2 * ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u

/-- Cohn–Kumar 1D minorant `h_A(x) = exp(-A x²) - R_A(x)`. -/
noncomputable def h_func (A x : ℝ) : ℝ :=
  Real.exp (-A * x ^ 2) - R_func A x

/-- Explicit Fourier transform `ĥ_A(ξ)` on `[-1, 1]` from Section 6.1:
`ĥ_A(ξ) = √(β/π) ∑_{j ≥ 1} 2 j exp(-β j²) (exp(-β z²) sinh(2 β j z) - 2 β j z)` for `z = 1 - |ξ|`. -/
noncomputable def h_hat (A ξ : ℝ) : ℝ :=
  let β := Real.pi ^ 2 / A
  let z := 1 - |ξ|
  if |ξ| ≤ 1 then
    Real.sqrt (β / Real.pi) *
      ∑' j : ℕ, 2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) *
        (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((j + 1 : ℕ) : ℝ) * z) -
          2 * β * ((j + 1 : ℕ) : ℝ) * z)
  else 0

/-! ### Summability and monotonicity of `c_func` and `c_deriv` -/

lemma summable_c_term {β : ℝ} (hβ : 0 < β) :
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  have h1 : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-(β / 2))) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    refine (hgeom.mul_left (2 / β)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    rw [← Real.exp_natCast_mul, mul_comm (n : ℝ)]
    have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    have hsplit : Real.exp (-β * (n : ℝ) ^ 2) ≤
        Real.exp (-(β / 2) * (n : ℝ) ^ 2) * Real.exp (-(β / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have hquad : (n : ℝ) ^ 2 * Real.exp (-(β / 2) * (n : ℝ) ^ 2) ≤ 2 / β := by
      have hexp : 1 + (β / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp ((β / 2) * (n : ℝ) ^ 2)]
      have hpos : 0 < Real.exp ((β / 2) * (n : ℝ) ^ 2) := Real.exp_pos _
      rw [show -(β / 2) * (n : ℝ) ^ 2 = -((β / 2) * (n : ℝ) ^ 2) by ring, Real.exp_neg, le_div_iff₀ hβ]
      have h1' : (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ ≤ 1 := by
        calc (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      nlinarith
    nlinarith [sq_nonneg (n : ℝ), Real.exp_nonneg (-(β / 2) * (n : ℝ))]
  exact (summable_nat_add_iff 1).mpr h1

lemma summable_c_deriv_term {A : ℝ} (hA : 0 < A) :
    let β := Real.pi ^ 2 / A
    Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 * ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / A) *
      Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
  intro β
  have hβ : 0 < β := by positivity
  have h4 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h2 := summable_c_term (by linarith : 0 < β / 2)
    refine (h2.mul_left (2 / β)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hsplit : Real.exp (-β * m ^ 2) = Real.exp (-(β / 2) * m ^ 2) * Real.exp (-(β / 2) * m ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hquad : m ^ 2 * Real.exp (-(β / 2) * m ^ 2) ≤ 2 / β := by
      have hexp : 1 + (β / 2) * m ^ 2 ≤ Real.exp ((β / 2) * m ^ 2) := by
        linarith [Real.add_one_le_exp ((β / 2) * m ^ 2)]
      have hpos : 0 < Real.exp ((β / 2) * m ^ 2) := Real.exp_pos _
      rw [show -(β / 2) * m ^ 2 = -((β / 2) * m ^ 2) by ring, Real.exp_neg, le_div_iff₀ hβ]
      have h1' : (β / 2) * m ^ 2 * (Real.exp ((β / 2) * m ^ 2))⁻¹ ≤ 1 := by
        calc (β / 2) * m ^ 2 * (Real.exp ((β / 2) * m ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * m ^ 2) * (Real.exp ((β / 2) * m ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      nlinarith
    have hm2 : 0 ≤ m ^ 2 * Real.exp (-(β / 2) * m ^ 2) := by positivity
    calc m ^ 4 * (Real.exp (-(β / 2) * m ^ 2) * Real.exp (-(β / 2) * m ^ 2))
        = (m ^ 2 * Real.exp (-(β / 2) * m ^ 2)) * (m ^ 2 * Real.exp (-(β / 2) * m ^ 2)) := by ring
      _ ≤ (2 / β) * (m ^ 2 * Real.exp (-(β / 2) * m ^ 2)) := mul_le_mul_of_nonneg_right hquad hm2
  have hdom : Summable (fun j : ℕ =>
      (β / A) * (((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) +
      ((3 / 2) / A) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2))) :=
    (h4.mul_left (β / A)).add ((summable_c_term hβ).mul_left ((3 / 2) / A))
  refine hdom.of_norm_bounded fun j => ?_
  set m : ℝ := ((j + 1 : ℕ) : ℝ)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg m), abs_of_nonneg (Real.exp_nonneg _),
    abs_div, abs_of_pos hA]
  have habs : |β * m ^ 2 - 3 / 2| ≤ β * m ^ 2 + 3 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg m]
  have h1 : m ^ 2 * (|β * m ^ 2 - 3 / 2| / A) * Real.exp (-β * m ^ 2) ≤
      m ^ 2 * ((β * m ^ 2 + 3 / 2) / A) * Real.exp (-β * m ^ 2) := by
    gcongr
  linarith [show m ^ 2 * ((β * m ^ 2 + 3 / 2) / A) * Real.exp (-β * m ^ 2) =
    β / A * (m ^ 4 * Real.exp (-β * m ^ 2)) + 3 / 2 / A * (m ^ 2 * Real.exp (-β * m ^ 2)) by ring]

/-- Lower bound `c(A) ≥ 4 π^(5/2) / A^(3/2) * exp(-π²/A)` (from the `j = 1` term). -/
lemma c_func_ge_first_term {A : ℝ} (hA : 0 < A) :
    4 * Real.pi ^ ((5 : ℝ) / 2) / A ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / A)) ≤ c_func A := by
  unfold c_func
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  have h0 := (summable_c_term hβ).le_tsum 0 (fun _ _ => by positivity)
  have hterm0 : (((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((0 + 1 : ℕ) : ℝ) ^ 2)) = Real.exp (-β) := by
    simp
  rw [hterm0] at h0
  have hpref : 4 * β * Real.sqrt (β / Real.pi) = 4 * Real.pi ^ ((5 : ℝ) / 2) / A ^ ((3 : ℝ) / 2) := by
    have hβpi : β / Real.pi = Real.pi / A := by dsimp [β]; field_simp [hA.ne', Real.pi_ne_zero]
    rw [hβpi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    dsimp [β]
    have hp5 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.pi ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast Real.pi 2, ← Real.rpow_add Real.pi_pos]; norm_num
    have hA3 : A ^ ((3 : ℝ) / 2) = A * A ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_one_add' hA.le (by norm_num)]; norm_num
    rw [hp5, hA3]
    field_simp [hA.ne', (Real.rpow_pos_of_pos hA _).ne']
  dsimp only
  rw [hpref]
  exact mul_le_mul_of_nonneg_left h0 (by positivity)

lemma c_func_pos {A : ℝ} (hA : 0 < A) : 0 < c_func A :=
  lt_of_lt_of_le (by positivity) (c_func_ge_first_term hA)

/-- Log-derivative lower bound `c'(A) ≥ ((π²/A - 3/2) / A) * c(A) > 0` for `0 < A ≤ 5.2`. -/
lemma c_deriv_ge_ratio {A : ℝ} (hA0 : 0 < A) (hA52 : A ≤ 52 / 10) :
    ((Real.pi ^ 2 / A - 3 / 2) / A) * c_func A ≤ c_deriv A := by
  unfold c_func c_deriv
  dsimp only
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hβ_gt : 3 / 2 < β := by
    dsimp [β]; rw [lt_div_iff₀ hA0]; nlinarith
  rw [mul_left_comm, ← tsum_mul_left]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine ((summable_c_term hβ).mul_left _).tsum_le_tsum (fun j => ?_) (summable_c_deriv_term hA0)
  have hm1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    nlinarith
  have hfrac : (β - 3 / 2) / A ≤ (β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / A := by
    apply div_le_div_of_nonneg_right _ hA0.le
    nlinarith
  have hpos : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) := by positivity
  calc ((β - 3 / 2) / A) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2))
      ≤ ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / A) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hfrac hpos
    _ = ((j + 1 : ℕ) : ℝ) ^ 2 * ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / A) * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) := by ring

lemma c_deriv_pos {A : ℝ} (hA0 : 0 < A) (hA52 : A ≤ 52 / 10) : 0 < c_deriv A := by
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hβ_gt : 3 / 2 < Real.pi ^ 2 / A := by rw [lt_div_iff₀ hA0]; nlinarith
  have h1 : 0 < ((Real.pi ^ 2 / A - 3 / 2) / A) * c_func A :=
    mul_pos (div_pos (by linarith) hA0) (c_func_pos hA0)
  exact lt_of_lt_of_le h1 (c_deriv_ge_ratio hA0 hA52)

/-! ### Elementary polynomial proof of Section 6.1 Fourier lower bound (9) (NO Euler product!) -/

private lemma exp_le_quad_on_zero_two {w : ℝ} (hw0 : 0 ≤ w) (hw2 : w ≤ 2) :
    Real.exp w ≤ 1 + w + (14 / 10 : ℝ) * w ^ 2 := by
  set t := w / 4
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 / 2 := by dsimp [t]; linarith
  have hpoly_pos : 0 < 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by nlinarith [sq_nonneg t]
  have he4 : (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 4 ≤ Real.exp (-w) := by
    have h1 := pow_le_pow_left₀ hpoly_pos.le (exp_neg_ge_poly3 ht0) 4
    rw [← Real.exp_natCast_mul] at h1
    have harg : ((4 : ℕ) : ℝ) * (-t) = -w := by dsimp [t]; push_cast; ring
    rwa [harg] at h1
  have hkey : 1 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 4 * (1 + w + (14 / 10 : ℝ) * w ^ 2) := by
    have hw4 : w = 4 * t := by dsimp [t]; ring
    rw [hw4]
    have hp_ge : 1 - t + (5 / 12 : ℝ) * t ^ 2 ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by nlinarith [sq_nonneg t]
    have hp_pos : 0 ≤ 1 - t + (5 / 12 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg t]
    have hp2 : (1 - t + (5 / 12 : ℝ) * t ^ 2) ^ 2 ≥ 1 - 2 * t + (11 / 6 : ℝ) * t ^ 2 - (5 / 6 : ℝ) * t ^ 3 := by
      nlinarith [sq_nonneg t]
    have hp2_ge : (1 - t + (5 / 12 : ℝ) * t ^ 2) ^ 2 ≥ 1 - 2 * t + (17 / 12 : ℝ) * t ^ 2 := by
      nlinarith [sq_nonneg t]
    have hp2_pos : 0 ≤ 1 - 2 * t + (17 / 12 : ℝ) * t ^ 2 := by nlinarith [sq_nonneg (t - 12 / 17)]
    have hp4 : (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 4 ≥ (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ^ 2 := by
      have h1 : (1 - t + (5 / 12 : ℝ) * t ^ 2) ^ 2 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 2 :=
        pow_le_pow_left₀ hp_pos hp_ge 2
      have h2 : (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 2 := le_trans hp2_ge h1
      calc (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ^ 2
          ≤ ((1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 2) ^ 2 := pow_le_pow_left₀ hp2_pos h2 2
        _ = (1 - t + t ^ 2 / 2 - t ^ 3 / 6) ^ 4 := by ring
    have hpoly4 : 1 ≤ (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ^ 2 * (1 + 4 * t + (14 / 10 : ℝ) * (4 * t) ^ 2) := by
      rcases le_total t (1 / 4) with htq | htq
      · have h1 : (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ^ 2 ≥ 1 - 4 * t + (41 / 6 : ℝ) * t ^ 2 - (17 / 3 : ℝ) * t ^ 3 := by
          have hexp : (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ^ 2 -
              (1 - 4 * t + (41 / 6 : ℝ) * t ^ 2 - (17 / 3 : ℝ) * t ^ 3) = (289 / 144 : ℝ) * t ^ 4 := by ring
          have h4 : 0 ≤ (289 / 144 : ℝ) * t ^ 4 := by positivity
          linarith only [hexp, h4]
        have h2 : (1 - 2 * t + (17 / 12 : ℝ) * t ^ 2) ^ 2 ≥ 1 - 4 * t + (5 : ℝ) * t ^ 2 := by
          have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
          have hdiff : (41 / 6 : ℝ) * t ^ 2 - (17 / 3 : ℝ) * t ^ 3 - 5 * t ^ 2 =
              t ^ 2 * ((11 / 6 : ℝ) - (17 / 3 : ℝ) * t) := by ring
          have hlin : 0 ≤ (11 / 6 : ℝ) - (17 / 3 : ℝ) * t := by linarith only [htq]
          have hprod : 0 ≤ t ^ 2 * ((11 / 6 : ℝ) - (17 / 3 : ℝ) * t) := mul_nonneg ht2 hlin
          linarith only [h1, hdiff, hprod]
        have h3 : 1 ≤ (1 - 4 * t + 5 * t ^ 2) * (1 + 4 * t + (14 / 10 : ℝ) * (4 * t) ^ 2) := by
          have hexp : (1 - 4 * t + 5 * t ^ 2) * (1 + 4 * t + (14 / 10 : ℝ) * (4 * t) ^ 2) - 1 =
              t ^ 2 * ((57 / 5 : ℝ) - (348 / 5 : ℝ) * t + 112 * t ^ 2) := by ring
          have hq : 0 ≤ (57 / 5 : ℝ) - (348 / 5 : ℝ) * t + 112 * t ^ 2 := by
            nlinarith only [sq_nonneg (t - 348 / 1120)]
          have hprod : 0 ≤ t ^ 2 * ((57 / 5 : ℝ) - (348 / 5 : ℝ) * t + 112 * t ^ 2) :=
            mul_nonneg (sq_nonneg t) hq
          linarith only [hexp, hprod]
        have hposR : 0 ≤ 1 + 4 * t + (14 / 10 : ℝ) * (4 * t) ^ 2 := by positivity
        exact le_trans h3 (mul_le_mul_of_nonneg_right h2 hposR)
      · set s := (1 / 2 : ℝ) - t
        have hs0 : 0 ≤ s := by dsimp [s]; linarith only [ht1]
        have hs4 : s ≤ 1 / 4 := by dsimp [s]; linarith only [htq]
        have hA : 1 - 2 * t + (17 / 12 : ℝ) * t ^ 2 = (17 / 48 : ℝ) + (7 / 12 : ℝ) * s + (17 / 12 : ℝ) * s ^ 2 := by
          dsimp [s]; ring
        have hB : 1 + 4 * t + (14 / 10 : ℝ) * (4 * t) ^ 2 = (86 / 10 : ℝ) - (264 / 10 : ℝ) * s + (224 / 10 : ℝ) * s ^ 2 := by
          dsimp [s]; ring
        rw [hA, hB]
        have hA2 : ((17 / 48 : ℝ) + (7 / 12 : ℝ) * s + (17 / 12 : ℝ) * s ^ 2) ^ 2 ≥
            (1254 / 10000 : ℝ) + (413 / 1000 : ℝ) * s + (134 / 100 : ℝ) * s ^ 2 + (165 / 100 : ℝ) * s ^ 3 := by
          have hexp : ((17 / 48 : ℝ) + (7 / 12 : ℝ) * s + (17 / 12 : ℝ) * s ^ 2) ^ 2 -
              ((1254 / 10000 : ℝ) + (413 / 1000 : ℝ) * s + (134 / 100 : ℝ) * s ^ 2 + (165 / 100 : ℝ) * s ^ 3) =
              (49 / 1440000 : ℝ) + (7 / 36000 : ℝ) * s + (3 / 800 : ℝ) * s ^ 2 +
              (1 / 360 : ℝ) * s ^ 3 + (289 / 144 : ℝ) * s ^ 4 := by ring
          have hnn : 0 ≤ (49 / 1440000 : ℝ) + (7 / 36000 : ℝ) * s + (3 / 800 : ℝ) * s ^ 2 +
              (1 / 360 : ℝ) * s ^ 3 + (289 / 144 : ℝ) * s ^ 4 := by positivity
          linarith only [hexp, hnn]
        have hBpos : 0 ≤ (86 / 10 : ℝ) - (264 / 10 : ℝ) * s + (224 / 10 : ℝ) * s ^ 2 := by
          nlinarith only [sq_nonneg (s - 33 / 56)]
        have hprod : ((1254 / 10000 : ℝ) + (413 / 1000 : ℝ) * s + (134 / 100 : ℝ) * s ^ 2 + (165 / 100 : ℝ) * s ^ 3) *
            ((86 / 10 : ℝ) - (264 / 10 : ℝ) * s + (224 / 10 : ℝ) * s ^ 2) ≥ 1 := by
          have hexp : ((1254 / 10000 : ℝ) + (413 / 1000 : ℝ) * s + (134 / 100 : ℝ) * s ^ 2 + (165 / 100 : ℝ) * s ^ 3) *
              ((86 / 10 : ℝ) - (264 / 10 : ℝ) * s + (224 / 10 : ℝ) * s ^ 2) - 1 =
              (7844 / 100000 : ℝ) + (24124 / 100000 : ℝ) * s +
              s ^ 2 * ((342976 / 100000 : ℝ) - (119348 / 10000 : ℝ) * s - (13544 / 1000 : ℝ) * s ^ 2 + (3696 / 100 : ℝ) * s ^ 3) := by ring
          have hs2_le : s ^ 2 ≤ 1 / 16 := by nlinarith only [hs0, hs4]
          have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
          have hinner : -(1 : ℝ) ≤ (342976 / 100000 : ℝ) - (119348 / 10000 : ℝ) * s -
              (13544 / 1000 : ℝ) * s ^ 2 + (3696 / 100 : ℝ) * s ^ 3 := by
            have h3 : 0 ≤ (3696 / 100 : ℝ) * s ^ 3 := by positivity
            linarith only [hs0, hs4, h3, hs2_le]
          have hs2_prod : -(1 / 16 : ℝ) ≤ s ^ 2 * ((342976 / 100000 : ℝ) - (119348 / 10000 : ℝ) * s -
              (13544 / 1000 : ℝ) * s ^ 2 + (3696 / 100 : ℝ) * s ^ 3) := by
            have h1 : -(s ^ 2) ≤ s ^ 2 * ((342976 / 100000 : ℝ) - (119348 / 10000 : ℝ) * s -
                (13544 / 1000 : ℝ) * s ^ 2 + (3696 / 100 : ℝ) * s ^ 3) := by
              have := mul_le_mul_of_nonneg_left hinner hs2_nn
              linarith only [this]
            linarith only [h1, hs2_le]
          linarith only [hexp, hs0, hs2_prod]
        exact le_trans hprod (mul_le_mul_of_nonneg_right hA2 hBpos)
    have hposR : 0 ≤ 1 + 4 * t + (14 / 10 : ℝ) * (4 * t) ^ 2 := by positivity
    exact le_trans hpoly4 (mul_le_mul_of_nonneg_right hp4 hposR)
  have hmul : 1 ≤ Real.exp (-w) * (1 + w + (14 / 10 : ℝ) * w ^ 2) :=
    le_trans hkey (mul_le_mul_of_nonneg_right he4 (by positivity))
  have hfinal := mul_le_mul_of_nonneg_left hmul (Real.exp_pos w).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hfinal
  exact hfinal

private lemma sinh_ge_poly7 {u : ℝ} (hu : 0 ≤ u) :
    u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 ≤ Real.sinh u := by
  have hc0 : ∀ x : ℝ, 0 ≤ x → 1 ≤ Real.cosh x := fun x _ => one_le_cosh' x
  have hstep : ∀ (f f' : ℝ → ℝ), (∀ x ≥ 0, HasDerivAt f (f' x) x) → Continuous f' →
      0 ≤ f 0 → (∀ x ≥ 0, 0 ≤ f' x) → ∀ x ≥ 0, 0 ≤ f x := by
    intro f f' hf hc h0 hd x hx
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hf s (by rw [Set.uIcc_of_le hx] at hs; exact hs.1)) (hc.intervalIntegrable 0 x)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, f' s := intervalIntegral.integral_nonneg hx fun s hs => hd s hs.1
    linarith
  have hs1 : ∀ x ≥ 0, x ≤ Real.sinh x := fun x hx => by
    have := hstep (fun y => Real.sinh y - y) (fun y => Real.cosh y - 1)
      (fun y _ => (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)) (by fun_prop) (by simp)
      (fun y hy => by linarith [hc0 y hy]) x hx
    linarith
  have hc2 : ∀ x ≥ 0, 1 + x ^ 2 / 2 ≤ Real.cosh x := fun x hx => by
    have := hstep (fun y => Real.cosh y - (1 + y ^ 2 / 2)) (fun y => Real.sinh y - y)
      (fun y _ => by
        have h := (hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 2)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_cosh y).sub h) (by norm_num)) (by fun_prop) (by simp)
      (fun y hy => by linarith [hs1 y hy]) x hx
    linarith
  have hs3 : ∀ x ≥ 0, x + x ^ 3 / 6 ≤ Real.sinh x := fun x hx => by
    have := hstep (fun y => Real.sinh y - (y + y ^ 3 / 6)) (fun y => Real.cosh y - (1 + y ^ 2 / 2))
      (fun y _ => by
        have h := (hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 6)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_sinh y).sub h) (by norm_num; ring)) (by fun_prop) (by simp)
      (fun y hy => by linarith [hc2 y hy]) x hx
    linarith
  have hc4 : ∀ x ≥ 0, 1 + x ^ 2 / 2 + x ^ 4 / 24 ≤ Real.cosh x := fun x hx => by
    have := hstep (fun y => Real.cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24)) (fun y => Real.sinh y - (y + y ^ 3 / 6))
      (fun y _ => by
        have h := ((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 4 y).div_const 24)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_cosh y).sub h) (by norm_num; ring)) (by fun_prop) (by simp)
      (fun y hy => by linarith [hs3 y hy]) x hx
    linarith
  have hs5 : ∀ x ≥ 0, x + x ^ 3 / 6 + x ^ 5 / 120 ≤ Real.sinh x := fun x hx => by
    have := hstep (fun y => Real.sinh y - (y + y ^ 3 / 6 + y ^ 5 / 120))
      (fun y => Real.cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24))
      (fun y _ => by
        have h := ((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 6)).add ((hasDerivAt_pow 5 y).div_const 120)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_sinh y).sub h) (by norm_num; ring)) (by fun_prop) (by simp)
      (fun y hy => by linarith [hc4 y hy]) x hx
    linarith
  have hc6 : ∀ x ≥ 0, 1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 ≤ Real.cosh x := fun x hx => by
    have := hstep (fun y => Real.cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 720))
      (fun y => Real.sinh y - (y + y ^ 3 / 6 + y ^ 5 / 120))
      (fun y _ => by
        have h := (((hasDerivAt_const y (1 : ℝ)).add ((hasDerivAt_pow 2 y).div_const 2)).add
          ((hasDerivAt_pow 4 y).div_const 24)).add ((hasDerivAt_pow 6 y).div_const 720)
        exact hasDerivAt_of_eq ((Real.hasDerivAt_cosh y).sub h) (by norm_num; ring)) (by fun_prop) (by simp)
      (fun y hy => by linarith [hs5 y hy]) x hx
    linarith
  have hs7 := hstep (fun y => Real.sinh y - (y + y ^ 3 / 6 + y ^ 5 / 120 + y ^ 7 / 5040))
    (fun y => Real.cosh y - (1 + y ^ 2 / 2 + y ^ 4 / 24 + y ^ 6 / 720))
    (fun y _ => by
      have h := (((hasDerivAt_id y).add ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).add ((hasDerivAt_pow 7 y).div_const 5040)
      exact hasDerivAt_of_eq ((Real.hasDerivAt_sinh y).sub h) (by norm_num; ring)) (by fun_prop) (by simp)
    (fun y hy => by linarith [hc6 y hy]) u hu
  linarith

/-- Key elementary inequality for (9): for `b ≥ 7.59`, `j ≥ 1`, `0 ≤ z ≤ 1`,
`exp(-b z²) * sinh(2 b j z) - 2 b j z ≥ b² z³`. -/
lemma h_hat_term_ge {b j z : ℝ} (hb : 759 / 100 ≤ b) (hj : 1 ≤ j) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    b ^ 2 * z ^ 3 ≤ Real.exp (-b * z ^ 2) * Real.sinh (2 * b * j * z) - 2 * b * j * z := by
  set w := b * z ^ 2
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  rcases le_total w 2 with hw2 | hw2
  · -- Subcase `0 ≤ b z² ≤ 2`: polynomial comparison against `sinh_ge_poly7`
    have hmul_pos : 0 < Real.exp (b * z ^ 2) := Real.exp_pos _
    suffices h : Real.exp w * (2 * b * j * z + b ^ 2 * z ^ 3) ≤ Real.sinh (2 * b * j * z) by
      have h1 := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-b * z ^ 2))
      have hcancel : Real.exp (-b * z ^ 2) * Real.exp w = 1 := by
        dsimp [w]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [← mul_assoc, hcancel, one_mul] at h1
      linarith
    have hexp := exp_le_quad_on_zero_two hw0 hw2
    have h1 : 2 * b * j * z + b ^ 2 * z ^ 3 ≤ (2 * b * j * z) * (1 + w / 2) := by
      have : (2 * b * j * z) * (1 + w / 2) - (2 * b * j * z + b ^ 2 * z ^ 3) = (j - 1) * b ^ 2 * z ^ 3 := by
        dsimp [w]; ring
      have : 0 ≤ (j - 1) * b ^ 2 * z ^ 3 :=
        mul_nonneg (mul_nonneg (by linarith) (sq_nonneg b)) (pow_nonneg hz0 3)
      linarith
    have h2 : Real.exp w * (2 * b * j * z + b ^ 2 * z ^ 3) ≤
        (2 * b * j * z) * ((1 + w + (14 / 10 : ℝ) * w ^ 2) * (1 + w / 2)) := by
      have hnonneg : 0 ≤ 2 * b * j * z + b ^ 2 * z ^ 3 := by positivity
      calc Real.exp w * (2 * b * j * z + b ^ 2 * z ^ 3)
          ≤ (1 + w + (14 / 10 : ℝ) * w ^ 2) * ((2 * b * j * z) * (1 + w / 2)) :=
            mul_le_mul hexp h1 hnonneg (by positivity)
        _ = (2 * b * j * z) * ((1 + w + (14 / 10 : ℝ) * w ^ 2) * (1 + w / 2)) := by ring
    set u := 2 * b * j * z
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hsinh := sinh_ge_poly7 hu0
    have hu2 : (30 : ℝ) * w ≤ u ^ 2 := by
      have hu2_eq : u ^ 2 = 4 * b * j ^ 2 * w := by dsimp [u, w]; ring
      have hj2 : 1 ≤ j ^ 2 := by nlinarith
      have h4b : (30 : ℝ) ≤ 4 * b := by linarith
      have h4bj : (30 : ℝ) ≤ 4 * b * j ^ 2 := by nlinarith
      rw [hu2_eq]; exact mul_le_mul_of_nonneg_right h4bj hw0
    have hpoly : (1 + w + (14 / 10 : ℝ) * w ^ 2) * (1 + w / 2) ≤
        1 + u ^ 2 / 6 + u ^ 4 / 120 + u ^ 6 / 5040 := by
      have hu4 : (900 : ℝ) * w ^ 2 ≤ u ^ 4 := by
        rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; nlinarith
      have hu6 : (27000 : ℝ) * w ^ 3 ≤ u ^ 6 := by
        rw [show u ^ 6 = u ^ 4 * u ^ 2 by ring]; nlinarith
      nlinarith [sq_nonneg w, pow_nonneg hw0 3]
    have hstep : (2 * b * j * z) * ((1 + w + (14 / 10 : ℝ) * w ^ 2) * (1 + w / 2)) ≤
        u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 := by
      have heq : u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 = u * (1 + u ^ 2 / 6 + u ^ 4 / 120 + u ^ 6 / 5040) := by
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hpoly hu0
    linarith
  · -- Subcase `b z² ≥ 2`: `X = 2 b j z - b z² ≥ 5` and `(1/3) exp(X) ≥ 2 X + X²`!
    set X := 2 * b * j * z - b * z ^ 2
    have hbjz : 2 ≤ b * j * z := by
      have : w ≤ b * j * z := by
        dsimp [w]; nlinarith [mul_nonneg (show 0 ≤ b by linarith) hz0]
      linarith
    have hX_ge_bjz : b * j * z ≤ X := by
      dsimp [X]; nlinarith [mul_nonneg (show 0 ≤ b by linarith) hz0]
    have hX_ge_5 : 5 ≤ X := by
      -- `X ≥ 2 b z - b z² = b z (2 - z)`. Since `b z² ≥ 2`, `z > 0` and `(2 b z - b z²) ≥ 5`:
      -- Proof: `2 b z - b z² ≥ 5 ↔ b z (2 - z) ≥ 5`.
      -- Since `b z² ≥ 2`, `b ≥ 7.59`, `z ≤ 1`:
      -- If `z ≥ 1/2`: `b z (2 - z) ≥ 7.59 * (1/2) * (3/2) = 5.69 ≥ 5`! (Actually `z(2-z)` increases on `[0, 1]`!)
      -- If `z ≤ 1/2`: `b z = (b z²) / z ≥ 2 / z ≥ 4`, and `2 - z ≥ 3/2`, so `b z (2 - z) ≥ 4 * (3/2) = 6 ≥ 5`!
      have hX_base : b * z * (2 - z) ≤ X := by
        dsimp [X]; nlinarith [mul_nonneg (show 0 ≤ b by linarith) hz0]
      rcases le_total z (1 / 2) with hz_lo | hz_hi
      · have hbz4 : 4 ≤ b * z := by
          have hz_pos : 0 < z := by
            by_contra hle; push Not at hle
            have : z = 0 := le_antisymm hle hz0
            dsimp [w] at hw2; rw [this] at hw2; norm_num at hw2
          nlinarith
        nlinarith
      · have h1 : (3 / 4 : ℝ) ≤ z * (2 - z) := by nlinarith
        nlinarith
    have hsinh_lb : (1 / 3 : ℝ) * Real.exp (2 * b * j * z) ≤ Real.sinh (2 * b * j * z) := by
      rw [Real.sinh_eq]
      have h4 : 4 ≤ 2 * b * j * z := by linarith
      have hexp4 : (3 : ℝ) ≤ Real.exp (4 * b * j * z) := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 4 * b * j * z) 2
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
        norm_num at h; linarith
      have hinv : Real.exp (-(2 * b * j * z)) ≤ (1 / 3 : ℝ) * Real.exp (2 * b * j * z) := by
        have h1 : Real.exp (-(2 * b * j * z)) * Real.exp (4 * b * j * z) = Real.exp (2 * b * j * z) := by
          rw [← Real.exp_add]; congr 1; ring
        nlinarith [Real.exp_pos (-(2 * b * j * z))]
      linarith
    have hterm_lb : (1 / 3 : ℝ) * Real.exp X ≤ Real.exp (-b * z ^ 2) * Real.sinh (2 * b * j * z) := by
      have h1 := mul_le_mul_of_nonneg_left hsinh_lb (Real.exp_nonneg (-b * z ^ 2))
      have harg : Real.exp (-b * z ^ 2) * Real.exp (2 * b * j * z) = Real.exp X := by
        rw [← Real.exp_add]; congr 1; dsimp [X]; ring
      linarith
    have hpoly_X : 2 * X + X ^ 2 ≤ (1 / 3 : ℝ) * Real.exp X := by
      have h6 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ X) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h6
      norm_num at h6
      -- `X^5 / 120 + X^6 / 720` vs `6 X + 3 X^2`: for `X ≥ 5`, `X^3 / 6 ≥ 25/6 X`, `X^4 / 24 ≥ 125/24 X^2 / 5`!
      have hX2 : 25 ≤ X ^ 2 := by nlinarith
      have hX3 : 5 * X ^ 2 ≤ X ^ 3 := by nlinarith
      have hX4 : 25 * X ^ 2 ≤ X ^ 4 := by nlinarith
      have hX5 : 125 * X ^ 2 ≤ X ^ 5 := by nlinarith
      have hX6 : 625 * X ^ 2 ≤ X ^ 6 := by nlinarith
      nlinarith
    have hdom_X : 2 * b * j * z + b ^ 2 * z ^ 3 ≤ 2 * X + X ^ 2 := by
      have h1 : 2 * b * j * z ≤ 2 * X := by linarith
      have h2 : b ^ 2 * z ^ 3 ≤ (b * j * z) ^ 2 := by
        have : (b * j * z) ^ 2 - b ^ 2 * z ^ 3 = b ^ 2 * z ^ 2 * (j ^ 2 - z) := by ring
        have : 0 ≤ j ^ 2 - z := by nlinarith
        nlinarith [sq_nonneg b, sq_nonneg z]
      have h3 : (b * j * z) ^ 2 ≤ X ^ 2 := by nlinarith
      linarith
    linarith

lemma summable_h_hat_term {A ξ : ℝ} (hA : 0 < A) :
    let β := Real.pi ^ 2 / A
    let z := 1 - |ξ|
    Summable (fun j : ℕ => 2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) *
      (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((j + 1 : ℕ) : ℝ) * z) -
        2 * β * ((j + 1 : ℕ) : ℝ) * z)) := by
  intro β z
  have hβ : 0 < β := by positivity
  -- Bound `|exp(-β j²) * exp(-β z²) * sinh(2 β j z)| ≤ exp(-β (j - |z|)²)` + linear term `4 β j² exp(-β j²) |z|`
  have h1 : Summable (fun j : ℕ => 2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * (((j + 1 : ℕ) : ℝ) - |z|) ^ 2)) := by
    have hshift := (summable_exp_neg_int_sq_shift (by linarith : 0 < β / 2) (|z|)).comp_injective Int.ofNat_injective
    have hnat : Summable (fun n : ℕ => 2 * (n : ℝ) * Real.exp (-β * ((n : ℝ) - |z|) ^ 2)) := by
      refine (hshift.mul_left (2 * (|z| + 2 / β + 1))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      have hsplit : Real.exp (-β * ((n : ℝ) - |z|) ^ 2) =
          Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hn_le : (n : ℝ) ≤ |z| + |(n : ℝ) - (|z|)| := by
        have := abs_sub_abs_le_abs_sub (n : ℝ) (|z|)
        rw [abs_of_nonneg (Nat.cast_nonneg n), abs_abs] at this
        linarith
      have hlin : |(n : ℝ) - (|z|)| * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) ≤ 2 / β + 1 := by
        set d := |(n : ℝ) - (|z|)|
        have hd0 : 0 ≤ d := abs_nonneg _
        rcases le_total d 1 with hd1 | hd1
        · refine (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith)) hd0).trans ?_
          have h2β : 0 ≤ 2 / β := by positivity
          linarith
        · have hexp : 1 + (β / 2) * d ^ 2 ≤ Real.exp ((β / 2) * d ^ 2) := by
            linarith [Real.add_one_le_exp ((β / 2) * d ^ 2)]
          have hpos : 0 < Real.exp ((β / 2) * d ^ 2) := Real.exp_pos _
          have hsq : d ^ 2 = ((n : ℝ) - |z|) ^ 2 := sq_abs _
          rw [← hsq, show -(β / 2) * d ^ 2 = -((β / 2) * d ^ 2) by ring, Real.exp_neg]
          have hd2 : d ≤ d ^ 2 := by nlinarith
          have hbound : d * (Real.exp ((β / 2) * d ^ 2))⁻¹ ≤ 2 / β := by
            rw [le_div_iff₀ hβ]
            have : (β / 2) * d ^ 2 * (Real.exp ((β / 2) * d ^ 2))⁻¹ ≤ 1 := by
              calc (β / 2) * d ^ 2 * (Real.exp ((β / 2) * d ^ 2))⁻¹
                  ≤ Real.exp ((β / 2) * d ^ 2) * (Real.exp ((β / 2) * d ^ 2))⁻¹ :=
                    mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
                _ = 1 := mul_inv_cancel₀ hpos.ne'
            have : d * β * (Real.exp ((β / 2) * d ^ 2))⁻¹ ≤ 2 := by
              have hinv0 := inv_nonneg.mpr hpos.le
              nlinarith
            linarith
          linarith
      have he1 : Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((n : ℝ) - |z|)])
      have htot : (n : ℝ) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) ≤ |z| + 2 / β + 1 := by
        calc (n : ℝ) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2)
            ≤ (|z| + |(n : ℝ) - (|z|)|) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) :=
              mul_le_mul_of_nonneg_right hn_le (Real.exp_nonneg _)
          _ = |z| * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) +
              |(n : ℝ) - (|z|)| * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) := by ring
          _ ≤ |z| * 1 + (2 / β + 1) := add_le_add (mul_le_mul_of_nonneg_left he1 (abs_nonneg _)) hlin
          _ = |z| + 2 / β + 1 := by ring
      have he0 := Real.exp_nonneg (-(β / 2) * ((n : ℝ) - |z|) ^ 2)
      calc 2 * (n : ℝ) * (Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2))
          = (2 * ((n : ℝ) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2))) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) := by ring
        _ ≤ (2 * (|z| + 2 / β + 1)) * Real.exp (-(β / 2) * ((n : ℝ) - |z|) ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith only [htot]) he0
    exact (summable_nat_add_iff 1).mpr hnat
  have h2 : Summable (fun j : ℕ => (4 * β * |z|) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2))) :=
    (summable_c_term hβ).mul_left _
  refine (h1.add h2).of_norm_bounded fun j => ?_
  set m : ℝ := ((j + 1 : ℕ) : ℝ)
  have hm0 : 0 ≤ m := by positivity
  rw [Real.norm_eq_abs]
  have hsinh_abs : |Real.sinh (2 * β * m * z)| ≤ Real.exp (2 * β * m * |z|) := by
    rw [Real.sinh_eq]
    have h1' : Real.exp (2 * β * m * z) ≤ Real.exp (2 * β * m * |z|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self z) (by positivity))
    have h2' : Real.exp (-(2 * β * m * z)) ≤ Real.exp (2 * β * m * |z|) := by
      apply Real.exp_le_exp.mpr
      have harg : -(2 * β * m * z) = (2 * β * m) * (-z) := by ring
      rw [harg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs z) (by positivity)
    rw [abs_le]; constructor <;> linarith [Real.exp_pos (2 * β * m * z), Real.exp_pos (-(2 * β * m * z))]
  have hfirst : |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z))| ≤
      2 * m * Real.exp (-β * (m - |z|) ^ 2) := by
    rw [abs_mul (2 * m * Real.exp (-β * m ^ 2)), abs_of_nonneg (by positivity : 0 ≤ 2 * m * Real.exp (-β * m ^ 2)),
      abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hexp_comb : Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * |z|)) =
        Real.exp (-β * (m - |z|) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      have hsq : (m - |z|) ^ 2 = m ^ 2 - 2 * m * |z| + z ^ 2 := by nlinarith [sq_abs z]
      rw [hsq]; ring
    calc 2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * |Real.sinh (2 * β * m * z)|)
        ≤ 2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * |z|)) := by gcongr
      _ = 2 * m * Real.exp (-β * (m - |z|) ^ 2) := by rw [← hexp_comb]; ring
  have hsecond : |2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z)| =
      (4 * β * |z|) * (m ^ 2 * Real.exp (-β * m ^ 2)) := by
    rw [show 2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z) =
        (4 * β * z) * (m ^ 2 * Real.exp (-β * m ^ 2)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * β),
      abs_of_nonneg (by positivity : 0 ≤ m ^ 2 * Real.exp (-β * m ^ 2))]
  calc |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z) - 2 * β * m * z)|
      = |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z)) -
          2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z)| := by ring_nf
    _ ≤ |2 * m * Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z))| +
        |2 * m * Real.exp (-β * m ^ 2) * (2 * β * m * z)| := abs_sub _ _
    _ ≤ 2 * m * Real.exp (-β * (m - |z|) ^ 2) + (4 * β * |z|) * (m ^ 2 * Real.exp (-β * m ^ 2)) := by
        linarith [hfirst, hsecond]

/-- **Section 6.1 Fourier Lower Bound (9):** For `0 < a ≤ 1.3` and `|ξ| ≤ 1` (`z = 1 - |ξ|`),
`ĥ_a(ξ) ≥ 2 b² √(b/π) q z³` where `b = π²/a`, `q = exp(-b)`. -/
theorem h_hat_lower_bound_9 {a ξ : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (hξ : |ξ| ≤ 1) :
    let b := Real.pi ^ 2 / a
    let q := Real.exp (-b)
    let z := 1 - |ξ|
    2 * b ^ 2 * Real.sqrt (b / Real.pi) * q * z ^ 3 ≤ h_hat a ξ := by
  intro b q z
  unfold h_hat
  dsimp only
  rw [if_pos hξ]
  have hpi : (314159 / 100000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
  have hb : (759 / 100 : ℝ) ≤ b := by dsimp [b]; rw [le_div_iff₀ ha0]; nlinarith
  have hz0 : 0 ≤ z := by dsimp [z]; linarith
  have hz1 : z ≤ 1 := by dsimp [z]; linarith [abs_nonneg ξ]
  have hterm_nn : ∀ j : ℕ, 0 ≤ 2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-b * ((j + 1 : ℕ) : ℝ) ^ 2) *
      (Real.exp (-b * z ^ 2) * Real.sinh (2 * b * ((j + 1 : ℕ) : ℝ) * z) -
        2 * b * ((j + 1 : ℕ) : ℝ) * z) := by
    intro j
    have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hge := h_hat_term_ge hb hj hz0 hz1
    exact mul_nonneg (by positivity) (le_trans (by positivity) hge)
  have h0 := (summable_h_hat_term (A := a) (ξ := ξ) ha0).le_tsum 0 (fun j _ => hterm_nn j)
  have hj1 := h_hat_term_ge hb le_rfl hz0 hz1
  have hterm0 : 2 * b ^ 2 * q * z ^ 3 ≤
      2 * ((0 + 1 : ℕ) : ℝ) * Real.exp (-b * ((0 + 1 : ℕ) : ℝ) ^ 2) *
        (Real.exp (-b * z ^ 2) * Real.sinh (2 * b * ((0 + 1 : ℕ) : ℝ) * z) -
          2 * b * ((0 + 1 : ℕ) : ℝ) * z) := by
    simp only [Nat.zero_add, Nat.cast_one, mul_one, one_pow]
    have : 2 * b ^ 2 * q * z ^ 3 = 2 * Real.exp (-b) * (b ^ 2 * z ^ 3) := by dsimp [q]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by simpa using hj1) (by positivity)
  have hmul := mul_le_mul_of_nonneg_left (le_trans hterm0 h0) (Real.sqrt_nonneg (b / Real.pi))
  linarith

/-- Positivity of a single `h_hat` term whenever `β * m² ≥ 2.5`, `β > 0`, `m ≥ 1`, `0 ≤ z ≤ 1`. -/
lemma h_hat_term_nonneg_of_large {β m z : ℝ} (hβ0 : 0 < β) (hm : 1 ≤ m)
    (hβm : 25 / 10 ≤ β * m ^ 2) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z) - 2 * β * m * z := by
  set w := β * z ^ 2
  have hw0 : 0 ≤ w := by dsimp [w]; positivity
  rcases le_total w 2 with hw2 | hw2
  · suffices h : Real.exp w * (2 * β * m * z) ≤ Real.sinh (2 * β * m * z) by
      have h1 := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-β * z ^ 2))
      have hcancel : Real.exp (-β * z ^ 2) * Real.exp w = 1 := by
        dsimp [w]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      rw [← mul_assoc, hcancel, one_mul] at h1
      linarith
    have hexp := exp_le_quad_on_zero_two hw0 hw2
    set u := 2 * β * m * z
    have hu0 : 0 ≤ u := by dsimp [u]; positivity
    have hsinh := sinh_ge_poly7 hu0
    have hu2 : 10 * w ≤ u ^ 2 := by
      have : u ^ 2 = 4 * (β * m ^ 2) * w := by dsimp [u, w]; ring
      nlinarith
    have hu4 : 100 * w ^ 2 ≤ u ^ 4 := by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; nlinarith
    have hu6 : 1000 * w ^ 3 ≤ u ^ 6 := by rw [show u ^ 6 = u ^ 4 * u ^ 2 by ring]; nlinarith
    have hpoly : 1 + w + (14 / 10 : ℝ) * w ^ 2 ≤ 1 + u ^ 2 / 6 + u ^ 4 / 120 + u ^ 6 / 5040 := by
      have hquad : 0 ≤ (2 / 3 : ℝ) - (17 / 30 : ℝ) * w + (25 / 126 : ℝ) * w ^ 2 := by
        nlinarith [sq_nonneg (w - 119 / 83)]
      have hmul := mul_nonneg hw0 hquad
      nlinarith
    have hstep : Real.exp w * u ≤ u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 := by
      have heq : u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 = u * (1 + u ^ 2 / 6 + u ^ 4 / 120 + u ^ 6 / 5040) := by
        ring
      rw [heq, mul_comm (Real.exp w) u]
      exact mul_le_mul_of_nonneg_left (le_trans hexp hpoly) hu0
    linarith
  · set X := 2 * β * m * z - β * z ^ 2
    have hX_ge_bmz : β * m * z ≤ X := by
      dsimp [X]; nlinarith [mul_nonneg hβ0.le hz0]
    have hX_ge_245 : 245 / 100 ≤ X := by
      -- Set `r = z / m ∈ (0, 1]`; then `X = (β m²) * (2 r - r²)` and `r² = (β z²) / (β m²) ≥ 2 / (β m²)`!
      set B := β * m ^ 2
      set r := z / m
      have hB : 25 / 10 ≤ B := hβm
      have hm_pos : 0 < m := by linarith
      have hr0 : 0 ≤ r := div_nonneg hz0 hm_pos.le
      have hr1 : r ≤ 1 := (div_le_one hm_pos).mpr (le_trans hz1 hm)
      have hX_eq : X = B * (2 * r - r ^ 2) := by
        dsimp [X, B, r]; field_simp [hm_pos.ne']
      have hr2 : 2 / B ≤ r ^ 2 := by
        dsimp [B, r]; rw [div_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hm_pos)]
        have : β * z ^ 2 ≥ 2 := hw2
        nlinarith
      have hr_ge : Real.sqrt (2 / B) ≤ r := by
        rw [Real.sqrt_le_left hr0]; exact hr2
      have hr0_le1 : Real.sqrt (2 / B) ≤ 1 := by
        rw [Real.sqrt_le_one, div_le_one (by linarith)]; linarith
      -- Since `t ↦ 2 t - t²` is increasing on `[0, 1]`, `2 r - r² ≥ 2 √(2/B) - 2/B`!
      have hinc : 2 * Real.sqrt (2 / B) - (2 / B) ≤ 2 * r - r ^ 2 := by
        have hsq : Real.sqrt (2 / B) ^ 2 = 2 / B := Real.sq_sqrt (by positivity)
        have hdiff : (2 * r - r ^ 2) - (2 * Real.sqrt (2 / B) - Real.sqrt (2 / B) ^ 2) =
            (r - Real.sqrt (2 / B)) * (2 - r - Real.sqrt (2 / B)) := by ring
        have hnn : 0 ≤ (r - Real.sqrt (2 / B)) * (2 - r - Real.sqrt (2 / B)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hB_mul : 2 * Real.sqrt (2 * B) - 2 ≤ X := by
        rw [hX_eq]
        have h1 : B * (2 * Real.sqrt (2 / B) - 2 / B) ≤ B * (2 * r - r ^ 2) :=
          mul_le_mul_of_nonneg_left hinc (by linarith)
        have h2 : B * (2 * Real.sqrt (2 / B) - 2 / B) = 2 * Real.sqrt (2 * B) - 2 := by
          have hBpos : 0 < B := by linarith
          have hsq : B * Real.sqrt (2 / B) = Real.sqrt (2 * B) := by
            calc B * Real.sqrt (2 / B)
                = Real.sqrt (B ^ 2) * Real.sqrt (2 / B) := by rw [Real.sqrt_sq hBpos.le]
              _ = Real.sqrt (B ^ 2 * (2 / B)) := (Real.sqrt_mul (sq_nonneg B) _).symm
              _ = Real.sqrt (2 * B) := by congr 1; field_simp [hBpos.ne']
          rw [mul_sub, mul_left_comm, hsq, mul_div_cancel₀ 2 hBpos.ne']
        linarith
      have hsq5 : (2225 / 1000 : ℝ) ≤ Real.sqrt (2 * B) := by
        rw [Real.le_sqrt (by norm_num) (by linarith)]
        nlinarith
      linarith
    have hpoly_X : 4 * X + 1 ≤ Real.exp X := by
      have h5 := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ X) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h5
      norm_num at h5
      have hX2 : (245 / 100 : ℝ) * X ≤ X ^ 2 := by nlinarith
      have hX3 : (245 / 100 : ℝ) ^ 2 * X ≤ X ^ 3 := by nlinarith
      have hX4 : (245 / 100 : ℝ) ^ 3 * X ≤ X ^ 4 := by nlinarith
      have hX5 : (245 / 100 : ℝ) ^ 4 * X ≤ X ^ 5 := by nlinarith
      nlinarith
    have hsinh_eq : Real.exp (-β * z ^ 2) * Real.sinh (2 * β * m * z) =
        (Real.exp X - Real.exp (-(2 * β * m * z + β * z ^ 2))) / 2 := by
      have h1 : Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * z) = Real.exp X := by
        rw [← Real.exp_add]; congr 1; dsimp [X]; ring
      have h2 : Real.exp (-β * z ^ 2) * Real.exp (-(2 * β * m * z)) =
          Real.exp (-(2 * β * m * z + β * z ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [Real.sinh_eq, mul_div_assoc', mul_sub, h1, h2]
    have hneg_le1 : Real.exp (-(2 * β * m * z + β * z ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ0.le hz0, sq_nonneg z])
    rw [hsinh_eq]
    linarith

private lemma exp_le_quad_small {w : ℝ} (hw0 : 0 ≤ w) (hw : w ≤ 5 / 8) :
    Real.exp w ≤ 1 + w + (3 / 4 : ℝ) * w ^ 2 := by
  have h1 : 1 - w / 2 + (w / 2) ^ 2 / 2 - (w / 2) ^ 3 / 6 ≤ Real.exp (-(w / 2)) :=
    exp_neg_ge_poly3 (by linarith)
  have hpoly_nn : 0 ≤ 1 - w / 2 + (w / 2) ^ 2 / 2 - (w / 2) ^ 3 / 6 := by nlinarith [sq_nonneg w]
  have h2 : (1 - w / 2 + (w / 2) ^ 2 / 2 - (w / 2) ^ 3 / 6) ^ 2 ≤ Real.exp (-w) := by
    have := pow_le_pow_left₀ hpoly_nn h1 2
    rw [← Real.exp_natCast_mul] at this
    have harg : ((2 : ℕ) : ℝ) * -(w / 2) = -w := by push_cast; ring
    rwa [harg] at this
  have hkey : 1 ≤ (1 - w / 2 + (w / 2) ^ 2 / 2 - (w / 2) ^ 3 / 6) ^ 2 * (1 + w + (3 / 4 : ℝ) * w ^ 2) := by
    have hp : 1 - w / 2 + (1 / 10 : ℝ) * w ^ 2 ≤ 1 - w / 2 + (w / 2) ^ 2 / 2 - (w / 2) ^ 3 / 6 := by
      nlinarith [sq_nonneg w]
    have hp_nn : 0 ≤ 1 - w / 2 + (1 / 10 : ℝ) * w ^ 2 := by nlinarith [sq_nonneg w]
    have hp2 : (1 - w / 2 + (1 / 10 : ℝ) * w ^ 2) ^ 2 ≤ (1 - w / 2 + (w / 2) ^ 2 / 2 - (w / 2) ^ 3 / 6) ^ 2 :=
      pow_le_pow_left₀ hp_nn hp 2
    have hlow38 : 1 - w + (38 / 100 : ℝ) * w ^ 2 ≤ (1 - w / 2 + (1 / 10 : ℝ) * w ^ 2) ^ 2 := by
      have hexp : (1 - w / 2 + (1 / 10 : ℝ) * w ^ 2) ^ 2 - (1 - w + (38 / 100 : ℝ) * w ^ 2) =
          w ^ 2 * ((7 / 100 : ℝ) - (1 / 10 : ℝ) * w + (1 / 100 : ℝ) * w ^ 2) := by ring
      have hq : 0 ≤ (7 / 100 : ℝ) - (1 / 10 : ℝ) * w + (1 / 100 : ℝ) * w ^ 2 := by nlinarith [sq_nonneg w]
      linarith [mul_nonneg (sq_nonneg w) hq]
    have hmul38 : 1 ≤ (1 - w + (38 / 100 : ℝ) * w ^ 2) * (1 + w + (3 / 4 : ℝ) * w ^ 2) := by
      have hexp : (1 - w + (38 / 100 : ℝ) * w ^ 2) * (1 + w + (3 / 4 : ℝ) * w ^ 2) - 1 =
          w ^ 2 * ((13 / 100 : ℝ) - (37 / 100 : ℝ) * w + (285 / 1000 : ℝ) * w ^ 2) := by ring
      have hq : 0 ≤ (13 / 100 : ℝ) - (37 / 100 : ℝ) * w + (285 / 1000 : ℝ) * w ^ 2 := by
        nlinarith [sq_nonneg (w - 37 / 57)]
      linarith [mul_nonneg (sq_nonneg w) hq]
    have hR : 0 ≤ 1 + w + (3 / 4 : ℝ) * w ^ 2 := by positivity
    nlinarith
  have hfinal := mul_le_mul_of_nonneg_left (le_trans hkey (mul_le_mul_of_nonneg_right h2 (by positivity))) (Real.exp_pos w).le
  rw [mul_one, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hfinal
  exact hfinal

private lemma mul_exp_neg_anti {c x y : ℝ} (hc : 0 < c) (hx : 1 / c ≤ x) (hxy : x ≤ y) :
    y * Real.exp (-c * y) ≤ x * Real.exp (-c * x) := by
  have hd : ∀ t ∈ Set.uIcc x y,
      HasDerivAt (fun s : ℝ => s * Real.exp (-c * s)) ((1 - c * t) * Real.exp (-c * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-c * s)) (-c * Real.exp (-c * t)) t :=
      hasDerivAt_of_eq ((hasDerivAt_id t).const_mul (-c)).exp (by dsimp only [id_eq]; ring)
    exact hasDerivAt_of_eq ((hasDerivAt_id t).mul h1) (by dsimp only [id_eq]; ring)
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ => (1 - c * t) * Real.exp (-c * t)).intervalIntegrable x y)
  have hle0 : ∫ t in x..y, (1 - c * t) * Real.exp (-c * t) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := x) (b := y)]
    refine intervalIntegral.integral_mono_on hxy
      ((by fun_prop : Continuous fun t : ℝ => (1 - c * t) * Real.exp (-c * t)).intervalIntegrable x y)
      (continuous_const.intervalIntegrable x y) fun t ht => ?_
    have hct : 1 ≤ c * t := by
      have : 1 ≤ c * x := (div_le_iff₀ hc).mp hx |>.trans_eq (mul_comm x c)
      nlinarith [ht.1]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
  linarith

/-- Pure 2-integer combination lemma: takes `rhs < lhs` directly without any `decide` reduction. -/
private lemma hhat_box_combine {β z : ℝ} (lhs rhs : ℤ)
    (hlt : rhs < lhs)
    (hL : fpR lhs ≤ Real.exp (-β * (1 - z) ^ 2) + 2 * Real.exp (-β * (2 - z) ^ 2))
    (hR : Real.exp (-β * (1 + z) ^ 2) + 2 * Real.exp (-β * (2 + z) ^ 2) +
          4 * β * z * (Real.exp (-β) + 4 * Real.exp (-4 * β)) ≤ fpR rhs) :
    0 ≤ (Real.exp (-β * (1 - z) ^ 2) - Real.exp (-β * (1 + z) ^ 2) - 4 * β * z * Real.exp (-β)) +
        2 * (Real.exp (-β * (2 - z) ^ 2) - Real.exp (-β * (2 + z) ^ 2) - 8 * β * z * Real.exp (-4 * β)) := by
  have hcheck_r : fpR rhs < fpR lhs := by
    unfold fpR; exact div_lt_div_of_pos_right (by exact_mod_cast hlt) fpS_pos
  linarith

private lemma fpR_add_two_mul (a b : ℤ) : fpR (a + 2 * b) = fpR a + 2 * fpR b := by
  unfold fpR; push_cast; ring

private lemma fpR_add_two_four (a b c : ℤ) : fpR (a + 2 * b + 4 * c) = fpR a + 2 * fpR b + 4 * fpR c := by
  unfold fpR; push_cast; ring

private lemma hhat_box_R3_aux {β z : ℝ} {bL zR : ℤ}
    (hbL_pos : 0 ≤ bL) (hbL_ge1 : 1 ≤ fpR bL) (hbL_le : fpR bL ≤ β)
    (hzL : 1 / 2 ≤ z) (hz_le_zR : z ≤ fpR zR) :
    4 * β * z * (Real.exp (-β) + 4 * Real.exp (-4 * β)) ≤
      4 * fpR (mulHi (mulHi bL zR) (expNegHi bL + 4 * expNegHi (4 * bL))) := by
  have hbe1 : β * Real.exp (-β) ≤ fpR bL * Real.exp (-fpR bL) := by
    simpa using mul_exp_neg_anti (c := 1) one_pos (by linarith) hbL_le
  have hbe4 : β * Real.exp (-4 * β) ≤ fpR bL * Real.exp (-4 * fpR bL) :=
    mul_exp_neg_anti (c := 4) (by norm_num) (by linarith) hbL_le
  have hex1 : Real.exp (-fpR bL) ≤ fpR (expNegHi bL) := expNegHi_ge hbL_pos le_rfl
  have hex4 : Real.exp (-4 * fpR bL) ≤ fpR (expNegHi (4 * bL)) := by
    rw [show -4 * fpR bL = -(4 * fpR bL) by ring]
    have h4eq : fpR (4 * bL) = 4 * fpR bL := by unfold fpR; push_cast; ring
    exact expNegHi_ge (by omega) h4eq.le
  have heq : fpR (expNegHi bL + 4 * expNegHi (4 * bL)) =
      fpR (expNegHi bL) + 4 * fpR (expNegHi (4 * bL)) := by unfold fpR; push_cast; ring
  have hsum_exp : β * (Real.exp (-β) + 4 * Real.exp (-4 * β)) ≤
      fpR bL * fpR (expNegHi bL + 4 * expNegHi (4 * bL)) := by
    have h0 := fpR_nonneg hbL_pos
    have hstep1 : β * (Real.exp (-β) + 4 * Real.exp (-4 * β)) ≤
        fpR bL * Real.exp (-fpR bL) + 4 * (fpR bL * Real.exp (-4 * fpR bL)) := by
      have : β * (Real.exp (-β) + 4 * Real.exp (-4 * β)) = β * Real.exp (-β) + 4 * (β * Real.exp (-4 * β)) := by ring
      linarith only [this, hbe1, hbe4]
    have hstep2 : fpR bL * Real.exp (-fpR bL) + 4 * (fpR bL * Real.exp (-4 * fpR bL)) ≤
        fpR bL * fpR (expNegHi bL) + 4 * (fpR bL * fpR (expNegHi (4 * bL))) :=
      add_le_add (mul_le_mul_of_nonneg_left hex1 h0) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hex4 h0) (by norm_num))
    have hstep3 : fpR bL * fpR (expNegHi bL) + 4 * (fpR bL * fpR (expNegHi (4 * bL))) =
        fpR bL * fpR (expNegHi bL + 4 * expNegHi (4 * bL)) := by rw [heq]; ring
    linarith only [hstep1, hstep2, hstep3]
  have hexp_nn : 0 ≤ fpR (expNegHi bL + 4 * expNegHi (4 * bL)) := by
    rw [heq]; linarith only [Real.exp_nonneg (-fpR bL), Real.exp_nonneg (-4 * fpR bL), hex1, hex4]
  have hmul_z : β * z * (Real.exp (-β) + 4 * Real.exp (-4 * β)) ≤
      fpR (mulHi bL zR) * fpR (expNegHi bL + 4 * expNegHi (4 * bL)) := by
    have h1 : β * z * (Real.exp (-β) + 4 * Real.exp (-4 * β)) =
        z * (β * (Real.exp (-β) + 4 * Real.exp (-4 * β))) := by ring
    rw [h1]
    have hnn_inner : 0 ≤ β * (Real.exp (-β) + 4 * Real.exp (-4 * β)) :=
      mul_nonneg (by linarith only [hbL_ge1, hbL_le]) (add_nonneg (Real.exp_nonneg _) (mul_nonneg (by norm_num) (Real.exp_nonneg _)))
    calc z * (β * (Real.exp (-β) + 4 * Real.exp (-4 * β)))
        ≤ fpR zR * (fpR bL * fpR (expNegHi bL + 4 * expNegHi (4 * bL))) :=
          mul_le_mul hz_le_zR hsum_exp hnn_inner (by linarith only [hzL, hz_le_zR])
      _ = (fpR bL * fpR zR) * fpR (expNegHi bL + 4 * expNegHi (4 * bL)) := by ring
      _ ≤ fpR (mulHi bL zR) * fpR (expNegHi bL + 4 * expNegHi (4 * bL)) :=
          mul_le_mul_of_nonneg_right mulHi_ge hexp_nn
  have hfin := hmul_z.trans mulHi_ge
  linarith only [hfin]

private lemma hhat_box_sound {β z : ℝ} (hβL : 189 / 100 ≤ β) (hβR : β ≤ 25 / 10)
    (hzL : 1 / 2 ≤ z) (hzR : z ≤ 1) :
    0 ≤ (Real.exp (-β * (1 - z) ^ 2) - Real.exp (-β * (1 + z) ^ 2) - 4 * β * z * Real.exp (-β)) +
        2 * (Real.exp (-β * (2 - z) ^ 2) - Real.exp (-β * (2 + z) ^ 2) - 8 * β * z * Real.exp (-4 * β)) := by
  set i : ℕ := min 15 (Nat.floor ((β - 189 / 100) * 25))
  set j : ℕ := min 15 (Nat.floor ((z - 1 / 2) * 32))
  have hi16 : i < 16 := by omega
  have hj16 : j < 16 := by omega
  have hidx : 16 * i + j < 256 := by omega
  have hlt := checkHhatBox_lt hidx
  have hdiv : (16 * i + j) / 16 = i := by omega
  have hmod : (16 * i + j) % 16 = j := by omega
  extract_lets i' j' bL bR zL zR omz tmz lhs opz tpz rhs at hlt
  have hi'_eq : i' = (i : ℤ) := by dsimp only [i']; exact_mod_cast hdiv
  have hj'_eq : j' = (j : ℤ) := by dsimp only [j']; exact_mod_cast hmod
  have hbLeq : fpR bL = 189 / 100 + (i : ℝ) / 25 := by
    unfold fpR bL FP_S; rw [hi'_eq]; push_cast; ring
  have hbReq : fpR bR = 189 / 100 + ((i : ℝ) + 1) / 25 := by
    unfold fpR bR bL FP_S; rw [hi'_eq]; push_cast; ring
  have hzLeq : fpR zL = 1 / 2 + (j : ℝ) / 32 := by
    unfold fpR zL FP_S; rw [hj'_eq]; push_cast; ring
  have hzReq : fpR zR = 1 / 2 + ((j : ℝ) + 1) / 32 := by
    unfold fpR zR zL FP_S; rw [hj'_eq]; push_cast; ring
  have hbL_le : fpR bL ≤ β := by
    have h1 : (i : ℝ) ≤ (β - 189 / 100) * 25 := by
      have : (i : ℝ) ≤ (Nat.floor ((β - 189 / 100) * 25) : ℝ) := by exact_mod_cast min_le_right 15 _
      exact this.trans (Nat.floor_le (by linarith))
    linarith
  have hβ_le_bR : β ≤ fpR bR := by
    have h1 : (β - 189 / 100) * 25 ≤ (i : ℝ) + 1 := by
      rcases le_total 15 (Nat.floor ((β - 189 / 100) * 25)) with h15 | h15
      · have hi15 : i = 15 := min_eq_left h15
        rw [hi15]; norm_num; linarith
      · have hi_eq : i = Nat.floor ((β - 189 / 100) * 25) := min_eq_right h15
        rw [hi_eq]; exact (Nat.lt_floor_add_one _).le
    linarith
  have hzL_le : fpR zL ≤ z := by
    have h1 : (j : ℝ) ≤ (z - 1 / 2) * 32 := by
      have : (j : ℝ) ≤ (Nat.floor ((z - 1 / 2) * 32) : ℝ) := by exact_mod_cast min_le_right 15 _
      exact this.trans (Nat.floor_le (by linarith))
    linarith
  have hz_le_zR : z ≤ fpR zR := by
    have h1 : (z - 1 / 2) * 32 ≤ (j : ℝ) + 1 := by
      rcases le_total 15 (Nat.floor ((z - 1 / 2) * 32)) with h15 | h15
      · have hj15 : j = 15 := min_eq_left h15
        rw [hj15]; norm_num; linarith
      · have hj_eq : j = Nat.floor ((z - 1 / 2) * 32) := min_eq_right h15
        rw [hj_eq]; exact (Nat.lt_floor_add_one _).le
    linarith
  have hbL_pos : (0 : ℤ) ≤ bL := by dsimp only [bL]; rw [hi'_eq]; omega
  have hbL_ge1 : (1 : ℝ) ≤ fpR bL := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hzL_nn : (0 : ℤ) ≤ zL := by dsimp only [zL]; rw [hj'_eq]; omega
  have hopz_nn : (0 : ℤ) ≤ opz := by dsimp only [opz, zL, FP_S]; rw [hj'_eq]; omega
  have htpz_nn : (0 : ℤ) ≤ tpz := by dsimp only [tpz, zL, FP_S]; rw [hj'_eq]; omega
  have hL1 : fpR (expNegLo (mulHi bR (mulHi omz omz))) ≤ Real.exp (-β * (1 - z) ^ 2) := by
    rw [show -β * (1 - z) ^ 2 = -(β * (1 - z) ^ 2) by ring]
    apply expNegLo_le
    have h1 : (1 - z) ^ 2 ≤ (1 - fpR zL) ^ 2 := by nlinarith only [hzL, hzR, hzL_le]
    have h2 : (1 - fpR zL) ^ 2 ≤ fpR (mulHi omz omz) := by
      have heq : fpR omz = 1 - fpR zL := by dsimp only [omz]; rw [fpR_sub, fpR_scale]
      rw [← heq, sq]; exact mulHi_ge
    have h3 : β * (1 - z) ^ 2 ≤ fpR bR * fpR (mulHi omz omz) :=
      mul_le_mul hβ_le_bR (le_trans h1 h2) (sq_nonneg _) (by linarith only [hβL, hβ_le_bR])
    exact h3.trans mulHi_ge
  have hL2 : fpR (expNegLo (mulHi bR (mulHi tmz tmz))) ≤ Real.exp (-β * (2 - z) ^ 2) := by
    rw [show -β * (2 - z) ^ 2 = -(β * (2 - z) ^ 2) by ring]
    apply expNegLo_le
    have h1 : (2 - z) ^ 2 ≤ (2 - fpR zL) ^ 2 := by nlinarith only [hzL, hzR, hzL_le]
    have h2 : (2 - fpR zL) ^ 2 ≤ fpR (mulHi tmz tmz) := by
      have heq : fpR tmz = 2 - fpR zL := by unfold fpR tmz FP_S; push_cast; ring
      rw [← heq, sq]; exact mulHi_ge
    have h3 : β * (2 - z) ^ 2 ≤ fpR bR * fpR (mulHi tmz tmz) :=
      mul_le_mul hβ_le_bR (le_trans h1 h2) (sq_nonneg _) (by linarith only [hβL, hβ_le_bR])
    exact h3.trans mulHi_ge
  have hR1 : Real.exp (-β * (1 + z) ^ 2) ≤ fpR (expNegHi (mulLo bL (mulLo opz opz))) := by
    rw [show -β * (1 + z) ^ 2 = -(β * (1 + z) ^ 2) by ring]
    apply expNegHi_ge (mulLo_nonneg hbL_pos (mulLo_nonneg hopz_nn hopz_nn))
    have h1 : fpR (mulLo opz opz) ≤ (1 + fpR zL) ^ 2 := by
      have heq : fpR opz = 1 + fpR zL := by dsimp only [opz]; rw [fpR_add, fpR_scale]
      rw [← heq, sq]; exact mulLo_le
    have h2 : (1 + fpR zL) ^ 2 ≤ (1 + z) ^ 2 := by nlinarith only [hzL, hzL_le, fpR_nonneg hzL_nn]
    exact mulLo_le.trans (mul_le_mul hbL_le (le_trans h1 h2) (fpR_nonneg (mulLo_nonneg hopz_nn hopz_nn)) (by linarith only [hβL]))
  have hR2 : Real.exp (-β * (2 + z) ^ 2) ≤ fpR (expNegHi (mulLo bL (mulLo tpz tpz))) := by
    rw [show -β * (2 + z) ^ 2 = -(β * (2 + z) ^ 2) by ring]
    apply expNegHi_ge (mulLo_nonneg hbL_pos (mulLo_nonneg htpz_nn htpz_nn))
    have h1 : fpR (mulLo tpz tpz) ≤ (2 + fpR zL) ^ 2 := by
      have heq : fpR tpz = 2 + fpR zL := by unfold fpR tpz FP_S; push_cast; ring
      rw [← heq, sq]; exact mulLo_le
    have h2 : (2 + fpR zL) ^ 2 ≤ (2 + z) ^ 2 := by nlinarith only [hzL, hzL_le, fpR_nonneg hzL_nn]
    exact mulLo_le.trans (mul_le_mul hbL_le (le_trans h1 h2) (fpR_nonneg (mulLo_nonneg htpz_nn htpz_nn)) (by linarith only [hβL]))
  have hL : fpR lhs ≤ Real.exp (-β * (1 - z) ^ 2) + 2 * Real.exp (-β * (2 - z) ^ 2) := by
    have hcast : fpR lhs = fpR (expNegLo (mulHi bR (mulHi omz omz))) +
        2 * fpR (expNegLo (mulHi bR (mulHi tmz tmz))) := by
      dsimp only [lhs]; exact fpR_add_two_mul _ _
    linarith only [hcast, hL1, hL2]
  have hR : Real.exp (-β * (1 + z) ^ 2) + 2 * Real.exp (-β * (2 + z) ^ 2) +
      4 * β * z * (Real.exp (-β) + 4 * Real.exp (-4 * β)) ≤ fpR rhs := by
    have hcast : fpR rhs = fpR (expNegHi (mulLo bL (mulLo opz opz))) +
        2 * fpR (expNegHi (mulLo bL (mulLo tpz tpz))) +
        4 * fpR (mulHi (mulHi bL zR) (expNegHi bL + 4 * expNegHi (4 * bL))) := by
      dsimp only [rhs]; exact fpR_add_two_four _ _ _
    linarith only [hcast, hR1, hR2, hhat_box_R3_aux hbL_pos hbL_ge1 hbL_le hzL hz_le_zR]
  exact hhat_box_combine lhs rhs hlt hL hR

/-- Nonnegativity of `h_hat A ξ` for all `0 < A ≤ 5.2` (covering both `a` and `4a` for `a ≤ 1.3`!). -/
theorem h_hat_nonneg {A : ℝ} (hA0 : 0 < A) (hA52 : A ≤ 52 / 10) (ξ : ℝ) :
    0 ≤ h_hat A ξ := by
  unfold h_hat
  dsimp only
  split_ifs with hξ
  · apply mul_nonneg (Real.sqrt_nonneg _)
    set β := Real.pi ^ 2 / A
    set z := 1 - |ξ|
    have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
    have hβ : (189 / 100 : ℝ) ≤ β := by dsimp [β]; rw [le_div_iff₀ hA0]; nlinarith
    have hβ0 : 0 < β := by linarith
    have hz0 : 0 ≤ z := by dsimp [z]; linarith
    have hz1 : z ≤ 1 := by dsimp [z]; linarith [abs_nonneg ξ]
    rcases le_or_gt (25 / 10) β with hβ25 | hβ25
    · -- `β ≥ 2.5`: every term is nonnegative!
      apply tsum_nonneg
      intro j
      have hm1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hβm : 25 / 10 ≤ β * ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      exact mul_nonneg (by positivity) (h_hat_term_nonneg_of_large hβ0 hm1 hβm hz0 hz1)
    · -- `1.89 ≤ β < 2.5`: split `j = 0`, `j = 1`, and `j ≥ 2`!
      have hs := summable_h_hat_term (A := A) (ξ := ξ) hA0
      have hsplit1 := hs.tsum_eq_zero_add
      have hsplit2 := ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add
      rw [hsplit1, hsplit2]
      have htail_nn : 0 ≤ ∑' j : ℕ, 2 * ((j + 1 + 1 + 1 : ℕ) : ℝ) * Real.exp (-β * ((j + 1 + 1 + 1 : ℕ) : ℝ) ^ 2) *
          (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((j + 1 + 1 + 1 : ℕ) : ℝ) * z) -
            2 * β * ((j + 1 + 1 + 1 : ℕ) : ℝ) * z) := by
        apply tsum_nonneg
        intro j
        have hm3 : (3 : ℝ) ≤ ((j + 1 + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        have hβm : 25 / 10 ≤ β * ((j + 1 + 1 + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        exact mul_nonneg (by positivity) (h_hat_term_nonneg_of_large hβ0 (by linarith) hβm hz0 hz1)
      suffices h01 : 0 ≤
          2 * ((0 + 1 : ℕ) : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((0 + 1 : ℕ) : ℝ) * z) -
              2 * β * ((0 + 1 : ℕ) : ℝ) * z) +
          2 * ((0 + 1 + 1 : ℕ) : ℝ) * Real.exp (-β * ((0 + 1 + 1 : ℕ) : ℝ) ^ 2) *
            (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((0 + 1 + 1 : ℕ) : ℝ) * z) -
              2 * β * ((0 + 1 + 1 : ℕ) : ℝ) * z) by
        dsimp only [β, z] at htail_nn h01; linarith
      rcases le_total z (1 / 2) with hz_lo | hz_hi
      · -- `0 ≤ z ≤ 1/2`: BOTH `j = 0` and `j = 1` are nonnegative!
        have ht2 : 0 ≤ Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((0 + 1 + 1 : ℕ) : ℝ) * z) -
            2 * β * ((0 + 1 + 1 : ℕ) : ℝ) * z :=
          h_hat_term_nonneg_of_large hβ0 (by norm_num) (by norm_num; nlinarith) hz0 hz1
        have ht1 : 0 ≤ Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((0 + 1 : ℕ) : ℝ) * z) -
            2 * β * ((0 + 1 : ℕ) : ℝ) * z := by
          simp only [Nat.zero_add, Nat.cast_one, mul_one]
          set w := β * z ^ 2
          have hw0 : 0 ≤ w := by dsimp [w]; positivity
          have hw58 : w ≤ 5 / 8 := by dsimp [w]; nlinarith
          have hexp := exp_le_quad_small hw0 hw58
          set u := 2 * β * z
          have hu0 : 0 ≤ u := by dsimp [u]; positivity
          have hsinh := sinh_ge_poly7 hu0
          have hu2 : (756 / 100 : ℝ) * w ≤ u ^ 2 := by
            have : u ^ 2 = 4 * β * w := by dsimp [u, w]; ring
            nlinarith
          have hu4 : (57 : ℝ) * w ^ 2 ≤ u ^ 4 := by
            rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; nlinarith
          have hpoly : 1 + w + (3 / 4 : ℝ) * w ^ 2 ≤ 1 + u ^ 2 / 6 + u ^ 4 / 120 + u ^ 6 / 5040 := by
            have hu6 : 0 ≤ u ^ 6 / 5040 := by positivity
            nlinarith
          have hmul1 : Real.exp w * u ≤ Real.sinh u := by
            have heq : u + u ^ 3 / 6 + u ^ 5 / 120 + u ^ 7 / 5040 =
                u * (1 + u ^ 2 / 6 + u ^ 4 / 120 + u ^ 6 / 5040) := by ring
            have := mul_le_mul_of_nonneg_left (le_trans hexp hpoly) hu0
            linarith
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 (Real.exp_nonneg (-β * z ^ 2))
          have hcancel : Real.exp (-β * z ^ 2) * Real.exp w = 1 := by
            dsimp [w]; rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
          rw [← mul_assoc, hcancel, one_mul] at hmul2
          linarith
        exact add_nonneg (mul_nonneg (by positivity) ht1) (mul_nonneg (by positivity) ht2)
      · -- `1/2 ≤ z ≤ 1` and `1.89 ≤ β < 2.5`: certified by `hhat_box_sound`!
        have hbox := hhat_box_sound hβ hβ25.le hz_hi hz1
        have heq01 :
            2 * ((0 + 1 : ℕ) : ℝ) * Real.exp (-β * ((0 + 1 : ℕ) : ℝ) ^ 2) *
              (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((0 + 1 : ℕ) : ℝ) * z) -
                2 * β * ((0 + 1 : ℕ) : ℝ) * z) +
            2 * ((0 + 1 + 1 : ℕ) : ℝ) * Real.exp (-β * ((0 + 1 + 1 : ℕ) : ℝ) ^ 2) *
              (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((0 + 1 + 1 : ℕ) : ℝ) * z) -
                2 * β * ((0 + 1 + 1 : ℕ) : ℝ) * z) =
            (Real.exp (-β * (1 - z) ^ 2) - Real.exp (-β * (1 + z) ^ 2) - 4 * β * z * Real.exp (-β)) +
            2 * (Real.exp (-β * (2 - z) ^ 2) - Real.exp (-β * (2 + z) ^ 2) - 8 * β * z * Real.exp (-4 * β)) := by
          simp only [Nat.zero_add, Nat.cast_one, Nat.cast_add, mul_one, one_pow, Real.sinh_eq]
          have ha1 : Real.exp (-β) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * z)) = Real.exp (-β * (1 - z) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have ha2 : Real.exp (-β) * (Real.exp (-β * z ^ 2) * Real.exp (-(2 * β * z))) = Real.exp (-β * (1 + z) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hb1 : Real.exp (-β * (1 + 1) ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * (1 + 1) * z)) =
              Real.exp (-β * (2 - z) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hb2 : Real.exp (-β * (1 + 1) ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (-(2 * β * (1 + 1) * z))) =
              Real.exp (-β * (2 + z) ^ 2) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          have hc4 : Real.exp (-β * (1 + 1) ^ 2) = Real.exp (-4 * β) := by congr 1; ring
          calc 2 * Real.exp (-β) * (Real.exp (-β * z ^ 2) * ((Real.exp (2 * β * z) - Real.exp (-(2 * β * z))) / 2) - 2 * β * z) +
              2 * (1 + 1) * Real.exp (-β * (1 + 1) ^ 2) *
                (Real.exp (-β * z ^ 2) * ((Real.exp (2 * β * (1 + 1) * z) - Real.exp (-(2 * β * (1 + 1) * z))) / 2) -
                  2 * β * (1 + 1) * z)
              = (Real.exp (-β) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * z)) -
                  Real.exp (-β) * (Real.exp (-β * z ^ 2) * Real.exp (-(2 * β * z))) - 4 * β * z * Real.exp (-β)) +
                2 * (Real.exp (-β * (1 + 1) ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * (1 + 1) * z)) -
                  Real.exp (-β * (1 + 1) ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (-(2 * β * (1 + 1) * z))) -
                  8 * β * z * Real.exp (-β * (1 + 1) ^ 2)) := by ring
            _ = _ := by rw [ha1, ha2, hb1, hb2, hc4]
        rw [heq01]; exact hbox
  · exact le_rfl

/-! ### Part 2: Analytic properties of `c_func`, `R_func`, `h_func` — (7), (8), decay, and Fourier inversion -/

/-- General termwise differentiation of a series `∑' n, f n x` on an open interval `(a, b)`
via MVT and dominated convergence. -/
private lemma hasDerivAt_tsum_Ioo {f f' : ℕ → ℝ → ℝ} {M : ℕ → ℝ} {a b x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (hderiv : ∀ n, ∀ x ∈ Set.Ioo a b, HasDerivAt (f n) (f' n x) x)
    (hM_sum : Summable M)
    (hM_bound : ∀ n, ∀ x ∈ Set.Ioo a b, |f' n x| ≤ M n)
    (hf_sum : ∀ x ∈ Set.Ioo a b, Summable (fun n => f n x))
    (hf'_sum : Summable (fun n => f' n x₀)) :
    HasDerivAt (fun x => ∑' n, f n x) (∑' n, f' n x₀) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmem : Set.Ioo a b ∈ nhdsWithin x₀ ({x₀}ᶜ) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx₀)
  have hdom : Tendsto (fun x => ∑' n, slope (f n) x₀ x) (nhdsWithin x₀ ({x₀}ᶜ))
      (nhds (∑' n, f' n x₀)) := by
    refine tendsto_tsum_of_dominated_convergence hM_sum (fun n => ?_) ?_
    · exact (hasDerivAt_iff_tendsto_slope.mp (hderiv n x₀ hx₀))
    · filter_upwards [hmem, self_mem_nhdsWithin] with x hx hne
      intro n
      have hne' : x ≠ x₀ := hne
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hIcc : Set.Icc x x₀ ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hx₀.2⟩
        have hcont : ContinuousOn (f n) (Set.Icc x x₀) :=
          fun t ht => (hderiv n t (hIcc ht)).continuousAt.continuousWithinAt
        have hdiff : ∀ t ∈ Set.Ioo x x₀, HasDerivAt (f n) (f' n t) t :=
          fun t ht => hderiv n t (hIcc ⟨ht.1.le, ht.2.le⟩)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f n) (f' n) hlt hcont hdiff
        have hseq : slope (f n) x₀ x = f' n c := by
          rw [slope_def_field]
          have hsub1 : f n x - f n x₀ = -(f n x₀ - f n x) := by ring
          have hsub2 : x - x₀ = -(x₀ - x) := by ring
          rw [hsub1, hsub2, neg_div_neg_eq, ← hslope]
        rw [Real.norm_eq_abs, hseq]
        exact hM_bound n c (hIcc ⟨hc.1.le, hc.2.le⟩)
      · have hIcc : Set.Icc x₀ x ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hx₀.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
        have hcont : ContinuousOn (f n) (Set.Icc x₀ x) :=
          fun t ht => (hderiv n t (hIcc ht)).continuousAt.continuousWithinAt
        have hdiff : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt (f n) (f' n t) t :=
          fun t ht => hderiv n t (hIcc ⟨ht.1.le, ht.2.le⟩)
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (f n) (f' n) hgt hcont hdiff
        have hseq : slope (f n) x₀ x = f' n c := by
          rw [slope_def_field, ← hslope]
        rw [Real.norm_eq_abs, hseq]
        exact hM_bound n c (hIcc ⟨hc.1.le, hc.2.le⟩)
  refine hdom.congr' ?_
  filter_upwards [hmem] with x hx
  simp only [slope_def_field, div_eq_mul_inv]
  rw [tsum_mul_right, (hf_sum x hx).tsum_sub (hf_sum x₀ hx₀)]

/-- General parametric differentiation under a finite interval integral `∫ t in c..d, F x t`
for `x ∈ (a, b)` via MVT and dominated convergence. -/
private lemma hasDerivAt_intervalIntegral_Ioo {F F' : ℝ → ℝ → ℝ} {a b c d x₀ B : ℝ}
    (hcd : c ≤ d) (hx₀ : x₀ ∈ Set.Ioo a b) (hB : 0 ≤ B)
    (hderiv : ∀ t ∈ Set.Icc c d, ∀ x ∈ Set.Ioo a b, HasDerivAt (fun y => F y t) (F' x t) x)
    (hbound : ∀ t ∈ Set.Icc c d, ∀ x ∈ Set.Ioo a b, |F' x t| ≤ B)
    (hcontF : ∀ x ∈ Set.Ioo a b, ContinuousOn (F x) (Set.Icc c d))
    (hcontF' : ContinuousOn (F' x₀) (Set.Icc c d)) :
    HasDerivAt (fun x => ∫ t in c..d, F x t) (∫ t in c..d, F' x₀ t) x₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hmem : Set.Ioo a b ∈ nhdsWithin x₀ ({x₀}ᶜ) :=
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx₀)
  have hIcc_eq : Set.uIcc c d = Set.Icc c d := Set.uIcc_of_le hcd
  have hIoc_sub : Set.uIoc c d ⊆ Set.Icc c d := by
    rw [Set.uIoc_of_le hcd]; exact Set.Ioc_subset_Icc_self
  have hlim : Tendsto (fun x => ∫ t in c..d, slope (fun y => F y t) x₀ x)
      (nhdsWithin x₀ ({x₀}ᶜ)) (nhds (∫ t in c..d, F' x₀ t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => B) ?_ ?_ (intervalIntegrable_const) ?_
    · filter_upwards [hmem] with x hx
      have h1 : ContinuousOn (fun t => (F x t - F x₀ t) * (x - x₀)⁻¹) (Set.uIcc c d) := by
        rw [hIcc_eq]
        exact ((hcontF x hx).sub (hcontF x₀ hx₀)).mul continuousOn_const
      exact (h1.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc |>.congr
        (Filter.Eventually.of_forall fun t => by simp only [slope_def_field, div_eq_mul_inv])
    · filter_upwards [hmem] with x hx
      refine ae_of_all _ fun t ht => ?_
      have ht' : t ∈ Set.Icc c d := hIoc_sub ht
      by_cases hne : x = x₀
      · subst hne; simp [slope_same, hB]
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hIcc : Set.Icc x x₀ ⊆ Set.Ioo a b := fun u hu => ⟨lt_of_lt_of_le hx.1 hu.1, lt_of_le_of_lt hu.2 hx₀.2⟩
          have hct : ContinuousOn (fun y => F y t) (Set.Icc x x₀) :=
            fun u hu => (hderiv t ht' u (hIcc hu)).continuousAt.continuousWithinAt
          have hdf : ∀ u ∈ Set.Ioo x x₀, HasDerivAt (fun y => F y t) (F' u t) u :=
            fun u hu => hderiv t ht' u (hIcc ⟨hu.1.le, hu.2.le⟩)
          obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun y => F y t) (fun u => F' u t) hlt hct hdf
          have hseq : slope (fun y => F y t) x₀ x = F' ξ t := by
            rw [slope_def_field]
            have h1 : F x t - F x₀ t = -(F x₀ t - F x t) := by ring
            have h2 : x - x₀ = -(x₀ - x) := by ring
            rw [h1, h2, neg_div_neg_eq, ← hsl]
          rw [Real.norm_eq_abs, hseq]
          exact hbound t ht' ξ (hIcc ⟨hξ.1.le, hξ.2.le⟩)
        · have hIcc : Set.Icc x₀ x ⊆ Set.Ioo a b := fun u hu => ⟨lt_of_lt_of_le hx₀.1 hu.1, lt_of_le_of_lt hu.2 hx.2⟩
          have hct : ContinuousOn (fun y => F y t) (Set.Icc x₀ x) :=
            fun u hu => (hderiv t ht' u (hIcc hu)).continuousAt.continuousWithinAt
          have hdf : ∀ u ∈ Set.Ioo x₀ x, HasDerivAt (fun y => F y t) (F' u t) u :=
            fun u hu => hderiv t ht' u (hIcc ⟨hu.1.le, hu.2.le⟩)
          obtain ⟨ξ, hξ, hsl⟩ := exists_hasDerivAt_eq_slope (fun y => F y t) (fun u => F' u t) hgt hct hdf
          have hseq : slope (fun y => F y t) x₀ x = F' ξ t := by
            rw [slope_def_field, ← hsl]
          rw [Real.norm_eq_abs, hseq]
          exact hbound t ht' ξ (hIcc ⟨hξ.1.le, hξ.2.le⟩)
    · refine ae_of_all _ fun t ht => ?_
      exact hasDerivAt_iff_tendsto_slope.mp (hderiv t (hIoc_sub ht) x₀ hx₀)
  refine hlim.congr' ?_
  filter_upwards [hmem] with x hx
  have hint1 : IntervalIntegrable (F x) volume c d :=
    (hcontF x hx).intervalIntegrable_of_Icc hcd
  have hint0 : IntervalIntegrable (F x₀) volume c d :=
    (hcontF x₀ hx₀).intervalIntegrable_of_Icc hcd
  simp only [slope_def_field]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hint1 hint0]

/-- Elementary decay bound: for `k : ℕ`, `c > 0`, `t > 0`, `t^k * exp(-c * t) ≤ (k / c)^k` (in fact `≤ k! / c^k`). -/
private lemma pow_mul_exp_neg_le {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (k : ℕ) :
    t ^ k * Real.exp (-c * t) ≤ (Nat.factorial k : ℝ) / c ^ k := by
  have h1 : (c * t) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (c * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le ht) (k + 1)
    have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
    exact le_trans (Finset.single_le_sum (f := fun i => (c * t) ^ i / (Nat.factorial i : ℝ))
      (fun i _ => by positivity) hmem) hsum
  have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
  have hfact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [show -c * t = -(c * t) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hc k)]
  have h2 : c ^ k * t ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (c * t) := by
    have := (div_le_iff₀ hfact_pos).mp h1
    rw [mul_pow] at this; linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hexp_pos.le)
  rw [mul_assoc (Nat.factorial k : ℝ), mul_inv_cancel₀ hexp_pos.ne', mul_one] at h3
  nlinarith [mul_nonneg (pow_nonneg hc.le k) (pow_nonneg ht k)]

/-- Prefactor identity `4 * (π² / A) * √((π² / A) / π) = 4 * π^(5/2) * A^(-3/2)` for `A > 0`. -/
private lemma c_prefactor_eq {A : ℝ} (hA : 0 < A) :
    4 * (Real.pi ^ 2 / A) * Real.sqrt ((Real.pi ^ 2 / A) / Real.pi) =
      4 * Real.pi ^ ((5 : ℝ) / 2) * A ^ (-(3 : ℝ) / 2) := by
  have hβpi : (Real.pi ^ 2 / A) / Real.pi = Real.pi / A := by
    field_simp [hA.ne', Real.pi_ne_zero]
  rw [hβpi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hA.le]
  have hp5 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.pi ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_natCast Real.pi 2, ← Real.rpow_add Real.pi_pos]; norm_num
  have hA3 : A ^ ((3 : ℝ) / 2) = A * A ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_one_add' hA.le (by norm_num)]; norm_num
  rw [hp5, hA3]
  field_simp [hA.ne', (Real.rpow_pos_of_pos hA _).ne']

/-- Termwise derivative of `A ↦ A^(-3/2) * exp(-k / A)` for `A > 0`. -/
private lemma hasDerivAt_c_base {A k : ℝ} (hA : 0 < A) :
    HasDerivAt (fun u => u ^ (-(3 : ℝ) / 2) * Real.exp (-k / u))
      (A ^ (-(3 : ℝ) / 2) * ((k / A - 3 / 2) / A) * Real.exp (-k / A)) A := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ (-(3 : ℝ) / 2)) ((-(3 : ℝ) / 2) * A ^ (-(3 : ℝ) / 2 - 1)) A :=
    Real.hasDerivAt_rpow_const (Or.inl hA.ne')
  have hinv : HasDerivAt (fun u : ℝ => -k / u) (k / A ^ 2) A := by
    have heq : (fun u : ℝ => -k / u) = fun u : ℝ => -k * u⁻¹ := funext fun u => div_eq_mul_inv (-k) u
    rw [heq]
    exact hasDerivAt_of_eq ((hasDerivAt_inv hA.ne').const_mul (-k)) (by field_simp [hA.ne'])
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (-k / u)) (Real.exp (-k / A) * (k / A ^ 2)) A :=
    hinv.exp
  refine hasDerivAt_of_eq (h1.mul h2) ?_
  have hpow : A ^ (-(3 : ℝ) / 2 - 1) = A ^ (-(3 : ℝ) / 2) * A⁻¹ := by
    rw [Real.rpow_sub hA, Real.rpow_one, div_eq_mul_inv]
  rw [hpow]
  field_simp [hA.ne']
  ring

/-- `c_func` is differentiable on `(0, ∞)` with derivative `c_deriv`. -/
theorem hasDerivAt_c_func {A : ℝ} (hA : 0 < A) : HasDerivAt c_func (c_deriv A) A := by
  set a0 := A / 2
  set b0 := 2 * A
  have ha0 : 0 < a0 := by positivity
  have hAx : A ∈ Set.Ioo a0 b0 := ⟨by dsimp [a0]; linarith, by dsimp [b0]; linarith⟩
  let f : ℕ → ℝ → ℝ := fun j u =>
    4 * Real.pi ^ ((5 : ℝ) / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 *
      (u ^ (-(3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / u))
  let f' : ℕ → ℝ → ℝ := fun j u =>
    4 * Real.pi ^ ((5 : ℝ) / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 *
      (u ^ (-(3 : ℝ) / 2) * ((Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / u - 3 / 2) / u) *
        Real.exp (-(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / u))
  have hc_eq : ∀ u ∈ Set.Ioo a0 b0, c_func u = ∑' j, f j u := by
    intro u hu
    have hu0 : 0 < u := lt_trans ha0 hu.1
    unfold c_func; dsimp only
    rw [c_prefactor_eq hu0, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [f]
    have harg : -(Real.pi ^ 2 / u) * ((j + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / u := by ring
    rw [harg]; ring
  have hcd_eq : c_deriv A = ∑' j, f' j A := by
    unfold c_deriv; dsimp only
    rw [c_prefactor_eq hA, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [f']
    have harg : -(Real.pi ^ 2 / A) * ((j + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / A := by ring
    have harg2 : Real.pi ^ 2 / A * ((j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / A := by ring
    rw [harg, harg2]; ring
  -- Uniform summable majorant on `(a0, b0)`
  set βb := Real.pi ^ 2 / b0
  have hβb : 0 < βb := by positivity
  let M : ℕ → ℝ := fun j =>
    4 * Real.pi ^ ((5 : ℝ) / 2) * a0 ^ (-(3 : ℝ) / 2) *
      (((Real.pi ^ 2 / a0 ^ 2) * ((j + 1 : ℕ) : ℝ) ^ 4 + (3 / (2 * a0)) * ((j + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2))
  have hM_sum : Summable M := by
    have h4 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
      have h2 := summable_c_term (by linarith : 0 < βb / 2)
      refine (h2.mul_left (2 / βb)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have hsplit : Real.exp (-βb * m ^ 2) = Real.exp (-(βb / 2) * m ^ 2) * Real.exp (-(βb / 2) * m ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hq := pow_mul_exp_neg_le (by linarith : 0 < βb / 2) (sq_nonneg m) 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hq
      have hq' : m ^ 2 * Real.exp (-(βb / 2) * m ^ 2) ≤ 2 / βb := by
        have : 1 / (βb / 2) = 2 / βb := by field_simp [hβb.ne']
        linarith
      calc m ^ 4 * (Real.exp (-(βb / 2) * m ^ 2) * Real.exp (-(βb / 2) * m ^ 2))
          = (m ^ 2 * Real.exp (-(βb / 2) * m ^ 2)) * (m ^ 2 * Real.exp (-(βb / 2) * m ^ 2)) := by ring
        _ ≤ (2 / βb) * (m ^ 2 * Real.exp (-(βb / 2) * m ^ 2)) :=
            mul_le_mul_of_nonneg_right hq' (by positivity)
    have hsum_in : Summable (fun j : ℕ =>
        (Real.pi ^ 2 / a0 ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2)) +
        (3 / (2 * a0)) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2))) :=
      (h4.mul_left _).add ((summable_c_term hβb).mul_left _)
    exact (hsum_in.mul_left (4 * Real.pi ^ ((5 : ℝ) / 2) * a0 ^ (-(3 : ℝ) / 2))).congr fun j => by
      dsimp only [M]; ring
  have hderiv_sum : HasDerivAt (fun u => ∑' j, f j u) (∑' j, f' j A) A := by
    refine hasDerivAt_tsum_Ioo hAx ?_ hM_sum ?_ ?_ ?_
    · intro j u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      exact (hasDerivAt_c_base (k := Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) hu0).const_mul _
    · intro j u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      dsimp only [f', M]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2),
        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_nonneg (Real.exp_nonneg _)]
      have hpow_le : u ^ (-(3 : ℝ) / 2) ≤ a0 ^ (-(3 : ℝ) / 2) := by
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hu0.le, Real.rpow_neg ha0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _) (Real.rpow_le_rpow ha0.le hu.1.le (by norm_num))
      have hexp_le : Real.exp (-(Real.pi ^ 2 * m ^ 2) / u) ≤ Real.exp (-βb * m ^ 2) := by
        apply Real.exp_le_exp.mpr
        dsimp [βb]
        have h1 : Real.pi ^ 2 * m ^ 2 / b0 ≤ Real.pi ^ 2 * m ^ 2 / u :=
          div_le_div_of_nonneg_left (by positivity) hu0 hu.2.le
        linarith [show -(Real.pi ^ 2 / b0) * m ^ 2 = -(Real.pi ^ 2 * m ^ 2 / b0) by ring,
          show -(Real.pi ^ 2 * m ^ 2) / u = -(Real.pi ^ 2 * m ^ 2 / u) by ring]
      have hmid_le : |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u| ≤
          Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0) := by
        rw [abs_div, abs_of_pos hu0]
        have h1 : |Real.pi ^ 2 * m ^ 2 / u - 3 / 2| ≤ Real.pi ^ 2 * m ^ 2 / u + 3 / 2 := by
          rw [abs_le]; constructor <;> linarith [show 0 ≤ Real.pi ^ 2 * m ^ 2 / u by positivity]
        have h2 : (Real.pi ^ 2 * m ^ 2 / u + 3 / 2) / u =
            Real.pi ^ 2 / u ^ 2 * m ^ 2 + 3 / (2 * u) := by field_simp [hu0.ne']
        have h3 : Real.pi ^ 2 / u ^ 2 ≤ Real.pi ^ 2 / a0 ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha0) (by nlinarith [hu.1])
        have h4 : 3 / (2 * u) ≤ 3 / (2 * a0) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hu.1])
        have h5 : (|Real.pi ^ 2 * m ^ 2 / u - 3 / 2|) / u ≤ (Real.pi ^ 2 * m ^ 2 / u + 3 / 2) / u :=
          div_le_div_of_nonneg_right h1 hu0.le
        nlinarith [sq_nonneg m]
      have hStep1 : u ^ (-(3 : ℝ) / 2) * |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u| ≤
          a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0)) :=
        mul_le_mul hpow_le hmid_le (abs_nonneg _) (Real.rpow_nonneg ha0.le _)
      have hStep2 : (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
            (u ^ (-(3 : ℝ) / 2) * |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u|) *
            Real.exp (-(Real.pi ^ 2 * m ^ 2) / u) ≤
          (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
            (a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0))) *
            Real.exp (-βb * m ^ 2) := by
        have hL : (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
              (u ^ (-(3 : ℝ) / 2) * |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u|) ≤
            (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
              (a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0))) :=
          mul_le_mul_of_nonneg_left hStep1 (by positivity)
        exact mul_le_mul hL hexp_le (Real.exp_nonneg _) (by positivity)
      linarith [show (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
          (a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0))) *
          Real.exp (-βb * m ^ 2) =
        4 * Real.pi ^ ((5 : ℝ) / 2) * a0 ^ (-(3 : ℝ) / 2) *
          ((Real.pi ^ 2 / a0 ^ 2 * m ^ 4 + 3 / (2 * a0) * m ^ 2) * Real.exp (-βb * m ^ 2)) by ring]
    · intro u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      have hs := (summable_c_term (by positivity : 0 < Real.pi ^ 2 / u)).mul_left
        (4 * Real.pi ^ ((5 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2))
      exact hs.congr fun j => by
        dsimp only [f]
        have harg : -(Real.pi ^ 2 / u) * ((j + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / u := by ring
        rw [harg]; ring
    · have hs := (summable_c_deriv_term hA).mul_left (4 * Real.pi ^ ((5 : ℝ) / 2) * A ^ (-(3 : ℝ) / 2))
      exact hs.congr fun j => by
        dsimp only [f']
        have harg : -(Real.pi ^ 2 / A) * ((j + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / A := by ring
        have harg2 : Real.pi ^ 2 / A * ((j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / A := by ring
        rw [harg, harg2]; ring
  rw [hcd_eq]
  exact hderiv_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hAx) hc_eq)

/-- `c_deriv` is continuous on `(0, ∞)`. -/
theorem continuousOn_c_deriv : ContinuousOn c_deriv (Set.Ioi 0) := by
  intro A hA
  have hA0 : 0 < A := hA
  set a0 := A / 2
  set b0 := 2 * A
  have ha0 : 0 < a0 := by positivity
  have hAx : A ∈ Set.Ioo a0 b0 := ⟨by dsimp [a0]; linarith, by dsimp [b0]; linarith⟩
  let f' : ℕ → ℝ → ℝ := fun j u =>
    4 * Real.pi ^ ((5 : ℝ) / 2) * ((j + 1 : ℕ) : ℝ) ^ 2 *
      (u ^ (-(3 : ℝ) / 2) * ((Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / u - 3 / 2) / u) *
        Real.exp (-(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / u))
  set βb := Real.pi ^ 2 / b0
  have hβb : 0 < βb := by positivity
  let M : ℕ → ℝ := fun j =>
    4 * Real.pi ^ ((5 : ℝ) / 2) * a0 ^ (-(3 : ℝ) / 2) *
      (((Real.pi ^ 2 / a0 ^ 2) * ((j + 1 : ℕ) : ℝ) ^ 4 + (3 / (2 * a0)) * ((j + 1 : ℕ) : ℝ) ^ 2) *
        Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2))
  have hM_sum : Summable M := by
    have h4 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
      have h2 := summable_c_term (by linarith : 0 < βb / 2)
      refine (h2.mul_left (2 / βb)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have hsplit : Real.exp (-βb * m ^ 2) = Real.exp (-(βb / 2) * m ^ 2) * Real.exp (-(βb / 2) * m ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hq := pow_mul_exp_neg_le (by linarith : 0 < βb / 2) (sq_nonneg m) 1
      simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hq
      have hq' : m ^ 2 * Real.exp (-(βb / 2) * m ^ 2) ≤ 2 / βb := by
        have : 1 / (βb / 2) = 2 / βb := by field_simp [hβb.ne']
        linarith
      calc m ^ 4 * (Real.exp (-(βb / 2) * m ^ 2) * Real.exp (-(βb / 2) * m ^ 2))
          = (m ^ 2 * Real.exp (-(βb / 2) * m ^ 2)) * (m ^ 2 * Real.exp (-(βb / 2) * m ^ 2)) := by ring
        _ ≤ (2 / βb) * (m ^ 2 * Real.exp (-(βb / 2) * m ^ 2)) :=
            mul_le_mul_of_nonneg_right hq' (by positivity)
    have hsum_in : Summable (fun j : ℕ =>
        (Real.pi ^ 2 / a0 ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2)) +
        (3 / (2 * a0)) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-βb * ((j + 1 : ℕ) : ℝ) ^ 2))) :=
      (h4.mul_left _).add ((summable_c_term hβb).mul_left _)
    exact (hsum_in.mul_left (4 * Real.pi ^ ((5 : ℝ) / 2) * a0 ^ (-(3 : ℝ) / 2))).congr fun j => by
      dsimp only [M]; ring
  have hcont_sum : ContinuousOn (fun u => ∑' j, f' j u) (Set.Ioo a0 b0) := by
    refine continuousOn_tsum (fun j => ?_) hM_sum fun j u hu => ?_
    · intro u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      dsimp only [f']
      refine (continuousAt_const.mul (((continuousAt_id.rpow_const (Or.inl hu0.ne')).mul
        (((continuousAt_const.div continuousAt_id hu0.ne').sub continuousAt_const).div
          continuousAt_id hu0.ne')).mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.div continuousAt_id hu0.ne')))).continuousWithinAt
    · have hu0 : 0 < u := lt_trans ha0 hu.1
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      rw [Real.norm_eq_abs]
      dsimp only [f', M]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2),
        abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu0.le _), abs_of_nonneg (Real.exp_nonneg _)]
      have hpow_le : u ^ (-(3 : ℝ) / 2) ≤ a0 ^ (-(3 : ℝ) / 2) := by
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hu0.le, Real.rpow_neg ha0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _) (Real.rpow_le_rpow ha0.le hu.1.le (by norm_num))
      have hexp_le : Real.exp (-(Real.pi ^ 2 * m ^ 2) / u) ≤ Real.exp (-βb * m ^ 2) := by
        apply Real.exp_le_exp.mpr
        dsimp [βb]
        have h1 : Real.pi ^ 2 * m ^ 2 / b0 ≤ Real.pi ^ 2 * m ^ 2 / u :=
          div_le_div_of_nonneg_left (by positivity) hu0 hu.2.le
        linarith [show -(Real.pi ^ 2 / b0) * m ^ 2 = -(Real.pi ^ 2 * m ^ 2 / b0) by ring,
          show -(Real.pi ^ 2 * m ^ 2) / u = -(Real.pi ^ 2 * m ^ 2 / u) by ring]
      have hmid_le : |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u| ≤
          Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0) := by
        rw [abs_div, abs_of_pos hu0]
        have h1 : |Real.pi ^ 2 * m ^ 2 / u - 3 / 2| ≤ Real.pi ^ 2 * m ^ 2 / u + 3 / 2 := by
          rw [abs_le]; constructor <;> linarith [show 0 ≤ Real.pi ^ 2 * m ^ 2 / u by positivity]
        have h2 : (Real.pi ^ 2 * m ^ 2 / u + 3 / 2) / u =
            Real.pi ^ 2 / u ^ 2 * m ^ 2 + 3 / (2 * u) := by field_simp [hu0.ne']
        have h3 : Real.pi ^ 2 / u ^ 2 ≤ Real.pi ^ 2 / a0 ^ 2 :=
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha0) (by nlinarith [hu.1])
        have h4 : 3 / (2 * u) ≤ 3 / (2 * a0) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith [hu.1])
        have h5 : (|Real.pi ^ 2 * m ^ 2 / u - 3 / 2|) / u ≤ (Real.pi ^ 2 * m ^ 2 / u + 3 / 2) / u :=
          div_le_div_of_nonneg_right h1 hu0.le
        nlinarith [sq_nonneg m]
      have hStep1 : u ^ (-(3 : ℝ) / 2) * |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u| ≤
          a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0)) :=
        mul_le_mul hpow_le hmid_le (abs_nonneg _) (Real.rpow_nonneg ha0.le _)
      have hStep2 : (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
            (u ^ (-(3 : ℝ) / 2) * |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u|) *
            Real.exp (-(Real.pi ^ 2 * m ^ 2) / u) ≤
          (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
            (a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0))) *
            Real.exp (-βb * m ^ 2) := by
        have hL : (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
              (u ^ (-(3 : ℝ) / 2) * |(Real.pi ^ 2 * m ^ 2 / u - 3 / 2) / u|) ≤
            (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
              (a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0))) :=
          mul_le_mul_of_nonneg_left hStep1 (by positivity)
        exact mul_le_mul hL hexp_le (Real.exp_nonneg _) (by positivity)
      linarith [show (4 * Real.pi ^ ((5 : ℝ) / 2) * m ^ 2) *
          (a0 ^ (-(3 : ℝ) / 2) * (Real.pi ^ 2 / a0 ^ 2 * m ^ 2 + 3 / (2 * a0))) *
          Real.exp (-βb * m ^ 2) =
        4 * Real.pi ^ ((5 : ℝ) / 2) * a0 ^ (-(3 : ℝ) / 2) *
          ((Real.pi ^ 2 / a0 ^ 2 * m ^ 4 + 3 / (2 * a0) * m ^ 2) * Real.exp (-βb * m ^ 2)) by ring]
  have hcat : ContinuousAt (fun u => ∑' j, f' j u) A :=
    hcont_sum.continuousAt (isOpen_Ioo.mem_nhds hAx)
  have hev : c_deriv =ᶠ[nhds A] (fun u => ∑' j, f' j u) := by
    refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hAx) fun u hu => ?_
    have hu0 : 0 < u := lt_trans ha0 hu.1
    unfold c_deriv; dsimp only
    rw [c_prefactor_eq hu0, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp only [f']
    have harg : -(Real.pi ^ 2 / u) * ((j + 1 : ℕ) : ℝ) ^ 2 = -(Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2) / u := by ring
    have harg2 : Real.pi ^ 2 / u * ((j + 1 : ℕ) : ℝ) ^ 2 = Real.pi ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 / u := by ring
    rw [harg, harg2]; ring
  exact (hcat.congr hev.symm).continuousWithinAt

/-- Exponential vanishing bound for `c_func` and `|c_deriv|` near `0+`. -/
lemma c_func_and_deriv_bound_Ioc {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ Set.Ioc 0 A,
      c_func u ≤ C * Real.exp (-(Real.pi ^ 2) / (4 * u)) ∧
      |c_deriv u| ≤ C * Real.exp (-(Real.pi ^ 2) / (4 * u)) := by
  set βA := Real.pi ^ 2 / A
  have hβA : 0 < βA := by positivity
  -- Use `exp(-β m²) ≤ exp(-β/2) * exp(-(βA/2) m²)` for `m ≥ 1` and `u ≤ A`!
  have hsum4 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    have h2 := summable_c_term (by linarith : 0 < βA / 4)
    refine (h2.mul_left (4 / βA)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hsplit : Real.exp (-(βA / 2) * m ^ 2) = Real.exp (-(βA / 4) * m ^ 2) * Real.exp (-(βA / 4) * m ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hq := pow_mul_exp_neg_le (by linarith : 0 < βA / 4) (sq_nonneg m) 1
    simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hq
    have hq' : m ^ 2 * Real.exp (-(βA / 4) * m ^ 2) ≤ 4 / βA := by
      have : 1 / (βA / 4) = 4 / βA := by field_simp [hβA.ne']
      linarith
    calc m ^ 4 * (Real.exp (-(βA / 4) * m ^ 2) * Real.exp (-(βA / 4) * m ^ 2))
        = (m ^ 2 * Real.exp (-(βA / 4) * m ^ 2)) * (m ^ 2 * Real.exp (-(βA / 4) * m ^ 2)) := by ring
      _ ≤ (4 / βA) * (m ^ 2 * Real.exp (-(βA / 4) * m ^ 2)) :=
          mul_le_mul_of_nonneg_right hq' (by positivity)
  have hsum2 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) :=
    summable_c_term (by positivity)
  set S4 := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)
  set S2 := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)
  have hS4_nn : 0 ≤ S4 := tsum_nonneg fun _ => by positivity
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ => by positivity
  -- Bound `(1/u)^k * exp(-π²/(4u)) ≤ k! / (π²/4)^k` for `k = 2, 4`!
  set K2 := (Nat.factorial 2 : ℝ) / (Real.pi ^ 2 / 4) ^ 2
  set K4 := (Nat.factorial 4 : ℝ) / (Real.pi ^ 2 / 4) ^ 4
  set C := max 1 (4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) * (K2 * S2 + Real.pi ^ 2 * K4 * S4 + 3 / 2 * K4 * S2))
  refine ⟨C, by positivity, fun u ⟨hu0, huA⟩ => ?_⟩
  set β := Real.pi ^ 2 / u
  have hβ_ge : βA ≤ β := div_le_div_of_nonneg_left (sq_nonneg _) hu0 huA
  have hβ0 : 0 < β := lt_of_lt_of_le hβA hβ_ge
  have hexp_split : ∀ j : ℕ, Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) ≤
      Real.exp (-β / 2) * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2) := by
    intro j
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hm1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      nlinarith
    nlinarith
  have hu32_le : u ^ (-(3 : ℝ) / 2) ≤ (1 + A) * (1 / u) ^ 2 := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hu0.le]
    have h1 : (1 / u) ^ 2 = (u ^ 2)⁻¹ := by rw [one_div, inv_pow]
    rw [h1]
    have hsq : u ^ ((3 : ℝ) / 2) * (1 + A) ≥ u ^ 2 := by
      have h32 : u ^ ((3 : ℝ) / 2) * u ^ ((1 : ℝ) / 2) = u ^ 2 := by
        rw [← Real.rpow_add hu0, ← Real.rpow_natCast u 2]; norm_num
      have hrt : u ^ ((1 : ℝ) / 2) ≤ 1 + A := by
        have hle : u ≤ (1 + A) ^ 2 := by nlinarith
        have := Real.rpow_le_rpow hu0.le hle (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast (1 + A) 2, ← Real.rpow_mul (by positivity)] at this
        norm_num at this; exact this
      nlinarith [Real.rpow_pos_of_pos hu0 ((3 : ℝ) / 2)]
    have hpos32 : 0 < u ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hu0 _
    have hpos2 : 0 < u ^ 2 := sq_pos_of_pos hu0
    rw [inv_le_iff_one_le_mul₀' hpos32]
    calc (1 : ℝ) = u ^ 2 * (u ^ 2)⁻¹ := (mul_inv_cancel₀ hpos2.ne').symm
      _ ≤ (u ^ ((3 : ℝ) / 2) * (1 + A)) * (u ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr hpos2.le)
      _ = u ^ ((3 : ℝ) / 2) * ((1 + A) * (u ^ 2)⁻¹) := by ring
  have hk2 : (1 / u) ^ 2 * Real.exp (-β / 4) ≤ K2 := by
    have := pow_mul_exp_neg_le (by positivity : 0 < Real.pi ^ 2 / 4) (by positivity : 0 ≤ 1 / u) 2
    have harg : -(Real.pi ^ 2 / 4) * (1 / u) = -β / 4 := by dsimp [β]; ring
    rwa [harg] at this
  have hk4 : (1 / u) ^ 4 * Real.exp (-β / 4) ≤ K4 := by
    have := pow_mul_exp_neg_le (by positivity : 0 < Real.pi ^ 2 / 4) (by positivity : 0 ≤ 1 / u) 4
    have harg : -(Real.pi ^ 2 / 4) * (1 / u) = -β / 4 := by dsimp [β]; ring
    rwa [harg] at this
  have hβ4 : -β / 2 = -β / 4 + -(Real.pi ^ 2) / (4 * u) := by dsimp [β]; ring
  constructor
  · -- Bound `c_func u`
    unfold c_func; dsimp only
    rw [c_prefactor_eq hu0]
    have hts : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) ≤
        Real.exp (-β / 2) * S2 := by
      rw [← tsum_mul_left]
      exact (summable_c_term hβ0).tsum_le_tsum (fun j => by
        have := hexp_split j
        have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by positivity
        nlinarith) (hsum2.mul_left _)
    calc 4 * Real.pi ^ ((5 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2) *
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)
        ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * ((1 + A) * (1 / u) ^ 2) * (Real.exp (-β / 2) * S2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hu32_le (by positivity)) hts
            (tsum_nonneg fun _ => by positivity) (by positivity)
      _ = 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) *
            (((1 / u) ^ 2 * Real.exp (-β / 4)) * S2) * Real.exp (-(Real.pi ^ 2) / (4 * u)) := by
          rw [hβ4, Real.exp_add]; ring
      _ ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) * (K2 * S2) * Real.exp (-(Real.pi ^ 2) / (4 * u)) := by
          gcongr
      _ ≤ C * Real.exp (-(Real.pi ^ 2) / (4 * u)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          have h1 : 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) * (K2 * S2) ≤
              4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) * (K2 * S2 + Real.pi ^ 2 * K4 * S4 + 3 / 2 * K4 * S2) := by
            have : 0 ≤ Real.pi ^ 2 * K4 * S4 + 3 / 2 * K4 * S2 := by positivity
            nlinarith [show 0 ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) by positivity]
          exact h1.trans (le_max_right _ _)
  · -- Bound `|c_deriv u|`
    unfold c_deriv; dsimp only
    rw [c_prefactor_eq hu0, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2))]
    have hnorm : |∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / u) *
          Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)| ≤
        Real.exp (-β / 2) * ((Real.pi ^ 2 * (1 / u) ^ 2) * S4 + (3 / 2 * (1 / u)) * S2) := by
      have hdom : Summable (fun j : ℕ =>
          Real.exp (-β / 2) * ((Real.pi ^ 2 * (1 / u) ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) +
          (3 / 2 * (1 / u)) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)))) :=
        ((hsum4.mul_left _).add (hsum2.mul_left _)).mul_left _
      have hle : ∀ j : ℕ, ‖((j + 1 : ℕ) : ℝ) ^ 2 * ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / u) *
            Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)‖ ≤
          Real.exp (-β / 2) * ((Real.pi ^ 2 * (1 / u) ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) +
          (3 / 2 * (1 / u)) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2))) := by
        intro j
        set m : ℝ := ((j + 1 : ℕ) : ℝ)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg m),
          abs_of_nonneg (Real.exp_nonneg _), abs_div, abs_of_pos hu0]
        have habs : |β * m ^ 2 - 3 / 2| ≤ β * m ^ 2 + 3 / 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg m]
        have hstep1 : m ^ 2 * (|β * m ^ 2 - 3 / 2| / u) ≤
            (Real.pi ^ 2 * (1 / u) ^ 2) * m ^ 4 + (3 / 2 * (1 / u)) * m ^ 2 := by
          have : m ^ 2 * ((β * m ^ 2 + 3 / 2) / u) =
              (Real.pi ^ 2 * (1 / u) ^ 2) * m ^ 4 + (3 / 2 * (1 / u)) * m ^ 2 := by
            dsimp [β]; field_simp [hu0.ne']
          have hdiv := div_le_div_of_nonneg_right habs hu0.le
          nlinarith [sq_nonneg m]
        have hstep2 := mul_le_mul hstep1 (hexp_split j) (Real.exp_nonneg _) (by positivity)
        linarith [show ((Real.pi ^ 2 * (1 / u) ^ 2) * m ^ 4 + (3 / 2 * (1 / u)) * m ^ 2) *
            (Real.exp (-β / 2) * Real.exp (-(βA / 2) * m ^ 2)) =
          Real.exp (-β / 2) * ((Real.pi ^ 2 * (1 / u) ^ 2) * (m ^ 4 * Real.exp (-(βA / 2) * m ^ 2)) +
            (3 / 2 * (1 / u)) * (m ^ 2 * Real.exp (-(βA / 2) * m ^ 2))) by ring]
      have hts_norm := norm_tsum_le_tsum_norm (summable_c_deriv_term hu0).norm
      have hts_le := (summable_c_deriv_term hu0).norm.tsum_le_tsum hle hdom
      have hdom_eq : (∑' j : ℕ, Real.exp (-β / 2) *
            ((Real.pi ^ 2 * (1 / u) ^ 2) * (((j + 1 : ℕ) : ℝ) ^ 4 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) +
            (3 / 2 * (1 / u)) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-(βA / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)))) =
          Real.exp (-β / 2) * ((Real.pi ^ 2 * (1 / u) ^ 2) * S4 + (3 / 2 * (1 / u)) * S2) := by
        rw [tsum_mul_left, (hsum4.mul_left _).tsum_add (hsum2.mul_left _), tsum_mul_left, tsum_mul_left]
      rw [← Real.norm_eq_abs]
      exact (hts_norm.trans hts_le).trans_eq hdom_eq
    have hu1_le : (1 / u) ^ 3 * Real.exp (-β / 4) ≤ (1 + A) * K4 := by
      have : (1 / u) ^ 3 = u * (1 / u) ^ 4 := by field_simp [hu0.ne']
      rw [this]
      calc u * (1 / u) ^ 4 * Real.exp (-β / 4)
          = u * ((1 / u) ^ 4 * Real.exp (-β / 4)) := by ring
        _ ≤ (1 + A) * K4 := mul_le_mul (by linarith) hk4 (by positivity) (by positivity)
    have hmul : 4 * Real.pi ^ ((5 : ℝ) / 2) * u ^ (-(3 : ℝ) / 2) *
          |∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ 2 * ((β * ((j + 1 : ℕ) : ℝ) ^ 2 - 3 / 2) / u) *
            Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)| ≤
        4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) *
          (Real.pi ^ 2 * ((1 / u) ^ 4 * Real.exp (-β / 4)) * S4 +
            3 / 2 * ((1 / u) ^ 3 * Real.exp (-β / 4)) * S2) *
          Real.exp (-(Real.pi ^ 2) / (4 * u)) := by
      have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hu32_le (by positivity : 0 ≤ 4 * Real.pi ^ ((5 : ℝ) / 2))) hnorm
        (abs_nonneg _) (by positivity)
      rw [hβ4, Real.exp_add] at h1
      linarith [show 4 * Real.pi ^ ((5 : ℝ) / 2) * ((1 + A) * (1 / u) ^ 2) *
            (Real.exp (-β / 4) * Real.exp (-(Real.pi ^ 2) / (4 * u)) *
              (Real.pi ^ 2 * (1 / u) ^ 2 * S4 + 3 / 2 * (1 / u) * S2)) =
          4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) *
            (Real.pi ^ 2 * ((1 / u) ^ 4 * Real.exp (-β / 4)) * S4 +
              3 / 2 * ((1 / u) ^ 3 * Real.exp (-β / 4)) * S2) *
            Real.exp (-(Real.pi ^ 2) / (4 * u)) by ring]
    have hK2_le_K4 : K2 ≤ K4 := by
      dsimp only [K2, K4]
      have hpi : Real.pi < 315 / 100 := by linarith [Real.pi_lt_d2]
      have hpi0 : 0 < Real.pi ^ 2 / 4 := by positivity
      have hpi2 : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, hpi]
      have hsq : (Real.pi ^ 2 / 4) ^ 2 < 12 := by nlinarith [hpi2, sq_nonneg Real.pi]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num [Nat.factorial]
      have hpow4 : (Real.pi ^ 2 / 4) ^ 4 = ((Real.pi ^ 2 / 4) ^ 2) ^ 2 := by ring
      rw [hpow4]
      nlinarith [sq_nonneg (Real.pi ^ 2 / 4)]
    have h1u3_max : (1 / u) ^ 3 * Real.exp (-β / 4) ≤ K4 := by
      rcases le_total (1 / u) 1 with hle1 | hge1
      · have hle2 : (1 / u) ^ 3 ≤ (1 / u) ^ 2 := by nlinarith [show 0 ≤ 1 / u by positivity]
        exact (mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _)).trans (hk2.trans hK2_le_K4)
      · have hle4 : (1 / u) ^ 3 ≤ (1 / u) ^ 4 := by
          have h1u3_nn : 0 ≤ (1 / u) ^ 3 := by positivity
          calc (1 / u) ^ 3 = (1 / u) ^ 3 * 1 := (mul_one _).symm
            _ ≤ (1 / u) ^ 3 * (1 / u) := mul_le_mul_of_nonneg_left hge1 h1u3_nn
            _ = (1 / u) ^ 4 := by ring
        exact (mul_le_mul_of_nonneg_right hle4 (Real.exp_nonneg _)).trans hk4
    have hfinal : 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) *
          (Real.pi ^ 2 * ((1 / u) ^ 4 * Real.exp (-β / 4)) * S4 +
            3 / 2 * ((1 / u) ^ 3 * Real.exp (-β / 4)) * S2) ≤ C := by
      have h1 : 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) *
            (Real.pi ^ 2 * ((1 / u) ^ 4 * Real.exp (-β / 4)) * S4 +
              3 / 2 * ((1 / u) ^ 3 * Real.exp (-β / 4)) * S2) ≤
          4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) *
            (Real.pi ^ 2 * K4 * S4 + 3 / 2 * K4 * S2) := by
        gcongr
      have h2 : 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) * (Real.pi ^ 2 * K4 * S4 + 3 / 2 * K4 * S2) ≤
          4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) * (K2 * S2 + Real.pi ^ 2 * K4 * S4 + 3 / 2 * K4 * S2) := by
        have : 0 ≤ K2 * S2 := by positivity
        nlinarith [show 0 ≤ 4 * Real.pi ^ ((5 : ℝ) / 2) * (1 + A) by positivity]
      exact (h1.trans h2).trans (le_max_right _ _)
    exact hmul.trans (mul_le_mul_of_nonneg_right hfinal (Real.exp_nonneg _))

lemma c_func_tendsto_zero : Tendsto c_func (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  obtain ⟨C, hC, hbound⟩ := c_func_and_deriv_bound_Ioc (A := 1) zero_lt_one
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun u : ℝ => C * Real.exp (-(Real.pi ^ 2) / (4 * u))) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) by
      have hinv : Tendsto (fun u : ℝ => (4 * u)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have h4 : Tendsto (fun u : ℝ => 4 * u) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using ((continuous_const_mul (4 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos (by norm_num) hu
        exact tendsto_inv_nhdsGT_zero.comp h4
      have hneg : Tendsto (fun u : ℝ => -(Real.pi ^ 2) / (4 * u)) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
        have := Filter.tendsto_neg_atTop_atBot.comp
          (Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.pi ^ 2) hinv)
        refine this.congr fun u => by dsimp only [Function.comp_apply]; ring
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul C)
    ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact (c_func_pos hu).le
  · filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with u ⟨hu0, hu1⟩
    exact (hbound u ⟨hu0, le_of_lt hu1⟩).1

lemma intervalIntegrable_exp_mul_c_deriv {A : ℝ} (hA : 0 < A) (x : ℝ) :
    IntervalIntegrable (fun u => Real.exp (-(A - u) * x ^ 2) * c_deriv u) volume 0 A := by
  obtain ⟨C, hC, hbound⟩ := c_func_and_deriv_bound_Ioc hA
  refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun u => Real.exp (-(A - u) * x ^ 2) * c_deriv u)
        (volume.restrict (Set.Ioc 0 A)) := by
      have hcont : ContinuousOn (fun u => Real.exp (-(A - u) * x ^ 2) * c_deriv u) (Set.Ioc 0 A) :=
        (by fun_prop : Continuous (fun u => Real.exp (-(A - u) * x ^ 2))).continuousOn.mul
          (continuousOn_c_deriv.mono fun u hu => hu.1)
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    rwa [Set.uIoc_of_le hA.le]
  · rw [Set.uIoc_of_le hA.le]
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-(A - u) * x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hu.2, sq_nonneg x])
    have hexp2 : Real.exp (-(Real.pi ^ 2) / (4 * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi]) (by linarith [hu.1]))
    calc Real.exp (-(A - u) * x ^ 2) * |c_deriv u|
        ≤ 1 * (C * Real.exp (-(Real.pi ^ 2) / (4 * u))) :=
          mul_le_mul hexp1 (hbound u hu).2 (abs_nonneg _) zero_le_one
      _ ≤ C := by nlinarith

lemma intervalIntegrable_c_deriv {A : ℝ} (hA : 0 < A) :
    IntervalIntegrable c_deriv volume 0 A := by
  simpa using intervalIntegrable_exp_mul_c_deriv hA 0

/-- Exact FTC identity `∫_0^A c'(u) du = c(A)`. -/
theorem integral_c_deriv_eq_c_func {A : ℝ} (hA : 0 < A) :
    ∫ u in (0 : ℝ)..A, c_deriv u = c_func A := by
  have hint := intervalIntegrable_c_deriv hA
  have hlim_int : Tendsto (fun ε : ℝ => ∫ u in ε..A, c_deriv u) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ u in (0 : ℝ)..A, c_deriv u)) := by
    have hcont : ContinuousOn (fun ε => ∫ u in ε..A, c_deriv u) (Set.Icc 0 A) := by
      have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..ε, c_deriv u) (Set.uIcc 0 A) :=
        intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hint Set.left_mem_uIcc
      have h2 : ∀ ε ∈ Set.Icc 0 A, ∫ u in ε..A, c_deriv u =
          (∫ u in (0 : ℝ)..A, c_deriv u) - ∫ u in (0 : ℝ)..ε, c_deriv u := by
        intro ε hε
        have h0ε : IntervalIntegrable c_deriv volume 0 ε :=
          hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1 hε.2))
        have hεA : IntervalIntegrable c_deriv volume ε A :=
          hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1 hε.2))
        linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hεA]
      exact (continuousOn_const.sub (by simpa [Set.uIcc_of_le hA.le] using h1)).congr h2
    have h0 : (0 : ℝ) ∈ Set.Icc 0 A := ⟨le_rfl, hA.le⟩
    have hnhds : Set.Icc 0 A ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA)))
        fun u ⟨hu0, huA⟩ => ⟨hu0.le, huA.le⟩
    exact (hcont 0 h0).mono_left (nhdsWithin_mono 0 fun u hu => hu) |>.mono_left
      (by rw [nhdsWithin_le_iff]; exact hnhds)
  have hlim_sub : Tendsto (fun ε : ℝ => c_func A - c_func ε) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (c_func A - 0)) := tendsto_const_nhds.sub c_func_tendsto_zero
  rw [sub_zero] at hlim_sub
  have hev : (fun ε : ℝ => ∫ u in ε..A, c_deriv u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
      (fun ε : ℝ => c_func A - c_func ε) := by
    filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA))] with ε ⟨hε0, hεA⟩
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_) ?_
    · rw [Set.uIcc_of_le hεA.le] at hu
      exact hasDerivAt_c_func (lt_of_lt_of_le hε0 hu.1)
    · exact hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le))
  exact tendsto_nhds_unique hlim_int (hlim_sub.congr' hev.symm)

/-- Equation (8): lower bound on the integral in `R_A(x)` for all `0 < A ≤ 5.2` and all `x : ℝ`. -/
theorem R_func_integral_lower_8 {A : ℝ} (hA0 : 0 < A) (hA52 : A ≤ 52 / 10) (x : ℝ) :
    let β := Real.pi ^ 2 / A
    c_func A * max (1 / (1 + A * x ^ 2 / (β - 3 / 2))) (Real.exp (-A * x ^ 2 / β)) ≤
      ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u := by
  intro β
  have hpi : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hβ_gt : (3 / 2 : ℝ) < β := by dsimp [β]; rw [lt_div_iff₀ hA0]; nlinarith
  have hβ0 : 0 < β := by linarith
  have hint := intervalIntegrable_exp_mul_c_deriv hA0 x
  have hint_c : IntervalIntegrable c_func volume 0 A := by
    obtain ⟨C, _, hbound⟩ := c_func_and_deriv_bound_Ioc hA0
    refine (intervalIntegrable_const (c := C)).mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le hA0.le]
      have hcont : ContinuousOn c_func (Set.Ioc 0 A) :=
        fun u hu => (hasDerivAt_c_func hu.1).continuousAt.continuousWithinAt
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · rw [Set.uIoc_of_le hA0.le]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (c_func_pos hu.1).le]
      have hexp1 : Real.exp (-(Real.pi ^ 2) / (4 * u)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi]) (by linarith [hu.1]))
      have hC0 : 0 ≤ C := by linarith [c_func_pos hu.1, (hbound u hu).1, Real.exp_pos (-(Real.pi ^ 2) / (4 * u))]
      exact (hbound u hu).1.trans (by nlinarith)
  rw [mul_max_of_nonneg _ _ (c_func_pos hA0).le]
  refine max_le ?_ ?_
  · -- Branch 1: FTC on `F(u) = exp(-(A - u) x²) * c_func u`
    set K := (β - 3 / 2) / A
    have hK : 0 < K := div_pos (by linarith) hA0
    have h1xK : 0 < 1 + x ^ 2 / K := by positivity
    have h1xK_eq : 1 + x ^ 2 / K = 1 + A * x ^ 2 / (β - 3 / 2) := by
      dsimp [K]; field_simp [hA0.ne', (show β - 3 / 2 ≠ 0 by linarith)]
    suffices h : c_func A ≤ (1 + x ^ 2 / K) * ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u by
      rw [← h1xK_eq, mul_one_div, div_le_iff₀ h1xK]; linarith
    have hstep : ∀ ε ∈ Set.Ioo 0 A,
        c_func A - Real.exp (-(A - ε) * x ^ 2) * c_func ε ≤
          (1 + x ^ 2 / K) * ∫ u in ε..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u := by
      intro ε ⟨hε0, hεA⟩
      let F : ℝ → ℝ := fun u => Real.exp (-(A - u) * x ^ 2) * c_func u
      let F' : ℝ → ℝ := fun u =>
        (x ^ 2 * Real.exp (-(A - u) * x ^ 2)) * c_func u + Real.exp (-(A - u) * x ^ 2) * c_deriv u
      have hFderiv : ∀ u ∈ Set.uIcc ε A, HasDerivAt F (F' u) u := by
        intro u hu
        rw [Set.uIcc_of_le hεA.le] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
        have he : HasDerivAt (fun t => Real.exp (-(A - t) * x ^ 2)) (x ^ 2 * Real.exp (-(A - u) * x ^ 2)) u := by
          have hlin : HasDerivAt (fun t : ℝ => -(A - t) * x ^ 2) (x ^ 2) u :=
            hasDerivAt_of_eq (((hasDerivAt_const u A).sub (hasDerivAt_id u)).neg.mul_const (x ^ 2)) (by ring)
          exact hasDerivAt_of_eq hlin.exp (by ring)
        exact he.mul (hasDerivAt_c_func hu0)
      have hF'int : IntervalIntegrable F' volume ε A := by
        have hcont : ContinuousOn F' (Set.Icc ε A) := by
          refine ContinuousOn.add ?_ ?_
          · exact ((by fun_prop : Continuous (fun u => x ^ 2 * Real.exp (-(A - u) * x ^ 2))).continuousOn).mul
              (fun u hu => (hasDerivAt_c_func (lt_of_lt_of_le hε0 hu.1)).continuousAt.continuousWithinAt)
          · exact ((by fun_prop : Continuous (fun u => Real.exp (-(A - u) * x ^ 2))).continuousOn).mul
              (continuousOn_c_deriv.mono fun u hu => lt_of_lt_of_le hε0 hu.1)
        exact hcont.intervalIntegrable_of_Icc hεA.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hFderiv hF'int
      have hFA : F A = c_func A := by dsimp [F]; simp
      rw [hFA] at hftc
      rw [← hftc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hεA.le hF'int
        ((hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le))).const_mul _) fun u hu => ?_
      have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
      have hratio := c_deriv_ge_ratio hu0 (le_trans hu.2 hA52)
      have hK_le : K ≤ (Real.pi ^ 2 / u - 3 / 2) / u := by
        dsimp [K, β]
        have h1 : Real.pi ^ 2 / A ≤ Real.pi ^ 2 / u := div_le_div_of_nonneg_left (sq_nonneg _) hu0 hu.2
        exact div_le_div₀ (by linarith) (by linarith) hu0 hu.2
      have hKc : K * c_func u ≤ c_deriv u :=
        (mul_le_mul_of_nonneg_right hK_le (c_func_pos hu0).le).trans hratio
      have hc_le : c_func u ≤ c_deriv u / K := (le_div_iff₀ hK).mpr (by linarith)
      dsimp only [F']
      have hmul := mul_le_mul_of_nonneg_left hc_le (by positivity : 0 ≤ x ^ 2 * Real.exp (-(A - u) * x ^ 2))
      have hrew : (1 + x ^ 2 / K) * (Real.exp (-(A - u) * x ^ 2) * c_deriv u) =
          x ^ 2 * Real.exp (-(A - u) * x ^ 2) * (c_deriv u / K) + Real.exp (-(A - u) * x ^ 2) * c_deriv u := by
        field_simp [hK.ne']; ring
      linarith
    have hlimL : Tendsto (fun ε : ℝ => c_func A - Real.exp (-(A - ε) * x ^ 2) * c_func ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (c_func A)) := by
      have he : Tendsto (fun ε : ℝ => Real.exp (-(A - ε) * x ^ 2)) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.exp (-A * x ^ 2))) := by
        simpa using ((by fun_prop : Continuous (fun ε : ℝ => Real.exp (-(A - ε) * x ^ 2))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using tendsto_const_nhds.sub (he.mul c_func_tendsto_zero)
    have hlimR : Tendsto (fun ε : ℝ => (1 + x ^ 2 / K) * ∫ u in ε..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 + x ^ 2 / K) * ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u)) := by
      have hcont : ContinuousOn (fun ε => ∫ u in ε..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u) (Set.Icc 0 A) := by
        have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..ε, Real.exp (-(A - u) * x ^ 2) * c_deriv u) (Set.uIcc 0 A) :=
          intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hint Set.left_mem_uIcc
        have h2 : ∀ ε ∈ Set.Icc 0 A, ∫ u in ε..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u =
            (∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u) -
              ∫ u in (0 : ℝ)..ε, Real.exp (-(A - u) * x ^ 2) * c_deriv u := by
          intro ε hε
          have h0ε := hint.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1 hε.2))
          have hεA := hint.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1 hε.2))
          linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hεA]
        exact (continuousOn_const.sub (by simpa [Set.uIcc_of_le hA0.le] using h1)).congr h2
      have hnhds : Set.Icc 0 A ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0)))
          fun u ⟨hu0, huA⟩ => ⟨hu0.le, huA.le⟩
      have h0 := (hcont 0 ⟨le_rfl, hA0.le⟩).mono_left (by rw [nhdsWithin_le_iff]; exact hnhds)
      exact h0.const_mul _
    exact le_of_tendsto_of_tendsto hlimL hlimR
      (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0)))
        fun ε hε => hstep ε hε)
  · -- Branch 2: `exp(t) ≥ exp(t₀) (1 + t - t₀)` + FTC on `(A - u) c(u)` + FTC on `(u² / π²) c(u)`!
    -- Step 2a: `∫_0^A c_func u du ≤ (A / β) * c_func A` via `d/du [(u²/π²) c(u)] ≥ c(u)`!
    have hmean_c : ∫ u in (0 : ℝ)..A, c_func u ≤ (A / β) * c_func A := by
      have hstep : ∀ ε ∈ Set.Ioo 0 A,
          ∫ u in ε..A, c_func u ≤ (A ^ 2 / Real.pi ^ 2) * c_func A - (ε ^ 2 / Real.pi ^ 2) * c_func ε := by
        intro ε ⟨hε0, hεA⟩
        let G : ℝ → ℝ := fun u => (u ^ 2 / Real.pi ^ 2) * c_func u
        let G' : ℝ → ℝ := fun u => (2 * u / Real.pi ^ 2) * c_func u + (u ^ 2 / Real.pi ^ 2) * c_deriv u
        have hGderiv : ∀ u ∈ Set.uIcc ε A, HasDerivAt G (G' u) u := by
          intro u hu
          rw [Set.uIcc_of_le hεA.le] at hu
          have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / Real.pi ^ 2) (2 * u / Real.pi ^ 2) u :=
            hasDerivAt_of_eq ((hasDerivAt_sq' u).div_const (Real.pi ^ 2)) (by ring)
          exact h1.mul (hasDerivAt_c_func (lt_of_lt_of_le hε0 hu.1))
        have hG'int : IntervalIntegrable G' volume ε A := by
          have hc_cont : ContinuousOn c_func (Set.Icc ε A) :=
            fun u hu => (hasDerivAt_c_func (lt_of_lt_of_le hε0 hu.1)).continuousAt.continuousWithinAt
          have hcont : ContinuousOn G' (Set.Icc ε A) :=
            (((by fun_prop : Continuous (fun u => 2 * u / Real.pi ^ 2)).continuousOn).mul hc_cont).add
              (((by fun_prop : Continuous (fun u => u ^ 2 / Real.pi ^ 2)).continuousOn).mul
                (continuousOn_c_deriv.mono fun u hu => lt_of_lt_of_le hε0 hu.1))
          exact hcont.intervalIntegrable_of_Icc hεA.le
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hGderiv hG'int]
        refine intervalIntegral.integral_mono_on hεA.le
          (hint_c.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le))) hG'int fun u hu => ?_
        have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
        have hratio := c_deriv_ge_ratio hu0 (le_trans hu.2 hA52)
        have hmul := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ u ^ 2 / Real.pi ^ 2)
        have hsimp : (u ^ 2 / Real.pi ^ 2) * ((Real.pi ^ 2 / u - 3 / 2) / u * c_func u) =
            (1 - (3 / 2) * u / Real.pi ^ 2) * c_func u := by
          field_simp [hu0.ne', Real.pi_ne_zero]
        have hpos_extra : 0 ≤ (u / (2 * Real.pi ^ 2)) * c_func u :=
          mul_nonneg (by positivity) (c_func_pos hu0).le
        have hid : 2 * u / Real.pi ^ 2 * c_func u + (1 - (3 / 2) * u / Real.pi ^ 2) * c_func u =
            c_func u + (u / (2 * Real.pi ^ 2)) * c_func u := by ring
        dsimp only [G']; linarith
      have hAβ : A ^ 2 / Real.pi ^ 2 = A / β := by dsimp [β]; field_simp [hA0.ne', Real.pi_ne_zero]
      rw [← hAβ]
      have hlimL : Tendsto (fun ε : ℝ => ∫ u in ε..A, c_func u) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ u in (0 : ℝ)..A, c_func u)) := by
        have hcont : ContinuousOn (fun ε => ∫ u in ε..A, c_func u) (Set.Icc 0 A) := by
          have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..ε, c_func u) (Set.uIcc 0 A) :=
            intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hint_c Set.left_mem_uIcc
          have h2 : ∀ ε ∈ Set.Icc 0 A, ∫ u in ε..A, c_func u =
              (∫ u in (0 : ℝ)..A, c_func u) - ∫ u in (0 : ℝ)..ε, c_func u := by
            intro ε hε
            have h0ε := hint_c.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1 hε.2))
            have hεA := hint_c.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1 hε.2))
            linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hεA]
          exact (continuousOn_const.sub (by simpa [Set.uIcc_of_le hA0.le] using h1)).congr h2
        have hnhds : Set.Icc 0 A ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0)))
            fun u ⟨hu0, huA⟩ => ⟨hu0.le, huA.le⟩
        exact (hcont 0 ⟨le_rfl, hA0.le⟩).mono_left (by rw [nhdsWithin_le_iff]; exact hnhds)
      have hlimR : Tendsto (fun ε : ℝ => (A ^ 2 / Real.pi ^ 2) * c_func A - (ε ^ 2 / Real.pi ^ 2) * c_func ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((A ^ 2 / Real.pi ^ 2) * c_func A)) := by
        have hε2 : Tendsto (fun ε : ℝ => ε ^ 2 / Real.pi ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using ((by fun_prop : Continuous (fun ε : ℝ => ε ^ 2 / Real.pi ^ 2)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            nhdsWithin_le_nhds
        simpa using tendsto_const_nhds.sub (hε2.mul c_func_tendsto_zero)
      exact le_of_tendsto_of_tendsto hlimL hlimR
        (Filter.eventually_of_mem (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0)))
          fun ε hε => hstep ε hε)
    -- Step 2b: `∫_0^A (A - u) c'(u) du = ∫_0^A c(u) du` via FTC on `(A - u) c(u)`
    have hint_Au : IntervalIntegrable (fun u => (A - u) * c_deriv u) volume 0 A := by
      have hcont : ContinuousOn (fun u => A - u) (Set.uIcc 0 A) := by fun_prop
      exact (intervalIntegrable_c_deriv hA0).continuousOn_mul hcont
    have hIBP : ∫ u in (0 : ℝ)..A, (A - u) * c_deriv u = ∫ u in (0 : ℝ)..A, c_func u := by
      have hev : (fun ε : ℝ => ∫ u in ε..A, (A - u) * c_deriv u) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
          (fun ε : ℝ => (∫ u in ε..A, c_func u) - (A - ε) * c_func ε) := by
        filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0))] with ε ⟨hε0, hεA⟩
        have hHderiv : ∀ u ∈ Set.uIcc ε A,
            HasDerivAt (fun t => (A - t) * c_func t) (-c_func u + (A - u) * c_deriv u) u := by
          intro u hu
          rw [Set.uIcc_of_le hεA.le] at hu
          have hlin : HasDerivAt (fun t : ℝ => A - t) (-1) u :=
            hasDerivAt_of_eq ((hasDerivAt_const u A).sub (hasDerivAt_id u)) (by ring)
          exact hasDerivAt_of_eq (hlin.mul (hasDerivAt_c_func (lt_of_lt_of_le hε0 hu.1))) (by ring)
        have hHint : IntervalIntegrable (fun u => -c_func u + (A - u) * c_deriv u) volume ε A :=
          (hint_c.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le))).neg.add
            (hint_Au.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le)))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hHderiv hHint
        simp only [sub_self, zero_mul, zero_sub] at hftc
        have hadd := intervalIntegral.integral_add
          (hint_c.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le))).neg
          (hint_Au.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le)))
        simp only [Pi.neg_apply] at hadd
        have hneg : ∫ u in ε..A, -c_func u = -∫ u in ε..A, c_func u := intervalIntegral.integral_neg
        linarith
      have hlim1 : Tendsto (fun ε : ℝ => ∫ u in ε..A, (A - u) * c_deriv u) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (∫ u in (0 : ℝ)..A, (A - u) * c_deriv u)) := by
        have hcont : ContinuousOn (fun ε => ∫ u in ε..A, (A - u) * c_deriv u) (Set.Icc 0 A) := by
          have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..ε, (A - u) * c_deriv u) (Set.uIcc 0 A) :=
            intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hint_Au Set.left_mem_uIcc
          have h2 : ∀ ε ∈ Set.Icc 0 A, ∫ u in ε..A, (A - u) * c_deriv u =
              (∫ u in (0 : ℝ)..A, (A - u) * c_deriv u) - ∫ u in (0 : ℝ)..ε, (A - u) * c_deriv u := by
            intro ε hε
            have h0ε := hint_Au.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1 hε.2))
            have hεA := hint_Au.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1 hε.2))
            linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hεA]
          exact (continuousOn_const.sub (by simpa [Set.uIcc_of_le hA0.le] using h1)).congr h2
        have hnhds : Set.Icc 0 A ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0)))
            fun u ⟨hu0, huA⟩ => ⟨hu0.le, huA.le⟩
        exact (hcont 0 ⟨le_rfl, hA0.le⟩).mono_left (by rw [nhdsWithin_le_iff]; exact hnhds)
      have hlim2 : Tendsto (fun ε : ℝ => (∫ u in ε..A, c_func u) - (A - ε) * c_func ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (∫ u in (0 : ℝ)..A, c_func u)) := by
        have hcont : ContinuousOn (fun ε => ∫ u in ε..A, c_func u) (Set.Icc 0 A) := by
          have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..ε, c_func u) (Set.uIcc 0 A) :=
            intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hint_c Set.left_mem_uIcc
          have h2 : ∀ ε ∈ Set.Icc 0 A, ∫ u in ε..A, c_func u =
              (∫ u in (0 : ℝ)..A, c_func u) - ∫ u in (0 : ℝ)..ε, c_func u := by
            intro ε hε
            have h0ε := hint_c.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1 hε.2))
            have hεA := hint_c.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1 hε.2))
            linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hεA]
          exact (continuousOn_const.sub (by simpa [Set.uIcc_of_le hA0.le] using h1)).congr h2
        have hnhds : Set.Icc 0 A ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
          Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA0)))
            fun u ⟨hu0, huA⟩ => ⟨hu0.le, huA.le⟩
        have hc0 := (hcont 0 ⟨le_rfl, hA0.le⟩).mono_left (by rw [nhdsWithin_le_iff]; exact hnhds)
        have hlin : Tendsto (fun ε : ℝ => A - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds A) := by
          simpa using ((by fun_prop : Continuous (fun ε : ℝ => A - ε)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        simpa using hc0.sub (hlin.mul c_func_tendsto_zero)
      exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)
    -- Step 2c: Tangent line `exp(-(A-u)x²) ≥ exp(-Ax²/β) * (1 + Ax²/β - (A-u)x²)`!
    have htan_int : IntervalIntegrable
        (fun u => Real.exp (-A * x ^ 2 / β) * ((1 + A * x ^ 2 / β) * c_deriv u - x ^ 2 * ((A - u) * c_deriv u)))
        volume 0 A :=
      (((intervalIntegrable_c_deriv hA0).const_mul _).sub (hint_Au.const_mul _)).const_mul _
    have hmono : ∫ u in (0 : ℝ)..A,
          Real.exp (-A * x ^ 2 / β) * ((1 + A * x ^ 2 / β) * c_deriv u - x ^ 2 * ((A - u) * c_deriv u)) ≤
        ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u := by
      refine intervalIntegral.integral_mono_ae_restrict hA0.le htan_int hint ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu => ?_)
      have hcd_nn : 0 ≤ c_deriv u := (c_deriv_pos hu.1 (le_trans hu.2 hA52)).le
      have hexp_tan : Real.exp (-A * x ^ 2 / β) * (1 + A * x ^ 2 / β - (A - u) * x ^ 2) ≤
          Real.exp (-(A - u) * x ^ 2) := by
        have h1 := Real.add_one_le_exp (A * x ^ 2 / β - (A - u) * x ^ 2)
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-A * x ^ 2 / β))
        rw [← Real.exp_add] at h2
        have harg : -A * x ^ 2 / β + (A * x ^ 2 / β - (A - u) * x ^ 2) = -(A - u) * x ^ 2 := by ring
        rw [harg] at h2; linarith
      have hmul := mul_le_mul_of_nonneg_right hexp_tan hcd_nn
      linarith [show Real.exp (-A * x ^ 2 / β) * (1 + A * x ^ 2 / β - (A - u) * x ^ 2) * c_deriv u =
        Real.exp (-A * x ^ 2 / β) * ((1 + A * x ^ 2 / β) * c_deriv u - x ^ 2 * ((A - u) * c_deriv u)) by ring]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((intervalIntegrable_c_deriv hA0).const_mul _) (hint_Au.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_c_deriv_eq_c_func hA0, hIBP] at hmono
    have hcalc : c_func A * Real.exp (-A * x ^ 2 / β) ≤
        Real.exp (-A * x ^ 2 / β) * ((1 + A * x ^ 2 / β) * c_func A - x ^ 2 * ∫ u in (0 : ℝ)..A, c_func u) := by
      have h1 : x ^ 2 * ∫ u in (0 : ℝ)..A, c_func u ≤ (A * x ^ 2 / β) * c_func A := by
        have := mul_le_mul_of_nonneg_left hmean_c (sq_nonneg x)
        linarith [show x ^ 2 * (A / β * c_func A) = A * x ^ 2 / β * c_func A by ring]
      nlinarith [Real.exp_pos (-A * x ^ 2 / β)]
    exact hcalc.trans hmono

/-- Quartic decay `|R_A(x)| ≤ C / (1 + |x|)⁴` for any `A > 0`. -/
theorem R_func_decay_x4 {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |R_func A x| ≤ C / (1 + |x|) ^ 4 := by
  obtain ⟨M, hM, hbound⟩ := c_func_and_deriv_bound_Ioc hA
  set C := max (16 * (M * A)) (16 * M / Real.pi ^ 2) + 1
  refine ⟨C, by positivity, fun x => ?_⟩
  have hM_int : ∀ u ∈ Set.Ioc 0 A, |Real.exp (-(A - u) * x ^ 2) * c_deriv u| ≤
      M * Real.exp (-(A - u) * x ^ 2) := by
    intro u hu
    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    have hexp1 : Real.exp (-(Real.pi ^ 2) / (4 * u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi]) (by linarith [hu.1]))
    have hcdM : |c_deriv u| ≤ M := (hbound u hu).2.trans (show M * Real.exp (-(Real.pi ^ 2) / (4 * u)) ≤ M by nlinarith)
    exact (mul_le_mul_of_nonneg_left hcdM (Real.exp_nonneg _)).trans_eq (mul_comm _ _)
  have hint_norm : |∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u| ≤
      M * ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) := by
    have h1 : |∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u| ≤
        ∫ u in (0 : ℝ)..A, |Real.exp (-(A - u) * x ^ 2) * c_deriv u| :=
      intervalIntegral.abs_integral_le_integral_abs hA.le
    have hint_e : IntervalIntegrable (fun u => M * Real.exp (-(A - u) * x ^ 2)) volume 0 A :=
      (by fun_prop : Continuous (fun u => M * Real.exp (-(A - u) * x ^ 2))).intervalIntegrable 0 A
    have h2 : ∫ u in (0 : ℝ)..A, |Real.exp (-(A - u) * x ^ 2) * c_deriv u| ≤
        ∫ u in (0 : ℝ)..A, M * Real.exp (-(A - u) * x ^ 2) := by
      refine intervalIntegral.integral_mono_ae_restrict hA.le (intervalIntegrable_exp_mul_c_deriv hA x).abs hint_e ?_
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ hM_int)
    rw [intervalIntegral.integral_const_mul] at h2
    exact h1.trans h2
  rcases le_total |x| 1 with hx1 | hx1
  · -- `|x| ≤ 1`: `(1 + |x|)⁴ ≤ 16`, `|sincPi x| ≤ 1`, `∫ exp ≤ A`
    have hsinc : sincPi x ^ 2 ≤ 1 := by
      have := abs_sincPi_le_one' x
      rw [← sq_abs]; nlinarith [abs_nonneg (sincPi x)]
    have hexp_int : ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) ≤ A := by
      calc ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2)
          ≤ ∫ _u in (0 : ℝ)..A, (1 : ℝ) :=
            intervalIntegral.integral_mono_on hA.le
              ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(A - u) * x ^ 2)).intervalIntegrable 0 A)
              intervalIntegrable_const fun u hu =>
                Real.exp_le_one_iff.mpr (by nlinarith [hu.2, sq_nonneg x])
        _ = A := by simp
    unfold R_func
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
    have h16 : (1 + |x|) ^ 4 ≤ 16 := by
      have h1 : 1 + |x| ≤ 2 := by linarith
      calc (1 + |x|) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
        _ = 16 := by norm_num
    have hR : sincPi x ^ 2 * |∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u| ≤ M * A :=
      (mul_le_mul hsinc (hint_norm.trans (mul_le_mul_of_nonneg_left hexp_int hM.le)) (abs_nonneg _) zero_le_one).trans
        (by linarith)
    have hCge : 16 * (M * A) ≤ C := le_trans (le_max_left _ _) (by dsimp [C]; linarith)
    calc sincPi x ^ 2 * |∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u| * (1 + |x|) ^ 4
        ≤ (M * A) * 16 := mul_le_mul hR h16 (by positivity) (by positivity)
      _ ≤ C := by linarith
  · -- `|x| ≥ 1`: `(1 + |x|)⁴ ≤ 16 x⁴`, `sincPi x² ≤ 1/(π² x²)`, `∫ exp ≤ 1/x²`
    have hx0 : x ≠ 0 := by intro h; subst h; norm_num at hx1
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    have hsinc : sincPi x ^ 2 ≤ 1 / (Real.pi ^ 2 * x ^ 2) := by
      unfold sincPi; rw [if_neg hx0, div_pow, mul_pow]
      exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (by positivity)
    have hexp_int : ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) ≤ 1 / x ^ 2 := by
      have hftc : ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) =
          (1 - Real.exp (-A * x ^ 2)) / x ^ 2 := by
        have hderiv : ∀ u ∈ Set.uIcc 0 A,
            HasDerivAt (fun t => Real.exp (-(A - t) * x ^ 2) / x ^ 2) (Real.exp (-(A - u) * x ^ 2)) u := by
          intro u _
          have hlin : HasDerivAt (fun t : ℝ => -(A - t) * x ^ 2) (x ^ 2) u :=
            hasDerivAt_of_eq (((hasDerivAt_const u A).sub (hasDerivAt_id u)).neg.mul_const (x ^ 2)) (by ring)
          exact hasDerivAt_of_eq (hlin.exp.div_const (x ^ 2)) (by field_simp [hx2.ne'])
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((by fun_prop : Continuous fun u : ℝ => Real.exp (-(A - u) * x ^ 2)).intervalIntegrable 0 A)
        simp only [sub_self, neg_zero, zero_mul, Real.exp_zero, sub_zero] at this
        rw [this]; ring
      rw [hftc]
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-A * x ^ 2)]) hx2.le
    unfold R_func
    rw [abs_mul, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (by positivity)]
    have h16 : (1 + |x|) ^ 4 ≤ 16 * x ^ 4 := by
      have h1 : 1 + |x| ≤ 2 * |x| := by linarith
      have h2 : (1 + |x|) ^ 4 ≤ (2 * |x|) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      have h3 : (2 * |x|) ^ 4 = 16 * x ^ 4 := by
        rw [mul_pow, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
      linarith
    have hR : sincPi x ^ 2 * |∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u| ≤
        M / (Real.pi ^ 2 * x ^ 4) := by
      have h1 := mul_le_mul hsinc (hint_norm.trans (mul_le_mul_of_nonneg_left hexp_int hM.le))
        (abs_nonneg _) (by positivity)
      linarith [show 1 / (Real.pi ^ 2 * x ^ 2) * (M * (1 / x ^ 2)) = M / (Real.pi ^ 2 * x ^ 4) by
        field_simp [Real.pi_ne_zero, hx2.ne']]
    have hCge : 16 * M / Real.pi ^ 2 ≤ C := le_trans (le_max_right _ _) (by dsimp [C]; linarith)
    calc sincPi x ^ 2 * |∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u| * (1 + |x|) ^ 4
        ≤ (M / (Real.pi ^ 2 * x ^ 4)) * (16 * x ^ 4) :=
          mul_le_mul hR h16 (by positivity) (by positivity)
      _ = 16 * M / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero, hx0]
      _ ≤ C := hCge

/-- Quartic decay `|h_A(x)| ≤ C / (1 + |x|)⁴` for any `A > 0`. -/
theorem h_func_decay_x4 {A : ℝ} (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |h_func A x| ≤ C / (1 + |x|) ^ 4 := by
  obtain ⟨CR, hCR, hR⟩ := R_func_decay_x4 hA
  set CG := 16 * (1 + (Nat.factorial 2 : ℝ) / A ^ 2)
  refine ⟨CG + CR, by positivity, fun x => ?_⟩
  have hexp : Real.exp (-A * x ^ 2) ≤ CG / (1 + |x|) ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    rcases le_total |x| 1 with hx1 | hx1
    · have h16 : (1 + |x|) ^ 4 ≤ 16 := by
        have h1 : 1 + |x| ≤ 2 := by linarith
        calc (1 + |x|) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
          _ = 16 := by norm_num
      have he1 : Real.exp (-A * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
      have hCG : 16 ≤ CG := by
        dsimp [CG]
        have hfac : 0 ≤ (Nat.factorial 2 : ℝ) / A ^ 2 := by positivity
        linarith
      nlinarith [Real.exp_pos (-A * x ^ 2)]
    · have h16 : (1 + |x|) ^ 4 ≤ 16 * x ^ 4 := by
        have h1 : 1 + |x| ≤ 2 * |x| := by linarith
        have h2 := pow_le_pow_left₀ (by positivity) h1 4
        have h3 : (2 * |x|) ^ 4 = 16 * x ^ 4 := by
          rw [mul_pow, show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
        linarith
      have hq := pow_mul_exp_neg_le hA (sq_nonneg x) 2
      have hq' : Real.exp (-A * x ^ 2) * x ^ 4 ≤ (Nat.factorial 2 : ℝ) / A ^ 2 := by
        linarith [show (x ^ 2) ^ 2 * Real.exp (-A * x ^ 2) = Real.exp (-A * x ^ 2) * x ^ 4 by ring]
      have h1 : Real.exp (-A * x ^ 2) * (1 + |x|) ^ 4 ≤ 16 * ((Nat.factorial 2 : ℝ) / A ^ 2) := by
        have := mul_le_mul_of_nonneg_left h16 (Real.exp_nonneg (-A * x ^ 2))
        linarith
      dsimp [CG]; linarith
  unfold h_func
  have habs : |Real.exp (-A * x ^ 2) - R_func A x| ≤ Real.exp (-A * x ^ 2) + |R_func A x| := by
    calc |Real.exp (-A * x ^ 2) - R_func A x|
        ≤ |Real.exp (-A * x ^ 2)| + |R_func A x| := abs_sub _ _
      _ = Real.exp (-A * x ^ 2) + |R_func A x| := by rw [abs_of_nonneg (Real.exp_nonneg _)]
  calc |Real.exp (-A * x ^ 2) - R_func A x|
      ≤ Real.exp (-A * x ^ 2) + |R_func A x| := habs
    _ ≤ CG / (1 + |x|) ^ 4 + CR / (1 + |x|) ^ 4 := add_le_add hexp (hR x)
    _ = (CG + CR) / (1 + |x|) ^ 4 := (add_div _ _ _).symm

/-! ### Heat-equation proof of Fourier inversion `h_func A x = ∫_{-1}^1 h_hat A ξ cos(2π ξ x) dξ` -/

/-- 1D dual Gaussian `g_A(w) = √(π / A) * exp(-(π² / A) * w²)`. -/
private noncomputable def dualGauss (A w : ℝ) : ℝ :=
  Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * w ^ 2)

/-- First `w`-derivative of `dualGauss A w`. -/
private noncomputable def dualGauss' (A w : ℝ) : ℝ :=
  -(2 * Real.pi ^ 2 * w / A) * dualGauss A w

/-- Second `w`-derivative of `dualGauss A w`. -/
private noncomputable def dualGauss'' (A w : ℝ) : ℝ :=
  4 * Real.pi ^ 2 * (Real.pi ^ 2 * w ^ 2 / A ^ 2 - 1 / (2 * A)) * dualGauss A w

private lemma hasDerivAt_dualGauss_w {A : ℝ} (hA : 0 < A) (w : ℝ) :
    HasDerivAt (dualGauss A) (dualGauss' A w) w := by
  unfold dualGauss dualGauss'
  have h1 : HasDerivAt (fun t : ℝ => -(Real.pi ^ 2 / A) * t ^ 2) (-(2 * Real.pi ^ 2 * w / A)) w :=
    hasDerivAt_of_eq ((hasDerivAt_sq' w).const_mul (-(Real.pi ^ 2 / A))) (by ring)
  exact hasDerivAt_of_eq (h1.exp.const_mul (Real.sqrt (Real.pi / A))) (by unfold dualGauss; ring)

private lemma hasDerivAt_dualGauss'_w {A : ℝ} (hA : 0 < A) (w : ℝ) :
    HasDerivAt (dualGauss' A) (dualGauss'' A w) w := by
  unfold dualGauss' dualGauss''
  have h1 : HasDerivAt (fun t : ℝ => -(2 * Real.pi ^ 2 * t / A)) (-(2 * Real.pi ^ 2 / A)) w :=
    hasDerivAt_of_eq ((((hasDerivAt_id w).const_mul (2 * Real.pi ^ 2)).div_const A).neg) (by ring)
  refine hasDerivAt_of_eq (h1.mul (hasDerivAt_dualGauss_w hA w)) ?_
  unfold dualGauss'; field_simp [hA.ne']; ring

private lemma hasDerivAt_dualGauss_A {A : ℝ} (hA : 0 < A) (w : ℝ) :
    HasDerivAt (fun u => dualGauss u w) ((1 / (4 * Real.pi ^ 2)) * dualGauss'' A w) A := by
  unfold dualGauss dualGauss''
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (Real.pi / u))
      (-(1 / (2 * A)) * Real.sqrt (Real.pi / A)) A := by
    have hdiv : HasDerivAt (fun u : ℝ => Real.pi / u) (-Real.pi / A ^ 2) A := by
      have heq : (fun u : ℝ => Real.pi / u) = fun u : ℝ => Real.pi * u⁻¹ := funext fun u => div_eq_mul_inv _ _
      rw [heq]
      exact hasDerivAt_of_eq ((hasDerivAt_inv hA.ne').const_mul Real.pi) (by ring)
    have hpos : Real.pi / A ≠ 0 := (div_pos Real.pi_pos hA).ne'
    have hsqrt_eq : (fun u : ℝ => Real.sqrt (Real.pi / u)) = fun u : ℝ => (Real.pi / u) ^ ((1 : ℝ) / 2) :=
      funext fun u => Real.sqrt_eq_rpow (Real.pi / u)
    rw [hsqrt_eq]
    have hrpow : HasDerivAt (fun x : ℝ => x ^ ((1 : ℝ) / 2)) (((1 : ℝ) / 2) * (Real.pi / A) ^ ((1 : ℝ) / 2 - 1)) (Real.pi / A) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos)
    refine hasDerivAt_of_eq (hrpow.comp A hdiv) ?_
    have hpow_neg : (Real.pi / A) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (Real.pi / A))⁻¹ := by
      rw [show (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg (div_pos Real.pi_pos hA).le, ← Real.sqrt_eq_rpow]
    rw [hpow_neg]
    have hsq : Real.sqrt (Real.pi / A) ^ 2 = Real.pi / A := Real.sq_sqrt (div_pos Real.pi_pos hA).le
    have hsne : Real.sqrt (Real.pi / A) ≠ 0 := (Real.sqrt_pos.mpr (div_pos Real.pi_pos hA)).ne'
    field_simp [hA.ne', hsne]
    rw [hsq, mul_div_cancel₀ _ hA.ne']
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (-(Real.pi ^ 2 / u) * w ^ 2))
      ((Real.pi ^ 2 * w ^ 2 / A ^ 2) * Real.exp (-(Real.pi ^ 2 / A) * w ^ 2)) A := by
    have harg : HasDerivAt (fun u : ℝ => -(Real.pi ^ 2 / u) * w ^ 2) (Real.pi ^ 2 * w ^ 2 / A ^ 2) A := by
      have heq : (fun u : ℝ => -(Real.pi ^ 2 / u) * w ^ 2) = fun u : ℝ => -(Real.pi ^ 2 * w ^ 2) * u⁻¹ :=
        funext fun u => by ring
      rw [heq]
      exact hasDerivAt_of_eq ((hasDerivAt_inv hA.ne').const_mul (-(Real.pi ^ 2 * w ^ 2))) (by ring)
    exact hasDerivAt_of_eq harg.exp (by ring)
  refine hasDerivAt_of_eq (hsqrt.mul hexp) ?_
  unfold dualGauss; field_simp [hA.ne', Real.pi_ne_zero] <;> ring

/-- Rewritten `h_hat A (1 - z)` in terms of `dualGauss` and `c_func A`. -/
private noncomputable def psiHat (A z : ℝ) : ℝ :=
  (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 : ℕ) : ℝ) + z))) -
    z * c_func A

private noncomputable def psiHat_z (A z : ℝ) : ℝ :=
  (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (-dualGauss' A (((j + 1 : ℕ) : ℝ) - z) - dualGauss' A (((j + 1 : ℕ) : ℝ) + z))) -
    c_func A

private noncomputable def psiHat_zz (A z : ℝ) : ℝ :=
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (dualGauss'' A (((j + 1 : ℕ) : ℝ) - z) - dualGauss'' A (((j + 1 : ℕ) : ℝ) + z))

private lemma summable_dualGauss_poly {β : ℝ} (hβ : 0 < β) (d : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) + R) ^ d * Real.exp (-β * (((j + 1 : ℕ) : ℝ) - R) ^ 2)) := by
  have hshift := (summable_exp_neg_int_sq_shift (by linarith : 0 < β / 2) R).comp_injective Int.ofNat_injective
  have hnat : Summable (fun n : ℕ => ((n : ℝ) + R) ^ d * Real.exp (-β * ((n : ℝ) - R) ^ 2)) := by
    set C0 := 2 ^ d * (2 * R) ^ d + 2 ^ d * ((Nat.factorial d : ℝ) / (β / 2) ^ d + 1)
    refine (hshift.mul_left C0).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hsplit : Real.exp (-β * ((n : ℝ) - R) ^ 2) =
        Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hle : (n : ℝ) + R ≤ 2 * R + |(n : ℝ) - R| := by
      have := le_abs_self ((n : ℝ) - R); linarith
    have hpow : ((n : ℝ) + R) ^ d ≤ (2 * R + |(n : ℝ) - R|) ^ d := pow_le_pow_left₀ (by positivity) hle d
    have hsplit_pow : (2 * R + |(n : ℝ) - R|) ^ d ≤ 2 ^ d * ((2 * R) ^ d + |(n : ℝ) - R| ^ d) := by
      have hmax : 2 * R + |(n : ℝ) - R| ≤ 2 * max (2 * R) |(n : ℝ) - R| := by
        have := le_max_left (2 * R) |(n : ℝ) - R|
        have := le_max_right (2 * R) |(n : ℝ) - R|
        linarith
      calc (2 * R + |(n : ℝ) - R|) ^ d
          ≤ (2 * max (2 * R) |(n : ℝ) - R|) ^ d := pow_le_pow_left₀ (by positivity) hmax d
        _ = 2 ^ d * (max (2 * R) |(n : ℝ) - R|) ^ d := mul_pow _ _ _
        _ ≤ 2 ^ d * ((2 * R) ^ d + |(n : ℝ) - R| ^ d) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rcases le_total (2 * R) |(n : ℝ) - R| with h | h
            · rw [max_eq_right h]; linarith [pow_nonneg (by positivity : 0 ≤ 2 * R) d]
            · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg ((n : ℝ) - R)) d]
    have hexp_d : |(n : ℝ) - R| ^ d * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) ≤
        (Nat.factorial d : ℝ) / (β / 2) ^ d + 1 := by
      set u := |(n : ℝ) - R|
      have hu0 : 0 ≤ u := abs_nonneg _
      have hu2 : ((n : ℝ) - R) ^ 2 = u ^ 2 := (sq_abs _).symm
      rw [hu2]
      rcases le_total u 1 with hu1 | hu1
      · have : u ^ d ≤ 1 := pow_le_one₀ hu0 hu1
        have he1 : Real.exp (-(β / 2) * u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        have hnn : 0 ≤ (Nat.factorial d : ℝ) / (β / 2) ^ d := by positivity
        nlinarith [pow_nonneg hu0 d, Real.exp_nonneg (-(β / 2) * u ^ 2)]
      · have hle2 : u ^ d ≤ (u ^ 2) ^ d := pow_le_pow_left₀ hu0 (by nlinarith) d
        have hq := pow_mul_exp_neg_le (by linarith : 0 < β / 2) (sq_nonneg u) d
        exact (mul_le_mul_of_nonneg_right hle2 (Real.exp_nonneg _)).trans (by linarith)
    have h1 : ((n : ℝ) + R) ^ d * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) ≤ C0 := by
      have he1 : Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((n : ℝ) - R)])
      have hmul := mul_le_mul_of_nonneg_right (hpow.trans hsplit_pow) (Real.exp_nonneg (-(β / 2) * ((n : ℝ) - R) ^ 2))
      have hpart1 : 2 ^ d * (2 * R) ^ d * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) ≤ 2 ^ d * (2 * R) ^ d :=
        (mul_le_mul_of_nonneg_left he1 (by positivity)).trans_eq (mul_one _)
      have hpart2 : 2 ^ d * (|(n : ℝ) - R| ^ d * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2)) ≤
          2 ^ d * ((Nat.factorial d : ℝ) / (β / 2) ^ d + 1) :=
        mul_le_mul_of_nonneg_left hexp_d (by positivity)
      dsimp only [C0]; linarith
    calc ((n : ℝ) + R) ^ d * (Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2))
        = (((n : ℝ) + R) ^ d * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2)) * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) := by ring
      _ ≤ C0 * Real.exp (-(β / 2) * ((n : ℝ) - R) ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
  exact (summable_nat_add_iff 1).mpr hnat

private lemma abs_sub_ge_sub_R {m z R : ℝ} (hz : |z| ≤ R) (hm : 0 ≤ m) :
    (m - R) ^ 2 ≤ (m - z) ^ 2 ∨ (m - R) ≤ 0 := by
  rcases le_or_gt m R with h | h
  · exact Or.inr (by linarith)
  · left
    have hz1 : z ≤ R := (abs_le.mp hz).2
    have h1 : 0 ≤ m - R := by linarith
    have h2 : m - R ≤ m - z := by linarith
    nlinarith

/-- Uniform exponential bound for `dualGauss A (m ± z)` when `A ∈ [a0, b0]` and `|z| ≤ R`. -/
private lemma exp_dualGauss_uniform {a0 b0 R : ℝ} (ha0 : 0 < a0) (hab : a0 ≤ b0) (hR : 0 ≤ R)
    {A z : ℝ} (hA : A ∈ Set.Icc a0 b0) (hz : |z| ≤ R) (m : ℝ) (hm : 0 ≤ m) :
    Real.exp (-(Real.pi ^ 2 / A) * (m - z) ^ 2) ≤
      Real.exp ((Real.pi ^ 2 / b0) * R ^ 2) * Real.exp (-(Real.pi ^ 2 / b0) * (m - R) ^ 2) ∧
    Real.exp (-(Real.pi ^ 2 / A) * (m + z) ^ 2) ≤
      Real.exp ((Real.pi ^ 2 / b0) * R ^ 2) * Real.exp (-(Real.pi ^ 2 / b0) * (m - R) ^ 2) := by
  have hb0 : 0 < b0 := lt_of_lt_of_le ha0 hab
  have hA0 : 0 < A := lt_of_lt_of_le ha0 hA.1
  have hβ : Real.pi ^ 2 / b0 ≤ Real.pi ^ 2 / A := div_le_div_of_nonneg_left (sq_nonneg _) hA0 hA.2
  have hstep : ∀ w : ℝ, |w| ≤ R → Real.exp (-(Real.pi ^ 2 / A) * (m - w) ^ 2) ≤
      Real.exp ((Real.pi ^ 2 / b0) * R ^ 2) * Real.exp (-(Real.pi ^ 2 / b0) * (m - R) ^ 2) := by
    intro w hw
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : -(Real.pi ^ 2 / A) * (m - w) ^ 2 ≤ -(Real.pi ^ 2 / b0) * (m - w) ^ 2 := by
      nlinarith [sq_nonneg (m - w)]
    rcases le_or_gt m R with hmR | hmR
    · have h2 : (m - R) ^ 2 ≤ R ^ 2 := by nlinarith
      nlinarith [sq_nonneg (m - w), show 0 ≤ Real.pi ^ 2 / b0 by positivity]
    · have hwR : w ≤ R := (abs_le.mp hw).2
      have h2 : (m - R) ^ 2 ≤ (m - w) ^ 2 := by nlinarith
      nlinarith [sq_nonneg R, show 0 ≤ Real.pi ^ 2 / b0 by positivity]
  exact ⟨hstep z hz, by simpa [sub_neg_eq_add] using hstep (-z) (by rwa [abs_neg])⟩

private lemma psiHat_eq_h_hat {A z : ℝ} (hA : 0 < A) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    h_hat A (1 - z) = psiHat A z := by
  have hξ : |1 - z| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hz_eq : 1 - |1 - z| = z := by rw [abs_of_nonneg (by linarith)]; ring
  unfold h_hat psiHat
  dsimp only
  rw [if_pos hξ, hz_eq]
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  have hsqrt_eq : Real.sqrt (β / Real.pi) = Real.sqrt (Real.pi / A) := by
    congr 1; dsimp [β]; field_simp [hA.ne', Real.pi_ne_zero]
  have hterm : ∀ j : ℕ,
      Real.sqrt (β / Real.pi) *
        (2 * ((j + 1 : ℕ) : ℝ) * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2) *
          (Real.exp (-β * z ^ 2) * Real.sinh (2 * β * ((j + 1 : ℕ) : ℝ) * z) -
            2 * β * ((j + 1 : ℕ) : ℝ) * z)) =
      ((j + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 : ℕ) : ℝ) + z)) -
        z * (4 * β * Real.sqrt (β / Real.pi) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2))) := by
    intro j
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    unfold dualGauss
    rw [hsqrt_eq, Real.sinh_eq]
    have h1 : Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (2 * β * m * z)) =
        Real.exp (-β * (m - z) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-β * m ^ 2) * (Real.exp (-β * z ^ 2) * Real.exp (-(2 * β * m * z))) =
        Real.exp (-β * (m + z) ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp only [β] at h1 h2 ⊢
    calc Real.sqrt (Real.pi / A) * (2 * m * Real.exp (-(Real.pi ^ 2 / A) * m ^ 2) *
          (Real.exp (-(Real.pi ^ 2 / A) * z ^ 2) *
            ((Real.exp (2 * (Real.pi ^ 2 / A) * m * z) - Real.exp (-(2 * (Real.pi ^ 2 / A) * m * z))) / 2) -
            2 * (Real.pi ^ 2 / A) * m * z))
        = m * Real.sqrt (Real.pi / A) *
            (Real.exp (-(Real.pi ^ 2 / A) * m ^ 2) * (Real.exp (-(Real.pi ^ 2 / A) * z ^ 2) * Real.exp (2 * (Real.pi ^ 2 / A) * m * z)) -
             Real.exp (-(Real.pi ^ 2 / A) * m ^ 2) * (Real.exp (-(Real.pi ^ 2 / A) * z ^ 2) * Real.exp (-(2 * (Real.pi ^ 2 / A) * m * z)))) -
          z * (4 * (Real.pi ^ 2 / A) * Real.sqrt (Real.pi / A) * (m ^ 2 * Real.exp (-(Real.pi ^ 2 / A) * m ^ 2))) := by ring
      _ = _ := by rw [h1, h2]; ring
  rw [← tsum_mul_left]
  simp_rw [hterm]
  have hs1 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) *
      (dualGauss A (((j + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 : ℕ) : ℝ) + z))) := by
    have hdom := (summable_dualGauss_poly hβ 1 2 (by norm_num)).mul_left
      (2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2))
    refine hdom.of_norm_bounded fun j => ?_
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hle := exp_dualGauss_uniform hA le_rfl (by norm_num : (0 : ℝ) ≤ 2) ⟨le_rfl, le_rfl⟩
      (z := z) (by rw [abs_le]; constructor <;> linarith) m (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
    unfold dualGauss
    have habs : |Real.sqrt (Real.pi / A) * Real.exp (-β * (m - z) ^ 2) -
          Real.sqrt (Real.pi / A) * Real.exp (-β * (m + z) ^ 2)| ≤
        2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2) := by
      have hsub : |Real.sqrt (Real.pi / A) * Real.exp (-β * (m - z) ^ 2) -
            Real.sqrt (Real.pi / A) * Real.exp (-β * (m + z) ^ 2)| ≤
          Real.sqrt (Real.pi / A) * Real.exp (-β * (m - z) ^ 2) +
          Real.sqrt (Real.pi / A) * Real.exp (-β * (m + z) ^ 2) :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have h1 := mul_le_mul_of_nonneg_left hle.1 (Real.sqrt_nonneg (Real.pi / A))
      have h2 := mul_le_mul_of_nonneg_left hle.2 (Real.sqrt_nonneg (Real.pi / A))
      dsimp only [β] at h1 h2 ⊢; linarith
    have hm_le : m ≤ (m + 2) ^ 1 := by simp
    calc m * |Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m - z) ^ 2) -
            Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + z) ^ 2)|
        ≤ (m + 2) ^ 1 * (2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2)) :=
          mul_le_mul hm_le habs (abs_nonneg _) (by positivity)
      _ = 2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * ((m + 2) ^ 1 * Real.exp (-β * (m - 2) ^ 2)) := by ring
  have hs2 : Summable (fun j : ℕ => z * (4 * β * Real.sqrt (β / Real.pi) *
      (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)))) :=
    ((summable_c_term hβ).mul_left _).mul_left _
  rw [hs1.tsum_sub hs2, tsum_mul_left, tsum_mul_left]
  unfold c_func; dsimp only [β]

private lemma psiHat_zero (A : ℝ) : psiHat A 0 = 0 := by
  simp [psiHat]

private lemma psiHat_z_zero {A : ℝ} (hA : 0 < A) : psiHat_z A 0 = 0 := by
  unfold psiHat_z c_func; dsimp only
  set β := Real.pi ^ 2 / A
  have hsqrt : Real.sqrt (Real.pi / A) = Real.sqrt (β / Real.pi) := by
    congr 1; dsimp [β]; field_simp [hA.ne', Real.pi_ne_zero]
  have hcongr : ∀ j : ℕ, ((j + 1 : ℕ) : ℝ) *
      (-dualGauss' A (((j + 1 : ℕ) : ℝ) - 0) - dualGauss' A (((j + 1 : ℕ) : ℝ) + 0)) =
      4 * β * Real.sqrt (β / Real.pi) * (((j + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
    intro j
    unfold dualGauss' dualGauss
    rw [sub_zero, add_zero, hsqrt]
    dsimp [β]; ring
  simp_rw [hcongr, tsum_mul_left, sub_self]

private lemma psiHat_z_one {A : ℝ} (hA : 0 < A) : psiHat_z A 1 = 0 := by
  unfold psiHat_z c_func; dsimp only
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  have hsqrt : Real.sqrt (Real.pi / A) = Real.sqrt (β / Real.pi) := by
    congr 1; dsimp [β]; field_simp [hA.ne', Real.pi_ne_zero]
  let a : ℕ → ℝ := fun k => -dualGauss' A (k : ℝ)
  have ha0 : a 0 = 0 := by simp [a, dualGauss']
  have ha_eq : ∀ k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1) =
      4 * β * Real.sqrt (β / Real.pi) * (((k + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    intro k; simp only [a, dualGauss', dualGauss, hsqrt]; dsimp [β]; ring
  have hsum_a : Summable (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1)) := by
    simpa only [ha_eq] using (summable_c_term hβ).mul_left (4 * β * Real.sqrt (β / Real.pi))
  -- Prove `∑' j, (j+1) * (a j + a (j+2)) = ∑' k, 2 (k+1) a (k+1)` by partial sums!
  have hpart : ∀ N : ℕ, 2 ≤ N →
      ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (a j + a (j + 2)) =
      (∑ k ∈ Finset.range (N - 1), 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1)) +
        (((N - 1 : ℕ) : ℝ) * a N + (N : ℝ) * a (N + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, ha0]
      norm_num; ring
    | succ n hn ih =>
      rw [Finset.sum_range_succ, ih]
      have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
      have hn1 : n - 1 + 1 = n := by omega
      rw [hsub, Finset.sum_range_succ, hn1, Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast; ring
  have ha_nonneg : ∀ k : ℕ, 0 ≤ a k := fun k => by
    simp only [a, dualGauss', dualGauss, neg_mul, neg_neg]; positivity
  have hsum_L : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * (a j + a (j + 2))) := by
    have h1 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * a j) := by
      have h : Summable (fun k : ℕ => 2 * (k : ℝ) * a k) := (summable_nat_add_iff 1).mp hsum_a
      refine (h.mul_left 1).of_nonneg_of_le (fun j => mul_nonneg (by positivity) (ha_nonneg j)) fun j => ?_
      rcases j with _ | j
      · simp [ha0]
      · simp only [one_mul]
        have hpos : 0 ≤ a (j + 1) := ha_nonneg (j + 1)
        have hle : ((j + 1 + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
        nlinarith
    have h2 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * a (j + 2)) := by
      have h := (summable_nat_add_iff 1).mpr hsum_a
      refine h.of_nonneg_of_le (fun j => mul_nonneg (by positivity) (ha_nonneg (j + 2))) fun j => ?_
      have hpos : 0 ≤ a (j + 2) := ha_nonneg (j + 2)
      have hle : ((j + 1 : ℕ) : ℝ) ≤ 2 * ((j + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
      nlinarith
    exact (h1.add h2).congr fun j => by ring
  have hlim_L : Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, ((j + 1 : ℕ) : ℝ) * (a j + a (j + 2)))
      atTop (nhds (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (a j + a (j + 2)))) :=
    hsum_L.hasSum.tendsto_sum_nat
  have htail : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) * a N + (N : ℝ) * a (N + 1)) atTop (nhds 0) := by
    have h0 : Tendsto (fun k : ℕ => 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1)) atTop (nhds 0) :=
      hsum_a.tendsto_atTop_zero
    have h1 : Tendsto (fun N : ℕ => ((N - 1 : ℕ) : ℝ) * a N) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ => 2 * (N : ℝ) * a N) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with N hN
        have ha_nn : 0 ≤ a N := ha_nonneg N
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ha_nn)]
        have hle : ((N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
          have : N - 1 ≤ N := Nat.sub_le N 1
          have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        nlinarith
      · exact (tendsto_add_atTop_iff_nat (f := fun N : ℕ => 2 * (N : ℝ) * a N) 1).mp (by simpa using h0)
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * a (N + 1)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun N : ℕ => 2 * ((N + 1 : ℕ) : ℝ) * a (N + 1)) ?_ h0
      filter_upwards with N
      have ha_nn : 0 ≤ a (N + 1) := ha_nonneg (N + 1)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) ha_nn)]
      have hle : (N : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N]
      nlinarith
    simpa using h1.add h2
  have hlim_R : Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.range (N - 1), 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1)) +
        (((N - 1 : ℕ) : ℝ) * a N + (N : ℝ) * a (N + 1)))
      atTop (nhds ((∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1)) + 0)) := by
    have hsub : Tendsto (fun N : ℕ => N - 1) atTop atTop :=
      tendsto_atTop.mpr fun b => Filter.eventually_atTop.mpr ⟨b + 1, fun n hn => by omega⟩
    exact (hsum_a.hasSum.tendsto_sum_nat.comp hsub).add htail
  rw [add_zero] at hlim_R
  have heq : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (a j + a (j + 2))) =
      ∑' k : ℕ, 2 * ((k + 1 : ℕ) : ℝ) * a (k + 1) := by
    refine tendsto_nhds_unique hlim_L (hlim_R.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN
    exact (hpart N hN).symm
  have hlhs_eq : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (-dualGauss' A (((j + 1 : ℕ) : ℝ) - 1) - dualGauss' A (((j + 1 : ℕ) : ℝ) + 1))) =
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * (a j + a (j + 2)) := by
    refine tsum_congr fun j => ?_
    simp only [a]; push_cast
    have h1 : (j : ℝ) + 1 - 1 = (j : ℝ) := by ring
    have h2 : (j : ℝ) + 1 + 1 = (j : ℝ) + 2 := by ring
    rw [h1, h2]; ring
  rw [hlhs_eq, heq]
  simp_rw [ha_eq, tsum_mul_left, sub_self]

/-- Helper for derivatives of `psiHat` on `z ∈ (-1/2, 3/2)` and `A > 0`. -/
private lemma hasDerivAt_psiHat_z {A : ℝ} (hA : 0 < A) {z : ℝ} (hz : z ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    HasDerivAt (psiHat A) (psiHat_z A z) z := by
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  let f : ℕ → ℝ → ℝ := fun j t => ((j + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 : ℕ) : ℝ) - t) - dualGauss A (((j + 1 : ℕ) : ℝ) + t))
  let f' : ℕ → ℝ → ℝ := fun j t => ((j + 1 : ℕ) : ℝ) * (-dualGauss' A (((j + 1 : ℕ) : ℝ) - t) - dualGauss' A (((j + 1 : ℕ) : ℝ) + t))
  let M : ℕ → ℝ := fun j =>
    (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
      ((((j + 1 : ℕ) : ℝ) + 2) ^ 2 * Real.exp (-β * (((j + 1 : ℕ) : ℝ) - 2) ^ 2))
  have hM_sum : Summable M := (summable_dualGauss_poly hβ 2 2 (by norm_num)).mul_left _
  have hsum_deriv : HasDerivAt (fun t => ∑' j, f j t) (∑' j, f' j z) z := by
    refine hasDerivAt_tsum_Ioo hz ?_ hM_sum ?_ ?_ ?_
    · intro j t _
      have h1 : HasDerivAt (fun u : ℝ => dualGauss A (((j + 1 : ℕ) : ℝ) - u)) (-dualGauss' A (((j + 1 : ℕ) : ℝ) - t)) t := by
        have hlin : HasDerivAt (fun u : ℝ => ((j + 1 : ℕ) : ℝ) - u) (-1) t :=
          hasDerivAt_of_eq ((hasDerivAt_const t (((j + 1 : ℕ) : ℝ))).sub (hasDerivAt_id t)) (by ring)
        exact hasDerivAt_of_eq ((hasDerivAt_dualGauss_w hA (((j + 1 : ℕ) : ℝ) - t)).comp t hlin) (by ring)
      have h2 : HasDerivAt (fun u : ℝ => dualGauss A (((j + 1 : ℕ) : ℝ) + u)) (dualGauss' A (((j + 1 : ℕ) : ℝ) + t)) t := by
        have hlin : HasDerivAt (fun u : ℝ => ((j + 1 : ℕ) : ℝ) + u) 1 t :=
          hasDerivAt_of_eq ((hasDerivAt_const t (((j + 1 : ℕ) : ℝ))).add (hasDerivAt_id t)) (by ring)
        exact hasDerivAt_of_eq ((hasDerivAt_dualGauss_w hA (((j + 1 : ℕ) : ℝ) + t)).comp t hlin) (by ring)
      exact (h1.sub h2).const_mul _
    · intro j t ht
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have ht2 : |t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hle := exp_dualGauss_uniform hA le_rfl (by norm_num : (0 : ℝ) ≤ 2) ⟨le_rfl, le_rfl⟩ ht2 m (by positivity)
      dsimp only [f', M]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
      have hbound_w : ∀ w : ℝ, |w| ≤ m + 2 → Real.exp (-β * w ^ 2) ≤ Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2) →
          |dualGauss' A w| ≤ (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
            ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by
        intro w hw hexp
        unfold dualGauss' dualGauss
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2),
          abs_of_pos hA, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
        have h1 : 2 * Real.pi ^ 2 * |w| / A * (Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * w ^ 2)) ≤
            2 * Real.pi ^ 2 * (m + 2) / A * (Real.sqrt (Real.pi / A) * (Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2))) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * Real.pi ^ 2)) hA.le)
            (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg (Real.pi / A))) (by positivity) (by positivity)
        linarith [show 2 * Real.pi ^ 2 * (m + 2) / A * (Real.sqrt (Real.pi / A) * (Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2))) =
          (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) by ring]
      have hb1 := hbound_w (m - t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, show 0 ≤ m by positivity]) hle.1
      have hb2 := hbound_w (m + t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, show 0 ≤ m by positivity]) hle.2
      have htri : |-dualGauss' A (m - t) - dualGauss' A (m + t)| ≤ |dualGauss' A (m - t)| + |dualGauss' A (m + t)| := by
        calc |-dualGauss' A (m - t) - dualGauss' A (m + t)|
            ≤ |-dualGauss' A (m - t)| + |dualGauss' A (m + t)| := abs_sub _ _
          _ = |dualGauss' A (m - t)| + |dualGauss' A (m + t)| := by rw [abs_neg]
      have hsum_b : |-dualGauss' A (m - t) - dualGauss' A (m + t)| ≤
          (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by
        have h24 : (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) +
            (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) =
            (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by ring
        linarith
      have hm_le : m ≤ m + 2 := by linarith
      calc m * |-dualGauss' A (m - t) - dualGauss' A (m + t)|
          ≤ (m + 2) * ((4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
              ((m + 2) * Real.exp (-β * (m - 2) ^ 2))) :=
            mul_le_mul hm_le hsum_b (abs_nonneg _) (by positivity)
        _ = (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
              ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2)) := by ring
    · intro t ht
      have hdom := (summable_dualGauss_poly hβ 1 2 (by norm_num)).mul_left
        (2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2))
      refine hdom.of_norm_bounded fun j => ?_
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have ht2 : |t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hle := exp_dualGauss_uniform hA le_rfl (by norm_num : (0 : ℝ) ≤ 2) ⟨le_rfl, le_rfl⟩ ht2 m (by positivity)
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
      unfold dualGauss
      have hsub : |Real.sqrt (Real.pi / A) * Real.exp (-β * (m - t) ^ 2) -
            Real.sqrt (Real.pi / A) * Real.exp (-β * (m + t) ^ 2)| ≤
          Real.sqrt (Real.pi / A) * Real.exp (-β * (m - t) ^ 2) +
          Real.sqrt (Real.pi / A) * Real.exp (-β * (m + t) ^ 2) :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have h1 := mul_le_mul_of_nonneg_left hle.1 (Real.sqrt_nonneg (Real.pi / A))
      have h2 := mul_le_mul_of_nonneg_left hle.2 (Real.sqrt_nonneg (Real.pi / A))
      have hm_le : m ≤ (m + 2) ^ 1 := by simp
      have habs : |Real.sqrt (Real.pi / A) * Real.exp (-β * (m - t) ^ 2) -
            Real.sqrt (Real.pi / A) * Real.exp (-β * (m + t) ^ 2)| ≤
          2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2) := by
        dsimp only [β] at h1 h2 ⊢; linarith
      calc m * |Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m - t) ^ 2) -
              Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + t) ^ 2)|
          ≤ (m + 2) ^ 1 * (2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2)) :=
            mul_le_mul hm_le habs (abs_nonneg _) (by positivity)
        _ = 2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * ((m + 2) ^ 1 * Real.exp (-β * (m - 2) ^ 2)) := by ring
    · refine hM_sum.of_norm_bounded fun j => ?_
      rw [Real.norm_eq_abs]
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have hz2 : |z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      have hle := exp_dualGauss_uniform hA le_rfl (by norm_num : (0 : ℝ) ≤ 2) ⟨le_rfl, le_rfl⟩ hz2 m (by positivity)
      dsimp only [f', M]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
      have hbound_w : ∀ w : ℝ, |w| ≤ m + 2 → Real.exp (-β * w ^ 2) ≤ Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2) →
          |dualGauss' A w| ≤ (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
            ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by
        intro w hw hexp
        unfold dualGauss' dualGauss
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2),
          abs_of_pos hA, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
        have h1 : 2 * Real.pi ^ 2 * |w| / A * (Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * w ^ 2)) ≤
            2 * Real.pi ^ 2 * (m + 2) / A * (Real.sqrt (Real.pi / A) * (Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2))) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * Real.pi ^ 2)) hA.le)
            (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg (Real.pi / A))) (by positivity) (by positivity)
        linarith [show 2 * Real.pi ^ 2 * (m + 2) / A * (Real.sqrt (Real.pi / A) * (Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2))) =
          (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) by ring]
      have hb1 := hbound_w (m - z) (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, show 0 ≤ m by positivity]) hle.1
      have hb2 := hbound_w (m + z) (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2, show 0 ≤ m by positivity]) hle.2
      have htri : |-dualGauss' A (m - z) - dualGauss' A (m + z)| ≤ |dualGauss' A (m - z)| + |dualGauss' A (m + z)| := by
        calc |-dualGauss' A (m - z) - dualGauss' A (m + z)|
            ≤ |-dualGauss' A (m - z)| + |dualGauss' A (m + z)| := abs_sub _ _
          _ = |dualGauss' A (m - z)| + |dualGauss' A (m + z)| := by rw [abs_neg]
      have hsum_b : |-dualGauss' A (m - z) - dualGauss' A (m + z)| ≤
          (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by
        have h24 : (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) +
            (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) =
            (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by ring
        linarith
      have hm_le : m ≤ m + 2 := by linarith
      calc m * |-dualGauss' A (m - z) - dualGauss' A (m + z)|
          ≤ (m + 2) * ((4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
              ((m + 2) * Real.exp (-β * (m - 2) ^ 2))) :=
            mul_le_mul hm_le hsum_b (abs_nonneg _) (by positivity)
        _ = (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
              ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2)) := by ring
  unfold psiHat psiHat_z
  have hlin : HasDerivAt (fun t : ℝ => t * c_func A) (c_func A) z :=
    hasDerivAt_of_eq ((hasDerivAt_id z).mul_const (c_func A)) (by ring)
  exact hsum_deriv.sub hlin

/-- Uniform bound on `|dualGauss'' u (m ± z)|` for `u ∈ [a0, b0]` and `|z| ≤ 2`. -/
private lemma dualGauss''_uniform_bound {a0 b0 : ℝ} (ha0 : 0 < a0) (hab : a0 ≤ b0)
    {u z : ℝ} (hu : u ∈ Set.Icc a0 b0) (hz : |z| ≤ 2) (m : ℝ) (hm : 0 ≤ m) :
    let βb := Real.pi ^ 2 / b0
    |dualGauss'' u (m - z) - dualGauss'' u (m + z)| ≤
      (8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
        ((m + 2) ^ 2 * Real.exp (-βb * (m - 2) ^ 2)) := by
  intro βb
  have hb0 : 0 < b0 := lt_of_lt_of_le ha0 hab
  have hu0 : 0 < u := lt_of_lt_of_le ha0 hu.1
  have hle := exp_dualGauss_uniform ha0 hab (by norm_num : (0 : ℝ) ≤ 2) hu hz m hm
  have hsqrt : Real.sqrt (Real.pi / u) ≤ Real.sqrt (Real.pi / a0) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le ha0 hu.1)
  have hbound_w : ∀ w : ℝ, |w| ≤ m + 2 → Real.exp (-(Real.pi ^ 2 / u) * w ^ 2) ≤ Real.exp (βb * 2 ^ 2) * Real.exp (-βb * (m - 2) ^ 2) →
      |dualGauss'' u w| ≤
        (4 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
          ((m + 2) ^ 2 * Real.exp (-βb * (m - 2) ^ 2)) := by
    intro w hw hexp
    unfold dualGauss'' dualGauss
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2),
      abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
    have hw2 : w ^ 2 ≤ (m + 2) ^ 2 := by rw [← sq_abs w]; nlinarith [abs_nonneg w]
    have hm2_ge1 : (1 : ℝ) ≤ (m + 2) ^ 2 := by nlinarith
    have hcoeff : |Real.pi ^ 2 * w ^ 2 / u ^ 2 - 1 / (2 * u)| ≤
        (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * (m + 2) ^ 2 := by
      have h1 : |Real.pi ^ 2 * w ^ 2 / u ^ 2 - 1 / (2 * u)| ≤ Real.pi ^ 2 * w ^ 2 / u ^ 2 + 1 / (2 * u) := by
        rw [abs_le]; constructor <;> linarith [show 0 ≤ Real.pi ^ 2 * w ^ 2 / u ^ 2 by positivity,
          show 0 ≤ 1 / (2 * u) by positivity]
      have h2 : Real.pi ^ 2 / u ^ 2 ≤ Real.pi ^ 2 / a0 ^ 2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos ha0) (by nlinarith [hu.1])
      have h3 : 1 / (2 * u) ≤ 1 / (2 * a0) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith [hu.1])
      have h4 : Real.pi ^ 2 * w ^ 2 / u ^ 2 = (Real.pi ^ 2 / u ^ 2) * w ^ 2 := by ring
      have h5 : (Real.pi ^ 2 / u ^ 2) * w ^ 2 ≤ (Real.pi ^ 2 / a0 ^ 2) * (m + 2) ^ 2 :=
        mul_le_mul h2 hw2 (sq_nonneg w) (by positivity)
      have h6 : 1 / (2 * u) ≤ (1 / (2 * a0)) * (m + 2) ^ 2 := by nlinarith [show 0 ≤ 1 / (2 * a0) by positivity]
      linarith
    have hstep1 := mul_le_mul (mul_le_mul_of_nonneg_left hcoeff (by positivity : 0 ≤ 4 * Real.pi ^ 2))
      (mul_le_mul hsqrt hexp (Real.exp_nonneg _) (Real.sqrt_nonneg _)) (by positivity) (by positivity)
    linarith [show 4 * Real.pi ^ 2 * ((Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * (m + 2) ^ 2) *
        (Real.sqrt (Real.pi / a0) * (Real.exp (βb * 2 ^ 2) * Real.exp (-βb * (m - 2) ^ 2))) =
      (4 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
        ((m + 2) ^ 2 * Real.exp (-βb * (m - 2) ^ 2)) by ring]
  have hb1 := hbound_w (m - z) (by rw [abs_le]; constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]) hle.1
  have hb2 := hbound_w (m + z) (by rw [abs_le]; constructor <;> linarith [(abs_le.mp hz).1, (abs_le.mp hz).2]) hle.2
  exact (abs_sub _ _).trans (by linarith)

private lemma hasDerivAt_psiHat_z_z {A : ℝ} (hA : 0 < A) {z : ℝ} (hz : z ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2)) :
    HasDerivAt (psiHat_z A) (psiHat_zz A z) z := by
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  set C := 8 * Real.pi ^ 2 * (Real.pi ^ 2 / A ^ 2 + 1 / (2 * A)) * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)
  let f : ℕ → ℝ → ℝ := fun j t => ((j + 1 : ℕ) : ℝ) * (-dualGauss' A (((j + 1 : ℕ) : ℝ) - t) - dualGauss' A (((j + 1 : ℕ) : ℝ) + t))
  let f' : ℕ → ℝ → ℝ := fun j t => ((j + 1 : ℕ) : ℝ) * (dualGauss'' A (((j + 1 : ℕ) : ℝ) - t) - dualGauss'' A (((j + 1 : ℕ) : ℝ) + t))
  let M : ℕ → ℝ := fun j => C * ((((j + 1 : ℕ) : ℝ) + 2) ^ 3 * Real.exp (-β * (((j + 1 : ℕ) : ℝ) - 2) ^ 2))
  have hM_sum : Summable M := (summable_dualGauss_poly hβ 3 2 (by norm_num)).mul_left C
  have hbound : ∀ j : ℕ, ∀ t ∈ Set.Ioo (-(1 / 2) : ℝ) (3 / 2), |f' j t| ≤ M j := by
    intro j t ht
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have ht2 : |t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hb : |dualGauss'' A (m - t) - dualGauss'' A (m + t)| ≤ C * ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2)) :=
      dualGauss''_uniform_bound hA le_rfl ⟨le_rfl, le_rfl⟩ ht2 m (by positivity)
    dsimp only [f', M]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
    have hm_le : m ≤ m + 2 := by linarith
    calc m * |dualGauss'' A (m - t) - dualGauss'' A (m + t)|
        ≤ (m + 2) * (C * ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2))) :=
          mul_le_mul hm_le hb (abs_nonneg _) (by positivity)
      _ = C * ((m + 2) ^ 3 * Real.exp (-β * (m - 2) ^ 2)) := by ring
  have hsum_deriv : HasDerivAt (fun t => ∑' j, f j t) (∑' j, f' j z) z := by
    refine hasDerivAt_tsum_Ioo hz ?_ hM_sum hbound ?_ ?_
    · intro j t _
      have h1 : HasDerivAt (fun u : ℝ => -dualGauss' A (((j + 1 : ℕ) : ℝ) - u)) (dualGauss'' A (((j + 1 : ℕ) : ℝ) - t)) t := by
        have hlin : HasDerivAt (fun u : ℝ => ((j + 1 : ℕ) : ℝ) - u) (-1) t :=
          hasDerivAt_of_eq ((hasDerivAt_const t (((j + 1 : ℕ) : ℝ))).sub (hasDerivAt_id t)) (by ring)
        exact hasDerivAt_of_eq (((hasDerivAt_dualGauss'_w hA (((j + 1 : ℕ) : ℝ) - t)).comp t hlin).neg) (by ring)
      have h2 : HasDerivAt (fun u : ℝ => dualGauss' A (((j + 1 : ℕ) : ℝ) + u)) (dualGauss'' A (((j + 1 : ℕ) : ℝ) + t)) t := by
        have hlin : HasDerivAt (fun u : ℝ => ((j + 1 : ℕ) : ℝ) + u) 1 t :=
          hasDerivAt_of_eq ((hasDerivAt_const t (((j + 1 : ℕ) : ℝ))).add (hasDerivAt_id t)) (by ring)
        exact hasDerivAt_of_eq ((hasDerivAt_dualGauss'_w hA (((j + 1 : ℕ) : ℝ) + t)).comp t hlin) (by ring)
      exact (h1.sub h2).const_mul _
    · intro t ht
      have hdom := (summable_dualGauss_poly hβ 2 2 (by norm_num)).mul_left
        (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2))
      refine hdom.of_norm_bounded fun j => ?_
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have ht2 : |t| ≤ 2 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hle := exp_dualGauss_uniform hA le_rfl (by norm_num : (0 : ℝ) ≤ 2) ⟨le_rfl, le_rfl⟩ ht2 m (by positivity)
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
      have hbw : ∀ w : ℝ, |w| ≤ m + 2 → Real.exp (-β * w ^ 2) ≤ Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2) →
          |dualGauss' A w| ≤ (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
            ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by
        intro w hw hexp
        unfold dualGauss' dualGauss
        rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2),
          abs_of_pos hA, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.exp_nonneg _)]
        have h1 : 2 * Real.pi ^ 2 * |w| / A * (Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * w ^ 2)) ≤
            2 * Real.pi ^ 2 * (m + 2) / A * (Real.sqrt (Real.pi / A) * (Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2))) :=
          mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2 * Real.pi ^ 2)) hA.le)
            (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg (Real.pi / A))) (by positivity) (by positivity)
        linarith [show 2 * Real.pi ^ 2 * (m + 2) / A * (Real.sqrt (Real.pi / A) * (Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2))) =
          (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) by ring]
      have hb1 := hbw (m - t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, show 0 ≤ m by positivity]) hle.1
      have hb2 := hbw (m + t) (by rw [abs_le]; constructor <;> linarith [ht.1, ht.2, show 0 ≤ m by positivity]) hle.2
      have htri : |-dualGauss' A (m - t) - dualGauss' A (m + t)| ≤ |dualGauss' A (m - t)| + |dualGauss' A (m + t)| := by
        calc |-dualGauss' A (m - t) - dualGauss' A (m + t)|
            ≤ |-dualGauss' A (m - t)| + |dualGauss' A (m + t)| := abs_sub _ _
          _ = |dualGauss' A (m - t)| + |dualGauss' A (m + t)| := by rw [abs_neg]
      have hsum_b : |-dualGauss' A (m - t) - dualGauss' A (m + t)| ≤
          (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by
        have h24 : (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) +
            (2 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) =
            (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) * ((m + 2) * Real.exp (-β * (m - 2) ^ 2)) := by ring
        linarith
      have hm_le : m ≤ m + 2 := by linarith
      calc m * |-dualGauss' A (m - t) - dualGauss' A (m + t)|
          ≤ (m + 2) * ((4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
              ((m + 2) * Real.exp (-β * (m - 2) ^ 2))) :=
            mul_le_mul hm_le hsum_b (abs_nonneg _) (by positivity)
        _ = (4 * Real.pi ^ 2 / A * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)) *
              ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2)) := by ring
    · exact hM_sum.of_norm_bounded fun j => by rw [Real.norm_eq_abs]; exact hbound j z hz
  unfold psiHat_z psiHat_zz
  exact hsum_deriv.sub_const (c_func A)

private lemma continuousOn_psiHat_zz {A : ℝ} (hA : 0 < A) : ContinuousOn (psiHat_zz A) (Set.Icc 0 1) := by
  set β := Real.pi ^ 2 / A
  have hβ : 0 < β := by positivity
  set C := 8 * Real.pi ^ 2 * (Real.pi ^ 2 / A ^ 2 + 1 / (2 * A)) * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2)
  let M : ℕ → ℝ := fun j => C * ((((j + 1 : ℕ) : ℝ) + 2) ^ 3 * Real.exp (-β * (((j + 1 : ℕ) : ℝ) - 2) ^ 2))
  have hM_sum : Summable M := (summable_dualGauss_poly hβ 3 2 (by norm_num)).mul_left C
  unfold psiHat_zz
  refine continuousOn_tsum (fun j => ?_) hM_sum fun j z hz => ?_
  · unfold dualGauss'' dualGauss; fun_prop
  · set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hz2 : |z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
    have hb : |dualGauss'' A (m - z) - dualGauss'' A (m + z)| ≤ C * ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2)) :=
      dualGauss''_uniform_bound hA le_rfl ⟨le_rfl, le_rfl⟩ hz2 m (by positivity)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
    have hm_le : m ≤ m + 2 := by linarith
    dsimp only [M]
    calc m * |dualGauss'' A (m - z) - dualGauss'' A (m + z)|
        ≤ (m + 2) * (C * ((m + 2) ^ 2 * Real.exp (-β * (m - 2) ^ 2))) :=
          mul_le_mul hm_le hb (abs_nonneg _) (by positivity)
      _ = C * ((m + 2) ^ 3 * Real.exp (-β * (m - 2) ^ 2)) := by ring

private lemma hasDerivAt_psiHat_A {A : ℝ} (hA : 0 < A) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => psiHat u z) ((1 / (4 * Real.pi ^ 2)) * psiHat_zz A z - z * c_deriv A) A := by
  set a0 := A / 2
  set b0 := 2 * A
  have ha0 : 0 < a0 := by positivity
  have hab : a0 ≤ b0 := by dsimp [a0, b0]; linarith
  have hAx : A ∈ Set.Ioo a0 b0 := ⟨by dsimp [a0]; linarith, by dsimp [b0]; linarith⟩
  set βb := Real.pi ^ 2 / b0
  have hβb : 0 < βb := by positivity
  set C := (1 / (4 * Real.pi ^ 2)) * (8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2))
  let f : ℕ → ℝ → ℝ := fun j u => ((j + 1 : ℕ) : ℝ) * (dualGauss u (((j + 1 : ℕ) : ℝ) - z) - dualGauss u (((j + 1 : ℕ) : ℝ) + z))
  let f' : ℕ → ℝ → ℝ := fun j u => ((j + 1 : ℕ) : ℝ) * ((1 / (4 * Real.pi ^ 2)) * (dualGauss'' u (((j + 1 : ℕ) : ℝ) - z) - dualGauss'' u (((j + 1 : ℕ) : ℝ) + z)))
  let M : ℕ → ℝ := fun j => C * ((((j + 1 : ℕ) : ℝ) + 2) ^ 3 * Real.exp (-βb * (((j + 1 : ℕ) : ℝ) - 2) ^ 2))
  have hM_sum : Summable M := (summable_dualGauss_poly hβb 3 2 (by norm_num)).mul_left C
  have hz2 : |z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
  have hbound : ∀ j : ℕ, ∀ u ∈ Set.Ioo a0 b0, |f' j u| ≤ M j := by
    intro j u hu
    set m : ℝ := ((j + 1 : ℕ) : ℝ)
    have hb := dualGauss''_uniform_bound ha0 hab ⟨hu.1.le, hu.2.le⟩ hz2 m (by positivity)
    dsimp only [f', M]
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m), abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * Real.pi ^ 2))]
    have hm_le : m ≤ m + 2 := by linarith
    have hmul : 1 / (4 * Real.pi ^ 2) * |dualGauss'' u (m - z) - dualGauss'' u (m + z)| ≤
        C * ((m + 2) ^ 2 * Real.exp (-βb * (m - 2) ^ 2)) := by
      have := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1 / (4 * Real.pi ^ 2))
      dsimp only [C, βb] at this ⊢; linarith
    calc m * (1 / (4 * Real.pi ^ 2) * |dualGauss'' u (m - z) - dualGauss'' u (m + z)|)
        ≤ (m + 2) * (C * ((m + 2) ^ 2 * Real.exp (-βb * (m - 2) ^ 2))) :=
          mul_le_mul hm_le hmul (by positivity) (by positivity)
      _ = C * ((m + 2) ^ 3 * Real.exp (-βb * (m - 2) ^ 2)) := by ring
  have hsum_deriv : HasDerivAt (fun u => ∑' j, f j u) (∑' j, f' j A) A := by
    refine hasDerivAt_tsum_Ioo hAx ?_ hM_sum hbound ?_ ?_
    · intro j u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      have h1 := hasDerivAt_dualGauss_A hu0 (((j + 1 : ℕ) : ℝ) - z)
      have h2 := hasDerivAt_dualGauss_A hu0 (((j + 1 : ℕ) : ℝ) + z)
      exact hasDerivAt_of_eq ((h1.sub h2).const_mul ((j + 1 : ℕ) : ℝ)) (by dsimp only [f']; ring)
    · intro u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      have hdom := (summable_dualGauss_poly hβb 1 2 (by norm_num)).mul_left
        (2 * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2))
      refine hdom.of_norm_bounded fun j => ?_
      set m : ℝ := ((j + 1 : ℕ) : ℝ)
      have hle := exp_dualGauss_uniform ha0 hab (by norm_num : (0 : ℝ) ≤ 2) ⟨hu.1.le, hu.2.le⟩ hz2 m (by positivity)
      have hsqrt : Real.sqrt (Real.pi / u) ≤ Real.sqrt (Real.pi / a0) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le ha0 hu.1.le)
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
      unfold dualGauss
      have hsub : |Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m - z) ^ 2) -
            Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m + z) ^ 2)| ≤
          Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m - z) ^ 2) +
          Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m + z) ^ 2) :=
        (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
      have h1 := mul_le_mul hsqrt hle.1 (Real.exp_nonneg _) (Real.sqrt_nonneg _)
      have h2 := mul_le_mul hsqrt hle.2 (Real.exp_nonneg _) (Real.sqrt_nonneg _)
      have hm_le : m ≤ (m + 2) ^ 1 := by simp
      have habs : |Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m - z) ^ 2) -
            Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m + z) ^ 2)| ≤
          2 * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2) * Real.exp (-βb * (m - 2) ^ 2) := by
        dsimp only [βb] at h1 h2 ⊢; linarith
      calc m * |Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m - z) ^ 2) -
              Real.sqrt (Real.pi / u) * Real.exp (-(Real.pi ^ 2 / u) * (m + z) ^ 2)|
          ≤ (m + 2) ^ 1 * (2 * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2) * Real.exp (-βb * (m - 2) ^ 2)) :=
            mul_le_mul hm_le habs (abs_nonneg _) (by positivity)
        _ = 2 * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2) * ((m + 2) ^ 1 * Real.exp (-βb * (m - 2) ^ 2)) := by ring
    · exact hM_sum.of_norm_bounded fun j => by rw [Real.norm_eq_abs]; exact hbound j A hAx
  have hts_eq : (∑' j, f' j A) = (1 / (4 * Real.pi ^ 2)) * psiHat_zz A z := by
    unfold psiHat_zz; rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_; dsimp only [f']; ring
  rw [hts_eq] at hsum_deriv
  unfold psiHat
  exact hsum_deriv.sub ((hasDerivAt_c_func hA).const_mul z)

/-- Exact double IBP on `[0, 1]`: all 4 boundary terms vanish identically! -/
private lemma integral_psiHat_zz_cos {A : ℝ} (hA : 0 < A) (x : ℝ) :
    ∫ z in (0 : ℝ)..1, psiHat_zz A z * Real.cos (2 * Real.pi * (1 - z) * x) =
      -(2 * Real.pi * x) ^ 2 * ∫ z in (0 : ℝ)..1, psiHat A z * Real.cos (2 * Real.pi * (1 - z) * x) := by
  let φ : ℝ → ℝ := fun z => Real.cos (2 * Real.pi * (1 - z) * x)
  let φ' : ℝ → ℝ := fun z => (2 * Real.pi * x) * Real.sin (2 * Real.pi * (1 - z) * x)
  let φ'' : ℝ → ℝ := fun z => -((2 * Real.pi * x) ^ 2) * φ z
  have hφ1 : ∀ z, HasDerivAt φ (φ' z) z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (1 - t) * x) (-(2 * Real.pi * x)) z :=
      hasDerivAt_of_eq ((((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).const_mul (2 * Real.pi)).mul_const x) (by ring)
    exact hasDerivAt_of_eq hlin.cos (by dsimp only [φ']; ring)
  have hφ2 : ∀ z, HasDerivAt φ' (φ'' z) z := by
    intro z
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * (1 - t) * x) (-(2 * Real.pi * x)) z :=
      hasDerivAt_of_eq ((((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).const_mul (2 * Real.pi)).mul_const x) (by ring)
    exact hasDerivAt_of_eq (hlin.sin.const_mul (2 * Real.pi * x)) (by dsimp only [φ'', φ]; ring)
  have hsubIoo : Set.uIcc (0 : ℝ) 1 ⊆ Set.Ioo (-(1 / 2) : ℝ) (3 / 2) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro z hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcont_psi : ContinuousOn (psiHat A) (Set.Icc 0 1) :=
    fun z hz => (hasDerivAt_psiHat_z hA (hsubIoo (by rwa [Set.uIcc_of_le zero_le_one]))).continuousAt.continuousWithinAt
  have hcont_psiz : ContinuousOn (psiHat_z A) (Set.Icc 0 1) :=
    fun z hz => (hasDerivAt_psiHat_z_z hA (hsubIoo (by rwa [Set.uIcc_of_le zero_le_one]))).continuousAt.continuousWithinAt
  have hint_zz : IntervalIntegrable (psiHat_zz A) volume 0 1 :=
    (continuousOn_psiHat_zz hA).intervalIntegrable_of_Icc zero_le_one
  have hint_z : IntervalIntegrable (psiHat_z A) volume 0 1 :=
    hcont_psiz.intervalIntegrable_of_Icc zero_le_one
  have hint_φ : IntervalIntegrable φ volume 0 1 := (by unfold φ; fun_prop : Continuous φ).intervalIntegrable 0 1
  have hint_φ' : IntervalIntegrable φ' volume 0 1 := (by unfold φ'; fun_prop : Continuous φ').intervalIntegrable 0 1
  have hint_φ'' : IntervalIntegrable φ'' volume 0 1 := (by unfold φ'' φ; fun_prop : Continuous φ'').intervalIntegrable 0 1
  -- 1st IBP: `∫_0^1 φ * psiHat_zz = [φ * psiHat_z]_0^1 - ∫_0^1 φ' * psiHat_z`
  have hIBP1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := φ) (u' := φ') (v := psiHat_z A) (v' := psiHat_zz A)
    (fun z _ => hφ1 z) (fun z hz => hasDerivAt_psiHat_z_z hA (hsubIoo hz)) hint_φ' hint_zz
  -- 2nd IBP: `∫_0^1 φ' * psiHat_z = [φ' * psiHat]_0^1 - ∫_0^1 φ'' * psiHat`
  have hIBP2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := φ') (u' := φ'') (v := psiHat A) (v' := psiHat_z A)
    (fun z _ => hφ2 z) (fun z hz => hasDerivAt_psiHat_z hA (hsubIoo hz)) hint_φ'' hint_z
  have hφ'1 : φ' 1 = 0 := by simp [φ']
  rw [psiHat_z_one hA, psiHat_z_zero hA, mul_zero, mul_zero, sub_self, zero_sub] at hIBP1
  rw [hφ'1, psiHat_zero A, zero_mul, mul_zero, sub_self, zero_sub] at hIBP2
  have hcomm1 : ∫ z in (0 : ℝ)..1, psiHat_zz A z * φ z = ∫ z in (0 : ℝ)..1, φ z * psiHat_zz A z :=
    intervalIntegral.integral_congr fun z _ => mul_comm _ _
  have hcomm2 : ∫ z in (0 : ℝ)..1, φ'' z * psiHat A z =
      -((2 * Real.pi * x) ^ 2) * ∫ z in (0 : ℝ)..1, psiHat A z * φ z := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z _ => ?_
    dsimp only [φ'']; ring
  rw [hcomm1, hIBP1, hIBP2, hcomm2]; ring

/-- Elementary Fourier transform of the tent function: `2 ∫_0^1 z cos(2π (1-z) x) dz = sincPi x ^ 2`. -/
private lemma two_mul_integral_z_cos (x : ℝ) :
    2 * ∫ z in (0 : ℝ)..1, z * Real.cos (2 * Real.pi * (1 - z) * x) = sincPi x ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp only [mul_zero, Real.cos_zero, mul_one, sincPi, ↓reduceIte, one_pow]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun z : ℝ => z ^ 2 / 2) (f' := fun z => z)
      (fun z _ => hasDerivAt_of_eq ((hasDerivAt_sq' z).div_const 2) (by ring))
      (continuous_id.intervalIntegrable 0 1)
    rw [hftc]; norm_num
  · set ω := 2 * Real.pi * x
    have hω : ω ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    let F : ℝ → ℝ := fun z => -(z * Real.sin (ω * (1 - z)) / ω) + Real.cos (ω * (1 - z)) / ω ^ 2
    have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (z * Real.cos (2 * Real.pi * (1 - z) * x)) z := by
      intro z _
      have hlin : HasDerivAt (fun t : ℝ => ω * (1 - t)) (-ω) z :=
        hasDerivAt_of_eq (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)).const_mul ω) (by ring)
      have h1 : HasDerivAt (fun t : ℝ => -(t * Real.sin (ω * (1 - t)) / ω))
          (-(Real.sin (ω * (1 - z)) / ω) + z * Real.cos (ω * (1 - z))) z :=
        hasDerivAt_of_eq ((((hasDerivAt_id z).mul hlin.sin).div_const ω).neg) (by dsimp only [id_eq]; field_simp [hω] <;> ring)
      have h2 : HasDerivAt (fun t : ℝ => Real.cos (ω * (1 - t)) / ω ^ 2)
          (Real.sin (ω * (1 - z)) / ω) z :=
        hasDerivAt_of_eq (hlin.cos.div_const (ω ^ 2)) (by field_simp [hω] <;> ring)
      refine hasDerivAt_of_eq (h1.add h2) ?_
      have harg : ω * (1 - z) = 2 * Real.pi * (1 - z) * x := by dsimp only [ω]; ring
      rw [harg]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun z : ℝ => z * Real.cos (2 * Real.pi * (1 - z) * x))).intervalIntegrable 0 1)
    rw [hftc]
    dsimp only [F]
    simp only [sub_self, mul_zero, Real.sin_zero, Real.cos_zero, zero_mul, zero_div, sub_zero, neg_zero, zero_add]
    unfold sincPi; rw [if_neg hx, div_pow]
    have hcos : Real.cos (ω * 1) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [mul_one, show ω = 2 * (Real.pi * x) by dsimp [ω]; ring, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
    rw [hcos]
    dsimp only [ω]
    field_simp [Real.pi_ne_zero, hx] <;> ring

/-- The Fourier integral `K(A, x) = 2 ∫_0^1 psiHat A z cos(2π (1-z) x) dz`. -/
private noncomputable def fourierK (A x : ℝ) : ℝ :=
  2 * ∫ z in (0 : ℝ)..1, psiHat A z * Real.cos (2 * Real.pi * (1 - z) * x)

private lemma hasDerivAt_fourierK {A : ℝ} (hA : 0 < A) (x : ℝ) :
    HasDerivAt (fun u => fourierK u x) (-x ^ 2 * fourierK A x - c_deriv A * sincPi x ^ 2) A := by
  set a0 := A / 2
  set b0 := 2 * A
  have ha0 : 0 < a0 := by positivity
  have hab : a0 ≤ b0 := by dsimp [a0, b0]; linarith
  have hAx : A ∈ Set.Ioo a0 b0 := ⟨by dsimp [a0]; linarith, by dsimp [b0]; linarith⟩
  set βb := Real.pi ^ 2 / b0
  have hβb : 0 < βb := by positivity
  set C := (1 / (4 * Real.pi ^ 2)) * (8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2))
  set S3 := ∑' j : ℕ, ((((j + 1 : ℕ) : ℝ) + 2) ^ 3 * Real.exp (-βb * (((j + 1 : ℕ) : ℝ) - 2) ^ 2))
  obtain ⟨Mc, hMc, hcbound⟩ := c_func_and_deriv_bound_Ioc (A := b0) (by positivity)
  set B := C * S3 + Mc
  have hB : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) (tsum_nonneg fun _ => by positivity)) hMc.le
  have hderiv_int : HasDerivAt (fun u => ∫ z in (0 : ℝ)..1, psiHat u z * Real.cos (2 * Real.pi * (1 - z) * x))
      (∫ z in (0 : ℝ)..1, ((1 / (4 * Real.pi ^ 2)) * psiHat_zz A z - z * c_deriv A) * Real.cos (2 * Real.pi * (1 - z) * x)) A := by
    refine hasDerivAt_intervalIntegral_Ioo
      (F := fun u z => psiHat u z * Real.cos (2 * Real.pi * (1 - z) * x))
      (F' := fun u z => ((1 / (4 * Real.pi ^ 2)) * psiHat_zz u z - z * c_deriv u) * Real.cos (2 * Real.pi * (1 - z) * x))
      zero_le_one hAx hB ?_ ?_ ?_ ?_
    · intro z hz u hu
      exact (hasDerivAt_psiHat_A (lt_trans ha0 hu.1) hz).mul_const _
    · intro z hz u hu
      have hu0 : 0 < u := lt_trans ha0 hu.1
      have hz2 : |z| ≤ 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]
      rw [abs_mul]
      have hcos : |Real.cos (2 * Real.pi * (1 - z) * x)| ≤ 1 := Real.abs_cos_le_one _
      have hzz : |(1 / (4 * Real.pi ^ 2)) * psiHat_zz u z| ≤ C * S3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (4 * Real.pi ^ 2))]
        unfold psiHat_zz
        have hdom : Summable (fun j : ℕ =>
            (8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
              ((((j + 1 : ℕ) : ℝ) + 2) ^ 3 * Real.exp (-βb * (((j + 1 : ℕ) : ℝ) - 2) ^ 2))) :=
          (summable_dualGauss_poly hβb 3 2 (by norm_num)).mul_left _
        have hle : ∀ j : ℕ, ‖((j + 1 : ℕ) : ℝ) * (dualGauss'' u (((j + 1 : ℕ) : ℝ) - z) - dualGauss'' u (((j + 1 : ℕ) : ℝ) + z))‖ ≤
            (8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
              ((((j + 1 : ℕ) : ℝ) + 2) ^ 3 * Real.exp (-βb * (((j + 1 : ℕ) : ℝ) - 2) ^ 2)) := by
          intro j
          set m : ℝ := ((j + 1 : ℕ) : ℝ)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m)]
          have hb := dualGauss''_uniform_bound ha0 hab ⟨hu.1.le, hu.2.le⟩ hz2 m (by positivity)
          have hm_le : m ≤ m + 2 := by linarith
          dsimp only [βb] at hb ⊢
          calc m * |dualGauss'' u (m - z) - dualGauss'' u (m + z)|
              ≤ (m + 2) * ((8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
                  ((m + 2) ^ 2 * Real.exp (-βb * (m - 2) ^ 2))) :=
                mul_le_mul hm_le hb (abs_nonneg _) (by positivity)
            _ = (8 * Real.pi ^ 2 * (Real.pi ^ 2 / a0 ^ 2 + 1 / (2 * a0)) * Real.sqrt (Real.pi / a0) * Real.exp (βb * 2 ^ 2)) *
                  ((m + 2) ^ 3 * Real.exp (-βb * (m - 2) ^ 2)) := by ring
        have hnorm := norm_tsum_le_tsum_norm (hdom.of_norm_bounded hle).norm
        have hsum_le := (hdom.of_norm_bounded hle).norm.tsum_le_tsum hle hdom
        rw [tsum_mul_left] at hsum_le
        rw [← Real.norm_eq_abs]
        have hmul := mul_le_mul_of_nonneg_left (hnorm.trans hsum_le) (by positivity : 0 ≤ 1 / (4 * Real.pi ^ 2))
        dsimp only [C, S3]; linarith
      have hcd : |z * c_deriv u| ≤ Mc := by
        rw [abs_mul, abs_of_nonneg hz.1]
        have h1 := (hcbound u ⟨hu0, hu.2.le⟩).2
        have he1 : Real.exp (-(Real.pi ^ 2) / (4 * u)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi]) (by positivity))
        calc z * |c_deriv u| ≤ 1 * (Mc * Real.exp (-(Real.pi ^ 2) / (4 * u))) :=
              mul_le_mul hz.2 h1 (abs_nonneg _) zero_le_one
          _ ≤ Mc := by nlinarith
      have htri : |(1 / (4 * Real.pi ^ 2)) * psiHat_zz u z - z * c_deriv u| ≤ B :=
        (abs_sub _ _).trans (by dsimp only [B]; linarith)
      exact (mul_le_mul htri hcos (abs_nonneg _) hB).trans (by linarith)
    · intro u hu
      have hsubIoo : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-(1 / 2) : ℝ) (3 / 2) := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hcont_psi : ContinuousOn (psiHat u) (Set.Icc 0 1) :=
        fun z hz => (hasDerivAt_psiHat_z (lt_trans ha0 hu.1) (hsubIoo hz)).continuousAt.continuousWithinAt
      exact hcont_psi.mul (by fun_prop : Continuous (fun z => Real.cos (2 * Real.pi * (1 - z) * x))).continuousOn
    · exact ((continuousOn_const.mul (continuousOn_psiHat_zz hA)).sub (continuousOn_id.mul continuousOn_const)).mul
        (by fun_prop : Continuous (fun z => Real.cos (2 * Real.pi * (1 - z) * x))).continuousOn
  have hsplit_int :
      2 * ∫ z in (0 : ℝ)..1, ((1 / (4 * Real.pi ^ 2)) * psiHat_zz A z - z * c_deriv A) * Real.cos (2 * Real.pi * (1 - z) * x) =
      -x ^ 2 * fourierK A x - c_deriv A * sincPi x ^ 2 := by
    have h1 : IntervalIntegrable (fun z => (1 / (4 * Real.pi ^ 2)) * (psiHat_zz A z * Real.cos (2 * Real.pi * (1 - z) * x))) volume 0 1 :=
      (((continuousOn_psiHat_zz hA).mul (by fun_prop : Continuous fun z : ℝ => Real.cos (2 * Real.pi * (1 - z) * x)).continuousOn).intervalIntegrable_of_Icc zero_le_one).const_mul _
    have h2 : IntervalIntegrable (fun z => c_deriv A * (z * Real.cos (2 * Real.pi * (1 - z) * x))) volume 0 1 :=
      ((by fun_prop : Continuous (fun z => z * Real.cos (2 * Real.pi * (1 - z) * x))).intervalIntegrable 0 1).const_mul _
    have hcongr : ∫ z in (0 : ℝ)..1, ((1 / (4 * Real.pi ^ 2)) * psiHat_zz A z - z * c_deriv A) * Real.cos (2 * Real.pi * (1 - z) * x) =
        ∫ z in (0 : ℝ)..1, ((1 / (4 * Real.pi ^ 2)) * (psiHat_zz A z * Real.cos (2 * Real.pi * (1 - z) * x)) -
          c_deriv A * (z * Real.cos (2 * Real.pi * (1 - z) * x))) :=
      intervalIntegral.integral_congr fun z _ => by ring
    rw [hcongr, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_psiHat_zz_cos hA x]
    have hs := two_mul_integral_z_cos x
    have h2int : 2 * (c_deriv A * ∫ z in (0 : ℝ)..1, z * Real.cos (2 * Real.pi * (1 - z) * x)) =
        c_deriv A * sincPi x ^ 2 := by rw [← hs]; ring
    have h1int : 2 * (1 / (4 * Real.pi ^ 2) * (-(2 * Real.pi * x) ^ 2 * ∫ z in (0 : ℝ)..1, psiHat A z * Real.cos (2 * Real.pi * (1 - z) * x))) =
        -x ^ 2 * fourierK A x := by unfold fourierK; field_simp [Real.pi_ne_zero] <;> ring
    linarith
  unfold fourierK
  exact hasDerivAt_of_eq (hderiv_int.const_mul 2) hsplit_int

/-- Limit `fourierK A x → 1` as `A → 0+`. -/
private lemma fourierK_tendsto_one (x : ℝ) :
    Tendsto (fun A => fourierK A x) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  -- Main term: `2 ∫_0^1 dualGauss A (1 - z) cos(2π (1-z) x) dz → 1`
  have hmain : Tendsto (fun A : ℝ => 2 * ∫ z in (0 : ℝ)..1, dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    -- Substitute `ξ = 1 - z`: `2 ∫_0^1 dualGauss A ξ cos(2π ξ x) dξ`
    have hsubst : ∀ A : ℝ, (2 * ∫ z in (0 : ℝ)..1, dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x)) =
        (2 * ∫ ξ in (0 : ℝ)..1, dualGauss A ξ) +
          2 * ∫ ξ in (0 : ℝ)..1, dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1) := by
      intro A
      have hcomp := intervalIntegral.integral_comp_sub_left
        (fun ξ => dualGauss A ξ * Real.cos (2 * Real.pi * ξ * x)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      simp only [sub_zero, sub_self] at hcomp
      rw [hcomp]
      have h1 : IntervalIntegrable (fun ξ => dualGauss A ξ) volume 0 1 :=
        (by unfold dualGauss; fun_prop : Continuous fun ξ : ℝ => dualGauss A ξ).intervalIntegrable 0 1
      have h2 : IntervalIntegrable (fun ξ => dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1)) volume 0 1 :=
        (by unfold dualGauss; fun_prop : Continuous fun ξ : ℝ => dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1)).intervalIntegrable 0 1
      have hadd := intervalIntegral.integral_add h1 h2
      have hcongr : ∫ ξ in (0 : ℝ)..1, (dualGauss A ξ + dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1)) =
          ∫ ξ in (0 : ℝ)..1, dualGauss A ξ * Real.cos (2 * Real.pi * ξ * x) :=
        intervalIntegral.integral_congr fun ξ _ => by ring
      rw [hcongr] at hadd; linarith
    simp_rw [hsubst]
    -- Part A: `2 ∫_0^1 dualGauss A ξ dξ → 1`
    have hgauss : Tendsto (fun A : ℝ => 2 * ∫ ξ in (0 : ℝ)..1, dualGauss A ξ)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have heq : ∀ A : ℝ, 0 < A →
          2 * ∫ ξ in (0 : ℝ)..1, dualGauss A ξ =
            (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..(Real.pi / Real.sqrt A), Real.exp (-t ^ 2) := by
        intro A hA
        set s := Real.pi / Real.sqrt A
        have hs : 0 < s := div_pos Real.pi_pos (Real.sqrt_pos.mpr hA)
        have hcomp := intervalIntegral.integral_comp_mul_left (fun t => Real.exp (-t ^ 2)) (a := (0 : ℝ)) (b := 1) hs.ne'
        simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
        unfold dualGauss
        rw [intervalIntegral.integral_const_mul]
        have harg : ∀ ξ : ℝ, -(Real.pi ^ 2 / A) * ξ ^ 2 = -(s * ξ) ^ 2 := by
          intro ξ; dsimp [s]; rw [mul_pow, div_pow, Real.sq_sqrt hA.le]; ring
        simp_rw [harg, hcomp]
        have hpref : 2 * Real.sqrt (Real.pi / A) * s⁻¹ = 2 / Real.sqrt Real.pi := by
          rw [Real.sqrt_div Real.pi_pos.le]
          dsimp [s]
          have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
          have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
          field_simp [hspi, hsA, Real.pi_ne_zero]
          nlinarith
        rw [← mul_assoc, ← mul_assoc, hpref]
      have htop : Tendsto (fun A : ℝ => Real.pi / Real.sqrt A) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
        have hrt : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with A hA; exact Real.sqrt_pos.mpr hA
        have hinv := tendsto_inv_nhdsGT_zero.comp hrt
        have hmul := Filter.Tendsto.const_mul_atTop Real.pi_pos hinv
        exact hmul.congr fun A => by dsimp only [Function.comp_apply]; ring
      have hint_g : Integrable (fun t : ℝ => Real.exp (-t ^ 2)) volume := by
        simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) zero_lt_one
      have hfull : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
        simpa using integral_gaussian (1 : ℝ)
      have hsym_int : Tendsto (fun R : ℝ => ∫ t in (-R)..R, Real.exp (-t ^ 2)) atTop
          (nhds (Real.sqrt Real.pi)) := by
        rw [← hfull]
        exact intervalIntegral_tendsto_integral (μ := (volume : Measure ℝ)) hint_g
          Filter.tendsto_neg_atTop_atBot tendsto_id
      have hhalf_eq : ∀ R : ℝ, 2 * ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2) = ∫ t in (-R)..R, Real.exp (-t ^ 2) := by
        intro R
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := R) (f := fun t : ℝ => Real.exp (-t ^ 2))
        simp only [neg_zero, neg_sq] at hcomp
        have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ))
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable (μ := (volume : Measure ℝ)) (-R) 0)
          ((by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable (μ := (volume : Measure ℝ)) 0 R)
        linarith
      have hint_Ioi : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, Real.exp (-t ^ 2)) atTop
          (nhds (Real.sqrt Real.pi / 2)) :=
        (hsym_int.div_const 2).congr fun R => by rw [← hhalf_eq R]; ring
      have hprod := (hint_Ioi.comp htop).const_mul (2 / Real.sqrt Real.pi)
      have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
        have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        field_simp [hspi]
      rw [h1] at hprod
      exact hprod.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun A hA => (heq A hA).symm)
    -- Part B: `2 ∫_0^1 dualGauss A ξ (cos(2π ξ x) - 1) dξ → 0`
    have herr : Tendsto (fun A : ℝ => 2 * ∫ ξ in (0 : ℝ)..1, dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      refine squeeze_zero_norm' (a := fun A => (2 * |x| / Real.sqrt Real.pi) * Real.sqrt A) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with A hA
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
        have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := (volume : Measure ℝ)) zero_le_one
          (f := fun ξ => dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1))
        have hmono : ∫ ξ in (0 : ℝ)..1, |dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1)| ≤
            ∫ ξ in (0 : ℝ)..1, (2 * Real.pi * |x|) * (ξ * dualGauss A ξ) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            ((by unfold dualGauss; fun_prop : Continuous fun ξ : ℝ => |dualGauss A ξ * (Real.cos (2 * Real.pi * ξ * x) - 1)|).intervalIntegrable 0 1)
            ((by unfold dualGauss; fun_prop : Continuous fun ξ : ℝ => (2 * Real.pi * |x|) * (ξ * dualGauss A ξ)).intervalIntegrable 0 1) fun ξ hξ => ?_
          rw [abs_mul, abs_of_nonneg (by unfold dualGauss; positivity)]
          have hlip : |Real.cos (2 * Real.pi * ξ * x) - 1| ≤ 2 * Real.pi * |x| * ξ := by
            have := Real.abs_cos_sub_cos_le (2 * Real.pi * ξ * x) 0
            simp only [Real.cos_zero, sub_zero, abs_mul, abs_two,
              abs_of_pos Real.pi_pos, abs_of_nonneg hξ.1] at this
            linarith
          nlinarith [show 0 ≤ dualGauss A ξ by unfold dualGauss; positivity]
        have hint_ξ : ∫ ξ in (0 : ℝ)..1, ξ * dualGauss A ξ ≤ Real.sqrt A / (2 * Real.pi * Real.sqrt Real.pi) := by
          have hA0' : 0 < A := hA
          set β := Real.pi ^ 2 / A
          have hβ : 0 < β := by positivity
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
            (f := fun ξ => -(Real.sqrt (Real.pi / A) / (2 * β)) * Real.exp (-β * ξ ^ 2))
            (f' := fun ξ => ξ * dualGauss A ξ)
            (fun ξ _ => by
              have hlin : HasDerivAt (fun t : ℝ => -β * t ^ 2) (-2 * β * ξ) ξ :=
                hasDerivAt_of_eq ((hasDerivAt_sq' ξ).const_mul (-β)) (by ring)
              refine hasDerivAt_of_eq (hlin.exp.const_mul (-(Real.sqrt (Real.pi / A) / (2 * β)))) ?_
              unfold dualGauss; dsimp [β]; field_simp [hA.ne', Real.pi_ne_zero] <;> ring)
            ((by unfold dualGauss; fun_prop : Continuous fun ξ : ℝ => ξ * dualGauss A ξ).intervalIntegrable 0 1)
          rw [hftc]
          simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one, one_pow]
          have hpos : 0 ≤ Real.sqrt (Real.pi / A) / (2 * β) * Real.exp (-β) := by positivity
          have hsimp : Real.sqrt (Real.pi / A) / (2 * β) = Real.sqrt A / (2 * Real.pi * Real.sqrt Real.pi) := by
            have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
            have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
            rw [Real.sqrt_div Real.pi_pos.le]
            dsimp [β]
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc Real.sqrt Real.pi / Real.sqrt A * (2 * Real.pi * Real.sqrt Real.pi)
                = 2 * Real.pi * (Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.sqrt A := by ring
              _ = 2 * Real.pi * Real.pi / Real.sqrt A := by rw [Real.mul_self_sqrt Real.pi_pos.le]
              _ = Real.sqrt A * (2 * Real.pi ^ 2 / (Real.sqrt A * Real.sqrt A)) := by field_simp [hsA] <;> ring
              _ = Real.sqrt A * (2 * (Real.pi ^ 2 / A)) := by rw [Real.mul_self_sqrt hA.le]; ring
          linarith
        rw [intervalIntegral.integral_const_mul] at hmono
        have hstep := h1.trans (hmono.trans (mul_le_mul_of_nonneg_left hint_ξ (by positivity)))
        have hsimp2 : 2 * (2 * Real.pi * |x| * (Real.sqrt A / (2 * Real.pi * Real.sqrt Real.pi))) =
            2 * |x| / Real.sqrt Real.pi * Real.sqrt A := by
          have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [Real.pi_ne_zero, hspi]
        linarith
      · simpa using ((Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).const_mul
          (2 * |x| / Real.sqrt Real.pi)
    simpa using hgauss.add herr
  -- Remainder `fourierK A x - 2 ∫_0^1 dualGauss A (1-z) cos(2π(1-z)x) dz → 0`
  have hrem : Tendsto (fun A : ℝ => fourierK A x -
      2 * ∫ z in (0 : ℝ)..1, dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    -- For `0 < A ≤ 1` and `z ∈ [0, 1]`, `|psiHat A z - dualGauss A (1-z)| ≤ C_rem * √(π/A) exp(-π²/(2A)) + c_func A`!
    set S1 := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)
    have hsum1 : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
      refine (summable_c_term (by positivity : 0 < Real.pi ^ 2 / 2)).of_nonneg_of_le (fun _ => by positivity) fun j => ?_
      have hm1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      have hle : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)
    have hS1_nn : 0 ≤ S1 := tsum_nonneg fun _ => by positivity
    set C_rem := 2 * (1 + 4 * S1)
    have hbound : ∀ A ∈ Set.Ioo (0 : ℝ) 1,
        |fourierK A x - 2 * ∫ z in (0 : ℝ)..1, dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x)| ≤
          2 * (C_rem * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) + c_func A) := by
      intro A ⟨hA0, hA1⟩
      set β := Real.pi ^ 2 / A
      have hβ : Real.pi ^ 2 ≤ β := by dsimp [β]; rw [le_div_iff₀ hA0]; nlinarith [sq_nonneg Real.pi]
      have hβ0 : 0 < β := by positivity
      have hsubIoo : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-(1 / 2) : ℝ) (3 / 2) := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have hcont_psi : ContinuousOn (psiHat A) (Set.Icc 0 1) :=
        fun z hz => (hasDerivAt_psiHat_z hA0 (hsubIoo hz)).continuousAt.continuousWithinAt
      have hint1 : IntervalIntegrable (fun z => psiHat A z * Real.cos (2 * Real.pi * (1 - z) * x)) volume 0 1 :=
        (hcont_psi.mul (by fun_prop : Continuous fun z : ℝ => Real.cos (2 * Real.pi * (1 - z) * x)).continuousOn).intervalIntegrable_of_Icc zero_le_one
      have hint2 : IntervalIntegrable (fun z => dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x)) volume 0 1 :=
        (by unfold dualGauss; fun_prop : Continuous fun z : ℝ => dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x)).intervalIntegrable 0 1
      unfold fourierK
      rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2, abs_mul, abs_of_pos zero_lt_two]
      refine mul_le_mul_of_nonneg_left ?_ zero_le_two
      have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := (volume : Measure ℝ)) zero_le_one
        (f := fun z => psiHat A z * Real.cos (2 * Real.pi * (1 - z) * x) -
          dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x))
      refine h1.trans ?_
      have h2 : ∫ z in (0 : ℝ)..1, |psiHat A z * Real.cos (2 * Real.pi * (1 - z) * x) -
            dualGauss A (1 - z) * Real.cos (2 * Real.pi * (1 - z) * x)| ≤
          ∫ _z in (0 : ℝ)..1, (C_rem * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) + c_func A) := by
        refine intervalIntegral.integral_mono_on zero_le_one (hint1.sub hint2).abs intervalIntegrable_const fun z hz => ?_
        rw [← sub_mul, abs_mul]
        have hcos : |Real.cos (2 * Real.pi * (1 - z) * x)| ≤ 1 := Real.abs_cos_le_one _
        suffices hpt : |psiHat A z - dualGauss A (1 - z)| ≤
            C_rem * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) + c_func A by
          exact (mul_le_mul hpt hcos (abs_nonneg _) ((abs_nonneg _).trans hpt)).trans (by linarith)
        -- Split `j = 0` from `psiHat A z`!
        have hs_psi : Summable (fun j : ℕ => ((j + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 : ℕ) : ℝ) + z))) := by
          have hdom := (summable_dualGauss_poly hβ0 1 2 (by norm_num)).mul_left
            (2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2))
          refine hdom.of_norm_bounded fun j => ?_
          set m : ℝ := ((j + 1 : ℕ) : ℝ)
          have hle := exp_dualGauss_uniform hA0 le_rfl (by norm_num : (0 : ℝ) ≤ 2) ⟨le_rfl, le_rfl⟩
            (z := z) (by rw [abs_le]; constructor <;> linarith [hz.1, hz.2]) m (Nat.cast_nonneg (j + 1))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg (j + 1) : 0 ≤ m)]
          unfold dualGauss
          have hsub : |Real.sqrt (Real.pi / A) * Real.exp (-β * (m - z) ^ 2) -
                Real.sqrt (Real.pi / A) * Real.exp (-β * (m + z) ^ 2)| ≤
              Real.sqrt (Real.pi / A) * Real.exp (-β * (m - z) ^ 2) +
              Real.sqrt (Real.pi / A) * Real.exp (-β * (m + z) ^ 2) :=
            (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
          have h1 := mul_le_mul_of_nonneg_left hle.1 (Real.sqrt_nonneg (Real.pi / A))
          have h2 := mul_le_mul_of_nonneg_left hle.2 (Real.sqrt_nonneg (Real.pi / A))
          have hm_le : m ≤ (m + 2) ^ 1 := by rw [pow_one]; linarith
          calc m * |Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m - z) ^ 2) -
                  Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + z) ^ 2)|
              ≤ (m + 2) ^ 1 * (2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * Real.exp (-β * (m - 2) ^ 2)) :=
                mul_le_mul hm_le (by dsimp only [β] at h1 h2 ⊢; linarith) (abs_nonneg _) (by positivity)
            _ = 2 * Real.sqrt (Real.pi / A) * Real.exp (β * 2 ^ 2) * ((m + 2) ^ 1 * Real.exp (-β * (m - 2) ^ 2)) := by ring
        unfold psiHat
        rw [hs_psi.tsum_eq_zero_add]
        simp only [Nat.zero_add, Nat.cast_one, one_mul]
        have hrew : dualGauss A (1 - z) - dualGauss A (1 + z) +
            (∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))) -
            z * c_func A - dualGauss A (1 - z) =
            (-dualGauss A (1 + z) + ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))) -
            z * c_func A := by ring
        rw [hrew]
        have hg1 : |dualGauss A (1 + z)| ≤ Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) := by
          unfold dualGauss; rw [abs_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          apply Real.exp_le_exp.mpr
          have : (1 : ℝ) ≤ (1 + z) ^ 2 := by nlinarith [hz.1]
          have : -(Real.pi ^ 2 / A) * (1 + z) ^ 2 ≤ -(Real.pi ^ 2 / A) := by nlinarith
          have : -(Real.pi ^ 2 / A) ≤ -(Real.pi ^ 2) / (2 * A) := by
            have : 0 < Real.pi ^ 2 / (2 * A) := by positivity
            linarith [show -(Real.pi ^ 2 / A) = -(Real.pi ^ 2) / (2 * A) - Real.pi ^ 2 / (2 * A) by ring]
          linarith
        have htail_sum : |∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))| ≤
            4 * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) * S1 := by
          have hdom := hsum1.mul_left (4 * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)))
          have hle_j : ∀ j : ℕ, ‖((j + 1 + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))‖ ≤
              4 * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) *
                (((j + 1 : ℕ) : ℝ) * Real.exp (-(Real.pi ^ 2 / 2) * ((j + 1 : ℕ) : ℝ) ^ 2)) := by
            intro j
            set m : ℝ := ((j + 1 : ℕ) : ℝ)
            have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_pos j
            have hcast : ((j + 1 + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
            rw [hcast, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m + 1)]
            have hm_le : m + 1 ≤ 2 * m := by linarith
            have hexp_ge : ∀ w : ℝ, m ≤ w → Real.exp (-β * w ^ 2) ≤ Real.exp (-(Real.pi ^ 2) / (2 * A)) * Real.exp (-(Real.pi ^ 2 / 2) * m ^ 2) := by
              intro w hw
              rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
              have hw2 : m ^ 2 ≤ w ^ 2 := by nlinarith
              have hm2 : 1 ≤ m ^ 2 := by nlinarith
              have h1 : -(Real.pi ^ 2 / A) * w ^ 2 ≤ -(Real.pi ^ 2 / A) * m ^ 2 := by nlinarith [show 0 ≤ Real.pi ^ 2 / A by positivity]
              have h2 : -(Real.pi ^ 2 / A) * m ^ 2 = -(Real.pi ^ 2 / (2 * A)) * m ^ 2 - (Real.pi ^ 2 / (2 * A)) * m ^ 2 := by ring
              have h3 : -(Real.pi ^ 2 / (2 * A)) * m ^ 2 ≤ -(Real.pi ^ 2) / (2 * A) := by
                have : 0 ≤ Real.pi ^ 2 / (2 * A) := by positivity
                nlinarith [show -(Real.pi ^ 2 / (2 * A)) * 1 = -(Real.pi ^ 2) / (2 * A) by ring]
              have h4 : -(Real.pi ^ 2 / (2 * A)) * m ^ 2 ≤ -(Real.pi ^ 2 / 2) * m ^ 2 := by
                have : Real.pi ^ 2 / 2 ≤ Real.pi ^ 2 / (2 * A) :=
                  div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
                nlinarith [sq_nonneg m]
              dsimp only [β]; linarith
            unfold dualGauss
            have hsub : |Real.sqrt (Real.pi / A) * Real.exp (-β * (m + 1 - z) ^ 2) -
                  Real.sqrt (Real.pi / A) * Real.exp (-β * (m + 1 + z) ^ 2)| ≤
                Real.sqrt (Real.pi / A) * Real.exp (-β * (m + 1 - z) ^ 2) +
                Real.sqrt (Real.pi / A) * Real.exp (-β * (m + 1 + z) ^ 2) :=
              (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)])
            have he1 := mul_le_mul_of_nonneg_left (hexp_ge (m + 1 - z) (by linarith [hz.2])) (Real.sqrt_nonneg (Real.pi / A))
            have he2 := mul_le_mul_of_nonneg_left (hexp_ge (m + 1 + z) (by linarith [hz.1])) (Real.sqrt_nonneg (Real.pi / A))
            have habs : |Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + 1 - z) ^ 2) -
                  Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + 1 + z) ^ 2)| ≤
                2 * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) * Real.exp (-(Real.pi ^ 2 / 2) * m ^ 2) := by
              dsimp only [β] at he1 he2 ⊢; linarith
            calc (m + 1) * |Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + 1 - z) ^ 2) -
                    Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2 / A) * (m + 1 + z) ^ 2)|
                ≤ (2 * m) * (2 * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) * Real.exp (-(Real.pi ^ 2 / 2) * m ^ 2)) :=
                  mul_le_mul hm_le habs (abs_nonneg _) (by positivity)
              _ = 4 * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) * (m * Real.exp (-(Real.pi ^ 2 / 2) * m ^ 2)) := by ring
          have hnorm := norm_tsum_le_tsum_norm (hdom.of_norm_bounded hle_j).norm
          have hsum_le := (hdom.of_norm_bounded hle_j).norm.tsum_le_tsum hle_j hdom
          rw [tsum_mul_left] at hsum_le
          rw [← Real.norm_eq_abs]
          exact hnorm.trans hsum_le
        have hzc : |z * c_func A| ≤ c_func A := by
          rw [abs_mul, abs_of_nonneg hz.1, abs_of_pos (c_func_pos hA0)]
          nlinarith [c_func_pos hA0, hz.2]
        have htri : |(-dualGauss A (1 + z) + ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) *
              (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))) - z * c_func A| ≤
            |dualGauss A (1 + z)| +
              |∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) * (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))| +
              |z * c_func A| := by
          have h1 := abs_sub (-dualGauss A (1 + z) + ∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) *
              (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z))) (z * c_func A)
          have h2 := abs_add_le (-dualGauss A (1 + z)) (∑' j : ℕ, ((j + 1 + 1 : ℕ) : ℝ) *
              (dualGauss A (((j + 1 + 1 : ℕ) : ℝ) - z) - dualGauss A (((j + 1 + 1 : ℕ) : ℝ) + z)))
          rw [abs_neg] at h2; linarith
        have hCrem_ge : (1 + 4 * S1) * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) ≤
            C_rem * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) := by
          dsimp only [C_rem]
          have hnn : 0 ≤ (1 + 4 * S1) * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) := by positivity
          linarith
        linarith
      simpa using h2
    refine squeeze_zero_norm' (a := fun A => 2 * (C_rem * Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)) + c_func A)) ?_ ?_
    · filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with A hA
      rw [Real.norm_eq_abs]; exact hbound A hA
    · have hexp_lim : Tendsto (fun A : ℝ => Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (2 * A)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        -- Bound `√(π/A) exp(-π²/(2A)) ≤ (1/√π) * (π/A) * exp(-π²/(4A)) * exp(-π²/(4A)) ≤ K * exp(-π²/(4A)) → 0`
        refine squeeze_zero_norm' (a := fun A => (4 / Real.pi + 1) * Real.exp (-(Real.pi ^ 2) / (4 * A))) ?_ ?_
        · filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))] with A ⟨hA0, _⟩
          have hA0' : 0 < A := hA0
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hrt : Real.sqrt (Real.pi / A) ≤ Real.pi / A + 1 := by
            have : (Real.sqrt (Real.pi / A) - 1) ^ 2 ≥ 0 := sq_nonneg _
            have hsq : Real.sqrt (Real.pi / A) ^ 2 = Real.pi / A := Real.sq_sqrt (by positivity)
            nlinarith [Real.sqrt_nonneg (Real.pi / A)]
          have h1 : (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (4 * A)) ≤ 4 / Real.pi := by
            have hq := pow_mul_exp_neg_le (by positivity : 0 < Real.pi ^ 2 / 4) (by positivity : 0 ≤ 1 / A) 1
            simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hq
            have harg : -(Real.pi ^ 2 / 4) * (1 / A) = -(Real.pi ^ 2) / (4 * A) := by ring
            rw [harg] at hq
            have := mul_le_mul_of_nonneg_left hq Real.pi_pos.le
            have hL : Real.pi * (1 / A * Real.exp (-(Real.pi ^ 2) / (4 * A))) = Real.pi / A * Real.exp (-(Real.pi ^ 2) / (4 * A)) := by ring
            have hR : Real.pi * (1 / (Real.pi ^ 2 / 4)) = 4 / Real.pi := by field_simp [Real.pi_ne_zero]
            linarith
          have hsplit : Real.exp (-(Real.pi ^ 2) / (2 * A)) =
              Real.exp (-(Real.pi ^ 2) / (4 * A)) * Real.exp (-(Real.pi ^ 2) / (4 * A)) := by
            rw [← Real.exp_add]; congr 1; ring
          have he1 : Real.exp (-(Real.pi ^ 2) / (4 * A)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg Real.pi]) (by positivity))
          rw [hsplit]
          have hstep : Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (4 * A)) ≤ 4 / Real.pi + 1 := by
            have := mul_le_mul_of_nonneg_right hrt (Real.exp_nonneg (-(Real.pi ^ 2) / (4 * A)))
            linarith
          calc Real.sqrt (Real.pi / A) * (Real.exp (-(Real.pi ^ 2) / (4 * A)) * Real.exp (-(Real.pi ^ 2) / (4 * A)))
              = (Real.sqrt (Real.pi / A) * Real.exp (-(Real.pi ^ 2) / (4 * A))) * Real.exp (-(Real.pi ^ 2) / (4 * A)) := by ring
            _ ≤ (4 / Real.pi + 1) * Real.exp (-(Real.pi ^ 2) / (4 * A)) :=
                mul_le_mul_of_nonneg_right hstep (Real.exp_nonneg _)
        · have hinv : Tendsto (fun u : ℝ => (4 * u)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
            have h4 : Tendsto (fun u : ℝ => 4 * u) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
              refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
              · simpa using ((continuous_const_mul (4 : ℝ)).continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos (by norm_num) hu
            exact tendsto_inv_nhdsGT_zero.comp h4
          have hneg : Tendsto (fun u : ℝ => -(Real.pi ^ 2) / (4 * u)) (nhdsWithin 0 (Set.Ioi 0)) atBot := by
            have := Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.const_mul_atTop (by positivity : 0 < Real.pi ^ 2) hinv)
            refine this.congr fun u => by dsimp only [Function.comp_apply]; ring
          simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul _
      have hcomb := ((hexp_lim.const_mul C_rem).add c_func_tendsto_zero).const_mul 2
      simpa only [mul_zero, add_zero] using hcomb.congr fun A => by ring
  have hsum := hmain.add hrem
  rw [add_zero] at hsum
  exact hsum.congr fun A => by ring

/-- Exact Fourier inversion for `h_func A x` on `[-1, 1]` for EVERY `A > 0` and EVERY `x : ℝ`! -/
theorem h_func_eq_fourier {A : ℝ} (hA : 0 < A) (x : ℝ) :
    h_func A x = ∫ ξ in (-1 : ℝ)..1, h_hat A ξ * Real.cos (2 * Real.pi * ξ * x) := by
  -- Step 1: Show `fourierK A x = h_func A x` by integrating `d/du [exp(u x²) fourierK u x] = -exp(u x²) c'(u) s(x)²`
  have hK_eq : fourierK A x = h_func A x := by
    have hint_f : IntervalIntegrable (fun u => Real.exp (u * x ^ 2) * c_deriv u) volume 0 A := by
      have h1 := (intervalIntegrable_exp_mul_c_deriv hA x).const_mul (Real.exp (A * x ^ 2))
      have hfun : (fun u : ℝ => Real.exp (A * x ^ 2) * (Real.exp (-(A - u) * x ^ 2) * c_deriv u)) =
          (fun u : ℝ => Real.exp (u * x ^ 2) * c_deriv u) :=
        funext fun u => by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      exact hfun ▸ h1
    have hev : (fun ε : ℝ => Real.exp (A * x ^ 2) * fourierK A x - Real.exp (ε * x ^ 2) * fourierK ε x) =ᶠ[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε : ℝ => -sincPi x ^ 2 * ∫ u in ε..A, Real.exp (u * x ^ 2) * c_deriv u) := by
      filter_upwards [inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA))] with ε ⟨hε0, hεA⟩
      have hderiv : ∀ u ∈ Set.uIcc ε A,
          HasDerivAt (fun t => Real.exp (t * x ^ 2) * fourierK t x)
            (-sincPi x ^ 2 * (Real.exp (u * x ^ 2) * c_deriv u)) u := by
        intro u hu
        rw [Set.uIcc_of_le hεA.le] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hε0 hu.1
        have he : HasDerivAt (fun t : ℝ => Real.exp (t * x ^ 2)) (x ^ 2 * Real.exp (u * x ^ 2)) u :=
          hasDerivAt_of_eq (((hasDerivAt_id u).mul_const (x ^ 2)).exp) (by dsimp only [id_eq]; ring)
        exact hasDerivAt_of_eq (he.mul (hasDerivAt_fourierK hu0 x)) (by ring)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((hint_f.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε0.le hεA.le))).const_mul (-sincPi x ^ 2))
      rw [intervalIntegral.integral_const_mul] at hftc
      exact hftc.symm
    have hlimL : Tendsto (fun ε : ℝ => Real.exp (A * x ^ 2) * fourierK A x - Real.exp (ε * x ^ 2) * fourierK ε x)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (A * x ^ 2) * fourierK A x - 1)) := by
      have he : Tendsto (fun ε : ℝ => Real.exp (ε * x ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa using ((by fun_prop : Continuous (fun ε : ℝ => Real.exp (ε * x ^ 2))).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds
      simpa using tendsto_const_nhds.sub (he.mul (fourierK_tendsto_one x))
    have hlimR : Tendsto (fun ε : ℝ => -sincPi x ^ 2 * ∫ u in ε..A, Real.exp (u * x ^ 2) * c_deriv u)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (-sincPi x ^ 2 * ∫ u in (0 : ℝ)..A, Real.exp (u * x ^ 2) * c_deriv u)) := by
      have hcont : ContinuousOn (fun ε => ∫ u in ε..A, Real.exp (u * x ^ 2) * c_deriv u) (Set.Icc 0 A) := by
        have h1 : ContinuousOn (fun ε => ∫ u in (0 : ℝ)..ε, Real.exp (u * x ^ 2) * c_deriv u) (Set.uIcc 0 A) :=
          intervalIntegral.continuousOn_primitive_interval' (a := (0 : ℝ)) hint_f Set.left_mem_uIcc
        have h2 : ∀ ε ∈ Set.Icc 0 A, ∫ u in ε..A, Real.exp (u * x ^ 2) * c_deriv u =
            (∫ u in (0 : ℝ)..A, Real.exp (u * x ^ 2) * c_deriv u) -
              ∫ u in (0 : ℝ)..ε, Real.exp (u * x ^ 2) * c_deriv u := by
          intro ε hε
          have h0ε := hint_f.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hε.1 hε.2))
          have hεA := hint_f.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hε.1 hε.2))
          linarith [intervalIntegral.integral_add_adjacent_intervals h0ε hεA]
        exact (continuousOn_const.sub (by simpa [Set.uIcc_of_le hA.le] using h1)).congr h2
      have hnhds : Set.Icc 0 A ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Filter.mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hA)))
          fun u ⟨hu0, huA⟩ => ⟨hu0.le, huA.le⟩
      exact ((hcont 0 ⟨le_rfl, hA.le⟩).mono_left (by rw [nhdsWithin_le_iff]; exact hnhds)).const_mul _
    have hident := tendsto_nhds_unique hlimL (hlimR.congr' hev.symm)
    have hmul := congr_arg (fun t => Real.exp (-A * x ^ 2) * t) hident
    have hcancel : Real.exp (-A * x ^ 2) * (Real.exp (A * x ^ 2) * fourierK A x) = fourierK A x := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    have hRint : Real.exp (-A * x ^ 2) * ∫ u in (0 : ℝ)..A, Real.exp (u * x ^ 2) * c_deriv u =
        ∫ u in (0 : ℝ)..A, Real.exp (-(A - u) * x ^ 2) * c_deriv u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    have hmul_rhs : Real.exp (-A * x ^ 2) * (-sincPi x ^ 2 * ∫ u in (0 : ℝ)..A, Real.exp (u * x ^ 2) * c_deriv u) =
        -sincPi x ^ 2 * (Real.exp (-A * x ^ 2) * ∫ u in (0 : ℝ)..A, Real.exp (u * x ^ 2) * c_deriv u) := by ring
    rw [mul_sub, mul_one, hcancel, hmul_rhs, hRint] at hmul
    unfold h_func R_func
    linarith
  -- Step 2: `∫ ξ in (-1)..1, h_hat A ξ cos(2π ξ x) = 2 ∫ ξ in 0..1, h_hat A ξ cos(2π ξ x) = fourierK A x`
  rw [← hK_eq]
  have heven : ∀ ξ : ℝ, h_hat A (-ξ) * Real.cos (2 * Real.pi * (-ξ) * x) =
      h_hat A ξ * Real.cos (2 * Real.pi * ξ * x) := by
    intro ξ
    have hh : h_hat A (-ξ) = h_hat A ξ := by unfold h_hat; simp [abs_neg]
    rw [hh, show 2 * Real.pi * (-ξ) * x = -(2 * Real.pi * ξ * x) by ring, Real.cos_neg]
  have hcont_01 : ContinuousOn (fun ξ => h_hat A ξ * Real.cos (2 * Real.pi * ξ * x)) (Set.Icc 0 1) := by
    have hsubIoo : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-(1 / 2) : ℝ) (3 / 2) := fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hcont_psi : ContinuousOn (psiHat A) (Set.Icc 0 1) :=
      fun z hz => (hasDerivAt_psiHat_z hA (hsubIoo hz)).continuousAt.continuousWithinAt
    have hcomp : ContinuousOn (fun ξ => psiHat A (1 - ξ)) (Set.Icc 0 1) :=
      hcont_psi.comp (by fun_prop : Continuous (fun ξ : ℝ => 1 - ξ)).continuousOn
        fun ξ hξ => ⟨by linarith [hξ.2], by linarith [hξ.1]⟩
    have hcongr : Set.EqOn (fun ξ => h_hat A ξ) (fun ξ => psiHat A (1 - ξ)) (Set.Icc 0 1) := by
      intro ξ hξ
      have h1 := psiHat_eq_h_hat hA (z := 1 - ξ) (by linarith [hξ.2]) (by linarith [hξ.1])
      simpa [sub_sub_cancel] using h1
    exact (hcomp.congr hcongr).mul (by fun_prop : Continuous fun ξ : ℝ => Real.cos (2 * Real.pi * ξ * x)).continuousOn
  have hint_01 : IntervalIntegrable (fun ξ => h_hat A ξ * Real.cos (2 * Real.pi * ξ * x)) volume 0 1 :=
    hcont_01.intervalIntegrable_of_Icc zero_le_one
  have hcont_m10 : ContinuousOn (fun ξ => h_hat A ξ * Real.cos (2 * Real.pi * ξ * x)) (Set.Icc (-1) 0) :=
    (hcont_01.comp continuous_neg.continuousOn fun ξ hξ => ⟨by linarith [hξ.2], by linarith [hξ.1]⟩).congr
      fun ξ _ => (heven ξ).symm
  have hint_m10 : IntervalIntegrable (fun ξ => h_hat A ξ * Real.cos (2 * Real.pi * ξ * x)) volume (-1) 0 :=
    hcont_m10.intervalIntegrable_of_Icc (by norm_num)
  have hsymm : ∫ ξ in (-1 : ℝ)..0, h_hat A ξ * Real.cos (2 * Real.pi * ξ * x) =
      ∫ ξ in (0 : ℝ)..1, h_hat A ξ * Real.cos (2 * Real.pi * ξ * x) := by
    have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1)
      (f := fun ξ => h_hat A ξ * Real.cos (2 * Real.pi * ξ * x))
    simp only [neg_zero] at h
    rw [← h]
    exact intervalIntegral.integral_congr fun ξ _ => heven ξ
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_m10 hint_01, hsymm, ← two_mul]
  unfold fourierK
  congr 1
  have hcomp := intervalIntegral.integral_comp_sub_left
    (fun ξ => h_hat A ξ * Real.cos (2 * Real.pi * ξ * x)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
  simp only [sub_zero, sub_self] at hcomp
  rw [← hcomp]
  refine intervalIntegral.integral_congr fun z hz => ?_
  rw [Set.uIcc_of_le zero_le_one] at hz
  rw [psiHat_eq_h_hat hA hz.1 hz.2]

end D4LayerOptimality

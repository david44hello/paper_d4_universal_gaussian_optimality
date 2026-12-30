-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# The one-dimensional theta factor for the checkerboard torus

We expand a finite product with two independent cutoffs. Extending the reciprocal
of the finite Euler product by zero to negative indices makes the coefficient
recurrence valid at both ends. Dominated convergence gives the Jacobi identity
on the unit circle. Poisson summation then identifies the Gaussian.
-/

@[expose] public section
noncomputable section

namespace Torus.Theta

open Filter Finset
open scoped Topology Real

variable {q : ℝ}

/-! ## A finite Laurent expansion -/

private def eulerFactor (q : ℝ) (k : ℤ) : ℝ := 1 - q ^ (2 * k)

private def euler (q : ℝ) (m : ℕ) : ℝ :=
  ∏ j ∈ range m, eulerFactor q (j + 1)

private def reciprocal (q : ℝ) (k : ℤ) : ℝ :=
  if 0 ≤ k then (euler q k.toNat)⁻¹ else 0

private lemma eulerFactor_nat (q : ℝ) (j : ℕ) :
    eulerFactor q (j + 1) = 1 - q ^ (2 * (j + 1)) := by
  unfold eulerFactor
  rw [← zpow_natCast]
  push_cast
  rfl

private lemma eulerFactor_pos (hq : 0 < q) (hq1 : q < 1) (j : ℕ) :
    0 < eulerFactor q (j + 1) := by
  rw [eulerFactor_nat]
  exact sub_pos.mpr (pow_lt_one₀ hq.le hq1 (by omega))

private lemma euler_succ (q : ℝ) (m : ℕ) :
    euler q (m + 1) = euler q m * eulerFactor q (m + 1) :=
  prod_range_succ _ _

private lemma reciprocal_pred (hq : 0 < q) (hq1 : q < 1) (k : ℤ) :
    reciprocal q (k - 1) = eulerFactor q k * reciprocal q k := by
  rcases lt_trichotomy k 0 with h | rfl | h
  · simp [reciprocal, not_le.mpr h, show ¬ 1 ≤ k by omega]
  · simp [reciprocal, eulerFactor]
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
    simp only [reciprocal, add_sub_cancel_right, Int.natCast_nonneg, ↓reduceIte,
      Int.toNat_natCast, show 0 ≤ (j : ℤ) + 1 by omega, show ((j : ℤ) + 1).toNat = j + 1 by omega]
    rw [euler_succ, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ (eulerFactor_pos hq hq1 j).ne', one_mul]

private lemma eulerFactor_add (hq : 0 < q) (a b : ℤ) :
    eulerFactor q (a + b) = eulerFactor q a + q ^ (2 * a) * eulerFactor q b := by
  unfold eulerFactor
  rw [mul_add, zpow_add₀ hq.ne']
  ring

private def weight (q : ℝ) (m n : ℕ) (k : ℤ) : ℝ :=
  euler q (m + n) * reciprocal q (m - k) * reciprocal q (n + k) * q ^ (k ^ 2)

private lemma weight_step (hq : 0 < q) (hq1 : q < 1) (m n : ℕ) (k : ℤ) :
    weight q (m + 1) n k =
      weight q m n k + q ^ (2 * m + 1) * weight q m n (k - 1) := by
  have hpow : q ^ (2 * m + 1) * q ^ ((k - 1) ^ 2) =
      q ^ (2 * ((m : ℤ) + 1 - k)) * q ^ (k ^ 2) := by
    rw [← zpow_natCast, ← zpow_add₀ hq.ne', ← zpow_add₀ hq.ne']
    congr 1
    push_cast
    ring
  have hfac : eulerFactor q (↑(m + n) + 1) =
      eulerFactor q (m + 1 - k) + q ^ (2 * ((m : ℤ) + 1 - k)) * eulerFactor q (n + k) := by
    rw [← eulerFactor_add hq]
    congr 1
    omega
  unfold weight
  rw [show m + 1 + n = m + n + 1 by omega, euler_succ, hfac, Nat.cast_add, Nat.cast_one,
    show (m : ℤ) - (k - 1) = m + 1 - k by omega,
    show (n : ℤ) + (k - 1) = n + k - 1 by omega,
    show (m : ℤ) - k = m + 1 - k - 1 by omega, reciprocal_pred hq hq1,
    reciprocal_pred hq hq1 (n + k)]
  linear_combination -euler q (m + n) * reciprocal q (m + 1 - k) *
    (eulerFactor q (n + k) * reciprocal q (n + k)) * hpow

private def halfProd (q : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ range m, (1 + (q ^ (2 * j + 1) : ℝ) * z)

private lemma finite_step (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) (m n : ℕ)
    (h : HasSum (fun k : ℤ ↦ (weight q m n k : ℂ) * z ^ k)
      (halfProd q z m * halfProd q z⁻¹ n)) :
    HasSum (fun k : ℤ ↦ (weight q (m + 1) n k : ℂ) * z ^ k)
      (halfProd q z (m + 1) * halfProd q z⁻¹ n) := by
  have hs := h.add (((Equiv.subRight (1 : ℤ)).hasSum_iff.mpr h).mul_left
    ((q ^ (2 * m + 1) : ℝ) * z))
  convert hs using 1
  · funext k
    simp only [Function.comp_apply, Equiv.subRight_apply, weight_step hq hq1, Complex.ofReal_add,
      Complex.ofReal_mul]
    rw [zpow_sub₀ hz, zpow_one]
    field_simp
  · unfold halfProd
    rw [prod_range_succ]
    ring

private lemma finite_one_side (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    HasSum (fun k : ℤ ↦ (weight q m 0 k : ℂ) * z ^ k)
      (halfProd q z m * halfProd q z⁻¹ 0) := by
  induction m with
  | zero =>
    convert hasSum_ite_eq (0 : ℤ) (1 : ℂ) using 1
    · funext k
      rcases lt_trichotomy k 0 with h | rfl | h
      · simp [weight, reciprocal, h.ne, not_le.mpr h]
      · simp [weight, reciprocal, euler]
      · simp [weight, reciprocal, h.ne', not_le.mpr h]
    · simp [halfProd]
  | succ m ih => exact finite_step hq hq1 hz m 0 ih

private lemma finite_expansion (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : z ≠ 0) (m n : ℕ) :
    HasSum (fun k : ℤ ↦ (weight q m n k : ℂ) * z ^ k)
      (halfProd q z m * halfProd q z⁻¹ n) := by
  induction m with
  | zero =>
    convert (Equiv.neg ℤ).hasSum_iff.mpr (finite_one_side hq hq1 (inv_ne_zero hz) n) using 1
    · funext k
      simp only [Function.comp_apply, Equiv.neg_apply, weight, sub_neg_eq_add, neg_sq,
        inv_zpow, zpow_neg, inv_inv, zero_add, add_zero, Nat.cast_zero, zero_sub]
      rw [mul_right_comm (euler q n)]
    · rw [inv_inv, mul_comm]
  | succ m ih => exact finite_step hq hq1 hz m n ih

/-! ## Summability and the positive Euler product -/

theorem summable_nome_sq (hq : 0 < q) (hq1 : q < 1) :
    Summable fun k : ℤ ↦ q ^ (k ^ 2) := by
  have h : Summable fun j : ℕ ↦ q ^ (j ^ 2) :=
    (summable_geometric_of_lt_one hq.le hq1).of_nonneg_of_le
      (fun _ ↦ by positivity) (fun j ↦ pow_le_pow_of_le_one hq.le hq1.le (by nlinarith))
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [neg_sq, ← Nat.cast_pow, zpow_natCast]
  exact ⟨h, h⟩

private lemma summable_progression (hq : 0 < q) (hq1 : q < 1) (a b : ℕ) (ha : 0 < a) :
    Summable fun j : ℕ ↦ q ^ (a * j + b) := by
  simp_rw [pow_add, pow_mul]
  exact (summable_geometric_of_lt_one (pow_nonneg hq.le a)
    (pow_lt_one₀ hq.le hq1 ha.ne')).mul_right _

private lemma positive_product {f : ℕ → ℝ} (hs : Summable f) (hp : ∀ j, 0 < 1 + f j) :
    0 < ∏' j, (1 + f j) := by
  rw [← Real.rexp_tsum_eq_tprod hp (Real.summable_log_one_add_of_summable hs)]
  exact Real.exp_pos _

private def eulerLimit (q : ℝ) : ℝ := ∏' j : ℕ, eulerFactor q (j + 1)

private lemma euler_summable (hq : 0 < q) (hq1 : q < 1) :
    Summable fun j : ℕ ↦ -(q ^ (2 * (j + 1))) := by
  simpa only [mul_add, mul_one] using (summable_progression hq hq1 2 2 (by decide)).neg

private lemma eulerLimit_pos (hq : 0 < q) (hq1 : q < 1) : 0 < eulerLimit q := by
  unfold eulerLimit
  simp_rw [eulerFactor_nat, sub_eq_add_neg]
  exact positive_product (euler_summable hq hq1)
    (fun j ↦ by simpa only [eulerFactor_nat, sub_eq_add_neg] using eulerFactor_pos hq hq1 j)

private lemma tendsto_euler (hq : 0 < q) (hq1 : q < 1) :
    Tendsto (euler q) atTop (𝓝 (eulerLimit q)) := by
  unfold euler eulerLimit
  simp_rw [eulerFactor_nat, sub_eq_add_neg]
  exact (Real.multipliable_one_add_of_summable
    (euler_summable hq hq1)).tendsto_prod_tprod_nat

private lemma tendsto_reciprocal (hq : 0 < q) (hq1 : q < 1) (s : ℕ → ℤ)
    (hs : Tendsto s atTop atTop) :
    Tendsto (fun m ↦ reciprocal q (s m)) atTop (𝓝 (eulerLimit q)⁻¹) := by
  have ht : Tendsto (fun m ↦ (s m).toNat) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [hs.eventually (eventually_ge_atTop (b : ℤ))] with m hm
    omega
  refine (((tendsto_euler hq hq1).inv₀ (eulerLimit_pos hq hq1).ne').comp ht).congr' ?_
  filter_upwards [hs.eventually (eventually_ge_atTop 0)] with m hm
  simp [reciprocal, hm]

private lemma tendsto_weight (hq : 0 < q) (hq1 : q < 1) (k : ℤ) :
    Tendsto (fun m : ℕ ↦ weight q m m k) atTop (𝓝 ((eulerLimit q)⁻¹ * q ^ (k ^ 2))) := by
  have h₁ : Tendsto (fun m : ℕ ↦ m + m) atTop atTop :=
    tendsto_atTop_mono (fun m : ℕ ↦ show m ≤ m + m by omega) tendsto_id
  have h₂ : Tendsto (fun m : ℕ ↦ (m : ℤ) - k) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b + k).toNat).mono fun m hm ↦ by omega
  have h₃ : Tendsto (fun m : ℕ ↦ (m : ℤ) + k) atTop atTop :=
    tendsto_atTop.2 fun b ↦ (eventually_ge_atTop (b - k).toNat).mono fun m hm ↦ by omega
  have h := ((((tendsto_euler hq hq1).comp h₁).mul (tendsto_reciprocal hq hq1 _ h₂)).mul
    (tendsto_reciprocal hq hq1 _ h₃)).mul_const (q ^ (k ^ 2))
  rw [mul_inv_cancel₀ (eulerLimit_pos hq hq1).ne', one_mul] at h
  exact h

private lemma weight_bound (hq : 0 < q) (hq1 : q < 1) (m : ℕ) (k : ℤ) :
    ‖weight q m m k‖ ≤ (eulerLimit q)⁻¹ ^ 2 * q ^ (k ^ 2) := by
  have hp (j : ℕ) : 0 < euler q j :=
    prod_pos fun i _ ↦ eulerFactor_pos hq hq1 i
  have ha : Antitone (euler q) := by
    apply antitone_nat_of_succ_le
    intro j
    rw [euler_succ, eulerFactor_nat]
    exact mul_le_of_le_one_right (hp j).le (sub_le_self _ (by positivity))
  have he : ‖euler q (m + m)‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hp _).le]
    simpa [euler] using ha (Nat.zero_le (m + m))
  have hi := eulerLimit_pos hq hq1
  have hr (t : ℤ) : ‖reciprocal q t‖ ≤ (eulerLimit q)⁻¹ := by
    unfold reciprocal
    split
    · rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp _).le)]
      exact (inv_le_inv₀ (hp _) hi).mpr (le_of_tendsto (tendsto_euler hq hq1)
        ((eventually_ge_atTop _).mono fun j hj ↦ ha hj))
    · rw [norm_zero]
      positivity
  simp only [weight, norm_mul, Real.norm_of_nonneg (show 0 ≤ q ^ (k ^ 2) by positivity)]
  rw [sq (eulerLimit q)⁻¹]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((mul_le_of_le_one_left (norm_nonneg _) he).trans (hr _)) (hr _) (norm_nonneg _)
    (by positivity)) (by positivity)

private lemma tendsto_expansion (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (fun m ↦ halfProd q z m * halfProd q z⁻¹ m) atTop
      (𝓝 (((eulerLimit q)⁻¹ : ℝ) * ∑' k : ℤ, (q ^ (k ^ 2) : ℝ) * z ^ k)) := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz ▸ one_ne_zero)
  rw [← tsum_mul_left]
  simp_rw [← (finite_expansion hq hq1 hz0 _ _).tsum_eq]
  refine tendsto_tsum_of_dominated_convergence
    ((summable_nome_sq hq hq1).mul_left ((eulerLimit q)⁻¹ ^ 2)) (fun k ↦ ?_) ?_
  · simpa only [Complex.ofReal_mul, mul_assoc] using
      (tendsto_weight hq hq1 k).ofReal.mul_const (z ^ k)
  · refine Eventually.of_forall fun m k ↦ ?_
    rw [norm_mul, Complex.norm_real, norm_zpow, hz, one_zpow, mul_one]
    exact weight_bound hq hq1 m k

/-! ## The factors in Part II, indexed from zero -/

private lemma even_pow (q : ℝ) (n : ℕ) :
    q ^ (4 * n + 2) = (q ^ (2 * n + 1)) ^ 2 := by
  rw [← pow_mul]
  congr 1
  omega

theorem r_pos (hq : 0 < q) (n : ℕ) : 0 < r q n := by
  unfold r
  positivity

theorem r_lt_one (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : r q n < 1 := by
  have h : q ^ (2 * n + 1) < 1 := pow_lt_one₀ hq.le hq1 (by omega)
  rw [r, even_pow, div_lt_one (by positivity)]
  nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

theorem r_strictAnti (hq : 0 < q) (hq1 : q < 1) : StrictAnti (r q) := by
  intro m n hmn
  have h : q ^ (2 * n + 1) < q ^ (2 * m + 1) :=
    pow_lt_pow_right_of_lt_one₀ hq hq1 (by omega)
  have h' : q ^ (2 * m + 1) * q ^ (2 * n + 1) < 1 := by
    rw [← pow_add]
    exact pow_lt_one₀ hq.le hq1 (by omega)
  rw [r, r, even_pow, even_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr h')]

theorem summable_r (hq : 0 < q) (hq1 : q < 1) : Summable (r q) := by
  refine ((summable_progression hq hq1 2 1 (by decide)).mul_left 2).of_nonneg_of_le
    (fun n ↦ (r_pos hq n).le) fun n ↦ ?_
  exact div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))

theorem multipliable_factors (hq : 0 < q) (hq1 : q < 1) (c : ℝ) :
    Multipliable (fun n : ℕ ↦ 1 + r q n * c) :=
  Real.multipliable_one_add_of_summable ((summable_r hq hq1).mul_right c)

theorem product_pos (hq : 0 < q) (hq1 : q < 1) {c : ℝ} (hc : -1 ≤ c) :
    0 < ∏' n : ℕ, (1 + r q n * c) := by
  refine positive_product ((summable_r hq hq1).mul_right c) fun n ↦ ?_
  linarith [r_lt_one hq hq1 n, mul_le_mul_of_nonneg_left hc (r_pos hq n).le]

private lemma normalization_eq (q : ℝ) :
    normalization q = eulerLimit q * ∏' n : ℕ, (1 + q ^ (4 * n + 2)) := by
  simp only [normalization, eulerLimit, eulerFactor_nat]

theorem normalization_pos (hq : 0 < q) (hq1 : q < 1) : 0 < normalization q := by
  rw [normalization_eq]
  exact mul_pos (eulerLimit_pos hq hq1)
    (positive_product (summable_progression hq hq1 4 2 (by decide)) (fun n ↦ by positivity))

private lemma pair_factor (hq : 0 < q) (n : ℕ) (t : ℝ) :
    (1 + (q ^ (2 * n + 1) : ℝ) * Complex.exp (t * Complex.I)) *
      (1 + (q ^ (2 * n + 1) : ℝ) * (Complex.exp (t * Complex.I))⁻¹) =
      (((1 + q ^ (4 * n + 2)) * (1 + r q n * Real.cos t) : ℝ) : ℂ) := by
  have hf : (1 + q ^ (4 * n + 2)) * (1 + r q n * Real.cos t) =
      1 + (q ^ (2 * n + 1)) ^ 2 + 2 * q ^ (2 * n + 1) * Real.cos t := by
    rw [r, even_pow]
    field_simp
  have hcos : Complex.exp (t * Complex.I) + (Complex.exp (t * Complex.I))⁻¹ =
      2 * (Real.cos t : ℂ) := by
    rw [← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos]
    ring
  have hinv := mul_inv_cancel₀ (Complex.exp_ne_zero ((t : ℂ) * Complex.I))
  rw [hf]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  linear_combination (q : ℂ) ^ (2 * n + 1) * hcos + ((q : ℂ) ^ (2 * n + 1)) ^ 2 * hinv

private lemma tendsto_pairs (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    Tendsto (fun m ↦ halfProd q (Complex.exp (t * Complex.I)) m *
      halfProd q (Complex.exp (t * Complex.I))⁻¹ m) atTop
      (𝓝 ((((∏' n : ℕ, (1 + q ^ (4 * n + 2))) *
        ∏' n : ℕ, (1 + r q n * Real.cos t) : ℝ) : ℂ))) := by
  have h := (Real.multipliable_one_add_of_summable
    (summable_progression hq hq1 4 2 (by decide))).hasProd.mul
      (multipliable_factors hq hq1 (Real.cos t)).hasProd
  refine h.tendsto_prod_nat.ofReal.congr' (Eventually.of_forall fun m ↦ ?_)
  simp only [halfProd, ← prod_mul_distrib, pair_factor hq, Complex.ofReal_prod]

/-- Jacobi's product on the unit circle, with the cosine-independent factors
separated off. -/
theorem jacobi_product_complex (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    (∑' k : ℤ, (q ^ (k ^ 2) : ℝ) * Complex.exp (t * Complex.I) ^ k) =
      ((normalization q * ∏' n : ℕ, (1 + r q n * Real.cos t) : ℝ) : ℂ) := by
  have h := tendsto_nhds_unique (tendsto_expansion hq hq1 (Complex.norm_exp_ofReal_mul_I t))
    (tendsto_pairs hq hq1 t)
  rw [Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr
    (eulerLimit_pos hq hq1).ne')] at h
  rw [normalization_eq, mul_assoc, Complex.ofReal_mul]
  exact h

/-! ## Real Fourier series -/

theorem summable_fourier_complex (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    Summable (fun k : ℤ ↦ (q ^ (k ^ 2) : ℝ) * Complex.exp (t * Complex.I) ^ k) := by
  apply (summable_nome_sq hq hq1).of_norm_bounded
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ q ^ (k ^ 2) by positivity),
    norm_zpow, Complex.norm_exp_ofReal_mul_I, one_zpow, mul_one]

theorem summable_fourier (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    Summable (fun k : ℤ ↦ q ^ (k ^ 2) * Real.cos (t * k)) := by
  apply (summable_nome_sq hq hq1).of_norm_bounded
  intro k
  rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ q ^ (k ^ 2) by positivity), Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma re_fourier (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    (∑' k : ℤ, (q ^ (k ^ 2) : ℝ) * Complex.exp (t * Complex.I) ^ k).re =
      ∑' k : ℤ, q ^ (k ^ 2) * Real.cos (t * k) := by
  rw [Complex.re_tsum (summable_fourier_complex hq hq1 t)]
  refine tsum_congr fun k ↦ ?_
  rw [Complex.re_ofReal_mul, ← Complex.exp_intCast_mul,
    show (k : ℂ) * (t * Complex.I) = ((t * k : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

/-- Real Jacobi identity, with angle in radians. -/
theorem jacobi_product (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    (∑' k : ℤ, q ^ (k ^ 2) * Real.cos (t * k)) =
      normalization q * ∏' n : ℕ, (1 + r q n * Real.cos t) := by
  rw [← re_fourier hq hq1, jacobi_product_complex hq hq1, Complex.ofReal_re]

/-! ## Poisson summation and the periodized Gaussian -/

variable {b : ℝ}

theorem nome_lt_one (hb : 0 < b) : Real.exp (-π ^ 2 / b) < 1 :=
  Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) hb)

private lemma poisson_term (b x : ℝ) (k : ℤ) :
    Complex.exp (-π * ((π / b : ℝ) : ℂ) * (k : ℂ) ^ 2 +
      2 * π * (-(x * Complex.I)) * k) =
      (Real.exp (-π ^ 2 / b) ^ (k ^ 2) : ℝ) *
        Complex.exp (((-(2 * π * x) : ℝ) : ℂ) * Complex.I) ^ k := by
  rw [Complex.ofReal_zpow, Complex.ofReal_exp, ← Complex.exp_intCast_mul,
    ← Complex.exp_intCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma poisson_dual_term (hb : 0 < b) (x : ℝ) (k : ℤ) :
    Complex.exp (-π / ((π / b : ℝ) : ℂ) *
      ((k : ℂ) + Complex.I * (-(x * Complex.I))) ^ 2) =
      (Real.exp (-b * (x + k) ^ 2) : ℂ) := by
  have hi : Complex.I * (-(x * Complex.I)) = x := by
    rw [mul_neg, mul_left_comm, Complex.I_mul_I]
    ring
  rw [hi, Complex.ofReal_exp]
  congr 1
  push_cast
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  ring

/-- Poisson summation for the translated Gaussian, in cycles. -/
theorem periodizedGaussian_eq_fourier (hb : 0 < b) (x : ℝ) :
    (∑' k : ℤ, Real.exp (-b * (x + k) ^ 2)) =
      Real.sqrt (π / b) * ∑' k : ℤ, Real.exp (-π ^ 2 / b) ^ (k ^ 2) *
        Real.cos (2 * π * x * k) := by
  have ha : 0 < π / b := div_pos Real.pi_pos hb
  have h := Complex.tsum_exp_neg_quadratic (a := ((π / b : ℝ) : ℂ))
    (by simpa only [Complex.ofReal_re] using ha) (-(x * Complex.I))
  have hs : ((π / b : ℝ) : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt (π / b) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ha.le]
    push_cast
    rfl
  simp_rw [poisson_term, poisson_dual_term hb, ← Complex.ofReal_tsum, hs, one_div] at h
  rw [eq_inv_mul_iff_mul_eq₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ha).ne')] at h
  have hr := congrArg Complex.re h.symm
  rw [Complex.ofReal_re, Complex.re_ofReal_mul,
    re_fourier (Real.exp_pos _) (nome_lt_one hb)] at hr
  simpa only [neg_mul, Real.cos_neg] using hr

theorem gaussianFactor_pos (hb : 0 < b) : 0 < gaussianFactor b :=
  mul_pos (Real.sqrt_pos.mpr (div_pos Real.pi_pos hb))
    (normalization_pos (Real.exp_pos _) (nome_lt_one hb))

/-- The one-dimensional product formula used in Parts II and V. -/
theorem periodizedGaussian_eq_tprod (hb : 0 < b) (x : ℝ) :
    (∑' k : ℤ, Real.exp (-b * (x + k) ^ 2)) =
      gaussianFactor b *
        ∏' n : ℕ, (1 + r (Real.exp (-π ^ 2 / b)) n * Real.cos (2 * π * x)) := by
  rw [periodizedGaussian_eq_fourier hb, jacobi_product (Real.exp_pos _) (nome_lt_one hb),
    gaussianFactor, ← mul_assoc (Real.sqrt _) (normalization _)]

theorem periodizedGaussian_pos (hb : 0 < b) (x : ℝ) :
    0 < ∑' k : ℤ, Real.exp (-b * (x + k) ^ 2) := by
  rw [periodizedGaussian_eq_tprod hb]
  exact mul_pos (gaussianFactor_pos hb)
    (product_pos (Real.exp_pos _) (nome_lt_one hb) (Real.neg_one_le_cos _))

theorem summable_periodizedGaussian (hb : 0 < b) (x : ℝ) :
    Summable (fun k : ℤ ↦ Real.exp (-b * (x + k) ^ 2)) := by
  by_contra h
  exact (periodizedGaussian_pos hb x).ne' (tsum_eq_zero_of_not_summable h)

/-- A half-shift changes just the sign of the cosine in each factor. -/
theorem periodizedGaussian_add_half_eq_tprod (hb : 0 < b) (x : ℝ) :
    (∑' k : ℤ, Real.exp (-b * (x + 1 / 2 + k) ^ 2)) =
      gaussianFactor b *
        ∏' n : ℕ, (1 + r (Real.exp (-π ^ 2 / b)) n * (-Real.cos (2 * π * x))) := by
  rw [periodizedGaussian_eq_tprod hb, show 2 * π * (x + 1 / 2) = 2 * π * x + π by ring,
    Real.cos_add_pi]

/-- The positive factor is common to every translate. -/
theorem exists_positive_factor (hb : 0 < b) :
    let q := Real.exp (-π ^ 2 / b)
    ∃ A : ℝ, 0 < A ∧ ∀ x : ℝ, (∑' k : ℤ, Real.exp (-b * (x + k) ^ 2)) =
      A * ∏' n : ℕ, (1 + (2 * q ^ (2 * n + 1) / (1 + q ^ (4 * n + 2))) *
        Real.cos (2 * π * x)) :=
  ⟨gaussianFactor b, gaussianFactor_pos hb, periodizedGaussian_eq_tprod hb⟩

/-- The Fourier formula with the phase supplied directly as a unit complex number. -/
theorem hasSum_jacobi_unit (hq : 0 < q) (hq1 : q < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    HasSum (fun k : ℤ ↦ (q ^ (k ^ 2) : ℝ) * z ^ k)
      ((normalization q * ∏' n : ℕ, (1 + r q n * z.re) : ℝ) : ℂ) := by
  obtain ⟨t, rfl⟩ := (Complex.norm_eq_one_iff z).mp hz
  rw [Complex.exp_ofReal_mul_I_re, ← jacobi_product_complex hq hq1]
  exact (summable_fourier_complex hq hq1 t).hasSum

/-! ## One-coordinate comparison for Part V.6 -/

private lemma strict_product {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (hpos : ∀ n, 0 < 1 + f n) (h : ∀ n, f n < g n) :
    (∏' n, (1 + f n)) < ∏' n, (1 + g n) := by
  have hlt (n : ℕ) : 1 + f n < 1 + g n := by gcongr; exact h n
  have hlog (n : ℕ) : Real.log (1 + f n) < Real.log (1 + g n) :=
    Real.log_lt_log (hpos n) (hlt n)
  have hs := Real.summable_log_one_add_of_summable hf
  have ht := Real.summable_log_one_add_of_summable hg
  rw [← Real.rexp_tsum_eq_tprod hpos hs,
    ← Real.rexp_tsum_eq_tprod (fun n ↦ (hpos n).trans (hlt n)) ht, Real.exp_lt_exp]
  exact hs.tsum_lt_tsum (fun n ↦ (hlog n).le) (hlog 0) ht

theorem product_lt_product (hq : 0 < q) (hq1 : q < 1) {c d : ℝ} (hc : -1 ≤ c) (h : c < d) :
    (∏' n : ℕ, (1 + r q n * c)) < ∏' n : ℕ, (1 + r q n * d) := by
  refine strict_product ((summable_r hq hq1).mul_right c) ((summable_r hq hq1).mul_right d)
    (fun n ↦ ?_) (fun n ↦ mul_lt_mul_of_pos_left h (r_pos hq n))
  linarith [r_lt_one hq hq1 n, mul_le_mul_of_nonneg_left hc (r_pos hq n).le]

theorem paired_product_eq (hq : 0 < q) (hq1 : q < 1) (c : ℝ) :
    (∏' n : ℕ, (1 + r q n * c)) * (∏' n : ℕ, (1 + r q n * (-c))) =
      ∏' n : ℕ, (1 - r q n ^ 2 * c ^ 2) := by
  rw [← (multipliable_factors hq hq1 c).tprod_mul (multipliable_factors hq hq1 (-c))]
  exact tprod_congr fun n ↦ by ring

private lemma paired_product_strict (hq : 0 < q) (hq1 : q < 1) {c : ℝ} (hc : |c| < 1) :
    (∏' n : ℕ, (1 - r q n ^ 2)) < ∏' n : ℕ, (1 - r q n ^ 2 * c ^ 2) := by
  have hs : Summable fun n ↦ r q n ^ 2 :=
    (summable_r hq hq1).of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ by
      rw [sq]
      exact mul_le_of_le_one_right (r_pos hq n).le (r_lt_one hq hq1 n).le)
  have hc' : c ^ 2 < 1 := by nlinarith [sq_abs c, abs_nonneg c]
  simp_rw [sub_eq_add_neg]
  refine strict_product hs.neg (hs.mul_right (c ^ 2)).neg (fun n ↦ ?_) (fun n ↦ ?_)
  · linarith [pow_lt_one₀ (r_pos hq n).le (r_lt_one hq hq1 n) (by decide : 2 ≠ 0)]
  · exact neg_lt_neg (mul_lt_of_lt_one_right (pow_pos (r_pos hq n) 2) hc')

/-- The sharp lower bound for a coordinate paired with its sign reversal,
including the equality condition. -/
theorem paired_product_min (hq : 0 < q) (hq1 : q < 1) {c : ℝ} (hc : |c| ≤ 1) :
    let A := (∏' n : ℕ, (1 + r q n * c)) * (∏' n : ℕ, (1 + r q n * (-c)))
    let B := ∏' n : ℕ, (1 - r q n ^ 2)
    B ≤ A ∧ (A = B ↔ |c| = 1) := by
  dsimp only
  rw [paired_product_eq hq hq1]
  rcases hc.eq_or_lt with h | h
  · have hs : c ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    simp [hs, h]
  · have hlt := paired_product_strict hq hq1 h
    exact ⟨hlt.le, iff_of_false hlt.ne' h.ne⟩

end Torus.Theta

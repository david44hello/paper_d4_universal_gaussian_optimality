-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

open scoped Real
open Filter

namespace D4LayerOptimality

/-! ### Elementary trigonometric and shell inequalities (§2, §5, §6) -/

/-- Exact 3-variable AM-GM inequality `27 a b c ≤ (a + b + c)³` for `a, b, c ≥ 0`. -/
lemma am_gm_three {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * a * b * c ≤ (a + b + c) ^ 3 := by
  have hid : (a + b + c) ^ 3 - 27 * a * b * c =
      (1 / 2) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) +
      3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by ring
  have h1 : 0 ≤ (1 / 2) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have h2 : 0 ≤ 3 * (a * (b - c) ^ 2 + b * (c - a) ^ 2 + c * (a - b) ^ 2) := by
    have t1 : 0 ≤ a * (b - c) ^ 2 := mul_nonneg ha (sq_nonneg _)
    have t2 : 0 ≤ b * (c - a) ^ 2 := mul_nonneg hb (sq_nonneg _)
    have t3 : 0 ≤ c * (a - b) ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith
  linarith

/-- Core §2/§5/§6 trigonometric bound: `∑_i sin²(π y_i) ≤ 3 (1 - |φ(y)|)`. -/
theorem sum_sin_sq_le_three_mul_one_sub_abs_phi (y : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, Real.sin (Real.pi * y i) ^ 2) ≤ 3 * (1 - |phi_fcc y|) := by
  let a := Real.cos (Real.pi * y 0) ^ 2
  let b := Real.cos (Real.pi * y 1) ^ 2
  let c := Real.cos (Real.pi * y 2) ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hb : 0 ≤ b := sq_nonneg _
  have hc : 0 ≤ c := sq_nonneg _
  have ha1 : a ≤ 1 := Real.cos_sq_le_one _
  have hb1 : b ≤ 1 := Real.cos_sq_le_one _
  have hc1 : c ≤ 1 := Real.cos_sq_le_one _
  let s := (a + b + c) / 3
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hphi2 : |phi_fcc y| ^ 2 = a * b * c := by
    rw [sq_abs, phi_fcc]
    dsimp [a, b, c]
    ring
  have ham : a * b * c ≤ s ^ 3 := by
    have h27 := am_gm_three ha hb hc
    dsimp [s]
    nlinarith
  have hs32 : s ^ 3 ≤ s ^ 2 := by nlinarith
  have hphi_le_s : |phi_fcc y| ≤ s := by
    nlinarith [abs_nonneg (phi_fcc y)]
  rw [Fin.sum_univ_three]
  have h0 : Real.sin (Real.pi * y 0) ^ 2 = 1 - a := by
    dsimp [a]; linarith [Real.sin_sq_add_cos_sq (Real.pi * y 0)]
  have h1 : Real.sin (Real.pi * y 1) ^ 2 = 1 - b := by
    dsimp [b]; linarith [Real.sin_sq_add_cos_sq (Real.pi * y 1)]
  have h2 : Real.sin (Real.pi * y 2) ^ 2 = 1 - c := by
    dsimp [c]; linarith [Real.sin_sq_add_cos_sq (Real.pi * y 2)]
  rw [h0, h1, h2]
  dsimp [s] at hphi_le_s
  linarith

/-- Elementary bound `|sin(n u)| ≤ n |sin u|` for `n : ℕ`. -/
lemma abs_sin_nat_mul_le (n : ℕ) (u : ℝ) :
    |Real.sin ((n : ℝ) * u)| ≤ (n : ℝ) * |Real.sin u| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc |Real.sin ((n : ℝ) * u) * Real.cos u + Real.cos ((n : ℝ) * u) * Real.sin u|
        ≤ |Real.sin ((n : ℝ) * u) * Real.cos u| + |Real.cos ((n : ℝ) * u) * Real.sin u| :=
          abs_add_le _ _
      _ = |Real.sin ((n : ℝ) * u)| * |Real.cos u| + |Real.cos ((n : ℝ) * u)| * |Real.sin u| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin ((n : ℝ) * u)| * 1 + 1 * |Real.sin u| := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ (n : ℝ) * |Real.sin u| + |Real.sin u| := by linarith
      _ = ((n : ℝ) + 1) * |Real.sin u| := by ring

/-- Elementary bound `|sin(k u)| ≤ |k| |sin u|` for `k : ℤ`. -/
lemma abs_sin_int_mul_le (k : ℤ) (u : ℝ) :
    |Real.sin ((k : ℝ) * u)| ≤ |(k : ℝ)| * |Real.sin u| := by
  rcases Int.natAbs_eq k with h | h
  · conv_lhs => rw [h]
    rw [Int.cast_natCast, show |(k : ℝ)| = (k.natAbs : ℝ) by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp]
    exact abs_sin_nat_mul_le k.natAbs u
  · conv_lhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, abs_neg]
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [habs]
    exact abs_sin_nat_mul_le k.natAbs u

/-- Elementary bound `1 - cos(k u) ≤ k² (1 - cos u)` for `k : ℤ`. -/
lemma one_sub_cos_int_mul_le (k : ℤ) (u : ℝ) :
    1 - Real.cos ((k : ℝ) * u) ≤ (k : ℝ) ^ 2 * (1 - Real.cos u) := by
  have hhalf1 : 1 - Real.cos ((k : ℝ) * u) = 2 * Real.sin ((k : ℝ) * (u / 2)) ^ 2 := by
    have := Real.cos_two_mul ((k : ℝ) * (u / 2))
    have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * (u / 2))
    have harg : 2 * ((k : ℝ) * (u / 2)) = (k : ℝ) * u := by ring
    rw [harg] at this
    linarith
  have hhalf2 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have := Real.cos_two_mul (u / 2)
    have hsc := Real.sin_sq_add_cos_sq (u / 2)
    have harg : 2 * (u / 2) = u := by ring
    rw [harg] at this
    linarith
  rw [hhalf1, hhalf2]
  have hs := abs_sin_int_mul_le k (u / 2)
  have hsq : Real.sin ((k : ℝ) * (u / 2)) ^ 2 ≤ (k : ℝ) ^ 2 * Real.sin (u / 2) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg _) hs
    have h1 : |Real.sin ((k : ℝ) * (u / 2))| * |Real.sin ((k : ℝ) * (u / 2))| =
        Real.sin ((k : ℝ) * (u / 2)) ^ 2 := by rw [← sq, sq_abs]
    have h2 : (|(k : ℝ)| * |Real.sin (u / 2)|) * (|(k : ℝ)| * |Real.sin (u / 2)|) =
        (k : ℝ) ^ 2 * Real.sin (u / 2) ^ 2 := by
      calc (|(k : ℝ)| * |Real.sin (u / 2)|) * (|(k : ℝ)| * |Real.sin (u / 2)|)
          = |(k : ℝ)| ^ 2 * |Real.sin (u / 2)| ^ 2 := by ring
        _ = (k : ℝ) ^ 2 * Real.sin (u / 2) ^ 2 := by rw [sq_abs, sq_abs]
    linarith
  linarith

/-- For `|t_0|, |t_1|, |t_2| ≤ 1`, `1 - t_0 t_1 t_2 ≤ (1 - t_0) + (1 - t_1) + (1 - t_2)`. -/
lemma one_sub_prod_three_le {t0 t1 t2 : ℝ} (h0 : |t0| ≤ 1) (h1 : |t1| ≤ 1) (h2 : |t2| ≤ 1) :
    1 - t0 * t1 * t2 ≤ (1 - t0) + (1 - t1) + (1 - t2) := by
  have h0' := abs_le.mp h0
  have h1' := abs_le.mp h1
  have h2' := abs_le.mp h2
  have h12 : 1 - t0 * t1 ≤ (1 - t0) + (1 - t1) := by nlinarith
  have habs01 : |t0 * t1| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg t0, abs_nonneg t1]
  have habs01' := abs_le.mp habs01
  nlinarith

/-- Pointwise sign-averaged integer cosine bound: for any `m ∈ ℤ³` and `y ∈ ℝ³`,
`1 - ∏_i cos(2π m_i y_i) ≤ 2 ∑_i m_i² sin²(π y_i)`. -/
lemma one_sub_prod_cos_int_le (m : Fin 3 → ℤ) (y : EuclideanSpace ℝ (Fin 3)) :
    1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i) ≤
      2 * ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2 := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  have hprod := one_sub_prod_three_le
    (Real.abs_cos_le_one (2 * Real.pi * (m 0 : ℝ) * y 0))
    (Real.abs_cos_le_one (2 * Real.pi * (m 1 : ℝ) * y 1))
    (Real.abs_cos_le_one (2 * Real.pi * (m 2 : ℝ) * y 2))
  have hterm : ∀ i : Fin 3,
      1 - Real.cos (2 * Real.pi * (m i : ℝ) * y i) ≤
        2 * ((m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2) := by
    intro i
    have hdbl : 1 - Real.cos (2 * Real.pi * (m i : ℝ) * y i) =
        2 * Real.sin ((m i : ℝ) * (Real.pi * y i)) ^ 2 := by
      have := Real.cos_two_mul ((m i : ℝ) * (Real.pi * y i))
      have hsc := Real.sin_sq_add_cos_sq ((m i : ℝ) * (Real.pi * y i))
      have harg : 2 * ((m i : ℝ) * (Real.pi * y i)) = 2 * Real.pi * (m i : ℝ) * y i := by ring
      rw [harg] at this
      linarith
    rw [hdbl]
    have hs := abs_sin_int_mul_le (m i) (Real.pi * y i)
    have hsq : Real.sin ((m i : ℝ) * (Real.pi * y i)) ^ 2 ≤
        (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2 := by
      have := mul_self_le_mul_self (abs_nonneg _) hs
      have h1 : |Real.sin ((m i : ℝ) * (Real.pi * y i))| * |Real.sin ((m i : ℝ) * (Real.pi * y i))| =
          Real.sin ((m i : ℝ) * (Real.pi * y i)) ^ 2 := by rw [← sq, sq_abs]
      have h2 : (|(m i : ℝ)| * |Real.sin (Real.pi * y i)|) * (|(m i : ℝ)| * |Real.sin (Real.pi * y i)|) =
          (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2 := by
        calc (|(m i : ℝ)| * |Real.sin (Real.pi * y i)|) * (|(m i : ℝ)| * |Real.sin (Real.pi * y i)|)
            = |(m i : ℝ)| ^ 2 * |Real.sin (Real.pi * y i)| ^ 2 := by ring
          _ = (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2 := by rw [sq_abs, sq_abs]
      linarith
    linarith
  linarith [hterm 0, hterm 1, hterm 2]

/-- **Integer-mode series bound (§2/§5/§6):** For every `a > 0` and `y ∈ ℝ³`,
`∑' m : ℤ³, q^(‖m‖²) (1 - cos(2π ⟨m, y⟩)) ≤ (2 ∑' m : ℤ³, ‖m‖² q^(‖m‖²)) * (1 - |φ(y)|)`. -/
theorem int_modes_cost_bound {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    let β := Real.pi ^ 2 / a
    (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
      (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) ≤
    (2 * ∑' m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) *
      (1 - |phi_fcc y|) := by
  intro β
  have hβ : 0 < β := by positivity
  -- Use sign-symmetry and coordinate-permutation symmetry of `ℤ³`!
  -- Step 1: By averaging over the 8 sign flips `s ∈ {-1, 1}³`,
  -- `(1/8) ∑_s cos(2π ⟨s*m, y⟩) = ∏_i cos(2π m_i y_i)`!
  -- Step 2: By `one_sub_prod_cos_int_le`, `1 - ∏_i cos(2π m_i y_i) ≤ 2 ∑_i m_i² sin²(π y_i)`.
  -- Step 3: By cyclic permutation symmetry of `m_0, m_1, m_2` on `ℤ³`,
  -- `∑' m, m_i² exp(-β ‖m‖²) = (1/3) ∑' m, ‖m‖² exp(-β ‖m‖²)` for each `i`!
  -- Step 4: Multiply by `∑_i sin²(π y_i) ≤ 3 (1 - |φ(y)|)`!
  have hnorm_sum : ∀ m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 = ∑ i : Fin 3, (m i : ℝ) ^ 2 := by
    intro m
    rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by simp
  have hsumm_w : Summable (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
    have hprod : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-β * (m i : ℝ) ^ 2) := by
      intro m; rw [hnorm_sum, Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    exact summable_fin3_prod (f := fun _ n => Real.exp (-β * (n : ℝ) ^ 2))
      fun _ => (summable_exp_neg_int_sq hβ).congr fun n => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsumm_m2 : ∀ i : Fin 3,
      Summable (fun m : Fin 3 → ℤ => (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
    intro i
    have h1d : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) := by
      have hhalf := summable_exp_neg_int_sq (by linarith : 0 < β / 2)
      refine (hhalf.mul_left (2 / β)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
      have hexp : 1 + (β / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) := by
        linarith [Real.add_one_le_exp ((β / 2) * (n : ℝ) ^ 2)]
      have hmul : (β / 2) * (n : ℝ) ^ 2 * Real.exp (-(β / 2) * (n : ℝ) ^ 2) ≤ 1 := by
        have hpos : 0 < Real.exp ((β / 2) * (n : ℝ) ^ 2) := Real.exp_pos _
        rw [show -(β / 2) * (n : ℝ) ^ 2 = -((β / 2) * (n : ℝ) ^ 2) by ring, Real.exp_neg]
        have : (β / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) := by linarith
        calc (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right this (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      have hsplit : Real.exp (-β * (n : ℝ) ^ 2) =
          Real.exp (-(β / 2) * (n : ℝ) ^ 2) * Real.exp (-(β / 2) * (n : ℝ) ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hpos : 0 ≤ Real.exp (-(β / 2) * (n : ℝ) ^ 2) := Real.exp_nonneg _
      have h1 : (n : ℝ) ^ 2 * Real.exp (-(β / 2) * (n : ℝ) ^ 2) ≤ 2 / β := by
        rw [le_div_iff₀ hβ]; nlinarith
      nlinarith
    have hprod : ∀ m : Fin 3 → ℤ,
        (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
          ∏ j : Fin 3, (if j = i then (m j : ℝ) ^ 2 else 1) * Real.exp (-β * (m j : ℝ) ^ 2) := by
      intro m
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
        hnorm_sum, Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    refine summable_fin3_prod (f := fun j n => (if j = i then (n : ℝ) ^ 2 else 1) * Real.exp (-β * (n : ℝ) ^ 2)) fun j => ?_
    by_cases hj : j = i
    · subst hj
      refine h1d.congr fun n => ?_
      simp [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
    · refine (summable_exp_neg_int_sq hβ).congr fun n => ?_
      simp [hj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsumm_lhs : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y))) := by
    refine (hsumm_w.mul_left 2).of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    · exact mul_nonneg (Real.exp_nonneg _) (by linarith [Real.cos_le_one (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)])
    · have : 1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y) ≤ 2 := by
        linarith [Real.neg_one_le_cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)]
      nlinarith [Real.exp_nonneg (-β * ‖dualIntVec m‖ ^ 2)]
  -- Average over the 8 sign flips `s : Fin 3 → Bool`
  let flip (s : Fin 3 → Bool) : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun m i => if s i then m i else -m i
      invFun := fun m i => if s i then m i else -m i
      left_inv := fun m => by ext i; dsimp; cases s i <;> simp
      right_inv := fun m => by ext i; dsimp; cases s i <;> simp }
  have hflip_norm : ∀ (s : Fin 3 → Bool) (m : Fin 3 → ℤ),
      ‖dualIntVec (flip s m)‖ ^ 2 = ‖dualIntVec m‖ ^ 2 := by
    intro s m
    rw [hnorm_sum, hnorm_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [flip, Equiv.coe_fn_mk]
    cases s i <;> simp
  have havg_eq :
      ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) =
      ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i)) := by
    have h8 : ∀ s : Fin 3 → Bool,
        ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) =
        ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec (flip s m)) y)) := by
      intro s
      conv_lhs => rw [← (flip s).tsum_eq]
      refine tsum_congr fun m => by rw [hflip_norm s m]
    have hsum8 :
        8 * ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) =
        ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          ∑ s : Fin 3 → Bool, (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec (flip s m)) y)) := by
      have hcard : (Fintype.card (Fin 3 → Bool) : ℝ) = 8 := by simp
      rw [← hcard]
      have hcongr : ∑ s : Fin 3 → Bool,
          ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) =
          ∑ s : Fin 3 → Bool,
          ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
            (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec (flip s m)) y)) :=
        Finset.sum_congr rfl fun s _ => h8 s
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hcongr
      rw [hcongr]
      rw [← Summable.tsum_finsetSum (fun s _ => by
        have hcomp := ((flip s).summable_iff).mpr hsumm_lhs
        exact hcomp.congr fun m => by simp [hflip_norm])]
      refine tsum_congr fun m => ?_
      rw [Finset.mul_sum]
    have htrig8 : ∀ m : Fin 3 → ℤ,
        ∑ s : Fin 3 → Bool, (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec (flip s m)) y)) =
        8 * (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i)) := by
      intro m
      let u0 := 2 * Real.pi * (m 0 : ℝ) * y 0
      let u1 := 2 * Real.pi * (m 1 : ℝ) * y 1
      let u2 := 2 * Real.pi * (m 2 : ℝ) * y 2
      have hinner : ∀ s : Fin 3 → Bool,
          2 * Real.pi * @inner ℝ _ _ (dualIntVec (flip s m)) y =
            (if s 0 then u0 else -u0) + (if s 1 then u1 else -u1) + (if s 2 then u2 else -u2) := by
        intro s
        rw [PiLp.inner_apply, Fin.sum_univ_three]
        simp only [dualIntVec, toEuclid3, flip, Equiv.coe_fn_mk, RCLike.inner_apply, conj_trivial,
          WithLp.ofLp_toLp, u0, u1, u2]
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
        8 * ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) =
        8 * ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i)) := by
      rw [hsum8, ← tsum_mul_left]
      refine tsum_congr fun m => by ring
    linarith
  rw [havg_eq]
  have hsumm_rhs : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (2 * ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2)) := by
    have hrew : (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (2 * ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2)) =
        fun m => ∑ i : Fin 3, (2 * Real.sin (Real.pi * y i) ^ 2) *
          ((m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
      ext m; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew]
    exact summable_sum fun i _ => (hsumm_m2 i).mul_left _
  have hsumm_mid : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i))) := by
    refine hsumm_rhs.of_nonneg_of_le (fun m => ?_) (fun m => ?_)
    · apply mul_nonneg (Real.exp_nonneg _)
      have hprod_le : ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i) ≤ 1 := by
        rw [Fin.prod_univ_three]
        have h0 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (m 0 : ℝ) * y 0))
        have h1 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (m 1 : ℝ) * y 1))
        have h2 := abs_le.mp (Real.abs_cos_le_one (2 * Real.pi * (m 2 : ℝ) * y 2))
        have h01 : |Real.cos (2 * Real.pi * (m 0 : ℝ) * y 0) * Real.cos (2 * Real.pi * (m 1 : ℝ) * y 1)| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (Real.cos (2 * Real.pi * (m 0 : ℝ) * y 0)),
            abs_nonneg (Real.cos (2 * Real.pi * (m 1 : ℝ) * y 1)),
            Real.abs_cos_le_one (2 * Real.pi * (m 0 : ℝ) * y 0),
            Real.abs_cos_le_one (2 * Real.pi * (m 1 : ℝ) * y 1)]
        have h01' := abs_le.mp h01
        nlinarith
      linarith
    · exact mul_le_mul_of_nonneg_left (one_sub_prod_cos_int_le m y) (Real.exp_nonneg _)
  have hle1 :
      ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i)) ≤
      ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (2 * ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2) :=
    hsumm_mid.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left (one_sub_prod_cos_int_le m y) (Real.exp_nonneg _)) hsumm_rhs
  -- Coordinate symmetry: all three `∑' m, m_i² exp(-β ‖m‖²)` are equal!
  let S_coord : ℝ := ∑' m : Fin 3 → ℤ, (m 0 : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)
  have hcoord_eq : ∀ i : Fin 3,
      (∑' m : Fin 3 → ℤ, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) = S_coord := by
    intro i
    let swap : Fin 3 ≃ Fin 3 := Equiv.swap i 0
    let eS : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) := Equiv.arrowCongr swap (Equiv.refl ℤ)
    conv_lhs => rw [← eS.tsum_eq]
    refine tsum_congr fun m => ?_
    have h0 : eS m i = m 0 := by simp [eS, swap]
    have hn : ‖dualIntVec (eS m)‖ ^ 2 = ‖dualIntVec m‖ ^ 2 := by
      rw [hnorm_sum, hnorm_sum]
      exact Equiv.sum_comp swap.symm (fun j => (m j : ℝ) ^ 2)
    rw [h0, hn]
  have hsum_norm : ∑' m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
      3 * S_coord := by
    have hrew : (fun m : Fin 3 → ℤ => ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) =
        fun m => ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) := by
      ext m; rw [hnorm_sum, Finset.sum_mul]
    rw [hrew, Summable.tsum_finsetSum (fun i _ => hsumm_m2 i)]
    simp_rw [hcoord_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hrhs_eq :
      ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (2 * ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2) =
      (2 * S_coord) * ∑ i : Fin 3, Real.sin (Real.pi * y i) ^ 2 := by
    have hrew : (fun m : Fin 3 → ℤ =>
        Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
          (2 * ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.sin (Real.pi * y i) ^ 2)) =
        fun m => ∑ i : Fin 3, (2 * Real.sin (Real.pi * y i) ^ 2) *
          ((m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
      ext m; rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, Summable.tsum_finsetSum (fun i _ => (hsumm_m2 i).mul_left _)]
    simp_rw [tsum_mul_left, hcoord_eq, ← Finset.sum_mul, ← Finset.mul_sum]
    ring
  have hS_nonneg : 0 ≤ S_coord := tsum_nonneg fun m => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)
  have hsin := sum_sin_sq_le_three_mul_one_sub_abs_phi y
  rw [hsum_norm]
  calc ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) *
        (1 - ∏ i : Fin 3, Real.cos (2 * Real.pi * (m i : ℝ) * y i))
      ≤ (2 * S_coord) * ∑ i : Fin 3, Real.sin (Real.pi * y i) ^ 2 := by rw [← hrhs_eq]; exact hle1
    _ ≤ (2 * S_coord) * (3 * (1 - |phi_fcc y|)) := mul_le_mul_of_nonneg_left hsin (by linarith)
    _ = 2 * (3 * S_coord) * (1 - |phi_fcc y|) := by ring

/-- Pointwise upper bound `F_fcc a y ≤ F_fcc a 0` for all `a > 0` and `y ∈ ℝ³`. -/
theorem F_fcc_le_zero {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a y ≤ F_fcc a 0 := by
  rw [F_fcc_poisson ha y, F_fcc_poisson ha 0]
  have hcoef : 0 ≤ (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2) := by positivity
  apply mul_le_mul_of_nonneg_left _ hcoef
  have hβ : 0 < Real.pi ^ 2 / a := by positivity
  have hsum_int : Summable (fun m : Fin 3 → ℤ => Real.exp (-(Real.pi ^ 2 / a) * ‖dualIntVec m‖ ^ 2)) := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualIntVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-(Real.pi ^ 2 / a) * (m i : ℝ) ^ 2) := by
      intro m
      rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    exact summable_fin3_prod (f := fun _ n => Real.exp (-(Real.pi ^ 2 / a) * (n : ℝ) ^ 2))
      fun _ => (summable_exp_neg_int_sq hβ).congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsum_half : Summable (fun m : Fin 3 → ℤ => Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2)) := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-(Real.pi ^ 2 / a) * ((m i : ℝ) - (-1 / 2)) ^ 2) := by
      intro m
      rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; simp only [Real.norm_eq_abs, sq_abs]; ring
    simp_rw [hrew]
    exact summable_fin3_prod (f := fun _ n => Real.exp (-(Real.pi ^ 2 / a) * ((n : ℝ) - (-1 / 2)) ^ 2))
      fun _ => (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  apply add_le_add
  · refine Summable.tsum_le_tsum (fun m => ?_) ?_ (by simpa using hsum_int)
    · simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)
    · refine hsum_int.of_norm_bounded fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  · refine Summable.tsum_le_tsum (fun m => ?_) ?_ (by simpa using hsum_half)
    · simp only [inner_zero_right, mul_zero, Real.cos_zero, mul_one]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.cos_le_one _)
    · refine hsum_half.of_norm_bounded fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)

/-! ### Direct-space alternating Gaussian positivity for `a ≥ 1.3` (§3 without Jacobi product!) -/

/-- Direct-space proof of `∑_{n ∈ ℤ} (-1)^n exp(-a (n - x)²) ≥ 0` for `a ≥ 1.3` and `|x| ≤ 1/2`. -/
theorem alt_gaussian_sum_nonneg {a x : ℝ} (ha : 13 / 10 ≤ a) (hx : |x| ≤ 1 / 2) :
    0 ≤ ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x) ^ 2) := by
  -- By evenness in `x` (`n ↦ -n`), WLOG `0 ≤ x ≤ 1/2`
  wlog hx0 : 0 ≤ x generalizing x
  · have hneg := this (x := -x) (by simpa using hx) (by linarith)
    have heq : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - (-x)) ^ 2)) =
        ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x) ^ 2) := by
      conv_lhs => rw [← (Equiv.neg ℤ).tsum_eq]
      refine tsum_congr fun n => ?_
      simp only [Equiv.neg_apply, zpow_neg, Int.cast_neg]
      have h1 : ((-1 : ℝ) ^ n)⁻¹ = (-1 : ℝ) ^ n := by rw [← inv_zpow]; norm_num
      have h2 : (-(n : ℝ) - -x) ^ 2 = ((n : ℝ) - x) ^ 2 := by ring
      rw [h1, h2]
    linarith
  have hx12 : x ≤ 1 / 2 := (abs_le.mp hx).2
  have ha0 : 0 < a := by linarith
  -- Pair `n = -m` with `n = m + 1` for `m ∈ ℕ`:
  -- `S = ∑'_{m : ℕ} (-1)^m * (exp(-a (m + x)²) - exp(-a (m + 1 - x)²))`
  let pairTerm (m : ℕ) : ℝ :=
    Real.exp (-a * ((m : ℝ) + x) ^ 2) - Real.exp (-a * ((m : ℝ) + 1 - x) ^ 2)
  have hpair_nonneg : ∀ m : ℕ, 0 ≤ pairTerm m := by
    intro m
    dsimp [pairTerm]
    have hsq : ((m : ℝ) + x) ^ 2 ≤ ((m : ℝ) + 1 - x) ^ 2 := by
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      nlinarith
    linarith [Real.exp_le_exp.mpr (by nlinarith : -a * ((m : ℝ) + 1 - x) ^ 2 ≤ -a * ((m : ℝ) + x) ^ 2)]
  have hsum_neg : Summable (fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-a * ((m : ℝ) + x) ^ 2)) := by
    have h1 := (summable_exp_neg_int_sq_shift ha0 (-x)).comp_injective Int.ofNat_injective
    refine h1.of_norm_bounded fun m => ?_
    simp [abs_mul, Real.exp_nonneg, sub_neg_eq_add]
  have hsum_pos : Summable (fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-a * ((m : ℝ) + 1 - x) ^ 2)) := by
    have h1 := (summable_exp_neg_int_sq_shift ha0 (x - 1)).comp_injective Int.ofNat_injective
    refine h1.of_norm_bounded fun m => ?_
    have harg : (m : ℝ) - (x - 1) = (m : ℝ) + 1 - x := by ring
    simp [abs_mul, Real.exp_nonneg, harg]
  have hpair_eq : (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x) ^ 2)) =
      ∑' m : ℕ, (-1 : ℝ) ^ m * pairTerm m := by
    let eP : ℕ × Bool ≃ ℤ :=
      { toFun := fun p => if p.2 then -(p.1 : ℤ) else (p.1 : ℤ) + 1
        invFun := fun n => if n ≤ 0 then ((-n).toNat, true) else ((n - 1).toNat, false)
        left_inv := fun ⟨m, b⟩ => by
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hgt : ¬((m : ℤ) + 1 ≤ 0) := by omega
            simp only [hgt, ↓reduceIte, Prod.mk.injEq, and_true]
            omega
          · simp only [↓reduceIte]
            have hle : -(m : ℤ) ≤ 0 := by omega
            simp only [hle, ↓reduceIte, Prod.mk.injEq, and_true]
            omega
        right_inv := fun n => by
          by_cases hn : n ≤ 0
          · simp only [hn, ↓reduceIte]; omega
          · simp only [hn, ↓reduceIte, Bool.false_eq_true]; omega }
    have hsummZ : Summable (fun n : ℤ => (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - x) ^ 2)) := by
      refine (summable_exp_neg_int_sq_shift ha0 x).of_norm_bounded fun n => ?_
      simp [abs_mul, Real.exp_nonneg]
    rw [← eP.tsum_eq]
    have hprod_sum : (∑' p : ℕ × Bool, (-1 : ℝ) ^ (eP p) * Real.exp (-a * ((eP p : ℝ) - x) ^ 2)) =
        ∑' m : ℕ, ∑' b : Bool, (-1 : ℝ) ^ (eP (m, b)) * Real.exp (-a * ((eP (m, b) : ℝ) - x) ^ 2) :=
      Summable.tsum_prod (eP.summable_iff.mpr hsummZ)
    rw [hprod_sum]
    refine tsum_congr fun m => ?_
    rw [tsum_bool]
    simp only [eP, Equiv.coe_fn_mk, Bool.false_eq_true, ↓reduceIte, zpow_neg, zpow_natCast,
      Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_one, pairTerm]
    have h1 : ((-1 : ℝ) ^ m)⁻¹ = (-1 : ℝ) ^ m := by rw [← inv_pow]; norm_num
    have h2 : (-1 : ℝ) ^ ((m : ℤ) + 1) = -((-1 : ℝ) ^ m) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_natCast, zpow_one]; ring
    have hsq1 : (-(m : ℝ) - x) ^ 2 = ((m : ℝ) + x) ^ 2 := by ring
    rw [h1, h2, hsq1]; ring
  rw [hpair_eq]
  have hratio : ∀ m : ℕ, pairTerm m ≤ ((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) * pairTerm 0 := by
    intro m
    dsimp [pairTerm]
    have hfactor0 : Real.exp (-a * ((0 : ℕ) + x) ^ 2) - Real.exp (-a * ((0 : ℕ) + 1 - x) ^ 2) =
        Real.exp (-a * x ^ 2) * (1 - Real.exp (-a * (1 - 2 * x))) := by
      simp only [Nat.cast_zero, zero_add, mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    have hfactorm : Real.exp (-a * ((m : ℝ) + x) ^ 2) - Real.exp (-a * ((m : ℝ) + 1 - x) ^ 2) =
        Real.exp (-a * ((m : ℝ) + x) ^ 2) * (1 - Real.exp (-((2 * m + 1 : ℕ) : ℝ) * (a * (1 - 2 * x)))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; push_cast; ring
    rw [hfactor0, hfactorm]
    have h1 : Real.exp (-a * ((m : ℝ) + x) ^ 2) ≤ Real.exp (-a * (m : ℝ) ^ 2) * Real.exp (-a * x ^ 2) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hmx : 0 ≤ (m : ℝ) * x := mul_nonneg hm0 hx0
      nlinarith
    have hpow_bound : ∀ (k : ℕ) {u : ℝ}, 0 ≤ u → u ≤ 1 → 1 - u ^ k ≤ (k : ℝ) * (1 - u) := by
      intro k u hu0 hu1
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        have hstep : 1 - u ^ (k + 1) = (1 - u ^ k) + u ^ k * (1 - u) := by ring
        have huk : u ^ k ≤ 1 := pow_le_one₀ hu0 hu1
        rw [hstep]; nlinarith
    have h2 : 1 - Real.exp (-((2 * m + 1 : ℕ) : ℝ) * (a * (1 - 2 * x))) ≤
        ((2 * (m : ℝ) + 1)) * (1 - Real.exp (-a * (1 - 2 * x))) := by
      have hrew : Real.exp (-((2 * m + 1 : ℕ) : ℝ) * (a * (1 - 2 * x))) =
          (Real.exp (-a * (1 - 2 * x))) ^ (2 * m + 1) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      rw [hrew]
      have hu0 : 0 ≤ Real.exp (-a * (1 - 2 * x)) := Real.exp_nonneg _
      have hu1 : Real.exp (-a * (1 - 2 * x)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      simpa [Nat.cast_add, Nat.cast_mul] using hpow_bound (2 * m + 1) hu0 hu1
    have hdiff0 : 0 ≤ 1 - Real.exp (-a * (1 - 2 * x)) := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -a * (1 - 2 * x) ≤ 0)]
    have h2m1 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
    have hneg_arg : -((2 * m + 1 : ℕ) : ℝ) * (a * (1 - 2 * x)) ≤ 0 := by
      have h1' : (0 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h2' : 0 ≤ a * (1 - 2 * x) := mul_nonneg ha0.le (by linarith)
      nlinarith
    calc Real.exp (-a * ((m : ℝ) + x) ^ 2) * (1 - Real.exp (-((2 * m + 1 : ℕ) : ℝ) * (a * (1 - 2 * x))))
        ≤ (Real.exp (-a * (m : ℝ) ^ 2) * Real.exp (-a * x ^ 2)) *
            ((2 * (m : ℝ) + 1) * (1 - Real.exp (-a * (1 - 2 * x)))) :=
          mul_le_mul h1 h2 (by linarith [Real.exp_le_one_iff.mpr hneg_arg]) (by positivity)
      _ = (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) *
            (Real.exp (-a * x ^ 2) * (1 - Real.exp (-a * (1 - 2 * x)))) := by ring
  have hsum_pair : Summable (fun m : ℕ => (-1 : ℝ) ^ m * pairTerm m) := by
    have : (fun m : ℕ => (-1 : ℝ) ^ m * pairTerm m) =
        fun m : ℕ => (-1 : ℝ) ^ m * Real.exp (-a * ((m : ℝ) + x) ^ 2) -
          (-1 : ℝ) ^ m * Real.exp (-a * ((m : ℝ) + 1 - x) ^ 2) := by
      ext m; dsimp [pairTerm]; ring
    rw [this]; exact hsum_neg.sub hsum_pos
  have hlow_sum : Summable (fun m : ℕ =>
      if m = 0 then pairTerm 0
      else -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0)) := by
    have hbase : Summable (fun m : ℕ => ((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) * pairTerm 0) := by
      have h1 : Summable (fun m : ℕ => (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) := by
        have hgeom : Summable (fun m : ℕ => (Real.exp (-(a / 2))) ^ m) :=
          summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
        refine (hgeom.mul_left (4 / a + 1)).of_nonneg_of_le (fun _ => by positivity) fun m => ?_
        rw [← Real.exp_natCast_mul, mul_comm (m : ℝ)]
        have hm2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          rcases m with _ | m
          · simp
          · have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
            nlinarith
        have hsplit : Real.exp (-a * (m : ℝ) ^ 2) ≤
            Real.exp (-(a / 2) * (m : ℝ)) * Real.exp (-(a / 2) * (m : ℝ)) := by
          rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
        have hlin : (2 * (m : ℝ) + 1) * Real.exp (-(a / 2) * (m : ℝ)) ≤ 4 / a + 1 := by
          have hexp : 1 + (a / 2) * (m : ℝ) ≤ Real.exp ((a / 2) * (m : ℝ)) := by
            linarith [Real.add_one_le_exp ((a / 2) * (m : ℝ))]
          have hpos : 0 < Real.exp ((a / 2) * (m : ℝ)) := Real.exp_pos _
          rw [show -(a / 2) * (m : ℝ) = -((a / 2) * (m : ℝ)) by ring, Real.exp_neg]
          calc (2 * (m : ℝ) + 1) * (Real.exp ((a / 2) * (m : ℝ)))⁻¹
              ≤ (4 / a * ((a / 2) * (m : ℝ)) + 1) * (Real.exp ((a / 2) * (m : ℝ)))⁻¹ := by
                have : 4 / a * ((a / 2) * (m : ℝ)) = 2 * (m : ℝ) := by field_simp [ha0.ne']; ring
                rw [this]
            _ ≤ (4 / a + 1) * (1 + (a / 2) * (m : ℝ)) * (Real.exp ((a / 2) * (m : ℝ)))⁻¹ := by
                apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hpos.le)
                have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
                have h4a : 0 ≤ 4 / a := by positivity
                nlinarith
            _ ≤ (4 / a + 1) * Real.exp ((a / 2) * (m : ℝ)) * (Real.exp ((a / 2) * (m : ℝ)))⁻¹ := by
                apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hpos.le)
                exact mul_le_mul_of_nonneg_left hexp (by positivity)
            _ = 4 / a + 1 := by rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
        have hpos' : 0 ≤ Real.exp (-(a / 2) * (m : ℝ)) := Real.exp_nonneg _
        have hm1 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
        nlinarith
      exact h1.mul_right (pairTerm 0)
    have hdiff : (fun m : ℕ => if m = 0 then pairTerm 0
        else -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0)) =
      fun m : ℕ => -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0) +
        if m = 0 then 2 * pairTerm 0 else 0 := by
      ext m; by_cases hm : m = 0 <;> simp [hm]; ring
    rw [hdiff]
    exact hbase.neg.add (summable_of_ne_finset_zero (s := {0}) fun m hm => by
      simp at hm; simp [hm])
  have hle_sum : (∑' m : ℕ, if m = 0 then pairTerm 0
        else -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0)) ≤
      ∑' m : ℕ, (-1 : ℝ) ^ m * pairTerm m := by
    refine hlow_sum.tsum_le_tsum (fun m => ?_) hsum_pair
    by_cases hm : m = 0
    · subst hm; simp
    · rw [if_neg hm]
      have h1 : -pairTerm m ≤ (-1 : ℝ) ^ m * pairTerm m := by
        rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, show k + k = 2 * k by ring, pow_mul]; norm_num; linarith [hpair_nonneg (2 * k)]
        · rw [hk, pow_add, pow_mul]; norm_num
      linarith [hratio m]
  -- Evaluate the lower bound: `(1 - ∑_{m ≥ 1} (2m+1) exp(-a m²)) * pairTerm 0 ≥ 0`!
  have htail_lt : ∑' m : ℕ, (if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) ≤ 1 := by
    -- Split `m = 1` and `m ≥ 2`, using `exp(-1.3) < 0.273` (since `exp(1.3) > 1 + 1.3 + 1.69/2 + 2.197/6 = 3.511 > 3.5`)
    -- Better: `1 + x + x^2/2 + x^3/6 ≤ exp x` for `x ≥ 0` gives `exp(1.3) ≥ 1 + 1.3 + 0.845 + 0.366 = 3.511` -> `3 * exp(-1.3) ≤ 3 / 3.511 < 0.855`!
    -- And for `m ≥ 2`, `m^2 ≥ 2 m`, so `exp(-a m²) ≤ exp(-2.6 m) ≤ (0.08)^m`, and `∑_{m ≥ 2} (2m+1) (0.08)^m < 0.04`!
    have hexp13 : (35 / 10 : ℝ) ≤ Real.exp (13 / 10) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10) 4
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
      norm_num at h
      linarith
    have he1 : Real.exp (-a) ≤ 2 / 7 := by
      have h1 : Real.exp (-a) ≤ Real.exp (-(13 / 10)) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(13 / 10)) ≤ 2 / 7 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith
      linarith
    have he2 : Real.exp (-2 * a) ≤ 1 / 12 := by
      have hrew : Real.exp (-2 * a) = Real.exp (-a) * Real.exp (-a) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hrew]
      have h0 := Real.exp_nonneg (-a)
      nlinarith
    -- For `m ≥ 2`: `(2m + 1) exp(-a m²) ≤ (2m + 1) (exp(-2 a))^m ≤ 5 * (1/6)^(m - 2) * (1/144)`!
    -- Even simpler: `(2m + 1) ≤ 3 * 2^(m - 1)` for `m ≥ 2` and `(1/12)^m = (1/144) * (1/12)^(m - 2)`,
    -- so `(2m + 1) (1/12)^m ≤ (5 / 144) * (1/6)^(m - 2)`!
    -- Sum over `m ≥ 2`: `(5 / 144) / (1 - 1/6) = 5 / 120 = 1/24`!
    -- Total: `3 * (2/7) + 1/24 = 6/7 + 1/24 = 151/168 < 1`!!
    let g : ℕ → ℝ := fun m =>
      if m = 0 then 0
      else if m = 1 then 6 / 7
      else (5 / 144 : ℝ) * (1 / 6 : ℝ) ^ (m - 2)
    have hg_sum : Summable g := by
      have hgeom : Summable (fun k : ℕ => (5 / 144 : ℝ) * (1 / 6 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hshift : Summable (fun m : ℕ => (5 / 144 : ℝ) * (1 / 6 : ℝ) ^ (m - 2)) := by
        rw [← summable_nat_add_iff 2]
        simpa using hgeom
      refine hshift.congr_cofinite ?_
      rw [Filter.EventuallyEq, Filter.eventually_cofinite]
      refine (Set.finite_Iio 2).subset fun m hm => ?_
      simp only [Set.mem_setOf_eq, Set.mem_Iio] at hm ⊢
      by_contra hge; push Not at hge
      have h0 : m ≠ 0 := by omega
      have h1 : m ≠ 1 := by omega
      exact hm (by simp [g, h0, h1])
    have hle_g : ∀ m : ℕ, (if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) ≤ g m := by
      intro m
      by_cases hm0 : m = 0
      · simp [g, hm0]
      by_cases hm1 : m = 1
      · subst hm1; simp [g]; linarith
      have hm2 : 2 ≤ m := by omega
      simp only [g, if_neg hm0, if_neg hm1]
      have h2m_le : (2 * (m : ℝ) + 1) ≤ 5 * (2 : ℝ) ^ (m - 2) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
        simp only [add_tsub_cancel_left]
        clear hm0 hm1 hm2
        induction k with
        | zero => norm_num
        | succ k ih =>
          push_cast at ih ⊢
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]; linarith
      have hexp_le : Real.exp (-a * (m : ℝ) ^ 2) ≤ (1 / 12 : ℝ) ^ m := by
        have hm_sq : 2 * (m : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          nlinarith
        have h1 : Real.exp (-a * (m : ℝ) ^ 2) ≤ Real.exp ((-2 * a) * (m : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have h2 : Real.exp ((-2 * a) * (m : ℝ)) = (Real.exp (-2 * a)) ^ m := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h2] at h1
        exact h1.trans (pow_le_pow_left₀ (Real.exp_nonneg _) he2 m)
      have hpow_split : (1 / 12 : ℝ) ^ m = (1 / 144 : ℝ) * (1 / 12 : ℝ) ^ (m - 2) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
        simp only [add_tsub_cancel_left, pow_add]; ring
      calc (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)
          ≤ (5 * (2 : ℝ) ^ (m - 2)) * (1 / 12 : ℝ) ^ m :=
            mul_le_mul h2m_le hexp_le (Real.exp_nonneg _) (by positivity)
        _ = (5 / 144 : ℝ) * (1 / 6 : ℝ) ^ (m - 2) := by
            rw [hpow_split]; rw [show (1 / 6 : ℝ) = 2 * (1 / 12 : ℝ) by norm_num, mul_pow]; ring
    have hg_val : ∑' m : ℕ, g m = 6 / 7 + 1 / 24 := by
      have hsplit2 := Summable.sum_add_tsum_nat_add 2 hg_sum
      have hhead : ∑ i ∈ Finset.range 2, g i = 6 / 7 := by
        simp [Finset.sum_range_succ, g]
      have htail2 : ∑' k : ℕ, g (k + 2) = 1 / 24 := by
        have hcongr : (fun k : ℕ => g (k + 2)) = fun k => (5 / 144 : ℝ) * (1 / 6 : ℝ) ^ k := by
          ext k; simp [g]
        rw [hcongr, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    have hsum_lhs_tail : Summable (fun m : ℕ => if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) :=
      hg_sum.of_nonneg_of_le (fun m => by by_cases hm : m = 0 <;> simp [hm]; positivity) hle_g
    calc ∑' m : ℕ, (if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2))
        ≤ ∑' m : ℕ, g m := hsum_lhs_tail.tsum_le_tsum hle_g hg_sum
      _ = 6 / 7 + 1 / 24 := hg_val
      _ ≤ 1 := by norm_num
  -- Conclude `0 ≤ (1 - tail) * pairTerm 0 ≤ ∑' m, (-1)^m * pairTerm m`
  have heval : ∑' m : ℕ, (if m = 0 then pairTerm 0
        else -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0)) =
      (1 - ∑' m : ℕ, if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) * pairTerm 0 := by
    have h1 : (fun m : ℕ => if m = 0 then pairTerm 0
          else -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0)) =
        fun m : ℕ => (if m = 0 then pairTerm 0 else 0) +
          -(if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) * pairTerm 0 := by
      ext m; by_cases hm : m = 0 <;> simp [hm]
    rw [h1]
    have hs1 : Summable (fun m : ℕ => if m = 0 then pairTerm 0 else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun m hm => by simp at hm; simp [hm]
    have hs2 : Summable (fun m : ℕ => -(if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) * pairTerm 0) := by
      have hsub := hlow_sum.sub hs1
      have heq : (fun m : ℕ => -(if m = 0 then (0 : ℝ) else (2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2)) * pairTerm 0) =
          fun m : ℕ => (if m = 0 then pairTerm 0 else -((2 * (m : ℝ) + 1) * Real.exp (-a * (m : ℝ) ^ 2) * pairTerm 0)) -
            (if m = 0 then pairTerm 0 else 0) := by
        ext m; by_cases hm : m = 0 <;> simp [hm]
      rwa [heq]
    rw [Summable.tsum_add hs1 hs2, tsum_ite_eq, tsum_mul_right, tsum_neg]
    ring
  rw [heval] at hle_sum
  exact le_trans (mul_nonneg (by linarith) (hpair_nonneg 0)) hle_sum

/-! ### Normalized horizontal sum `W_fcc` and Section 6 horizontal bound (6) -/

/-- Normalized horizontal FCC sum `W(a, y) = F(a, y) / ((1/2) (π/a)^(3/2))` from Section 6. -/
noncomputable def W_fcc (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  F_fcc a y / ((1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2))

/-- Minimum normalized horizontal energy `W_- = W(a, h)`. -/
noncomputable def W_minus (a : ℝ) : ℝ := W_fcc a hShift

lemma W_fcc_poisson {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    W_fcc a y =
      (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualIntVec m‖ ^ 2) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) +
      (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
  unfold W_fcc
  rw [F_fcc_poisson ha y]
  have hpos : (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hpos

lemma W_minus_poisson {a : ℝ} (ha : 0 < a) :
    W_minus a =
      (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualIntVec m‖ ^ 2)) -
      (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2)) := by
  unfold W_minus
  rw [W_fcc_poisson ha hShift, sub_eq_add_neg, ← tsum_neg]
  congr 1
  · refine tsum_congr fun m => ?_
    have hi : @inner ℝ _ _ (dualIntVec m) hShift = (m 0 : ℝ) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [dualIntVec, toEuclid3, hShift]
    rw [hi, show 2 * Real.pi * (m 0 : ℝ) = ((2 * m 0 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi]
    have h1 : (-1 : ℝ) ^ (2 * m 0) = 1 := by
      rw [zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
    rw [h1, mul_one]
  · refine tsum_congr fun m => ?_
    have hi : @inner ℝ _ _ (dualHalfVec m) hShift = (m 0 : ℝ) + 1 / 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [dualHalfVec, hShift]
    rw [hi, show 2 * Real.pi * ((m 0 : ℝ) + 1 / 2) = ((2 * m 0 + 1 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.cos_int_mul_pi]
    have h1 : (-1 : ℝ) ^ (2 * m 0 + 1) = -1 := by
      rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
        show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]
      norm_num
    rw [h1]; ring

/-- Elementary 1D Gaussian theta bounds for `q = exp(-β)` with `β > 0`. -/
lemma tsum_exp_neg_int_sq_le {β : ℝ} (hβ : 0 < β) :
    let q := Real.exp (-β)
    (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ≤ 1 + 2 * q / (1 - q) := by
  intro q
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => Real.exp (-β * (n : ℝ) ^ 2))
    ((summable_exp_neg_int_sq hβ).comp_injective Int.ofNat_injective)
    ((summable_exp_neg_int_sq hβ).comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from fun a b h => by dsimp at h; omega))
  rw [hsplit]
  have h0 : ∑' n : ℕ, Real.exp (-β * ((n : ℤ) : ℝ) ^ 2) =
      1 + ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hs := ((summable_exp_neg_int_sq hβ).comp_injective Int.ofNat_injective).tsum_eq_zero_add
    simpa [Int.cast_natCast] using hs
  have hneg : ∑' n : ℕ, Real.exp (-β * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
      ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    refine tsum_congr fun n => ?_; push_cast; congr 1; ring
  rw [h0, hneg]
  have hgeom_sum : Summable (fun n : ℕ => q * q ^ n) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left q
  have hle : ∀ n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ q * q ^ n := by
    intro n
    have hpow : q * q ^ n = Real.exp (-β * ((n + 1 : ℕ) : ℝ)) := by
      dsimp [q]; rw [← pow_succ', ← Real.exp_natCast_mul]; congr 1; ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hsq : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    nlinarith
  have htail : ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ q / (1 - q) := by
    have hs : Summable (fun n : ℕ => Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      hgeom_sum.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle
    calc ∑' n : ℕ, Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑' n : ℕ, q * q ^ n := hs.tsum_le_tsum hle hgeom_sum
      _ = q * (1 - q)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      _ = q / (1 - q) := by rw [div_eq_mul_inv]
  have h2q : 2 * (q / (1 - q)) = 2 * q / (1 - q) := by ring
  linarith

lemma tsum_sq_exp_neg_int_sq_le {β : ℝ} (hβ : 0 < β) (hq4 : 4 * Real.exp (-β) ^ 3 < 1) :
    let q := Real.exp (-β)
    (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) ≤ 2 * q / (1 - 4 * q ^ 3) := by
  intro q
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hsumZ : Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) := by
    have h1 := summable_exp_neg_int_sq (by linarith : 0 < β / 2)
    refine (h1.mul_left (2 / β)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    have hexp : 1 + (β / 2) * (n : ℝ) ^ 2 ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) := by
      linarith [Real.add_one_le_exp ((β / 2) * (n : ℝ) ^ 2)]
    have hpos : 0 < Real.exp ((β / 2) * (n : ℝ) ^ 2) := Real.exp_pos _
    have hmul : (n : ℝ) ^ 2 * Real.exp (-(β / 2) * (n : ℝ) ^ 2) ≤ 2 / β := by
      rw [show -(β / 2) * (n : ℝ) ^ 2 = -((β / 2) * (n : ℝ) ^ 2) by ring, Real.exp_neg,
        le_div_iff₀ hβ]
      have h1' : (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ ≤ 1 := by
        calc (β / 2) * (n : ℝ) ^ 2 * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹
            ≤ Real.exp ((β / 2) * (n : ℝ) ^ 2) * (Real.exp ((β / 2) * (n : ℝ) ^ 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos.le)
          _ = 1 := mul_inv_cancel₀ hpos.ne'
      nlinarith
    have hsplit : Real.exp (-β * (n : ℝ) ^ 2) =
        Real.exp (-(β / 2) * (n : ℝ) ^ 2) * Real.exp (-(β / 2) * (n : ℝ) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    nlinarith [Real.exp_nonneg (-(β / 2) * (n : ℝ) ^ 2)]
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2))
    (hsumZ.comp_injective Int.ofNat_injective)
    (hsumZ.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from fun a b h => by dsimp at h; omega))
  rw [hsplit]
  have h0 : ∑' n : ℕ, ((n : ℤ) : ℝ) ^ 2 * Real.exp (-β * ((n : ℤ) : ℝ) ^ 2) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hs := (hsumZ.comp_injective Int.ofNat_injective).tsum_eq_zero_add
    simpa [Int.cast_natCast] using hs
  have hneg : ∑' n : ℕ, ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2 * Real.exp (-β * ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    refine tsum_congr fun n => ?_; push_cast; congr 1 <;> [ring; (congr 1; ring)]
  rw [h0, hneg]
  have hgeom : Summable (fun n : ℕ => q * (4 * q ^ 3) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) hq4).mul_left q
  have hle : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ q * (4 * q ^ 3) ^ n := by
    intro n
    have h4 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ n := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hstep : ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
        rw [pow_succ (4 : ℝ) n]; linarith
    have hexp : Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ q * (q ^ 3) ^ n := by
      have hpow : q * (q ^ 3) ^ n = Real.exp (-β * (1 + 3 * (n : ℝ))) := by
        dsimp [q]; rw [← pow_mul, ← pow_succ', ← Real.exp_natCast_mul]; congr 1; push_cast; ring
      rw [hpow]
      apply Real.exp_le_exp.mpr
      have hsq : 1 + 3 * (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
        rcases n with _ | n
        · norm_num
        · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          push_cast; nlinarith
      nlinarith
    calc ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2)
        ≤ (4 : ℝ) ^ n * (q * (q ^ 3) ^ n) := mul_le_mul h4 hexp (Real.exp_nonneg _) (by positivity)
      _ = q * (4 * q ^ 3) ^ n := by rw [mul_pow]; ring
  have hs_pos : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    hgeom.of_nonneg_of_le (fun _ => by positivity) hle
  have htail : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ q / (1 - 4 * q ^ 3) := by
    calc ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-β * ((n + 1 : ℕ) : ℝ) ^ 2)
        ≤ ∑' n : ℕ, q * (4 * q ^ 3) ^ n := hs_pos.tsum_le_tsum hle hgeom
      _ = q * (1 - 4 * q ^ 3)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq4]
      _ = q / (1 - 4 * q ^ 3) := by rw [div_eq_mul_inv]
  have h2q : 2 * (q / (1 - 4 * q ^ 3)) = 2 * q / (1 - 4 * q ^ 3) := by ring
  linarith

lemma tsum_exp_neg_half_sq_le {β : ℝ} (hβ : 0 < β) :
    let q := Real.exp (-β)
    (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ≤ 2 * Real.exp (-β / 4) / (1 - q ^ 2) := by
  intro q
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq2lt : q ^ 2 < 1 := by
    have hq1 : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  have hsZ : Summable (fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
    (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
  have hsplit := tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2))
    (hsZ.comp_injective Int.ofNat_injective)
    (hsZ.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from fun a b h => by dsimp at h; omega))
  rw [hsplit]
  have hneg : ∑' n : ℕ, Real.exp (-β * (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) ^ 2) =
      ∑' n : ℕ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) := by
    refine tsum_congr fun n => ?_; push_cast; congr 1; ring
  have hpos_cast : ∑' n : ℕ, Real.exp (-β * (((n : ℤ) : ℝ) + 1 / 2) ^ 2) =
      ∑' n : ℕ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) := by
    refine tsum_congr fun n => by simp
  rw [hneg, hpos_cast]
  have hgeom : Summable (fun n : ℕ => Real.exp (-β / 4) * (q ^ 2) ^ n) :=
    (summable_geometric_of_lt_one (sq_nonneg q) hq2lt).mul_left _
  have hle : ∀ n : ℕ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) ≤ Real.exp (-β / 4) * (q ^ 2) ^ n := by
    intro n
    have hpow : Real.exp (-β / 4) * (q ^ 2) ^ n = Real.exp (-β * (1 / 4 + 2 * (n : ℝ))) := by
      dsimp [q]; rw [← pow_mul, ← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hsq : 1 / 4 + 2 * (n : ℝ) ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
      rcases n with _ | n
      · norm_num
      · have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith
  have hs_nat : Summable (fun n : ℕ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
    hgeom.of_nonneg_of_le (fun _ => Real.exp_nonneg _) hle
  have htail : ∑' n : ℕ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) ≤ Real.exp (-β / 4) / (1 - q ^ 2) := by
    calc ∑' n : ℕ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)
        ≤ ∑' n : ℕ, Real.exp (-β / 4) * (q ^ 2) ^ n := hs_nat.tsum_le_tsum hle hgeom
      _ = Real.exp (-β / 4) * (1 - q ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg q) hq2lt]
      _ = Real.exp (-β / 4) / (1 - q ^ 2) := by ring
  have h2q : 2 * (Real.exp (-β / 4) / (1 - q ^ 2)) = 2 * Real.exp (-β / 4) / (1 - q ^ 2) := by ring
  linarith

private lemma exp_neg_pi_sq_div_le_of_le_13 {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) :
    Real.exp (-(Real.pi ^ 2 / a)) ≤ 51 / 100000 := by
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hβ : (759 / 100 : ℝ) ≤ Real.pi ^ 2 / a := by
    rw [le_div_iff₀ ha0]
    nlinarith
  have hexp1 : (2135 / 1000 : ℝ) ≤ Real.exp (759 / 1000) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 759 / 1000) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
    norm_num at h
    linarith
  have hexp10 : (1965 : ℝ) ≤ Real.exp (759 / 100) := by
    have h10 : (1965 : ℝ) ≤ (2135 / 1000 : ℝ) ^ 10 := by norm_num
    have hpow : (2135 / 1000 : ℝ) ^ 10 ≤ Real.exp (759 / 1000) ^ 10 :=
      pow_le_pow_left₀ (by norm_num) hexp1 10
    rw [← Real.exp_natCast_mul] at hpow
    have harg : ((10 : ℕ) : ℝ) * (759 / 1000 : ℝ) = 759 / 100 := by norm_num
    rw [harg] at hpow
    linarith
  have h1 : Real.exp (-(Real.pi ^ 2 / a)) ≤ Real.exp (-(759 / 100)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (-(759 / 100)) ≤ 51 / 100000 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  linarith

/-- Section 6 lower bound `W_- > 0.96` for all `0 < a ≤ 1.3`. -/
theorem W_minus_gt_096 {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) :
    (96 / 100 : ℝ) < W_minus a := by
  rw [W_minus_poisson ha0]
  set β := Real.pi ^ 2 / a
  set q := Real.exp (-β)
  have hβ : 0 < β := by positivity
  have hq_le : q ≤ 51 / 100000 := exp_neg_pi_sq_div_le_of_le_13 ha0 ha13
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hint_ge : (1 : ℝ) ≤ ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) := by
    have hsum : Summable (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
      have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
          ∏ i : Fin 3, Real.exp (-β * (m i : ℝ) ^ 2) := by
        intro m
        rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by simp
      simp_rw [hrew]
      exact summable_fin3_prod (f := fun _ n => Real.exp (-β * (n : ℝ) ^ 2))
        fun _ => (summable_exp_neg_int_sq hβ).congr fun _ => by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have h0 := hsum.le_tsum (0 : Fin 3 → ℤ) (fun _ _ => Real.exp_nonneg _)
    have hzero : ‖dualIntVec (0 : Fin 3 → ℤ)‖ = 0 := by
      have : dualIntVec (0 : Fin 3 → ℤ) = 0 := by ext i; simp [dualIntVec, toEuclid3]
      simp [this]
    simpa [hzero] using h0
  have hhalf_eq : ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
      (∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) ^ 3 := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-β * ((m i : ℝ) + 1 / 2) ^ 2) := by
      intro m
      rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have hs_half : Summable (fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
      (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
    have h1 := tsum_fin3_prod (f := fun _ n => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2))
      fun _ => hs_half.congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [← h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h1d := tsum_exp_neg_half_sq_le hβ
  have hq14 : Real.exp (-β / 4) ≤ 151 / 1000 := by
    have hpow4 : (Real.exp (-β / 4)) ^ 4 = q := by
      dsimp [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
    have h0 : 0 ≤ Real.exp (-β / 4) := Real.exp_nonneg _
    by_contra hgt; push Not at hgt
    have : (151 / 1000 : ℝ) ^ 4 < (Real.exp (-β / 4)) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    rw [hpow4] at this
    norm_num at this; linarith
  have h1d_num : ∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) ≤ 31 / 100 := by
    have hden : (99 / 100 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
    have h2 : 2 * Real.exp (-β / 4) / (1 - q ^ 2) ≤ 2 * (151 / 1000) / (99 / 100) :=
      div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
    linarith [h1d, h2]
  have hhalf_le : ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) ≤ (31 / 100 : ℝ) ^ 3 := by
    rw [hhalf_eq]
    exact pow_le_pow_left₀ (tsum_nonneg fun _ => Real.exp_nonneg _) h1d_num 3
  have hnum31 : (31 / 100 : ℝ) ^ 3 < 4 / 100 := by norm_num
  linarith

/-- **Section 6 Horizontal Lower Bound (6):** For all `0 < a ≤ 1.3` and all `y ∈ ℝ³`:
`W(a, y) ≥ W_-(a) + ∑_{m ∈ ℤ³} exp(-(π²/a) ‖m+1/2‖²) (1 + cos(2π ⟨m+1/2, y⟩)) - 12.1 q (1 - |φ(y)|)`. -/
theorem W_fcc_ge_section6 {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (y : EuclideanSpace ℝ (Fin 3)) :
    let β := Real.pi ^ 2 / a
    let q := Real.exp (-β)
    W_minus a +
      (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) *
        (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) -
      (121 / 10 : ℝ) * q * (1 - |phi_fcc y|) ≤ W_fcc a y := by
  intro β q
  have hβ : 0 < β := by positivity
  have hq_le : q ≤ 51 / 100000 := exp_neg_pi_sq_div_le_of_le_13 ha0 ha13
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  -- Exact identity: `W(y) - W_- = ∑_{half} (1 + cos) - ∑_{int} (1 - cos)`
  have hsum_int : Summable (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualIntVec m‖ ^ 2)) := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-β * (m i : ℝ) ^ 2) := by
      intro m; rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    exact summable_fin3_prod (f := fun _ n => Real.exp (-β * (n : ℝ) ^ 2))
      fun _ => (summable_exp_neg_int_sq hβ).congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsum_half : Summable (fun m : Fin 3 → ℤ => Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := by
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
    rw [W_fcc_poisson ha0 y, W_minus_poisson ha0]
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
  -- Bound `2 * ∑' m, ‖m‖² exp(-β ‖m‖²) = 6 * (∑ n² q^(n²)) * (∑ q^(n²))² ≤ 12.1 q`
  have hcost := int_modes_cost_bound ha0 y
  have hcoeff : 2 * ∑' m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) ≤
      (121 / 10 : ℝ) * q := by
    -- Express `∑' m, ‖m‖² exp(-β ‖m‖²) = 3 * (∑' n, n² exp(-β n²)) * (∑' n, exp(-β n²))²`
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
    have hcoord : ∀ i : Fin 3,
        ∑' m : Fin 3 → ℤ, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
          (∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) *
            (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2 := by
      intro i
      have hprod : ∀ m : Fin 3 → ℤ, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
          ∏ j : Fin 3, (if j = i then (m j : ℝ) ^ 2 else 1) * Real.exp (-β * (m j : ℝ) ^ 2) := by
        intro m
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
          hnorm_sum, Finset.mul_sum, Real.exp_sum]
      simp_rw [hprod]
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
      have hprod : ∀ m : Fin 3 → ℤ, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
          ∏ j : Fin 3, (if j = i then (m j : ℝ) ^ 2 else 1) * Real.exp (-β * (m j : ℝ) ^ 2) := by
        intro m
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ i),
          hnorm_sum, Finset.mul_sum, Real.exp_sum]
      simp_rw [hprod]
      exact summable_fin3_prod (f := fun j n => (if j = i then (n : ℝ) ^ 2 else 1) * Real.exp (-β * (n : ℝ) ^ 2)) fun j => by
        by_cases hj : j = i
        · subst hj; exact h1d_sq.congr fun n => by
            simp [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
        · exact (summable_exp_neg_int_sq hβ).congr fun n => by
            simp [hj, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    have htotal : ∑' m : Fin 3 → ℤ, ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
        3 * ((∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2)) *
             (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2) := by
      have hrew : (fun m : Fin 3 → ℤ => ‖dualIntVec m‖ ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2)) =
          fun m => ∑ i : Fin 3, (m i : ℝ) ^ 2 * Real.exp (-β * ‖dualIntVec m‖ ^ 2) := by
        ext m; rw [hnorm_sum, Finset.sum_mul]
      rw [hrew, Summable.tsum_finsetSum (fun i _ => hsum_m2 i)]
      simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    rw [htotal]
    have hq3 : q ^ 3 ≤ (51 / 100000 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq_le 3
    have hq4 : 4 * q ^ 3 < 1 := by norm_num at hq3; linarith
    have hb1 := tsum_exp_neg_int_sq_le hβ
    have hb2 := tsum_sq_exp_neg_int_sq_le hβ hq4
    have hS1 : ∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2) ≤ 1002 / 1000 := by
      have hden : (999 / 1000 : ℝ) ≤ 1 - q := by linarith
      have hdiv : 2 * q / (1 - q) ≤ 2 * (51 / 100000) / (999 / 1000) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
      linarith
    have hS2 : ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2) ≤ (2002 / 1000 : ℝ) * q := by
      have hden : (9995 / 10000 : ℝ) ≤ 1 - 4 * q ^ 3 := by norm_num at hq3; linarith
      have hdiv : 2 * q / (1 - 4 * q ^ 3) ≤ 2 * q / (9995 / 10000) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      have hfrac : 2 * q / (9995 / 10000) ≤ (2002 / 1000 : ℝ) * q := by linarith
      linarith
    have hS1_nn : 0 ≤ ∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2) := tsum_nonneg fun _ => Real.exp_nonneg _
    have hS2_nn : 0 ≤ ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-β * (n : ℝ) ^ 2) := tsum_nonneg fun _ => by positivity
    have hS1_sq : (∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2)) ^ 2 ≤ (1002 / 1000 : ℝ) ^ 2 := by nlinarith
    have hprod_le := mul_le_mul hS2 hS1_sq (sq_nonneg _) (by positivity)
    nlinarith
  have hphi_nn : 0 ≤ 1 - |phi_fcc y| := by
    have hle : |phi_fcc y| ≤ 1 := by
      unfold phi_fcc; rw [abs_mul, abs_mul]
      have h0 := Real.abs_cos_le_one (Real.pi * y 0)
      have h1 := Real.abs_cos_le_one (Real.pi * y 1)
      have h2 := Real.abs_cos_le_one (Real.pi * y 2)
      have h01 : |Real.cos (Real.pi * y 0)| * |Real.cos (Real.pi * y 1)| ≤ 1 := by
        nlinarith [abs_nonneg (Real.cos (Real.pi * y 0)), abs_nonneg (Real.cos (Real.pi * y 1))]
      nlinarith [abs_nonneg (Real.cos (Real.pi * y 0)), abs_nonneg (Real.cos (Real.pi * y 1)),
        abs_nonneg (Real.cos (Real.pi * y 2))]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff hphi_nn
  linarith

end D4LayerOptimality

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.GramEngine
import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

open scoped Real ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Uniform Gaussian-smoothing approximation lemmas (`δ → 0+`) -/

/-- Gaussian-smoothed density average `2 * ∑'_{v : D3} gauss3D δ (O_j v + b_j - c)`. -/
noncomputable def layerAvgOne (S : FCCStack) (δ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (j : ℤ) : ℝ :=
  layerAvgCos S δ c j 0 0

lemma layerAvgOne_eq (S : FCCStack) (δ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) (j : ℤ) :
    layerAvgOne S δ c j =
      2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
        gauss3D δ (S.O j (toEuclid3 v.1) + S.b j - c) := by
  unfold layerAvgOne layerAvgCos
  simp

/-- Uniform bound on `|layerAvgOne S δ c j - 1|` as `δ → 0+`, independent of `S, c, j`. -/
theorem layerAvgOne_approx {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (S : FCCStack) (c : EuclideanSpace ℝ (Fin 3)) (j : ℤ),
        |layerAvgOne S δ c j - 1| ≤ ε := by
  -- For `q = exp(-π²/δ)`, error is `≤ (1 + 2 q / (1 - q))³ - 1 + (2 q^(1/4) / (1 - q²))³`.
  -- Choose `δ₀` small enough that `q = exp(-π²/δ)` satisfies `q^(1/4) ≤ min (1/10) (ε / 100)`!
  set η : ℝ := min (1 / 10) (ε / 100)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η ≤ 1 / 10 := min_le_left _ _
  have hηε : η ≤ ε / 100 := min_le_right _ _
  -- Need `exp(-π² / (4 δ)) ≤ η`, i.e., `π² / (4 δ) ≥ -log η`, so pick `δ₀ = π² / (4 * (|Real.log η| + 1))`!
  set δ₀ : ℝ := Real.pi ^ 2 / (4 * (|Real.log η| + 1))
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδlt S c j => ?_⟩
  set β : ℝ := Real.pi ^ 2 / δ
  set q : ℝ := Real.exp (-β)
  have hβ : 0 < β := by positivity
  have hq14_le : Real.exp (-β / 4) ≤ η := by
    have hlog : Real.log η ≤ 0 := Real.log_nonpos hη.le (by linarith)
    have hβ4 : -Real.log η ≤ β / 4 := by
      have h1 : |Real.log η| + 1 ≤ Real.pi ^ 2 / (4 * δ) := by
        have hlt : δ < Real.pi ^ 2 / (4 * (|Real.log η| + 1)) := hδlt
        rw [lt_div_iff₀ (by positivity)] at hlt
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : β / 4 = Real.pi ^ 2 / (4 * δ) := by dsimp [β]; ring
      have h3 : -Real.log η ≤ |Real.log η| := neg_le_abs _
      linarith
    have := Real.exp_le_exp.mpr (show -β / 4 ≤ Real.log η by linarith)
    rwa [Real.exp_log hη] at this
  have hq14_nn : 0 ≤ Real.exp (-β / 4) := Real.exp_nonneg _
  have hq_eq : q = (Real.exp (-β / 4)) ^ 4 := by
    dsimp [q]; rw [← Real.exp_natCast_mul]; congr 1; ring
  have hq_le : q ≤ η ^ 4 := by rw [hq_eq]; exact pow_le_pow_left₀ hq14_nn hq14_le 4
  have hq_le_η : q ≤ η := by
    have h2 : η ^ 2 ≤ η := by nlinarith
    have h4 : η ^ 4 ≤ η ^ 2 := by nlinarith [sq_nonneg η]
    linarith
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  -- Apply `layerAvgCos_poisson` at `w = 0, b = 0`!
  have hpois := layerAvgCos_poisson S hδ0 c j 0 0
  unfold layerAvgOne
  rw [hpois]
  have hnorm_int : ∀ m : Fin 3 → ℤ, ‖S.O j (dualIntVec m) - 0‖ ^ 2 = ‖dualIntVec m‖ ^ 2 := fun m => by
    rw [sub_zero, (S.O j).norm_map]
  have hnorm_half : ∀ m : Fin 3 → ℤ, ‖S.O j (dualHalfVec m) - 0‖ ^ 2 = ‖dualHalfVec m‖ ^ 2 := fun m => by
    rw [sub_zero, (S.O j).norm_map]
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
  -- Split `m = 0` from the first sum (gives `1`)
  have hsum_int_cos : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-β * ‖S.O j (dualIntVec m) - 0‖ ^ 2) *
        Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
          @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))) := by
    refine hsum_int.of_norm_bounded fun m => ?_
    rw [hnorm_int m, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hsum_half_cos : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-β * ‖S.O j (dualHalfVec m) - 0‖ ^ 2) *
        Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
          @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))) := by
    refine hsum_half.of_norm_bounded fun m => ?_
    rw [hnorm_half m, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hsplit0 := hsum_int_cos.tsum_eq_add_tsum_ite (0 : Fin 3 → ℤ)
  have hzero_val : Real.exp (-β * ‖S.O j (dualIntVec 0) - 0‖ ^ 2) *
      Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec 0)) (c - S.b j) -
        @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0))) = 1 := by
    have hd0 : dualIntVec (0 : Fin 3 → ℤ) = 0 := by ext i; simp [dualIntVec, toEuclid3]
    simp [hd0]
  rw [hsplit0, hzero_val, show 1 + (∑' m : Fin 3 → ℤ, if m = 0 then 0 else _) + _ - 1 =
      (∑' m : Fin 3 → ℤ, if m = 0 then 0 else
        Real.exp (-β * ‖S.O j (dualIntVec m) - 0‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
            @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))) +
      (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖S.O j (dualHalfVec m) - 0‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
            @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))) by ring]
  -- Triangle inequality on both sums
  have hbound1 : |∑' m : Fin 3 → ℤ, if m = 0 then 0 else
      Real.exp (-β * ‖S.O j (dualIntVec m) - 0‖ ^ 2) *
        Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
          @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))| ≤
      (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) - 1 := by
    have hsplit_pos := hsum_int.tsum_eq_add_tsum_ite (0 : Fin 3 → ℤ)
    have h0pos : Real.exp (-β * ‖dualIntVec 0‖ ^ 2) = 1 := by
      have hd0 : dualIntVec (0 : Fin 3 → ℤ) = 0 := by ext i; simp [dualIntVec, toEuclid3]
      simp [hd0]
    have hsub_eq : (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) - 1 =
        ∑' m : Fin 3 → ℤ, if m = 0 then 0 else Real.exp (-β * ‖dualIntVec m‖ ^ 2) := by
      linarith [hsplit_pos, h0pos]
    rw [hsub_eq]
    have hs_pos_nz : Summable (fun m : Fin 3 → ℤ => if m = 0 then 0 else Real.exp (-β * ‖dualIntVec m‖ ^ 2)) :=
      hsum_int.of_nonneg_of_le (fun m => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
        (fun m => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
    have hs_cos_nz : Summable (fun m : Fin 3 → ℤ => if m = 0 then 0 else
        Real.exp (-β * ‖S.O j (dualIntVec m) - 0‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m)) (c - S.b j) -
            @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))) :=
      hs_pos_nz.of_norm_bounded fun m => by
        split_ifs
        · simp
        · rw [hnorm_int m, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
    calc |∑' m, _| ≤ ∑' m, |if m = 0 then 0 else _| := norm_tsum_le_tsum_norm hs_cos_nz.norm
      _ ≤ ∑' m, if m = 0 then 0 else Real.exp (-β * ‖dualIntVec m‖ ^ 2) :=
          hs_cos_nz.norm.tsum_le_tsum (fun m => by
            split_ifs
            · simp
            · rw [hnorm_int m, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
              exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)) hs_pos_nz
  have hbound2 : |∑' m : Fin 3 → ℤ, Real.exp (-β * ‖S.O j (dualHalfVec m) - 0‖ ^ 2) *
        Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m)) (c - S.b j) -
          @inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 3)) (c - 0)))| ≤
      ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) := by
    calc |∑' m, _| ≤ ∑' m, |_| := norm_tsum_le_tsum_norm hsum_half_cos.norm
      _ ≤ ∑' m, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) :=
          hsum_half_cos.norm.tsum_le_tsum (fun m => by
            rw [hnorm_half m, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
            exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)) hsum_half
  -- Bound the two 3D sums in terms of `η`
  have hint_3d : ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) ≤ (1 + 3 * η) ^ 3 := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-β * (m i : ℝ) ^ 2) := by
      intro m; rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have htp := tsum_fin3_prod (f := fun _ n => Real.exp (-β * (n : ℝ) ^ 2))
      fun _ => (summable_exp_neg_int_sq hβ).congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [← htp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1d := tsum_exp_neg_int_sq_le hβ
    have h1d' : ∑' n : ℤ, Real.exp (-β * (n : ℝ) ^ 2) ≤ 1 + 3 * η := by
      have hden : (2 / 3 : ℝ) ≤ 1 - q := by linarith
      have hdiv : 2 * q / (1 - q) ≤ 2 * q / (2 / 3) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      linarith
    exact pow_le_pow_left₀ (tsum_nonneg fun _ => Real.exp_nonneg _) h1d' 3
  have hhalf_3d : ∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) ≤ (3 * η) ^ 3 := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-β * ((m i : ℝ) + 1 / 2) ^ 2) := by
      intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have hs_half : Summable (fun n : ℤ => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2)) :=
      (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
    have htp := tsum_fin3_prod (f := fun _ n => Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2))
      fun _ => hs_half.congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    rw [← htp, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1d := tsum_exp_neg_half_sq_le hβ
    have h1d' : ∑' n : ℤ, Real.exp (-β * ((n : ℝ) + 1 / 2) ^ 2) ≤ 3 * η := by
      have hden : (2 / 3 : ℝ) ≤ 1 - q ^ 2 := by nlinarith
      have hdiv : 2 * Real.exp (-β / 4) / (1 - q ^ 2) ≤ 2 * η / (2 / 3) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) hden
      linarith
    exact pow_le_pow_left₀ (tsum_nonneg fun _ => Real.exp_nonneg _) h1d' 3
  have hpoly : (1 + 3 * η) ^ 3 - 1 + (3 * η) ^ 3 ≤ 100 * η := by
    have : (1 + 3 * η) ^ 3 - 1 + (3 * η) ^ 3 = η * (9 + 27 * η + 54 * η ^ 2) := by ring
    rw [this]
    have : 9 + 27 * η + 54 * η ^ 2 ≤ 100 := by nlinarith [sq_nonneg η]
    nlinarith
  calc |∑' m, _ + ∑' m, _| ≤ |∑' m, _| + |∑' m, _| := abs_add_le _ _
    _ ≤ ((∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualIntVec m‖ ^ 2)) - 1) +
        (∑' m : Fin 3 → ℤ, Real.exp (-β * ‖dualHalfVec m‖ ^ 2)) := add_le_add hbound1 hbound2
    _ ≤ (1 + 3 * η) ^ 3 - 1 + (3 * η) ^ 3 := by linarith
    _ ≤ 100 * η := hpoly
    _ ≤ ε := by linarith

/-- Gaussian-smoothed half-integer shell average `2 ∑'_{v : D3} g_δ(O_j v + b_j - c) φ_r(O_k⁻¹(O_j v + b_j - b_k))`. -/
noncomputable def layerAvgPhiHalf (S : FCCStack) (r : ℕ) (δ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ) : ℝ :=
  2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
    gauss3D δ (S.O j (toEuclid3 v.1) + S.b j - c) *
      phiShellHalf r ((S.O k).symm (S.O j (toEuclid3 v.1) + S.b j - S.b k))

/-- Uniform off-shell error bound: for any nonempty half-integer shell `r`,
`layerAvgPhiHalf S r δ c j k → gramHalf S r δ c j k` as `δ → 0+` UNIFORMLY in `S, c, j, k`! -/
theorem layerAvgPhiHalf_approx {r : ℕ} (hr : (shellHalf r).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (S : FCCStack) (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ),
        |layerAvgPhiHalf S r δ c j k - gramHalf S r δ c j k| ≤ ε := by
  have hcard_pos : (0 : ℝ) < ((shellHalf r).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hr)
  -- Fixed shell radius `R = √(r/4)` and spectral gap `γ_r = min 1 (1 / (4 (2 R + 1)))`
  set R : ℝ := Real.sqrt ((r : ℝ) / 4)
  set γr : ℝ := min 1 (1 / (4 * (2 * R + 1)))
  have hγr : 0 < γr := lt_min one_pos (by positivity)
  -- Fixed uniform summable envelope `C_r = exp((π²/2) R²) * (∑_int exp(-(π²/4) ‖m‖²) + ∑_half exp(-(π²/4) ‖m+1/2‖²))`
  have hsum_int_env : Summable (fun m : Fin 3 → ℤ => Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m‖ ^ 2)) := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-(Real.pi ^ 2 / 4) * (m i : ℝ) ^ 2) := by
      intro m; rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    exact summable_fin3_prod (f := fun _ n => Real.exp (-(Real.pi ^ 2 / 4) * (n : ℝ) ^ 2))
      fun _ => (summable_exp_neg_int_sq (α := Real.pi ^ 2 / 4) (by positivity)).congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsum_half_env : Summable (fun m : Fin 3 → ℤ => Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m‖ ^ 2)) := by
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-(Real.pi ^ 2 / 4) * ((m i : ℝ) + 1 / 2) ^ 2) := by
      intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have hs_half : Summable (fun n : ℤ => Real.exp (-(Real.pi ^ 2 / 4) * ((n : ℝ) + 1 / 2) ^ 2)) :=
      (summable_exp_neg_int_sq_shift (α := Real.pi ^ 2 / 4) (by positivity) (-1 / 2)).congr fun n => by
        congr 1; ring
    exact summable_fin3_prod (f := fun _ n => Real.exp (-(Real.pi ^ 2 / 4) * ((n : ℝ) + 1 / 2) ^ 2))
      fun _ => hs_half.congr fun _ => by
        simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  set Cr : ℝ := Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) *
    ((∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m‖ ^ 2)) +
     (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m‖ ^ 2))) + 1
  have hCr_pos : 0 < Cr := by
    have h1 : 0 ≤ ∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m‖ ^ 2) :=
      tsum_nonneg fun _ => Real.exp_nonneg _
    have h2 : 0 ≤ ∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m‖ ^ 2) :=
      tsum_nonneg fun _ => Real.exp_nonneg _
    have h3 : 0 < Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) := Real.exp_pos _
    dsimp [Cr]; nlinarith
  -- Choose `δ₀ ≤ 1` small enough that `Cr * exp(-(π² γr²) / (2 δ)) ≤ ε`!
  set η : ℝ := ε / Cr
  have hη : 0 < η := div_pos hε hCr_pos
  set δ₀ : ℝ := min 1 ((Real.pi ^ 2 * γr ^ 2) / (2 * (|Real.log η| + 1)))
  have hδ₀ : 0 < δ₀ := lt_min one_pos (by positivity)
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδlt S c j k => ?_⟩
  have hδ1 : δ ≤ 1 := (lt_of_lt_of_le hδlt (min_le_left _ _)).le
  have hexp_γ : Real.exp (-(Real.pi ^ 2 / (2 * δ)) * γr ^ 2) ≤ η := by
    have hlt2 : δ < (Real.pi ^ 2 * γr ^ 2) / (2 * (|Real.log η| + 1)) :=
      lt_of_lt_of_le hδlt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at hlt2
    have hlog : -Real.log η ≤ (Real.pi ^ 2 / (2 * δ)) * γr ^ 2 := by
      have h1 : |Real.log η| + 1 ≤ (Real.pi ^ 2 * γr ^ 2) / (2 * δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : (Real.pi ^ 2 / (2 * δ)) * γr ^ 2 = (Real.pi ^ 2 * γr ^ 2) / (2 * δ) := by ring
      linarith [neg_le_abs (Real.log η)]
    have := Real.exp_le_exp.mpr (show -(Real.pi ^ 2 / (2 * δ)) * γr ^ 2 ≤ Real.log η by linarith)
    rwa [Real.exp_log hη] at this
  -- Rewrite `layerAvgPhiHalf` as `(1 / N_r) ∑_{m₂ ∈ shellHalf r} layerAvgCos S δ c j (S.O k (dualHalfVec m₂)) (S.b k)`
  have havg_eq : layerAvgPhiHalf S r δ c j k =
      (1 / ((shellHalf r).card : ℝ)) *
        ∑ m₂ ∈ shellHalf r, layerAvgCos S δ c j (S.O k (dualHalfVec m₂)) (S.b k) := by
    unfold layerAvgPhiHalf phiShellHalf layerAvgCos
    have hsum_v : ∀ m₂ : Fin 3 → ℤ, Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
        gauss3D δ (S.O j (toEuclid3 v.1) + S.b j - c) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (S.O j (toEuclid3 v.1) + S.b j - S.b k))) := by
      intro m₂
      have hbase : Summable (fun v : Fin 3 → ℤ => gauss3D δ (S.O j (toEuclid3 v) + S.b j - c)) := by
        have hrew : ∀ v : Fin 3 → ℤ, gauss3D δ (S.O j (toEuclid3 v) + S.b j - c) =
            (δ / Real.pi) ^ ((3 : ℝ) / 2) * ∏ i : Fin 3, Real.exp (-δ * ((v i : ℝ) - ((S.O j).symm (c - S.b j)) i) ^ 2) := by
          intro v
          unfold gauss3D
          have hn : ‖S.O j (toEuclid3 v) + S.b j - c‖ ^ 2 = ‖toEuclid3 v - (S.O j).symm (c - S.b j)‖ ^ 2 := by
            have h1 : S.O j (toEuclid3 v) + S.b j - c = S.O j (toEuclid3 v - (S.O j).symm (c - S.b j)) := by
              simp [map_sub]; abel
            rw [h1, (S.O j).norm_map]
          rw [hn, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
          congr 1; refine Finset.prod_congr rfl fun i _ => by simp [toEuclid3]
        simp_rw [hrew]
        exact (summable_fin3_prod (f := fun i n => Real.exp (-δ * ((n : ℝ) - ((S.O j).symm (c - S.b j)) i) ^ 2))
          fun i => (summable_exp_neg_int_sq_shift hδ0 (((S.O j).symm (c - S.b j)) i)).congr fun _ => by
            simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]).mul_left _
      refine (hbase.subtype (· ∈ D3)).of_norm_bounded fun v => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ0 _)]
      exact mul_le_of_le_one_right (gauss3D_nonneg hδ0 _) (Real.abs_cos_le_one _)
    have hinner : ∀ (v : { n : Fin 3 → ℤ // n ∈ D3 }) (m₂ : Fin 3 → ℤ),
        @inner ℝ _ _ (dualHalfVec m₂) ((S.O k).symm (S.O j (toEuclid3 v.1) + S.b j - S.b k)) =
        @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (S.O j (toEuclid3 v.1) + S.b j - S.b k) := by
      intro v m₂
      simpa using ((S.O k).inner_map_map (dualHalfVec m₂) ((S.O k).symm (S.O j (toEuclid3 v.1) + S.b j - S.b k))).symm
    have hrew : (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
        gauss3D δ (S.O j (toEuclid3 v.1) + S.b j - c) *
          ((∑ m₂ ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m₂)
              ((S.O k).symm (S.O j (toEuclid3 v.1) + S.b j - S.b k)))) / ((shellHalf r).card : ℝ))) =
        fun v => (1 / ((shellHalf r).card : ℝ)) *
          ∑ m₂ ∈ shellHalf r, gauss3D δ (S.O j (toEuclid3 v.1) + S.b j - c) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (S.O j (toEuclid3 v.1) + S.b j - S.b k)) := by
      ext v
      simp_rw [hinner v]
      rw [mul_div_assoc', div_eq_mul_inv, mul_comm _ (((shellHalf r).card : ℝ)⁻¹), ← one_div, Finset.mul_sum]
    rw [hrew, tsum_mul_left, Summable.tsum_finsetSum (fun m₂ _ => hsum_v m₂)]
    rw [← Finset.mul_sum]; ring
  rw [havg_eq, gramHalf_eq_sum S r hδ0 c j k, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hcard_pos)]
  -- Swap the order of `m₁, m₂` in `gramHalf_eq_sum` so `m₂` is outer!
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  -- Bound each `m₂ ∈ shellHalf r` difference by `Cr * η = ε`!
  have hper_m2 : ∀ m₂ ∈ shellHalf r,
      |layerAvgCos S δ c j (S.O k (dualHalfVec m₂)) (S.b k) -
        ∑ m₁ ∈ shellHalf r,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - S.O k (dualHalfVec m₂)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                      @inner ℝ _ _ (S.O k (dualHalfVec m₂)) (c - S.b k)))| ≤ ε := by
    intro m₂ hm₂
    set w := S.O k (dualHalfVec m₂)
    have hw_norm : ‖w‖ ^ 2 = (r : ℝ) / 4 := by
      dsimp [w]; rw [(S.O k).norm_map, dualHalfVec_norm_sq, (mem_shellHalf_iff r m₂).mp hm₂]
    have hw_eq_R : ‖w‖ = R := by
      rw [← Real.sqrt_sq (norm_nonneg w), hw_norm]
    rw [layerAvgCos_poisson S hδ0 c j w (S.b k)]
    -- Helper: for any vector `η` with `|‖η‖² - R²| ≥ 1/4`, `exp(-(π²/δ) ‖O_j η - w‖²) ≤ η * exp((π²/2) R²) * exp(-(π²/4) ‖η‖²)`!
    have hoff_bound : ∀ (v : EuclideanSpace ℝ (Fin 3)),
        (1 / 4 : ℝ) ≤ |‖v‖ ^ 2 - (r : ℝ) / 4| →
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j v - w‖ ^ 2) ≤
          η * (Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) * Real.exp (-(Real.pi ^ 2 / 4) * ‖v‖ ^ 2)) := by
      intro v hgap
      have hdiff_ge : γr ≤ ‖S.O j v - w‖ := by
        have htri : |‖v‖ - R| ≤ ‖S.O j v - w‖ := by
          have := abs_norm_sub_norm_le (S.O j v) w
          rwa [(S.O j).norm_map, hw_eq_R] at this
        rcases le_or_gt ‖v‖ (R + 1) with hv_le | hv_gt
        · have hR2 : R ^ 2 = (r : ℝ) / 4 := Real.sq_sqrt (by positivity)
          have hfact : |‖v‖ ^ 2 - (r : ℝ) / 4| = |‖v‖ - R| * (‖v‖ + R) := by
            rw [← hR2, show ‖v‖ ^ 2 - R ^ 2 = (‖v‖ - R) * (‖v‖ + R) by ring, abs_mul,
              abs_of_nonneg (add_nonneg (norm_nonneg v) (Real.sqrt_nonneg _))]
          have h1 : 1 / (4 * (2 * R + 1)) ≤ |‖v‖ - R| := by
            have hden : 0 < 2 * R + 1 := by positivity
            rw [div_le_iff₀ (by positivity)]
            have hsum_le : ‖v‖ + R ≤ 2 * R + 1 := by linarith
            have : |‖v‖ - R| * (‖v‖ + R) ≤ |‖v‖ - R| * (2 * R + 1) :=
              mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
            linarith
          exact le_trans (min_le_right _ _) (le_trans h1 htri)
        · have h1 : 1 ≤ |‖v‖ - R| := by rw [abs_of_pos (by linarith)]; linarith
          exact le_trans (min_le_left _ _) (le_trans h1 htri)
      have hsq_ge : γr ^ 2 ≤ ‖S.O j v - w‖ ^ 2 := by nlinarith [norm_nonneg (S.O j v - w)]
      have htri2 : (1 / 2 : ℝ) * ‖v‖ ^ 2 - R ^ 2 ≤ ‖S.O j v - w‖ ^ 2 := by
        have h1 : ‖v‖ ≤ ‖S.O j v - w‖ + R := by
          have := norm_add_le (S.O j v - w) w
          rw [sub_add_cancel, (S.O j).norm_map, hw_eq_R] at this; exact this
        have h2 : ‖v‖ ^ 2 ≤ (‖S.O j v - w‖ + R) ^ 2 := by nlinarith [norm_nonneg v]
        nlinarith [sq_nonneg (‖S.O j v - w‖ - R)]
      have hsplit : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j v - w‖ ^ 2) =
          Real.exp (-(Real.pi ^ 2 / (2 * δ)) * ‖S.O j v - w‖ ^ 2) *
          Real.exp (-(Real.pi ^ 2 / (2 * δ)) * ‖S.O j v - w‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hf1 : Real.exp (-(Real.pi ^ 2 / (2 * δ)) * ‖S.O j v - w‖ ^ 2) ≤ η := by
        have := Real.exp_le_exp.mpr (show -(Real.pi ^ 2 / (2 * δ)) * ‖S.O j v - w‖ ^ 2 ≤
            -(Real.pi ^ 2 / (2 * δ)) * γr ^ 2 by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) (by positivity : 0 < 2 * δ)])
        exact this.trans hexp_γ
      have hf2 : Real.exp (-(Real.pi ^ 2 / (2 * δ)) * ‖S.O j v - w‖ ^ 2) ≤
          Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) * Real.exp (-(Real.pi ^ 2 / 4) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hδinv : (Real.pi ^ 2 / 2 : ℝ) ≤ Real.pi ^ 2 / (2 * δ) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [sq_pos_of_pos Real.pi_pos]
        nlinarith [sq_nonneg ‖S.O j v - w‖, sq_pos_of_pos Real.pi_pos]
      exact mul_le_mul hf1 hf2 (Real.exp_nonneg _) hη.le
    -- Apply `hoff_bound` to ALL integer terms `m₁ : Fin 3 → ℤ` and all off-shell half-integer terms `m₁ ∉ shellHalf r`!
    have hsum_int_dom : Summable (fun m₁ : Fin 3 → ℤ =>
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualIntVec m₁) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k)))) := by
      refine (hsum_int_env.mul_left (η * Real.exp ((Real.pi ^ 2 / 2) * R ^ 2))).of_norm_bounded fun m₁ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
      have hne : fourNormInt m₁ ≠ r := by
        rw [← (mem_shellHalf_iff r m₂).mp hm₂]; exact fourNormInt_ne_fourNormHalf m₁ m₂
      have hgap : (1 / 4 : ℝ) ≤ |‖dualIntVec m₁‖ ^ 2 - (r : ℝ) / 4| := by
        rw [dualIntVec_norm_sq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h1 : (1 : ℝ) ≤ |(fourNormInt m₁ : ℝ) - (r : ℝ)| := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [abs_of_neg (by exact_mod_cast (show (fourNormInt m₁ : ℤ) - r < 0 by omega))]
            have : (fourNormInt m₁ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
            linarith
          · rw [abs_of_pos (by exact_mod_cast (show 0 < (fourNormInt m₁ : ℤ) - r by omega))]
            have : (r : ℝ) + 1 ≤ (fourNormInt m₁ : ℝ) := by exact_mod_cast hgt
            linarith
        linarith
      have hb := hoff_bound (dualIntVec m₁) hgap
      linarith
    have hsum_half_off : Summable (fun m₁ : Fin 3 → ℤ =>
        if m₁ ∈ shellHalf r then 0
        else Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k)))) := by
      refine (hsum_half_env.mul_left (η * Real.exp ((Real.pi ^ 2 / 2) * R ^ 2))).of_norm_bounded fun m₁ => ?_
      by_cases hm₁ : m₁ ∈ shellHalf r
      · simp [hm₁]; positivity
      · rw [if_neg hm₁, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        have hne : fourNormHalf m₁ ≠ r := fun h => hm₁ ((mem_shellHalf_iff r m₁).mpr h)
        have hgap : (1 / 4 : ℝ) ≤ |‖dualHalfVec m₁‖ ^ 2 - (r : ℝ) / 4| := by
          rw [dualHalfVec_norm_sq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h1 : (1 : ℝ) ≤ |(fourNormHalf m₁ : ℝ) - (r : ℝ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [abs_of_neg (by exact_mod_cast (show (fourNormHalf m₁ : ℤ) - r < 0 by omega))]
              have : (fourNormHalf m₁ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
              linarith
            · rw [abs_of_pos (by exact_mod_cast (show 0 < (fourNormHalf m₁ : ℤ) - r by omega))]
              have : (r : ℝ) + 1 ≤ (fourNormHalf m₁ : ℝ) := by exact_mod_cast hgt
              linarith
          linarith
        have hb := hoff_bound (dualHalfVec m₁) hgap
        linarith
    -- Split the half-integer sum into `m₁ ∈ shellHalf r` (cancels!) + `m₁ ∉ shellHalf r`
    have hsplit_half :
        (∑' m₁ : Fin 3 → ℤ,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k)))) -
        (∑ m₁ ∈ shellHalf r,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k)))) =
        ∑' m₁ : Fin 3 → ℤ, if m₁ ∈ shellHalf r then 0 else
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))) := by
      have hfin_sum : Summable (fun m₁ : Fin 3 → ℤ => if m₁ ∈ shellHalf r then
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))) else 0) :=
        summable_of_ne_finset_zero (s := shellHalf r) fun m₁ hm₁ => by simp [hm₁]
      have hadd := hfin_sum.tsum_add hsum_half_off
      have hcongr : (fun m₁ : Fin 3 → ℤ =>
          (if m₁ ∈ shellHalf r then
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))) else 0) +
          (if m₁ ∈ shellHalf r then 0 else
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))))) =
          fun m₁ => Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))) := by
        ext m₁; by_cases hm₁ : m₁ ∈ shellHalf r <;> simp [hm₁]
      rw [hcongr] at hadd
      have hfin_eq : ∑' m₁ : Fin 3 → ℤ, (if m₁ ∈ shellHalf r then
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))) else 0) =
          ∑ m₁ ∈ shellHalf r,
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k))) := by
        rw [tsum_eq_sum (s := shellHalf r) (fun m₁ hm₁ => by simp [hm₁])]
        refine Finset.sum_congr rfl fun m₁ hm₁ => by simp [hm₁]
      linarith
    rw [add_sub_assoc, hsplit_half]
    have hb1 : |∑' m₁ : Fin 3 → ℤ,
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualIntVec m₁) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualIntVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k)))| ≤
        η * Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) *
          ∑' m₁ : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m₁‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hsum_int_dom.norm).trans ?_
      refine hsum_int_dom.norm.tsum_le_tsum (fun m₁ => ?_) (hsum_int_env.mul_left _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
      have hne : fourNormInt m₁ ≠ r := by
        rw [← (mem_shellHalf_iff r m₂).mp hm₂]; exact fourNormInt_ne_fourNormHalf m₁ m₂
      have hgap : (1 / 4 : ℝ) ≤ |‖dualIntVec m₁‖ ^ 2 - (r : ℝ) / 4| := by
        rw [dualIntVec_norm_sq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h1 : (1 : ℝ) ≤ |(fourNormInt m₁ : ℝ) - (r : ℝ)| := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rw [abs_of_neg (by exact_mod_cast (show (fourNormInt m₁ : ℤ) - r < 0 by omega))]
            have : (fourNormInt m₁ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
            linarith
          · rw [abs_of_pos (by exact_mod_cast (show 0 < (fourNormInt m₁ : ℤ) - r by omega))]
            have : (r : ℝ) + 1 ≤ (fourNormInt m₁ : ℝ) := by exact_mod_cast hgt
            linarith
        linarith
      linarith [hoff_bound (dualIntVec m₁) hgap]
    have hb2 : |∑' m₁ : Fin 3 → ℤ, if m₁ ∈ shellHalf r then 0 else
        Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - w‖ ^ 2) *
          Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) - @inner ℝ _ _ w (c - S.b k)))| ≤
        η * Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) *
          ∑' m₁ : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m₁‖ ^ 2) := by
      rw [← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hsum_half_off.norm).trans ?_
      refine hsum_half_off.norm.tsum_le_tsum (fun m₁ => ?_) (hsum_half_env.mul_left _)
      by_cases hm₁ : m₁ ∈ shellHalf r
      · simp [hm₁]; positivity
      · rw [if_neg hm₁, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
        refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
        have hne : fourNormHalf m₁ ≠ r := fun h => hm₁ ((mem_shellHalf_iff r m₁).mpr h)
        have hgap : (1 / 4 : ℝ) ≤ |‖dualHalfVec m₁‖ ^ 2 - (r : ℝ) / 4| := by
          rw [dualHalfVec_norm_sq, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          have h1 : (1 : ℝ) ≤ |(fourNormHalf m₁ : ℝ) - (r : ℝ)| := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [abs_of_neg (by exact_mod_cast (show (fourNormHalf m₁ : ℤ) - r < 0 by omega))]
              have : (fourNormHalf m₁ : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hlt
              linarith
            · rw [abs_of_pos (by exact_mod_cast (show 0 < (fourNormHalf m₁ : ℤ) - r by omega))]
              have : (r : ℝ) + 1 ≤ (fourNormHalf m₁ : ℝ) := by exact_mod_cast hgt
              linarith
          linarith
        linarith [hoff_bound (dualHalfVec m₁) hgap]
    have hcomb : η * Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) *
        (∑' m₁ : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m₁‖ ^ 2)) +
      η * Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) *
        (∑' m₁ : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m₁‖ ^ 2)) ≤ ε := by
      have hle_Cr : Real.exp ((Real.pi ^ 2 / 2) * R ^ 2) *
          ((∑' m₁ : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualIntVec m₁‖ ^ 2)) +
           (∑' m₁ : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / 4) * ‖dualHalfVec m₁‖ ^ 2))) ≤ Cr := by
        dsimp [Cr]; linarith
      have hηCr : η * Cr = ε := div_mul_cancel₀ ε hCr_pos.ne'
      nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  calc (1 / ((shellHalf r).card : ℝ)) * |∑ m₂ ∈ shellHalf r, _|
      ≤ (1 / ((shellHalf r).card : ℝ)) * ∑ m₂ ∈ shellHalf r, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hcard_pos.le)
    _ ≤ (1 / ((shellHalf r).card : ℝ)) * ∑ _m₂ ∈ shellHalf r, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_m2) (one_div_nonneg.mpr hcard_pos.le)
    _ = ε := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hcard_pos.ne']

/-- Uniform diagonal bound: `|gramHalf S r δ c j j - 1| ≤ N_r * exp(-π²/δ) → 0` as `δ → 0+`. -/
theorem gramHalf_diag_approx {r : ℕ} (hr : (shellHalf r).Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (S : FCCStack) (c : EuclideanSpace ℝ (Fin 3)) (j : ℤ),
        |gramHalf S r δ c j j - 1| ≤ ε := by
  have hcard_pos : (0 : ℝ) < ((shellHalf r).card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hr)
  set η : ℝ := ε / ((shellHalf r).card : ℝ)
  have hη : 0 < η := div_pos hε hcard_pos
  set δ₀ : ℝ := Real.pi ^ 2 / (|Real.log η| + 1)
  have hδ₀ : 0 < δ₀ := by positivity
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδlt S c j => ?_⟩
  have hexp_le : Real.exp (-(Real.pi ^ 2 / δ)) ≤ η := by
    have h1 : |Real.log η| + 1 ≤ Real.pi ^ 2 / δ := by
      rw [le_div_iff₀ hδ0]
      have hlt : δ < Real.pi ^ 2 / (|Real.log η| + 1) := hδlt
      rw [lt_div_iff₀ (by positivity)] at hlt
      linarith
    have := Real.exp_le_exp.mpr (show -(Real.pi ^ 2 / δ) ≤ Real.log η by linarith [neg_le_abs (Real.log η)])
    rwa [Real.exp_log hη] at this
  rw [gramHalf_eq_sum S r hδ0 c j j]
  have hsub_eq :
      (1 / ((shellHalf r).card : ℝ)) *
          (∑ m₁ ∈ shellHalf r, ∑ m₂ ∈ shellHalf r,
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - S.O j (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                        @inner ℝ _ _ (S.O j (dualHalfVec m₂)) (c - S.b j)))) - 1 =
      (1 / ((shellHalf r).card : ℝ)) *
          ∑ m₁ ∈ shellHalf r,
            ((∑ m₂ ∈ shellHalf r,
              Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - S.O j (dualHalfVec m₂)‖ ^ 2) *
                Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                          @inner ℝ _ _ (S.O j (dualHalfVec m₂)) (c - S.b j)))) - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, mul_sub]
    congr 1; field_simp [hcard_pos.ne']
  rw [hsub_eq, abs_mul, abs_of_pos (one_div_pos.mpr hcard_pos)]
  have hinner : ∀ m₁ ∈ shellHalf r,
      |(∑ m₂ ∈ shellHalf r,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - S.O j (dualHalfVec m₂)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j (dualHalfVec m₁)) (c - S.b j) -
                                      @inner ℝ _ _ (S.O j (dualHalfVec m₂)) (c - S.b j)))) - 1| ≤
      ((shellHalf r).card : ℝ) * η := by
    intro m₁ hm₁
    rw [← Finset.add_sum_erase _ _ hm₁]
    simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, Real.cos_zero,
      mul_one, add_sub_cancel_left]
    calc |∑ m₂ ∈ (shellHalf r).erase m₁, _|
        ≤ ∑ m₂ ∈ (shellHalf r).erase m₁, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m₂ ∈ (shellHalf r).erase m₁, η := by
          refine Finset.sum_le_sum fun m₂ hm₂ => ?_
          have hne : m₂ ≠ m₁ := (Finset.mem_erase.mp hm₂).1
          rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
          refine (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)).trans ?_
          have hnorm1 : 1 ≤ ‖S.O j (dualHalfVec m₁) - S.O j (dualHalfVec m₂)‖ ^ 2 := by
            rw [← map_sub, (S.O j).norm_map, EuclideanSpace.norm_sq_eq]
            have hex : ∃ i : Fin 3, m₁ i ≠ m₂ i := by
              by_contra hall; push Not at hall; exact hne (funext fun i => (hall i).symm)
            rcases hex with ⟨i, hi⟩
            have hterm : 1 ≤ ‖(dualHalfVec m₁ - dualHalfVec m₂) i‖ ^ 2 := by
              simp only [PiLp.sub_apply, dualHalfVec, Real.norm_eq_abs, sq_abs]
              have hdiff : ((m₁ i : ℝ) + 1 / 2) - ((m₂ i : ℝ) + 1 / 2) = ((m₁ i - m₂ i : ℤ) : ℝ) := by
                push_cast; ring
              rw [hdiff]
              have habs : (1 : ℤ) ≤ |m₁ i - m₂ i| := Int.one_le_abs (sub_ne_zero.mpr hi)
              have habsr : (1 : ℝ) ≤ |((m₁ i - m₂ i : ℤ) : ℝ)| := by exact_mod_cast habs
              rw [← sq_abs]
              nlinarith [abs_nonneg ((m₁ i - m₂ i : ℤ) : ℝ)]
            exact le_trans hterm (Finset.single_le_sum (f := fun k => ‖(dualHalfVec m₁ - dualHalfVec m₂) k‖ ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          have hle_e : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j (dualHalfVec m₁) - S.O j (dualHalfVec m₂)‖ ^ 2) ≤
              Real.exp (-(Real.pi ^ 2 / δ)) :=
            Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ0])
          exact hle_e.trans hexp_le
      _ = (((shellHalf r).erase m₁).card : ℝ) * η := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((shellHalf r).card : ℝ) * η :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_erase_le) hη.le
  calc (1 / ((shellHalf r).card : ℝ)) * |∑ m₁ ∈ shellHalf r, _|
      ≤ (1 / ((shellHalf r).card : ℝ)) * ∑ m₁ ∈ shellHalf r, |_| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (one_div_nonneg.mpr hcard_pos.le)
    _ ≤ (1 / ((shellHalf r).card : ℝ)) * ∑ _m₁ ∈ shellHalf r, (((shellHalf r).card : ℝ) * η) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hinner) (one_div_nonneg.mpr hcard_pos.le)
    _ = ε := by
        rw [Finset.sum_const, nsmul_eq_mul]
        dsimp [η]; field_simp [hcard_pos.ne']

/-! ### Finite-Ball to `M`-Block Smoothed-Layer Bridge -/

/-- `M`-block Gaussian-smoothed layer energy centered at `c` starting at layer `j`. -/
noncomputable def blockSmoothedEnergy (S : FCCStack) (a : ℝ) (M : ℕ) (δ : ℝ)
    (c : EuclideanSpace ℝ (Fin 3)) (j : ℤ) : ℝ :=
  ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
    2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
      gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
        Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
          F_fcc a ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))

/-- Uniform truncation tail error `tailErr a δ ρ → 0` as `ρ → ∞`. -/
noncomputable def blockTailErr (a δ ρ : ℝ) : ℝ :=
  2 * F_fcc a 0 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-(δ / 2) * ρ ^ 2) * F_fcc (δ / 2) 0 +
  2 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * F_fcc δ 0 * Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0

lemma blockTailErr_tendsto_zero {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Tendsto (fun ρ : ℝ => blockTailErr a δ ρ) atTop (nhds 0) := by
  unfold blockTailErr
  have h1 : Tendsto (fun ρ : ℝ => Real.exp (-(δ / 2) * ρ ^ 2)) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    rw [tendsto_atBot]
    intro B
    refine Filter.eventually_atTop.mpr ⟨max 1 (Real.sqrt (|B| * (2 / δ) + 1)), fun ρ hρ => ?_⟩
    have hρ1 : 1 ≤ ρ := le_trans (le_max_left _ _) hρ
    have hρ2 : Real.sqrt (|B| * (2 / δ) + 1) ≤ ρ := le_trans (le_max_right _ _) hρ
    have hsq : |B| * (2 / δ) + 1 ≤ ρ ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hρ2
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have hmul : |B| + δ / 2 ≤ (δ / 2) * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ δ / 2)
      have heq : (δ / 2) * (|B| * (2 / δ) + 1) = |B| + δ / 2 := by field_simp [hδ.ne']
      linarith
    linarith [neg_le_abs B]
  have h2 : Tendsto (fun ρ : ℝ => Real.exp (-(a / 2) * ρ ^ 2)) atTop (nhds 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    rw [tendsto_atBot]
    intro B
    refine Filter.eventually_atTop.mpr ⟨max 1 (Real.sqrt (|B| * (2 / a) + 1)), fun ρ hρ => ?_⟩
    have hρ2 : Real.sqrt (|B| * (2 / a) + 1) ≤ ρ := le_trans (le_max_right _ _) hρ
    have hsq : |B| * (2 / a) + 1 ≤ ρ ^ 2 := by
      have := mul_self_le_mul_self (Real.sqrt_nonneg _) hρ2
      rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
    have hmul : |B| + a / 2 ≤ (a / 2) * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ a / 2)
      have heq : (a / 2) * (|B| * (2 / a) + 1) = |B| + a / 2 := by field_simp [ha.ne']
      linarith
    linarith [neg_le_abs B]
  have ht1 : Tendsto (fun ρ : ℝ => 2 * F_fcc a 0 * (δ / Real.pi) ^ ((3 : ℝ) / 2) *
      Real.exp (-(δ / 2) * ρ ^ 2) * F_fcc (δ / 2) 0) atTop (nhds 0) := by
    simpa using ((h1.const_mul _).mul_const _)
  have ht2 : Tendsto (fun ρ : ℝ => 2 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * F_fcc δ 0 *
      Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0) atTop (nhds 0) := by
    simpa using ((h2.const_mul _).mul_const _)
  simpa using ht1.add ht2

/-- Helper: horizontal projection of `p ∈ ℝ⁴`. -/
noncomputable def horiz3 (p : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => p i.castSucc)

lemma embedLayer_sub_norm_sq (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (z₁ z₂ : ℝ) :
    ‖embedLayer x₁ z₁ - embedLayer x₂ z₂‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + (z₁ - z₂) ^ 2 := by
  have hsub : embedLayer x₁ z₁ - embedLayer x₂ z₂ = embedLayer (x₁ - x₂) (z₁ - z₂) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [PiLp.sub_apply, embedLayer, WithLp.ofLp_toLp]
      simp only [Fin.snoc_last (α := fun _ => ℝ)]
    · intro k
      simp only [PiLp.sub_apply, embedLayer, WithLp.ofLp_toLp]
      simp only [Fin.snoc_castSucc (α := fun _ => ℝ)]
  rw [hsub, embedLayer_norm_sq]

/-- Helper: uniform `F_fcc` tail bound outside radius `ρ`. -/
private lemma fcc_tail_bound {a' ρ : ℝ} (ha' : 0 < a') (hρ : 0 < ρ) (y : EuclideanSpace ℝ (Fin 3)) :
    (∑' w : { n : Fin 3 → ℤ // n ∈ D3 },
      if ‖y - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a' * ‖y - toEuclid3 w.1‖ ^ 2)) ≤
    Real.exp (-(a' / 2) * ρ ^ 2) * F_fcc (a' / 2) 0 := by
  have hsum_half : Summable (fun w : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-(a' / 2) * ‖y - toEuclid3 w.1‖ ^ 2)) := by
    have hZ : Summable (fun w : Fin 3 → ℤ => Real.exp (-(a' / 2) * ‖y - toEuclid3 w‖ ^ 2)) := by
      have hrew : ∀ w : Fin 3 → ℤ, Real.exp (-(a' / 2) * ‖y - toEuclid3 w‖ ^ 2) =
          ∏ i : Fin 3, Real.exp (-(a' / 2) * ((w i : ℝ) - y i) ^ 2) := by
        intro w; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun i _ => by
          congr 1; simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]; ring
      simp_rw [hrew]
      exact summable_fin3_prod (f := fun i n => Real.exp (-(a' / 2) * ((n : ℝ) - y i) ^ 2))
        fun i => (summable_exp_neg_int_sq_shift (α := a' / 2) (by positivity) (y i)).congr fun _ => by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    exact hZ.subtype (· ∈ D3)
  have hle_pt : ∀ w : { n : Fin 3 → ℤ // n ∈ D3 },
      (if ‖y - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a' * ‖y - toEuclid3 w.1‖ ^ 2)) ≤
      Real.exp (-(a' / 2) * ρ ^ 2) * Real.exp (-(a' / 2) * ‖y - toEuclid3 w.1‖ ^ 2) := by
    intro w
    split_ifs with hle
    · positivity
    · push Not at hle
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq : ρ ^ 2 ≤ ‖y - toEuclid3 w.1‖ ^ 2 := by nlinarith
      nlinarith
  have hsum_lhs : Summable (fun w : { n : Fin 3 → ℤ // n ∈ D3 } =>
      if ‖y - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a' * ‖y - toEuclid3 w.1‖ ^ 2)) :=
    (hsum_half.mul_left _).of_nonneg_of_le (fun w => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]) hle_pt
  have hle_tsum :
      (∑' w : { n : Fin 3 → ℤ // n ∈ D3 },
        if ‖y - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a' * ‖y - toEuclid3 w.1‖ ^ 2)) ≤
      Real.exp (-(a' / 2) * ρ ^ 2) * F_fcc (a' / 2) y := by
    rw [F_fcc, ← tsum_mul_left]
    exact hsum_lhs.tsum_le_tsum hle_pt (hsum_half.mul_left _)
  exact hle_tsum.trans (mul_le_mul_of_nonneg_left (F_fcc_le_zero (by positivity) y) (Real.exp_nonneg _))

/-- **Core Finite-Ball to `M`-Block Smoothed-Layer Bridge:**
Suppose `Φ : ℤ → ℝ` satisfies `Φ j ≤ blockSmoothedEnergy S a M δ c j` for every good layer `j`
(`|S.z j| ≤ T₀` and `S.z (j + M - 1) - S.z j ≤ H`) and every `c ∈ B_3(0, √(T₀² - (S.z j)²))`.
Then the slice-volume weighted sum of `Φ j - M² * blockTailErr a δ ρ` over good layers is bounded
above by `2 * M * |S.ballPoints T| * (orderedGaussianEnergy S a T + 1)`. -/
theorem block_bridge_lower_bound (S : FCCStack) {a : ℝ} (ha : 0 < a)
    {M : ℕ} (hM : 0 < M) {H δ ρ T : ℝ} (hH : 0 < H) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hT : 2 * ρ + H + 1 < T) (hcard : 0 < (S.ballPoints T).ncard)
    (Φ : ℤ → ℝ)
    (hΦ : ∀ j ∈ ((S.activeLayers_finite (T - 2 * ρ - H)).toFinset).filter
        (fun j => S.z (j + M - 1) - S.z j ≤ H),
      ∀ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt ((T - 2 * ρ - H) ^ 2 - (S.z j) ^ 2)),
      Φ j ≤ blockSmoothedEnergy S a M δ c j) :
    let T₀ := T - 2 * ρ - H
    let G := ((S.activeLayers_finite T₀).toFinset).filter (fun j => S.z (j + M - 1) - S.z j ≤ H)
    (∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
      (2 * (M : ℝ) * ((S.ballPoints T).ncard : ℝ)) ≤
    orderedGaussianEnergy S a T + 1 := by
  intro T₀ G
  classical
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcard_pos : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ) := Nat.cast_pos.mpr hcard
  have hfinBT := S.ballPoints_finite T
  let BT : Finset (EuclideanSpace ℝ (Fin 4)) := hfinBT.toFinset
  have hBT_card : (BT.card : ℝ) = ((S.ballPoints T).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card (S.ballPoints T) hfinBT]
  -- Step 1: Express `(orderedGaussianEnergy S a T + 1) * |X ∩ B_T|` as full double sum over `BT × BT`!
  have hfull_sum :
      (orderedGaussianEnergy S a T + 1) * ((S.ballPoints T).ncard : ℝ) =
      ∑ p ∈ BT, ∑ q ∈ BT, Real.exp (-a * ‖p - q‖ ^ 2) := by
    unfold orderedGaussianEnergy
    rw [add_mul, div_mul_cancel₀ _ hcard_pos.ne', one_mul, ← hBT_card]
    let eBT : S.ballPoints T ≃ BT :=
      { toFun := fun p => ⟨p.1, hfinBT.mem_toFinset.mpr p.2⟩
        invFun := fun p => ⟨p.1, hfinBT.mem_toFinset.mp p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    letI : Fintype (S.ballPoints T) := Fintype.ofEquiv BT eBT.symm
    have htsum_eq : (∑' p : S.ballPoints T, ∑' q : S.ballPoints T,
        if p.1 ≠ q.1 then Real.exp (-a * ‖p.1 - q.1‖ ^ 2) else 0) =
        ∑ p ∈ BT, ∑ q ∈ BT, if p ≠ q then Real.exp (-a * ‖p - q‖ ^ 2) else 0 := by
      simp_rw [tsum_fintype]
      rw [← Finset.sum_coe_sort BT, ← eBT.sum_comp]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_coe_sort BT, ← eBT.sum_comp]
      rfl
    rw [htsum_eq]
    have hdiag : (BT.card : ℝ) = ∑ p ∈ BT, ∑ q ∈ BT, if p = q then Real.exp (-a * ‖p - q‖ ^ 2) else 0 := by
      have h1 : ∀ p ∈ BT, (∑ q ∈ BT, if p = q then Real.exp (-a * ‖p - q‖ ^ 2) else 0) = 1 := by
        intro p hp
        have hsymm : (∑ q ∈ BT, if p = q then Real.exp (-a * ‖p - q‖ ^ 2) else 0) =
            ∑ q ∈ BT, if q = p then Real.exp (-a * ‖p - q‖ ^ 2) else 0 :=
          Finset.sum_congr rfl fun q _ => by by_cases h : p = q <;> simp [h, eq_comm]
        rw [hsymm, Finset.sum_ite_eq', if_pos hp]; simp
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p = q <;> simp [h]
  -- Step 2: For each layer `k : ℤ`, define its finite intersection `layerFin k := BT.filter (· ∈ S.layerSet k)`.
  let layerFin (k : ℤ) : Finset (EuclideanSpace ℝ (Fin 4)) := BT.filter (fun p => p ∈ S.layerSet k)
  -- Step 3: For each `j ∈ G`, `c ∈ B_3(0, √(T₀² - (S.z j)²))`, and `r, s < M`,
  -- bound the `(r, s)` term of `blockSmoothedEnergy` above by `2 ∑_{p ∈ layerFin (j+r)} ∑_{q ∈ layerFin (j+s)} g_δ(horiz3 p - c) exp(-a ‖p - q‖²) + blockTailErr a δ ρ`!
  have hpair_trunc : ∀ j ∈ G,
      ∀ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (T₀ ^ 2 - (S.z j) ^ 2)),
      ∀ r ∈ Finset.range M, ∀ s ∈ Finset.range M,
      2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
        gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
          Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s))) ≤
      2 * (∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
            gauss3D δ (horiz3 p - c) * Real.exp (-a * ‖p - q‖ ^ 2)) + blockTailErr a δ ρ := by
    intro j hj c hc r hr s hs
    have hj_mem : |S.z j| ≤ T₀ := by
      have := (Finset.mem_filter.mp hj).1
      rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    have hj_gap : S.z (j + M - 1) - S.z j ≤ H := (Finset.mem_filter.mp hj).2
    have hr_lt : r < M := Finset.mem_range.mp hr
    have hs_lt : s < M := Finset.mem_range.mp hs
    have hzr_gap : |S.z (j + r) - S.z j| ≤ H := by
      have h1 : S.z j ≤ S.z (j + r) := S.z_strictMono.monotone (by omega)
      have h2 : S.z (j + r) ≤ S.z (j + M - 1) := S.z_strictMono.monotone (by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hzs_gap : |S.z (j + s) - S.z j| ≤ H := by
      have h1 : S.z j ≤ S.z (j + s) := S.z_strictMono.monotone (by omega)
      have h2 : S.z (j + s) ≤ S.z (j + M - 1) := S.z_strictMono.monotone (by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    have hc_norm : ‖embedLayer c (S.z j)‖ ≤ T₀ := by
      rw [Metric.mem_closedBall, dist_zero_right] at hc
      have hsq : ‖c‖ ^ 2 ≤ T₀ ^ 2 - (S.z j) ^ 2 := by
        have h1 := mul_self_le_mul_self (norm_nonneg c) hc
        have hzj_sq : (S.z j) ^ 2 ≤ T₀ ^ 2 := by rw [← sq_abs (S.z j)]; nlinarith [abs_nonneg (S.z j)]
        rw [Real.mul_self_sqrt (by linarith), ← sq] at h1
        exact h1
      have h4 : ‖embedLayer c (S.z j)‖ ^ 2 ≤ T₀ ^ 2 := by rw [embedLayer_norm_sq]; linarith
      nlinarith [norm_nonneg (embedLayer c (S.z j))]
    -- Helper: any horizontal point `x` with `‖x - c‖ ≤ 2ρ` and height `z'` with `|z' - z_j| ≤ H` gives `embedLayer x z' ∈ B_T`!
    have hmem_BT : ∀ (x : EuclideanSpace ℝ (Fin 3)) (z' : ℝ),
        ‖x - c‖ ≤ 2 * ρ → |z' - S.z j| ≤ H → ‖embedLayer x z'‖ ≤ T := by
      intro x z' hx hz'
      have hdiff : ‖embedLayer x z' - embedLayer c (S.z j)‖ ≤ 2 * ρ + H := by
        have hsq : ‖embedLayer x z' - embedLayer c (S.z j)‖ ^ 2 ≤ (2 * ρ + H) ^ 2 := by
          rw [embedLayer_sub_norm_sq]
          have h1 : ‖x - c‖ ^ 2 ≤ (2 * ρ) ^ 2 := by nlinarith [norm_nonneg (x - c)]
          have h2 : (z' - S.z j) ^ 2 ≤ H ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (z' - S.z j)]
          nlinarith
        nlinarith [norm_nonneg (embedLayer x z' - embedLayer c (S.z j))]
      have htri := norm_add_le (embedLayer c (S.z j)) (embedLayer x z' - embedLayer c (S.z j))
      rw [add_sub_cancel] at htri
      dsimp [T₀] at hc_norm; linarith
    have hfcc_tail : ∀ {a' : ℝ} (ha' : 0 < a') (y : EuclideanSpace ℝ (Fin 3)),
        (∑' w : { n : Fin 3 → ℤ // n ∈ D3 },
          if ‖y - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a' * ‖y - toEuclid3 w.1‖ ^ 2)) ≤
        Real.exp (-(a' / 2) * ρ ^ 2) * F_fcc (a' / 2) 0 :=
      fun ha' y => fcc_tail_bound ha' hρ y
    -- Split `v : D3` into `‖O_{j+r} v + b_{j+r} - c‖ ≤ ρ` (finite!) vs `> ρ` (tail 1!)
    let posR (v : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) := S.O (j + r) (toEuclid3 v) + S.b (j + r)
    let posS (w : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) := S.O (j + s) (toEuclid3 w) + S.b (j + s)
    let Vgood : Set (Fin 3 → ℤ) := { v | v ∈ D3 ∧ ‖posR v - c‖ ≤ ρ }
    have hVgood_fin : Vgood.Finite := by
      have := int_ball3_finite (S.O (j + r)) (S.b (j + r) - c) ρ
      refine this.subset fun v hv => ?_
      change ‖S.O (j + r) (toEuclid3 v) + (S.b (j + r) - c)‖ ≤ ρ
      have : S.O (j + r) (toEuclid3 v) + (S.b (j + r) - c) = posR v - c := by dsimp [posR]; abel
      rw [this]; exact hv.2
    -- Pointwise upper bound on `F_fcc a ((O_{j+s})⁻¹ (posR v - b_{j+s}))` for `v ∈ Vgood`:
    -- split `w : D3` into `‖posR v - posS w‖ ≤ ρ` (lands in `layerFin (j+s)`!) vs `> ρ` (tail 2!)
    have hF_split : ∀ v ∈ hVgood_fin.toFinset,
        Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
          F_fcc a ((S.O (j + s)).symm (posR v - S.b (j + s))) ≤
        (∑ q ∈ layerFin (j + s), Real.exp (-a * ‖embedLayer (posR v) (S.z (j + r)) - q‖ ^ 2)) +
          Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0 := by
      intro v hv
      have hv' : v ∈ D3 ∧ ‖posR v - c‖ ≤ ρ := hVgood_fin.mem_toFinset.mp hv
      set y1 := (S.O (j + s)).symm (posR v - S.b (j + s))
      have hdist_w : ∀ w : Fin 3 → ℤ, ‖y1 - toEuclid3 w‖ = ‖posR v - posS w‖ := by
        intro w
        have h1 : S.O (j + s) (y1 - toEuclid3 w) = posR v - posS w := by
          simp [y1, posS, map_sub]; abel
        rw [← (S.O (j + s)).norm_map, h1]
      have hsum_F : Summable (fun w : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2)) := by
        have hZ : Summable (fun w : Fin 3 → ℤ => Real.exp (-a * ‖y1 - toEuclid3 w‖ ^ 2)) := by
          have hrew : ∀ w : Fin 3 → ℤ, Real.exp (-a * ‖y1 - toEuclid3 w‖ ^ 2) =
              ∏ i : Fin 3, Real.exp (-a * ((w i : ℝ) - y1 i) ^ 2) := by
            intro w; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun i _ => by
              congr 1; simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]; ring
          simp_rw [hrew]
          exact summable_fin3_prod (f := fun i n => Real.exp (-a * ((n : ℝ) - y1 i) ^ 2))
            fun i => (summable_exp_neg_int_sq_shift ha (y1 i)).congr fun _ => by
              simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact hZ.subtype (· ∈ D3)
      have hWgood_fin : ({ w : Fin 3 → ℤ | w ∈ D3 ∧ ‖posR v - posS w‖ ≤ ρ }).Finite := by
        have := int_ball3_finite (S.O (j + s)) (S.b (j + s) - posR v) ρ
        refine this.subset fun w hw => ?_
        change ‖S.O (j + s) (toEuclid3 w) + (S.b (j + s) - posR v)‖ ≤ ρ
        have : S.O (j + s) (toEuclid3 w) + (S.b (j + s) - posR v) = -(posR v - posS w) := by
          dsimp [posS]; abel
        rw [this, norm_neg]; exact hw.2
      have hsplit_w : F_fcc a y1 =
          (∑' w : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖y1 - toEuclid3 w.1‖ ≤ ρ then Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2) else 0) +
          (∑' w : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖y1 - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2)) := by
        unfold F_fcc
        have hs1 : Summable (fun w : { n : Fin 3 → ℤ // n ∈ D3 } =>
            if ‖y1 - toEuclid3 w.1‖ ≤ ρ then Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2) else 0) :=
          hsum_F.of_nonneg_of_le (fun _ => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
            (fun _ => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
        have hs2 : Summable (fun w : { n : Fin 3 → ℤ // n ∈ D3 } =>
            if ‖y1 - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2)) :=
          hsum_F.of_nonneg_of_le (fun _ => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
            (fun _ => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
        rw [← hs1.tsum_add hs2]
        refine tsum_congr fun w => by split_ifs <;> ring
      -- Map the finite near-set `{w ∈ D3 | ‖posR v - posS w‖ ≤ ρ}` injectively into `layerFin (j + s)`!
      let Wfin : Finset { n : Fin 3 → ℤ // n ∈ D3 } :=
        hWgood_fin.toFinset.attach.map
          ⟨fun w => ⟨w.1, (hWgood_fin.mem_toFinset.mp w.2).1⟩,
           fun w₁ w₂ h => by cases w₁; cases w₂; simp_all⟩
      have hnear_eq :
          Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            (∑' w : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖y1 - toEuclid3 w.1‖ ≤ ρ then Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2) else 0) ≤
          ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖embedLayer (posR v) (S.z (j + r)) - q‖ ^ 2) := by
        rw [tsum_eq_sum (s := Wfin) (fun w hw => by
          rw [if_neg]; intro hle; apply hw
          simp only [Wfin, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists]
          refine ⟨w.1, hWgood_fin.mem_toFinset.mpr ⟨w.2, ?_⟩, rfl⟩
          rwa [← hdist_w])]
        rw [Finset.mul_sum]
        have hle_fin : ∑ w ∈ Wfin, Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
              (if ‖y1 - toEuclid3 w.1‖ ≤ ρ then Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2) else 0) ≤
            ∑ w ∈ Wfin, Real.exp (-a * ‖embedLayer (posR v) (S.z (j + r)) - embedLayer (posS w.1) (S.z (j + s))‖ ^ 2) := by
          refine Finset.sum_le_sum fun w _ => ?_
          split_ifs
          · rw [← Real.exp_add, embedLayer_sub_norm_sq, hdist_w w.1]; apply le_of_eq; congr 1; ring
          · rw [mul_zero]; exact Real.exp_nonneg _
        refine hle_fin.trans ?_
        -- Injection `w ↦ embedLayer (posS w.1) (S.z (j + s))` from `Wfin` into `layerFin (j + s)`!
        let fW : { n : Fin 3 → ℤ // n ∈ D3 } → EuclideanSpace ℝ (Fin 4) :=
          fun w => embedLayer (posS w.1) (S.z (j + s))
        have hfW_inj : Set.InjOn fW Wfin := by
          intro w₁ _ w₂ _ h
          have h3 : posS w₁.1 = posS w₂.1 := by
            ext i
            have hi := congr_arg (fun p : EuclideanSpace ℝ (Fin 4) => p i.castSucc) h
            simp only [fW, embedLayer] at hi
            have h1 := Fin.snoc_castSucc (α := fun _ => ℝ) (S.z (j + s)) (fun k => posS w₁.1 k) i
            have h2 := Fin.snoc_castSucc (α := fun _ => ℝ) (S.z (j + s)) (fun k => posS w₂.1 k) i
            exact h1.symm.trans (hi.trans h2)
          have h4 : toEuclid3 w₁.1 = toEuclid3 w₂.1 := (S.O (j + s)).injective (add_right_cancel h3)
          apply Subtype.ext; ext i
          have := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) => p i) h4
          simp only [toEuclid3] at this
          exact_mod_cast this
        have hfW_maps : ∀ w ∈ Wfin, fW w ∈ layerFin (j + s) := by
          intro w hw
          simp only [Wfin, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists] at hw
          rcases hw with ⟨u, hu, heq⟩
          have hu' := hWgood_fin.mem_toFinset.mp hu
          have hw1 : w.1 = u := congr_arg Subtype.val heq.symm
          have hdist_c : ‖posS w.1 - c‖ ≤ 2 * ρ := by
            have htri := norm_add_le (posR v - c) (posS w.1 - posR v)
            have hsub : (posR v - c) + (posS w.1 - posR v) = posS w.1 - c := by abel
            rw [hsub] at htri
            have hnorm_s : ‖posS w.1 - posR v‖ = ‖posR v - posS u‖ := by rw [hw1, norm_sub_rev]
            rw [hnorm_s] at htri; linarith [hv'.2, hu'.2]
          have hinBT : fW w ∈ S.ballPoints T := by
            refine ⟨Set.mem_iUnion.mpr ⟨j + s, ⟨w.1, w.2, rfl⟩⟩, ?_⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hmem_BT (posS w.1) (S.z (j + s)) hdist_c hzs_gap
          exact Finset.mem_filter.mpr ⟨hfinBT.mem_toFinset.mpr hinBT, ⟨w.1, w.2, rfl⟩⟩
        have hsum_img := Finset.sum_image (s := Wfin) (g := fW)
          (f := fun q => Real.exp (-a * ‖embedLayer (posR v) (S.z (j + r)) - q‖ ^ 2))
          (fun x hx y hy h => hfW_inj hx hy h)
        rw [← hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hfW_maps)
          (fun _ _ _ => Real.exp_nonneg _)
      rw [hsplit_w, mul_add]
      have htail2 : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            (∑' w : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖y1 - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2)) ≤
          Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0 := by
        have he1 : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (S.z (j + r) - S.z (j + s))])
        have ht := hfcc_tail ha y1
        have hnn : 0 ≤ ∑' w : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖y1 - toEuclid3 w.1‖ ≤ ρ then 0 else Real.exp (-a * ‖y1 - toEuclid3 w.1‖ ^ 2) :=
          tsum_nonneg fun _ => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _]
        exact le_trans (mul_le_of_le_one_left hnn he1) ht
      linarith
    -- Now split the outer `v : D3` sum into `v ∈ Vgood` vs `v ∉ Vgood`!
    set y0 := (S.O (j + r)).symm (c - S.b (j + r))
    have hdist_v : ∀ v : Fin 3 → ℤ, ‖posR v - c‖ = ‖y0 - toEuclid3 v‖ := by
      intro v
      have h1 : S.O (j + r) (y0 - toEuclid3 v) = -(posR v - c) := by
        simp [y0, posR, map_sub]; abel
      rw [← (S.O (j + r)).norm_map (y0 - toEuclid3 v), h1, norm_neg]
    have hsum_v : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
        gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
          F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) := by
      have hbase : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2)) := by
        have hZ : Summable (fun v : Fin 3 → ℤ => Real.exp (-δ * ‖y0 - toEuclid3 v‖ ^ 2)) := by
          have hrew : ∀ v : Fin 3 → ℤ, Real.exp (-δ * ‖y0 - toEuclid3 v‖ ^ 2) =
              ∏ i : Fin 3, Real.exp (-δ * ((v i : ℝ) - y0 i) ^ 2) := by
            intro v; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun i _ => by
              congr 1; simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]; ring
          simp_rw [hrew]
          exact summable_fin3_prod (f := fun i n => Real.exp (-δ * ((n : ℝ) - y0 i) ^ 2))
            fun i => (summable_exp_neg_int_sq_shift hδ (y0 i)).congr fun _ => by
              simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact hZ.subtype (· ∈ D3)
      refine (hbase.mul_left ((δ / Real.pi) ^ ((3 : ℝ) / 2) * F_fcc a 0)).of_nonneg_of_le
        (fun v => by
          have hFnn : 0 ≤ F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) :=
            tsum_nonneg fun _ => Real.exp_nonneg _
          exact mul_nonneg (mul_nonneg (gauss3D_nonneg hδ _) (Real.exp_nonneg _)) hFnn)
        (fun v => by
          have hF : F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) ≤ F_fcc a 0 :=
            F_fcc_le_zero ha _
          have he : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (S.z (j + r) - S.z (j + s))])
          have hF0 : 0 ≤ F_fcc a 0 := tsum_nonneg fun _ => Real.exp_nonneg _
          unfold gauss3D
          rw [hdist_v v.1]
          have h1 : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
              F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) ≤ F_fcc a 0 :=
            le_trans (mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)) (mul_le_of_le_one_left hF0 he)
          have h2 : (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2) *
              (Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
                F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) ≤
              (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2) * F_fcc a 0 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith)
    have hsplit_v :
        (∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) =
        (∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖posR v.1 - c‖ ≤ ρ then
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) else 0) +
        (∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖posR v.1 - c‖ ≤ ρ then 0 else
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) := by
      have hnn : ∀ v : { n : Fin 3 → ℤ // n ∈ D3 },
          0 ≤ gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) := fun v =>
        mul_nonneg (mul_nonneg (gauss3D_nonneg hδ _) (Real.exp_nonneg _)) (tsum_nonneg fun _ => Real.exp_nonneg _)
      have hs1 : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => if ‖posR v.1 - c‖ ≤ ρ then
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) else 0) :=
        hsum_v.of_nonneg_of_le (fun v => by split_ifs <;> [exact hnn v; exact le_rfl])
          (fun v => by split_ifs <;> [exact le_rfl; exact hnn v])
      have hs2 : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => if ‖posR v.1 - c‖ ≤ ρ then 0 else
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) :=
        hsum_v.of_nonneg_of_le (fun v => by split_ifs <;> [exact le_rfl; exact hnn v])
          (fun v => by split_ifs <;> [exact hnn v; exact le_rfl])
      rw [← hs1.tsum_add hs2]
      refine tsum_congr fun v => by split_ifs <;> ring
    -- Bound tail 1 (`v ∉ Vgood`)!
    have htail1 : 2 * (∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖posR v.1 - c‖ ≤ ρ then 0 else
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) ≤
        2 * F_fcc a 0 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-(δ / 2) * ρ ^ 2) * F_fcc (δ / 2) 0 := by
      have hsum_d : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
          if ‖y0 - toEuclid3 v.1‖ ≤ ρ then 0 else Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2)) := by
        have hZ : Summable (fun v : Fin 3 → ℤ => Real.exp (-δ * ‖y0 - toEuclid3 v‖ ^ 2)) := by
          have hrew : ∀ v : Fin 3 → ℤ, Real.exp (-δ * ‖y0 - toEuclid3 v‖ ^ 2) =
              ∏ i : Fin 3, Real.exp (-δ * ((v i : ℝ) - y0 i) ^ 2) := by
            intro v; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun i _ => by
              congr 1; simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]; ring
          simp_rw [hrew]
          exact summable_fin3_prod (f := fun i n => Real.exp (-δ * ((n : ℝ) - y0 i) ^ 2))
            fun i => (summable_exp_neg_int_sq_shift hδ (y0 i)).congr fun _ => by
              simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
        exact (hZ.subtype (· ∈ D3)).of_nonneg_of_le (fun _ => by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
          (fun _ => by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])
      have hpt : ∀ v : { n : Fin 3 → ℤ // n ∈ D3 },
          (if ‖posR v.1 - c‖ ≤ ρ then 0 else
            gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
              F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) ≤
          (F_fcc a 0 * (δ / Real.pi) ^ ((3 : ℝ) / 2)) *
            (if ‖y0 - toEuclid3 v.1‖ ≤ ρ then 0 else Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2)) := by
        intro v
        rw [hdist_v v.1]
        split_ifs
        · simp
        · unfold gauss3D
          rw [hdist_v v.1]
          have hF := F_fcc_le_zero ha ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))
          have he : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (S.z (j + r) - S.z (j + s))])
          have hF0 : 0 ≤ F_fcc a 0 := tsum_nonneg fun _ => Real.exp_nonneg _
          have h1 : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
              F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) ≤ F_fcc a 0 :=
            le_trans (mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)) (mul_le_of_le_one_left hF0 he)
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2))
          linarith
      have hs_lhs : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => if ‖posR v.1 - c‖ ≤ ρ then 0 else
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s)))) :=
        (hsum_d.mul_left _).of_nonneg_of_le (fun v => by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (gauss3D_nonneg hδ _) (Real.exp_nonneg _)) (tsum_nonneg fun _ => Real.exp_nonneg _))
          hpt
      have hts := hs_lhs.tsum_le_tsum hpt (hsum_d.mul_left _)
      rw [tsum_mul_left] at hts
      have ht := hfcc_tail hδ y0
      have hcoef : 0 ≤ F_fcc a 0 * (δ / Real.pi) ^ ((3 : ℝ) / 2) :=
        mul_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_left ht hcoef
      linarith
    -- Bound the near `v ∈ Vgood` sum using `hF_split`!
    let Vfin : Finset { n : Fin 3 → ℤ // n ∈ D3 } :=
      hVgood_fin.toFinset.attach.map
        ⟨fun v => ⟨v.1, (hVgood_fin.mem_toFinset.mp v.2).1⟩,
         fun v₁ v₂ h => by cases v₁; cases v₂; simp_all⟩
    have hnear_v : 2 * (∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, if ‖posR v.1 - c‖ ≤ ρ then
          gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) else 0) ≤
        2 * (∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
              gauss3D δ (horiz3 p - c) * Real.exp (-a * ‖p - q‖ ^ 2)) +
        2 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * F_fcc δ 0 * Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0 := by
      rw [tsum_eq_sum (s := Vfin) (fun v hv => by
        rw [if_neg]; intro hle; apply hv
        simp only [Vfin, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨v.1, hVgood_fin.mem_toFinset.mpr ⟨v.2, hle⟩, rfl⟩)]
      have hstep : ∑ v ∈ Vfin, (if ‖posR v.1 - c‖ ≤ ρ then
            gauss3D δ (posR v.1 - c) * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
              F_fcc a ((S.O (j + s)).symm (posR v.1 - S.b (j + s))) else 0) ≤
          (∑ v ∈ Vfin, gauss3D δ (posR v.1 - c) *
            ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖embedLayer (posR v.1) (S.z (j + r)) - q‖ ^ 2)) +
          (∑ v ∈ Vfin, gauss3D δ (posR v.1 - c)) * (Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun v hv => ?_
        simp only [Vfin, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists] at hv
        rcases hv with ⟨u, hu, heq⟩
        have hu1 : v.1 = u := congr_arg Subtype.val heq.symm
        have hle := hF_split u hu
        rw [← hu1] at hle
        split_ifs
        · rw [mul_assoc]
          have := mul_le_mul_of_nonneg_left hle (gauss3D_nonneg hδ (posR v.1 - c))
          linarith
        · exact add_nonneg
            (mul_nonneg (gauss3D_nonneg hδ _) (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _))
            (mul_nonneg (gauss3D_nonneg hδ _) (mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _)))
      -- Bound `∑ v ∈ Vfin, gauss3D δ (posR v.1 - c) ≤ (δ / π)^(3/2) * F_fcc δ 0`!
      have hg_sum_le : ∑ v ∈ Vfin, gauss3D δ (posR v.1 - c) ≤ (δ / Real.pi) ^ ((3 : ℝ) / 2) * F_fcc δ 0 := by
        have hsum_g : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } => Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2)) := by
          have hZ : Summable (fun v : Fin 3 → ℤ => Real.exp (-δ * ‖y0 - toEuclid3 v‖ ^ 2)) := by
            have hrew : ∀ v : Fin 3 → ℤ, Real.exp (-δ * ‖y0 - toEuclid3 v‖ ^ 2) =
                ∏ i : Fin 3, Real.exp (-δ * ((v i : ℝ) - y0 i) ^ 2) := by
              intro v; rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
              refine Finset.prod_congr rfl fun i _ => by
                congr 1; simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]; ring
            simp_rw [hrew]
            exact summable_fin3_prod (f := fun i n => Real.exp (-δ * ((n : ℝ) - y0 i) ^ 2))
              fun i => (summable_exp_neg_int_sq_shift hδ (y0 i)).congr fun _ => by
                simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
          exact hZ.subtype (· ∈ D3)
        have hrew : ∀ v ∈ Vfin, gauss3D δ (posR v.1 - c) =
            (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-δ * ‖y0 - toEuclid3 v.1‖ ^ 2) := fun v _ => by
          unfold gauss3D; rw [hdist_v v.1]
        rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (hsum_g.sum_le_tsum Vfin (fun _ _ => Real.exp_nonneg _)).trans (F_fcc_le_zero hδ y0)
      -- Inject `Vfin` into `layerFin (j + r)` via `v ↦ embedLayer (posR v.1) (S.z (j + r))`!
      let fV : { n : Fin 3 → ℤ // n ∈ D3 } → EuclideanSpace ℝ (Fin 4) :=
        fun v => embedLayer (posR v.1) (S.z (j + r))
      have hfV_horiz : ∀ v : { n : Fin 3 → ℤ // n ∈ D3 }, horiz3 (fV v) = posR v.1 := by
        intro v; ext i
        simp only [horiz3, fV, embedLayer]
        exact Fin.snoc_castSucc (α := fun _ => ℝ) (S.z (j + r)) (fun k => posR v.1 k) i
      have hfV_inj : Set.InjOn fV Vfin := by
        intro v₁ _ v₂ _ h
        have h3 : posR v₁.1 = posR v₂.1 := by rw [← hfV_horiz v₁, ← hfV_horiz v₂, h]
        have h4 : toEuclid3 v₁.1 = toEuclid3 v₂.1 := (S.O (j + r)).injective (add_right_cancel h3)
        apply Subtype.ext; ext i
        have := congr_arg (fun p : EuclideanSpace ℝ (Fin 3) => p i) h4
        simp only [toEuclid3] at this; exact_mod_cast this
      have hfV_maps : ∀ v ∈ Vfin, fV v ∈ layerFin (j + r) := by
        intro v hv
        simp only [Vfin, Finset.mem_map, Finset.mem_attach, true_and, Function.Embedding.coeFn_mk, Subtype.exists] at hv
        rcases hv with ⟨u, hu, heq⟩
        have hu' := hVgood_fin.mem_toFinset.mp hu
        have hv1 : v.1 = u := congr_arg Subtype.val heq.symm
        have hinBT : fV v ∈ S.ballPoints T := by
          refine ⟨Set.mem_iUnion.mpr ⟨j + r, ⟨v.1, v.2, rfl⟩⟩, ?_⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hmem_BT (posR v.1) (S.z (j + r)) (by rw [hv1]; linarith [hu'.2]) hzr_gap
        exact Finset.mem_filter.mpr ⟨hfinBT.mem_toFinset.mpr hinBT, ⟨v.1, v.2, rfl⟩⟩
      have hmain_le :
          ∑ v ∈ Vfin, gauss3D δ (posR v.1 - c) *
            ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖embedLayer (posR v.1) (S.z (j + r)) - q‖ ^ 2) ≤
          ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
            gauss3D δ (horiz3 p - c) * Real.exp (-a * ‖p - q‖ ^ 2) := by
        have hrew_v : ∀ v ∈ Vfin,
            gauss3D δ (posR v.1 - c) *
              ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖embedLayer (posR v.1) (S.z (j + r)) - q‖ ^ 2) =
            ∑ q ∈ layerFin (j + s), gauss3D δ (horiz3 (fV v) - c) * Real.exp (-a * ‖fV v - q‖ ^ 2) := by
          intro v _; rw [Finset.mul_sum, hfV_horiz v]
        have hsum_img := Finset.sum_image (s := Vfin) (g := fV)
          (f := fun p => ∑ q ∈ layerFin (j + s), gauss3D δ (horiz3 p - c) * Real.exp (-a * ‖p - q‖ ^ 2))
          (fun x hx y hy h => hfV_inj hx hy h)
        rw [Finset.sum_congr rfl hrew_v, ← hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hfV_maps)
          (fun p _ _ => Finset.sum_nonneg fun q _ => mul_nonneg (gauss3D_nonneg hδ _) (Real.exp_nonneg _))
      have htail2_nn : 0 ≤ Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0 :=
        mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun _ => Real.exp_nonneg _)
      have := mul_le_mul_of_nonneg_right hg_sum_le htail2_nn
      linarith
    rw [hsplit_v, mul_add]
    unfold blockTailErr
    linarith
  -- Step 4: Integrate `Φ j - M² * blockTailErr` over `c ∈ B_3(0, √(T₀² - (S.z j)²))` for each `j ∈ G`!
  have hgauss_ball_le_one : ∀ (x : EuclideanSpace ℝ (Fin 3)) (R3 : ℝ),
      ∫ c in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R3, gauss3D δ (x - c) ≤ 1 := by
    intro x R3
    have hint_g : Integrable (fun c : EuclideanSpace ℝ (Fin 3) => gauss3D δ (x - c)) volume := by
      have hrew : (fun c : EuclideanSpace ℝ (Fin 3) => gauss3D δ (x - c)) =
          fun c => gauss3D δ (c + (-x)) := by
        ext c; rw [← gauss3D_neg δ (x - c)]; congr 1; abel
      rw [hrew]
      exact (integrable_gauss3D hδ).comp_add_right (-x)
    have hle_all : ∫ c in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R3, gauss3D δ (x - c) ≤
        ∫ c : EuclideanSpace ℝ (Fin 3), gauss3D δ (x - c) :=
      setIntegral_le_integral hint_g (Filter.Eventually.of_forall fun c => gauss3D_nonneg hδ _)
    have heq1 : ∫ c : EuclideanSpace ℝ (Fin 3), gauss3D δ (x - c) = 1 := by
      have hrew : (fun c : EuclideanSpace ℝ (Fin 3) => gauss3D δ (x - c)) =
          fun c => gauss3D δ (c + (-x)) := by
        ext c; rw [← gauss3D_neg δ (x - c)]; congr 1; abel
      rw [hrew, integral_add_right_eq_self (gauss3D δ) (-x), integral_gauss3D hδ]
    linarith
  have hlayer_bound : ∀ j ∈ G,
      sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) ≤
      2 * ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
        ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖p - q‖ ^ 2) := by
    intro j hj
    have hj_mem : |S.z j| ≤ T₀ := by
      have := (Finset.mem_filter.mp hj).1
      rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at this
    set Rj := Real.sqrt (T₀ ^ 2 - (S.z j) ^ 2)
    have hRj0 : 0 ≤ Rj := Real.sqrt_nonneg _
    have hvol_eq : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) Rj) = sliceVol T₀ (S.z j) := by
      rw [volume_real_closedBall_fin3 hRj0]
      unfold sliceVol
      have hsq : 0 ≤ T₀ ^ 2 - (S.z j) ^ 2 := by
        have h1 : (S.z j) ^ 2 ≤ T₀ ^ 2 := by rw [← sq_abs (S.z j)]; nlinarith [abs_nonneg (S.z j)]
        linarith
      rw [max_eq_right hsq]
      have hpow : Rj ^ 3 = (T₀ ^ 2 - (S.z j) ^ 2) ^ ((3 : ℝ) / 2) := by
        dsimp [Rj]; rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hsq]; norm_num
      rw [hpow]
    set B3 := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) Rj
    have hpt_c : ∀ c ∈ B3,
        Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ ≤
        ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
          ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
            (2 * Real.exp (-a * ‖p - q‖ ^ 2)) * gauss3D δ (horiz3 p - c) := by
      intro c hc
      have h1 := hΦ j hj c hc
      have h2 : blockSmoothedEnergy S a M δ c j ≤
          (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
            2 * ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
              gauss3D δ (horiz3 p - c) * Real.exp (-a * ‖p - q‖ ^ 2)) +
          (M : ℝ) ^ 2 * blockTailErr a δ ρ := by
        unfold blockSmoothedEnergy
        have hsum_le := Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs =>
          hpair_trunc j hj c hc r hr s hs
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
        linarith [show (M : ℝ) * ((M : ℝ) * blockTailErr a δ ρ) = (M : ℝ) ^ 2 * blockTailErr a δ ρ by ring]
      have hrew : (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
            2 * ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
              gauss3D δ (horiz3 p - c) * Real.exp (-a * ‖p - q‖ ^ 2)) =
          ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
            ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s),
              (2 * Real.exp (-a * ‖p - q‖ ^ 2)) * gauss3D δ (horiz3 p - c) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
      linarith
    have hint_g : ∀ p : EuclideanSpace ℝ (Fin 4),
        IntegrableOn (fun c : EuclideanSpace ℝ (Fin 3) => gauss3D δ (horiz3 p - c)) B3 volume := by
      intro p
      have hc_cont : Continuous (fun c : EuclideanSpace ℝ (Fin 3) => gauss3D δ (horiz3 p - c)) := by
        unfold gauss3D; fun_prop
      exact hc_cont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    have hconst_int : ∫ _c in B3, (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) =
        sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) := by
      rw [setIntegral_const, smul_eq_mul, hvol_eq]
    have hmono := setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
      (integrable_finset_sum_aux _ fun r _ => integrable_finset_sum_aux _ fun s _ =>
        integrable_finset_sum_aux _ fun p _ => integrable_finset_sum_aux _ fun q _ =>
          (hint_g p).const_mul _) measurableSet_closedBall hpt_c
    rw [hconst_int] at hmono
    refine hmono.trans ?_
    rw [integral_finset_sum_aux _ fun r _ => integrable_finset_sum_aux _ fun s _ =>
          integrable_finset_sum_aux _ fun p _ => integrable_finset_sum_aux _ fun q _ => (hint_g p).const_mul _]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [integral_finset_sum_aux _ fun s _ => integrable_finset_sum_aux _ fun p _ =>
          integrable_finset_sum_aux _ fun q _ => (hint_g p).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [integral_finset_sum_aux _ fun p _ => integrable_finset_sum_aux _ fun q _ => (hint_g p).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [integral_finset_sum_aux _ fun q _ => (hint_g p).const_mul _, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [integral_const_mul]
    exact mul_le_of_le_one_right (by positivity) (hgauss_ball_le_one (horiz3 p) Rj)
  -- Step 5: Sum over `j ∈ G`! Each pair `(p, q) ∈ BT × BT` has unique layer indices `(i₁, i₂)` and appears for AT MOST `M` values of `j`!
  have hdisj : ∀ (p : EuclideanSpace ℝ (Fin 4)) (i₁ i₂ : ℤ),
      p ∈ S.layerSet i₁ → p ∈ S.layerSet i₂ → i₁ = i₂ := by
    intro p i₁ i₂ h1 h2
    rcases h1 with ⟨v₁, _, rfl⟩
    rcases h2 with ⟨v₂, _, heq⟩
    have hlast := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) => y (Fin.last 3)) heq
    simp only [embedLayer] at hlast
    have ha1 := Fin.snoc_last (α := fun _ => ℝ) (S.z i₁) (fun k => (S.O i₁ (toEuclid3 v₁) + S.b i₁) k)
    have ha2 := Fin.snoc_last (α := fun _ => ℝ) (S.z i₂) (fun k => (S.O i₂ (toEuclid3 v₂) + S.b i₂) k)
    exact S.z_strictMono.injective (ha1.symm.trans (hlast.trans ha2))
  have hsum_G :
      ∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) ≤
      2 * (M : ℝ) * ∑ p ∈ BT, ∑ q ∈ BT, Real.exp (-a * ‖p - q‖ ^ 2) := by
    refine (Finset.sum_le_sum hlayer_bound).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    -- Rewrite each inner sum as indicator over `p ∈ BT, q ∈ BT`!
    have hind_sum : ∀ j ∈ G,
        ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
          ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖p - q‖ ^ 2) =
        ∑ p ∈ BT, ∑ q ∈ BT,
          (if (∃ r ∈ Finset.range M, p ∈ S.layerSet (j + r)) ∧ (∃ s ∈ Finset.range M, q ∈ S.layerSet (j + s))
           then Real.exp (-a * ‖p - q‖ ^ 2) else 0) := by
      intro j _
      have hrew1 : ∀ r ∈ Finset.range M, ∀ s ∈ Finset.range M,
          ∑ p ∈ layerFin (j + r), ∑ q ∈ layerFin (j + s), Real.exp (-a * ‖p - q‖ ^ 2) =
          ∑ p ∈ BT, ∑ q ∈ BT,
            (if p ∈ S.layerSet (j + r) ∧ q ∈ S.layerSet (j + s) then Real.exp (-a * ‖p - q‖ ^ 2) else 0) := by
        intro r _ s _
        simp only [layerFin, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p ∈ S.layerSet (j + r)
        · simp only [hp, true_and, ↓reduceIte]
        · simp [hp]
      rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hrew1 r hr s hs]
      have hswap : ∀ p ∈ BT,
          ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, ∑ q ∈ BT,
            (if p ∈ S.layerSet (j + r) ∧ q ∈ S.layerSet (j + s) then Real.exp (-a * ‖p - q‖ ^ 2) else 0) =
          ∑ q ∈ BT, ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M,
            (if p ∈ S.layerSet (j + r) ∧ q ∈ S.layerSet (j + s) then Real.exp (-a * ‖p - q‖ ^ 2) else 0) := by
        intro p _
        trans (∑ r ∈ Finset.range M, ∑ q ∈ BT, ∑ s ∈ Finset.range M,
            (if p ∈ S.layerSet (j + r) ∧ q ∈ S.layerSet (j + s) then Real.exp (-a * ‖p - q‖ ^ 2) else 0))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · exact Finset.sum_comm
      trans (∑ p ∈ BT, ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, ∑ q ∈ BT,
          (if p ∈ S.layerSet (j + r) ∧ q ∈ S.layerSet (j + s) then Real.exp (-a * ‖p - q‖ ^ 2) else 0))
      · trans (∑ r ∈ Finset.range M, ∑ p ∈ BT, ∑ s ∈ Finset.range M, ∑ q ∈ BT,
            (if p ∈ S.layerSet (j + r) ∧ q ∈ S.layerSet (j + s) then Real.exp (-a * ‖p - q‖ ^ 2) else 0))
        · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
        · exact Finset.sum_comm
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [hswap p hp]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hex : (∃ r ∈ Finset.range M, p ∈ S.layerSet (j + r)) ∧ (∃ s ∈ Finset.range M, q ∈ S.layerSet (j + s))
      · rw [if_pos hex]
        rcases hex with ⟨⟨r₀, hr₀, hp₀⟩, ⟨s₀, hs₀, hq₀⟩⟩
        rw [Finset.sum_eq_single r₀]
        · rw [Finset.sum_eq_single s₀]
          · simp [hp₀, hq₀]
          · intro s _ hsne
            have hnot : ¬ q ∈ S.layerSet (j + s) := fun h => hsne (by have := hdisj q _ _ h hq₀; omega)
            simp [hnot]
          · intro h; exact absurd hs₀ h
        · intro r _ hrne
          refine Finset.sum_eq_zero fun s _ => ?_
          have hnot : ¬ p ∈ S.layerSet (j + r) := fun h => hrne (by have := hdisj p _ _ h hp₀; omega)
          simp [hnot]
        · intro h; exact absurd hr₀ h
      · rw [if_neg hex]
        refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
        rw [if_neg]; rintro ⟨hp', hq'⟩; exact hex ⟨⟨r, hr, hp'⟩, ⟨s, hs, hq'⟩⟩
    rw [Finset.sum_congr rfl hind_sum, Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    -- Count how many `j ∈ G` have `∃ r ∈ range M, p ∈ S.layerSet (j + r)`: at most `M`!
    have hp_pts : p ∈ S.points := (hfinBT.mem_toFinset.mp hp).1
    rcases Set.mem_iUnion.mp hp_pts with ⟨i₁, hi₁⟩
    let hitJ := G.filter (fun j => ∃ r ∈ Finset.range M, p ∈ S.layerSet (j + r))
    have hhit_sub : hitJ ⊆ (Finset.range M).image (fun r : ℕ => i₁ - (r : ℤ)) := by
      intro j hj
      rcases (Finset.mem_filter.mp hj).2 with ⟨r, hr, hpr⟩
      have heq : j + (r : ℤ) = i₁ := hdisj p _ _ hpr hi₁
      exact Finset.mem_image.mpr ⟨r, hr, by omega⟩
    have hhit_card : (hitJ.card : ℝ) ≤ (M : ℝ) := by
      have h1 : hitJ.card ≤ ((Finset.range M).image (fun r : ℕ => i₁ - (r : ℤ))).card :=
        Finset.card_le_card hhit_sub
      have h2 : ((Finset.range M).image (fun r : ℕ => i₁ - (r : ℤ))).card ≤ (Finset.range M).card :=
        Finset.card_image_le
      rw [Finset.card_range] at h2
      exact_mod_cast le_trans h1 h2
    calc ∑ j ∈ G, (if (∃ r ∈ Finset.range M, p ∈ S.layerSet (j + r)) ∧ (∃ s ∈ Finset.range M, q ∈ S.layerSet (j + s))
            then Real.exp (-a * ‖p - q‖ ^ 2) else 0)
        ≤ ∑ j ∈ G, (if (∃ r ∈ Finset.range M, p ∈ S.layerSet (j + r)) then Real.exp (-a * ‖p - q‖ ^ 2) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; exact h2 h1.1
          · exact Real.exp_nonneg _
          · exact le_rfl
      _ = ∑ _j ∈ hitJ, Real.exp (-a * ‖p - q‖ ^ 2) := by rw [← Finset.sum_filter]
      _ = (hitJ.card : ℝ) * Real.exp (-a * ‖p - q‖ ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * Real.exp (-a * ‖p - q‖ ^ 2) := mul_le_mul_of_nonneg_right hhit_card (Real.exp_nonneg _)
  -- Divide by `2 * M * |X ∩ B_T|`!
  rw [div_le_iff₀ (by positivity)]
  have hR : (orderedGaussianEnergy S a T + 1) * (2 * (M : ℝ) * ((S.ballPoints T).ncard : ℝ)) =
      2 * (M : ℝ) * ((orderedGaussianEnergy S a T + 1) * ((S.ballPoints T).ncard : ℝ)) := by ring
  rw [hR, hfull_sum]
  exact hsum_G

end D4LayerOptimality

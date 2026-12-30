-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.BlockBridge
public import D4LayerOptimality.Proofs.SteepPointwise
public import D4LayerOptimality.Proofs.MixturesGeometry
import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

open scoped Real ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Pairwise nonnegativity and alternating-cube strictness of `gramHalf S 3` -/

/-- Elementary 2-point positivity: for any `δ > 0`, `c`, `j₁, j₂`,
`0 ≤ gramHalf S r δ c j₁ j₁ + gramHalf S r δ c j₂ j₂ + 2 * gramHalf S r δ c j₁ j₂`. -/
lemma gramHalf_two_point_nonneg (S : FCCStack) (r : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (j₁ j₂ : ℤ) :
    0 ≤ gramHalf S r δ c j₁ j₁ + gramHalf S r δ c j₂ j₂ + 2 * gramHalf S r δ c j₁ j₂ := by
  have h11 := integrable_gauss3D_mul_shellWaveHalf S r hδ c j₁ j₁
  have h22 := integrable_gauss3D_mul_shellWaveHalf S r hδ c j₂ j₂
  have h12 := integrable_gauss3D_mul_shellWaveHalf S r hδ c j₁ j₂
  have hsum_int : Integrable (fun u =>
      gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₁ (c - u) +
      gauss3D δ u * shellWaveHalf S r j₂ (c - u) * shellWaveHalf S r j₂ (c - u) +
      2 * (gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₂ (c - u))) volume :=
    (h11.add h22).add (h12.const_mul 2)
  have hnonneg : ∀ u : EuclideanSpace ℝ (Fin 3),
      0 ≤ gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₁ (c - u) +
          gauss3D δ u * shellWaveHalf S r j₂ (c - u) * shellWaveHalf S r j₂ (c - u) +
          2 * (gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₂ (c - u)) := by
    intro u
    have hsq : gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₁ (c - u) +
        gauss3D δ u * shellWaveHalf S r j₂ (c - u) * shellWaveHalf S r j₂ (c - u) +
        2 * (gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₂ (c - u)) =
        gauss3D δ u * (shellWaveHalf S r j₁ (c - u) + shellWaveHalf S r j₂ (c - u)) ^ 2 := by ring
    rw [hsq]
    exact mul_nonneg (gauss3D_nonneg hδ u) (sq_nonneg _)
  have hint := integral_nonneg (μ := volume)
    (f := fun u =>
      (gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₁ (c - u) +
       gauss3D δ u * shellWaveHalf S r j₂ (c - u) * shellWaveHalf S r j₂ (c - u)) +
      2 * (gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₂ (c - u)))
    hnonneg
  have h12' : Integrable (fun u =>
      gauss3D δ u * shellWaveHalf S r j₁ (c - u) * shellWaveHalf S r j₁ (c - u) +
      gauss3D δ u * shellWaveHalf S r j₂ (c - u) * shellWaveHalf S r j₂ (c - u)) volume :=
    h11.add h22
  rw [integral_add h12' (h12.const_mul 2), integral_add h11 h22, integral_const_mul] at hint
  simpa [gramHalf] using hint

/-- Uniform positive lower bound for a strictly positive function on any `Finset` (avoids unfolding). -/
private lemma exists_pos_lb_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ d : ℝ, 0 < d ∧ ∀ x ∈ s, d ≤ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a t _ ih =>
    have hfa : 0 < f a := hf a (Finset.mem_insert_self a t)
    obtain ⟨d, hd, hle⟩ := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    refine ⟨min d (f a), lt_min hd hfa, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxt
    · exact min_le_right _ _
    · exact le_trans (min_le_left _ _) (hle x hxt)

/-- Uniform lower bound: if `|gramHalf S 3 δ c j j - 1| ≤ ε` for all `j`,
then `-ε ≤ 1 + gramHalf S 3 δ c j₁ j₂` for ALL `j₁, j₂`. -/
lemma one_add_gramHalf_ge_neg_eps {S : FCCStack} {r : ℕ} {δ ε : ℝ} (hδ : 0 < δ)
    {c : EuclideanSpace ℝ (Fin 3)} {j₁ j₂ : ℤ}
    (hd1 : |gramHalf S r δ c j₁ j₁ - 1| ≤ ε)
    (hd2 : |gramHalf S r δ c j₂ j₂ - 1| ≤ ε) :
    -ε ≤ 1 + gramHalf S r δ c j₁ j₂ := by
  have h2 := gramHalf_two_point_nonneg S r hδ c j₁ j₂
  have h1 := (abs_le.mp hd1).2
  have h2' := (abs_le.mp hd2).2
  linarith

/-- Helper for `one_add_gramHalf_pos_of_not_alternating_cube`, parameterized by an abstract
`Finset` `s` of cardinality 8 so `shellHalf 3` is never unfolded during elaboration or kernel checking. -/
private lemma one_add_gramHalf_pos_aux (S : FCCStack) (j₀ : ℤ)
    (s : Finset (Fin 3 → ℤ)) (hs_card : s.card = 8)
    (hnot : ¬ (∀ m₁ ∈ s, ∃ m₂ ∈ s,
      S.O j₀ (dualHalfVec m₁) = S.O (j₀ + 1) (dualHalfVec m₂) ∧
      Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (S.b (j₀ + 1) - S.b j₀)) = -1)) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ c : EuclideanSpace ℝ (Fin 3),
        η ≤ 1 + (1 / (s.card : ℝ)) *
          ∑ m₁ ∈ s, ∑ m₂ ∈ s,
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
  classical
  push Not at hnot
  rcases hnot with ⟨m₁_star, hm₁_star, hbad⟩
  let pairs := s.product s
  let nzPairs := pairs.filter (fun p => S.O j₀ (dualHalfVec p.1) ≠ S.O (j₀ + 1) (dualHalfVec p.2))
  have hd_min : ∃ d : ℝ, 0 < d ∧ ∀ p ∈ nzPairs,
      d ≤ ‖S.O j₀ (dualHalfVec p.1) - S.O (j₀ + 1) (dualHalfVec p.2)‖ ^ 2 :=
    exists_pos_lb_finset nzPairs
      (fun p => ‖S.O j₀ (dualHalfVec p.1) - S.O (j₀ + 1) (dualHalfVec p.2)‖ ^ 2)
      fun p hp => sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2))
  rcases hd_min with ⟨d, hd_pos, hd_le⟩
  have hrow_gap : ∃ gap : ℝ, 0 < gap ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (c : EuclideanSpace ℝ (Fin 3)),
      -1 + gap - 8 * Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
        ∑ m₂ ∈ s,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
    by_cases hex : ∃ m₂ ∈ s, S.O j₀ (dualHalfVec m₁_star) = S.O (j₀ + 1) (dualHalfVec m₂)
    · rcases hex with ⟨m₂_star, hm₂_star, hOm⟩
      have hcos_ne : Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (S.b (j₀ + 1) - S.b j₀)) ≠ -1 :=
        hbad m₂_star hm₂_star hOm
      have hcos_gt : -1 < Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (S.b (j₀ + 1) - S.b j₀)) :=
        lt_of_le_of_ne (Real.neg_one_le_cos _) hcos_ne.symm
      set gap := 1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (S.b (j₀ + 1) - S.b j₀))
      refine ⟨gap, by dsimp [gap]; linarith, fun δ hδ c => ?_⟩
      rw [← Finset.add_sum_erase _ _ hm₂_star]
      have hdiag_term :
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂_star)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂_star)) (c - S.b (j₀ + 1)))) =
          -1 + gap := by
        rw [hOm, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul,
          ← inner_sub_right]
        have hsub : (c - S.b j₀) - (c - S.b (j₀ + 1)) = S.b (j₀ + 1) - S.b j₀ := by abel
        rw [hsub, ← hOm]
        dsimp [gap]; ring
      rw [hdiag_term]
      have hoff : -(8 * Real.exp (-(Real.pi ^ 2 / δ) * d)) ≤
          ∑ m₂ ∈ s.erase m₂_star,
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        have hterm : ∀ m₂ ∈ s.erase m₂_star,
            -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
              Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
                Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
          intro m₂ hm₂
          have hm₂_ne : m₂ ≠ m₂_star := (Finset.mem_erase.mp hm₂).1
          have hm₂_mem : m₂ ∈ s := (Finset.mem_erase.mp hm₂).2
          have hne_vec : S.O j₀ (dualHalfVec m₁_star) ≠ S.O (j₀ + 1) (dualHalfVec m₂) := by
            intro heq
            have h1 : dualHalfVec m₂_star = dualHalfVec m₂ := (S.O (j₀ + 1)).injective (hOm.symm.trans heq)
            apply hm₂_ne
            ext i
            have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h1
            simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
            have : (m₂_star i : ℝ) = (m₂ i : ℝ) := by linarith
            exact (Int.cast_injective this).symm
          have hd_m2 := hd_le (m₁_star, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁_star, hm₂_mem⟩, hne_vec⟩)
          have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
              Real.exp (-(Real.pi ^ 2 / δ) * d) :=
            Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
          have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                            @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
          nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard : ((s.erase m₂_star).card : ℝ) ≤ 8 := by
          have h1 : (s.erase m₂_star).card ≤ s.card := Finset.card_erase_le
          rw [hs_card] at h1; exact_mod_cast h1
        have hexp_nn : 0 ≤ Real.exp (-(Real.pi ^ 2 / δ) * d) := Real.exp_nonneg _
        nlinarith
      linarith
    · push Not at hex
      refine ⟨1, zero_lt_one, fun δ hδ c => ?_⟩
      have hterm : ∀ m₂ ∈ s,
          -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        intro m₂ hm₂
        have hd_m2 := hd_le (m₁_star, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁_star, hm₂⟩, hex m₂ hm₂⟩)
        have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * d) :=
          Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
        have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁_star)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
        nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁_star) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hs_card, nsmul_eq_mul] at hsum
      norm_num at hsum ⊢; linarith
  rcases hrow_gap with ⟨gap, hgap_pos, hrow_star⟩
  have hother_row : ∀ m₁ ∈ s, ∀ (δ : ℝ) (hδ : 0 < δ) (c : EuclideanSpace ℝ (Fin 3)),
      -1 - 8 * Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
        ∑ m₂ ∈ s,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
    intro m₁ hm₁ δ hδ c
    by_cases hex : ∃ m₂ ∈ s, S.O j₀ (dualHalfVec m₁) = S.O (j₀ + 1) (dualHalfVec m₂)
    · rcases hex with ⟨m₂_star, hm₂_star, hOm⟩
      rw [← Finset.add_sum_erase _ _ hm₂_star]
      have hmatch : -1 ≤
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂_star)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂_star)) (c - S.b (j₀ + 1)))) := by
        rw [hOm, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul]
        exact Real.neg_one_le_cos _
      have hterm : ∀ m₂ ∈ s.erase m₂_star,
          -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        intro m₂ hm₂
        have hm₂_ne : m₂ ≠ m₂_star := (Finset.mem_erase.mp hm₂).1
        have hm₂_mem : m₂ ∈ s := (Finset.mem_erase.mp hm₂).2
        have hne_vec : S.O j₀ (dualHalfVec m₁) ≠ S.O (j₀ + 1) (dualHalfVec m₂) := by
          intro heq
          have h1 : dualHalfVec m₂_star = dualHalfVec m₂ := (S.O (j₀ + 1)).injective (hOm.symm.trans heq)
          apply hm₂_ne
          ext i
          have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h1
          simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
          exact (Int.cast_injective (by linarith : (m₂_star i : ℝ) = (m₂ i : ℝ))).symm
        have hd_m2 := hd_le (m₁, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂_mem⟩, hne_vec⟩)
        have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * d) :=
          Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
        have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
        nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : ((s.erase m₂_star).card : ℝ) ≤ 8 := by
        have h1 : (s.erase m₂_star).card ≤ s.card := Finset.card_erase_le
        rw [hs_card] at h1; exact_mod_cast h1
      nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * d)]
    · push Not at hex
      have hterm : ∀ m₂ ∈ s,
          -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        intro m₂ hm₂
        have hd_m2 := hd_le (m₁, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂⟩, hex m₂ hm₂⟩)
        have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * d) :=
          Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
        have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
        nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hs_card, nsmul_eq_mul] at hsum
      norm_num at hsum ⊢; linarith
  set ε_e := gap / 128
  have hε_e : 0 < ε_e := by positivity
  set δ₀ := (Real.pi ^ 2 * d) / (|Real.log ε_e| + 1)
  refine ⟨gap / 16, by positivity, δ₀, by positivity, fun δ hδ0 hδlt c => ?_⟩
  have hexp_le : Real.exp (-(Real.pi ^ 2 / δ) * d) ≤ ε_e := by
    have hlt : δ < (Real.pi ^ 2 * d) / (|Real.log ε_e| + 1) := hδlt
    rw [lt_div_iff₀ (by positivity)] at hlt
    have h1 : |Real.log ε_e| + 1 ≤ (Real.pi ^ 2 / δ) * d := by
      have : (Real.pi ^ 2 / δ) * d = (Real.pi ^ 2 * d) / δ := by ring
      rw [this, le_div_iff₀ hδ0]; linarith
    have := Real.exp_le_exp.mpr (show -(Real.pi ^ 2 / δ) * d ≤ Real.log ε_e by linarith [neg_le_abs (Real.log ε_e)])
    rwa [Real.exp_log hε_e] at this
  rw [hs_card, ← Finset.add_sum_erase _ _ hm₁_star]
  have hsum_other := Finset.sum_le_sum (s := s.erase m₁_star) fun m₁ hm₁ => hother_row m₁ (Finset.mem_erase.mp hm₁).2 δ hδ0 c
  rw [Finset.sum_const, Finset.card_erase_of_mem hm₁_star, hs_card, nsmul_eq_mul] at hsum_other
  have hstar := hrow_star δ hδ0 c
  norm_num at hsum_other hstar hexp_le ⊢
  dsimp [ε_e] at hexp_le
  linarith only [hsum_other, hstar, hexp_le]

/-- If step `(j₀, j₀ + 1)` does NOT satisfy the alternating cube-shell condition,
then `1 + gramHalf S 3 δ c j₀ (j₀ + 1) ≥ η > 0` UNIFORMLY in `c ∈ ℝ³` for all sufficiently small `δ > 0`! -/
theorem one_add_gramHalf_pos_of_not_alternating_cube (S : FCCStack) (j₀ : ℤ)
    (hnot : ¬ (∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
      S.O j₀ (dualHalfVec m₁) = S.O (j₀ + 1) (dualHalfVec m₂) ∧
      Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (S.b (j₀ + 1) - S.b j₀)) = -1)) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ c : EuclideanSpace ℝ (Fin 3), η ≤ 1 + gramHalf S 3 δ c j₀ (j₀ + 1) := by
  obtain ⟨η, hη, δ₀, hδ₀, h⟩ := one_add_gramHalf_pos_aux S j₀ (shellHalf 3) shellHalf_three_card hnot
  exact ⟨η, hη, δ₀, hδ₀, fun δ hδ hδlt c => by
    rw [gramHalf_eq_sum S 3 hδ c j₀ (j₀ + 1)]
    exact h δ hδ hδlt c⟩

/-! ### Exact shift invariance of `shellWaveHalf` and `gramHalf` under vertical periodicity -/

/-- An orthogonal map preserving the FCC lattice `D₃` preserves its dual cube shell `{±1/2}³`. -/
private lemma ortho_preserves_D3_preserves_shellHalf3
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hQ : ∀ v : Fin 3 → ℤ, v ∈ D3 → ∃ w : Fin 3 → ℤ, w ∈ D3 ∧ Q.symm (toEuclid3 v) = toEuclid3 w)
    {m : Fin 3 → ℤ} (hm : m ∈ shellHalf 3) :
    ∃ m' : Fin 3 → ℤ, m' ∈ shellHalf 3 ∧ Q (dualHalfVec m) = dualHalfVec m' := by
  set w := Q (dualHalfVec m)
  have hw_norm : ‖w‖ ^ 2 = 3 / 4 := by
    dsimp [w]; rw [Q.norm_map, dualHalfVec_norm_sq, (mem_shellHalf_iff 3 m).mp hm]; norm_num
  have hinner_int : ∀ v : Fin 3 → ℤ, v ∈ D3 → ∃ k : ℤ, @inner ℝ _ _ w (toEuclid3 v) = (k : ℝ) := by
    intro v hv
    rcases hQ v hv with ⟨u, hu, hQu⟩
    have heq : @inner ℝ _ _ w (toEuclid3 v) = @inner ℝ _ _ (dualHalfVec m) (toEuclid3 u) := by
      dsimp [w]; rw [← hQu, Q.inner_map_eq_flip]
    rw [heq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, dualHalfVec, toEuclid3, WithLp.ofLp_toLp]
    rcases hu with ⟨s, hs⟩
    refine ⟨u 0 * m 0 + u 1 * m 1 + u 2 * m 2 + s, ?_⟩
    have hsr : (u 0 : ℝ) + (u 1 : ℝ) + (u 2 : ℝ) = (s : ℝ) + (s : ℝ) := by exact_mod_cast hs
    push_cast; linarith
  -- Evaluate on the 6 shortest `D₃` vectors `e_i ± e_j` to show `2 w_i ∈ ℤ`!
  have hpair_int : ∀ (i j : Fin 3), i ≠ j →
      (∃ k : ℤ, w i + w j = (k : ℝ)) ∧ (∃ k : ℤ, w i - w j = (k : ℝ)) := by
    intro i j hij
    let vp : Fin 3 → ℤ := fun t => if t = i then 1 else if t = j then 1 else 0
    let vm : Fin 3 → ℤ := fun t => if t = i then 1 else if t = j then -1 else 0
    have hvp : vp ∈ D3 := by
      simp only [D3, Set.mem_ofPred_eq, vp]
      fin_cases i <;> fin_cases j <;> simp_all
    have hvm : vm ∈ D3 := by
      simp only [D3, Set.mem_ofPred_eq, vm]
      fin_cases i <;> fin_cases j <;> simp_all
    rcases hinner_int vp hvp with ⟨kp, hkp⟩
    rcases hinner_int vm hvm with ⟨km, hkm⟩
    have h1 : @inner ℝ _ _ w (toEuclid3 vp) = w i + w j := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, toEuclid3, WithLp.ofLp_toLp, vp]
      fin_cases i <;> fin_cases j <;> simp_all <;> ring
    have h2 : @inner ℝ _ _ w (toEuclid3 vm) = w i - w j := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, toEuclid3, WithLp.ofLp_toLp, vm]
      fin_cases i <;> fin_cases j <;> simp_all <;> ring
    exact ⟨⟨kp, h1.symm.trans hkp⟩, ⟨km, h2.symm.trans hkm⟩⟩
  have h2w_int : ∀ i : Fin 3, ∃ z : ℤ, 2 * w i = (z : ℝ) := by
    intro i
    have hj : ∃ j : Fin 3, i ≠ j := by fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    rcases hj with ⟨j, hij⟩
    rcases hpair_int i j hij with ⟨⟨kp, hkp⟩, ⟨km, hkm⟩⟩
    exact ⟨kp + km, by push_cast; linarith⟩
  choose z hz using h2w_int
  have hz_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 3 := by
    have h4 : (2 * w 0) ^ 2 + (2 * w 1) ^ 2 + (2 * w 2) ^ 2 = 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hw_norm
      simp only [Real.norm_eq_abs, sq_abs] at hw_norm
      linarith
    have h4z : ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 : ℤ) : ℝ) = (3 : ℤ) := by
      push_cast; rw [← hz 0, ← hz 1, ← hz 2]; exact h4
    exact Int.cast_injective h4z
  have hz_odd : ∀ i : Fin 3, z i = 1 ∨ z i = -1 := by
    intro i
    have hsq1 : z i ^ 2 = 1 := by
      have h0 : 0 ≤ z 0 ^ 2 := sq_nonneg _
      have h1 : 0 ≤ z 1 ^ 2 := sq_nonneg _
      have h2 : 0 ≤ z 2 ^ 2 := sq_nonneg _
      have hne0 : ∀ k : Fin 3, z k ^ 2 ≠ 0 := by
        intro k hk
        have hsum2 : ∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 3 := by
          intro a b hab
          have ha : -1 ≤ a ∧ a ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          have hb : -1 ≤ b ∧ b ≤ 1 := ⟨by nlinarith, by nlinarith⟩
          have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
          have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
          rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> norm_num at hab
        fin_cases k
        · change z 0 ^ 2 = 0 at hk; exact hsum2 (z 1) (z 2) (by linarith)
        · change z 1 ^ 2 = 0 at hk; exact hsum2 (z 0) (z 2) (by linarith)
        · change z 2 ^ 2 = 0 at hk; exact hsum2 (z 0) (z 1) (by linarith)
      have hge1 : ∀ k : Fin 3, 1 ≤ z k ^ 2 := fun k => by
        have := hne0 k; have := sq_nonneg (z k); omega
      have hg0 := hge1 0; have hg1 := hge1 1; have hg2 := hge1 2
      fin_cases i
      · change z 0 ^ 2 = 1; linarith
      · change z 1 ^ 2 = 1; linarith
      · change z 2 ^ 2 = 1; linarith
    have : (z i - 1) * (z i + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> omega
  let m' : Fin 3 → ℤ := fun i => if z i = 1 then 0 else -1
  have hm'_eq : ∀ i : Fin 3, 2 * m' i + 1 = z i := by
    intro i; dsimp [m']; rcases hz_odd i with h | h <;> simp [h]
  refine ⟨m', (mem_shellHalf_iff 3 m').mpr ?_, ?_⟩
  · unfold fourNormHalf
    have hnat : ∀ i : Fin 3, (2 * m' i + 1).natAbs ^ 2 = 1 := by
      intro i; rw [hm'_eq i]; rcases hz_odd i with h | h <;> simp [h]
    rw [hnat 0, hnat 1, hnat 2]
  · ext i
    change w i = (m' i : ℝ) + 1 / 2
    have h1 := hm'_eq i
    have h2 : (2 * (m' i : ℝ) + 1) = (z i : ℝ) := by exact_mod_cast h1
    linarith [hz i]

/-- Under a vertical period `(m₀, v₀)`, `shellWaveHalf S 3 (j + m₀) x = shellWaveHalf S 3 j (x - v₀)` identically! -/
lemma shellWaveHalf_periodic_step (S : FCCStack) (m₀ : ℕ) (v₀ : EuclideanSpace ℝ (Fin 3))
    (hlayer : ∀ j : ℤ, S.layerSet (j + m₀) = (fun x => x + embedLayer v₀ (m₀ : ℝ)) '' S.layerSet j)
    (j : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    shellWaveHalf S 3 (j + m₀) x = shellWaveHalf S 3 j (x - v₀) := by
  -- Extract horizontal lattice equality `O_{j+m₀} D₃ + b_{j+m₀} = O_j D₃ + b_j + v₀`
  have hhoriz : ∀ v : Fin 3 → ℤ, v ∈ D3 → ∃ w : Fin 3 → ℤ, w ∈ D3 ∧
      S.O (j + m₀) (toEuclid3 v) + S.b (j + m₀) = S.O j (toEuclid3 w) + S.b j + v₀ := by
    intro v hv
    have hmem : embedLayer (S.O (j + m₀) (toEuclid3 v) + S.b (j + m₀)) (S.z (j + m₀)) ∈ S.layerSet (j + m₀) :=
      ⟨v, hv, rfl⟩
    rw [hlayer j] at hmem
    rcases hmem with ⟨p, ⟨w, hw, rfl⟩, heq⟩
    refine ⟨w, hw, ?_⟩
    ext i
    have hi := congr_arg (fun q : EuclideanSpace ℝ (Fin 4) => q i.castSucc) heq
    simp only [PiLp.add_apply, embedLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc (α := fun _ => ℝ)] at hi
    simp only [PiLp.add_apply]
    exact hi.symm
  have hhoriz_rev : ∀ w : Fin 3 → ℤ, w ∈ D3 → ∃ v : Fin 3 → ℤ, v ∈ D3 ∧
      S.O (j + m₀) (toEuclid3 v) + S.b (j + m₀) = S.O j (toEuclid3 w) + S.b j + v₀ := by
    intro w hw
    have hmem : embedLayer (S.O j (toEuclid3 w) + S.b j) (S.z j) + embedLayer v₀ (m₀ : ℝ) ∈ S.layerSet (j + m₀) := by
      rw [hlayer j]; exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rcases hmem with ⟨v, hv, heq⟩
    refine ⟨v, hv, ?_⟩
    ext i
    have hi := congr_arg (fun q : EuclideanSpace ℝ (Fin 4) => q i.castSucc) heq
    simp only [PiLp.add_apply, embedLayer, WithLp.ofLp_toLp, Fin.snoc_castSucc (α := fun _ => ℝ)] at hi
    simp only [PiLp.add_apply]
    exact hi.symm
  -- At `v = 0 ∈ D3`: `b_{j+m₀} - b_j - v₀ = O_j (toEuclid3 w₀)` for some `w₀ ∈ D3`!
  have h0D3 : (0 : Fin 3 → ℤ) ∈ D3 := by simp [D3]
  rcases hhoriz 0 h0D3 with ⟨w₀, hw₀, hb_eq⟩
  have hb_shift : S.b (j + m₀) - S.b j - v₀ = S.O j (toEuclid3 w₀) := by
    have h0 : toEuclid3 (0 : Fin 3 → ℤ) = 0 := by ext i; simp [toEuclid3]
    rw [h0, map_zero, zero_add] at hb_eq
    have : S.b (j + m₀) - S.b j - v₀ = (S.O j (toEuclid3 w₀) + S.b j + v₀) - S.b j - v₀ := by rw [hb_eq]
    rw [this]; abel
  let Q := (S.O (j + m₀)).trans (S.O j).symm
  have hQ_D3 : ∀ u : Fin 3 → ℤ, u ∈ D3 → ∃ v : Fin 3 → ℤ, v ∈ D3 ∧ Q.symm (toEuclid3 u) = toEuclid3 v := by
    intro u hu
    have huw : u + w₀ ∈ D3 := by
      rcases hu with ⟨s1, hs1⟩; rcases hw₀ with ⟨s2, hs2⟩
      exact ⟨s1 + s2, by simp only [Pi.add_apply]; omega⟩
    rcases hhoriz_rev (u + w₀) huw with ⟨v, hv, hveq⟩
    refine ⟨v, hv, ?_⟩
    have hlin : toEuclid3 (u + w₀) = toEuclid3 u + toEuclid3 w₀ := by ext i; simp [toEuclid3]
    have h1 : S.O (j + m₀) (toEuclid3 v) = S.O j (toEuclid3 u) := by
      rw [hlin, map_add] at hveq
      have h2 := congr_arg (fun y => y - S.b (j + m₀)) hveq
      have h3 : S.O (j + m₀) (toEuclid3 v) + S.b (j + m₀) - S.b (j + m₀) = S.O (j + m₀) (toEuclid3 v) := by abel
      rw [h3] at h2
      have h4 : S.O j (toEuclid3 u) + S.O j (toEuclid3 w₀) + S.b j + v₀ - S.b (j + m₀) =
          S.O j (toEuclid3 u) + (S.O j (toEuclid3 w₀) - (S.b (j + m₀) - S.b j - v₀)) := by abel
      rw [h4, hb_shift, sub_self, add_zero] at h2
      exact h2
    have hsym : Q.symm (toEuclid3 u) = (S.O (j + m₀)).symm (S.O j (toEuclid3 u)) := rfl
    rw [hsym, ← h1, LinearIsometryEquiv.symm_apply_apply]
  -- So `Q` bijects `shellHalf 3` onto `shellHalf 3`, i.e., `S.O (j+m₀) (dualHalfVec m) = S.O j (dualHalfVec (σ m))`!
  have hmap : ∀ m ∈ shellHalf 3, ∃ m' ∈ shellHalf 3, S.O (j + m₀) (dualHalfVec m) = S.O j (dualHalfVec m') := by
    intro m hm
    rcases ortho_preserves_D3_preserves_shellHalf3 Q hQ_D3 hm with ⟨m', hm', hQm⟩
    refine ⟨m', hm', ?_⟩
    have h1 := congr_arg (S.O j) hQm
    simpa [Q] using h1
  choose σ hσ_mem hσ_eq using hmap
  have hσ_inj : ∀ m₁ (hm₁ : m₁ ∈ shellHalf 3) m₂ (hm₂ : m₂ ∈ shellHalf 3),
      σ m₁ hm₁ = σ m₂ hm₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : S.O (j + m₀) (dualHalfVec m₁) = S.O (j + m₀) (dualHalfVec m₂) := by
      rw [hσ_eq m₁ hm₁, hσ_eq m₂ hm₂, heq]
    have h2 : dualHalfVec m₁ = dualHalfVec m₂ := (S.O (j + m₀)).injective h1
    ext i
    have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) => y i) h2
    simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
    exact Int.cast_injective (by linarith : (m₁ i : ℝ) = (m₂ i : ℝ))
  -- Also `σ` is surjective onto `shellHalf 3` (injective endomap of finite set!)
  have hσ_surj : ∀ m' ∈ shellHalf 3, ∃ (m : Fin 3 → ℤ) (hm : m ∈ shellHalf 3), σ m hm = m' := by
    let f : { m // m ∈ shellHalf 3 } → { m // m ∈ shellHalf 3 } := fun x => ⟨σ x.1 x.2, hσ_mem x.1 x.2⟩
    have hfinj : Function.Injective f := fun x y h =>
      Subtype.ext (hσ_inj x.1 x.2 y.1 y.2 (congr_arg Subtype.val h))
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    intro m' hm'
    rcases hfsurj ⟨m', hm'⟩ with ⟨⟨m, hm⟩, hfm⟩
    exact ⟨m, hm, congr_arg Subtype.val hfm⟩
  -- Compare cosines term-by-term!
  unfold shellWaveHalf
  congr 1
  refine Finset.sum_bij (fun m hm => σ m hm) (fun m hm => hσ_mem m hm) hσ_inj hσ_surj fun m hm => ?_
  rw [hσ_eq m hm]
  have hdiff : (x - S.b (j + m₀)) - ((x - v₀) - S.b j) = -(S.b (j + m₀) - S.b j - v₀) := by abel
  have hinner_diff : @inner ℝ _ _ (S.O j (dualHalfVec (σ m hm))) (x - S.b (j + m₀)) =
      @inner ℝ _ _ (S.O j (dualHalfVec (σ m hm))) ((x - v₀) - S.b j) -
        @inner ℝ _ _ (dualHalfVec (σ m hm)) (toEuclid3 w₀) := by
    have h1 : x - S.b (j + m₀) = ((x - v₀) - S.b j) - S.O j (toEuclid3 w₀) := by rw [← hb_shift]; abel
    rw [h1, inner_sub_right, (S.O j).inner_map_map]
  rw [hinner_diff, mul_sub]
  -- `⟨dualHalfVec m', toEuclid3 w₀⟩ ∈ ℤ` since `w₀ ∈ D3`!
  have hint_k : ∃ k : ℤ, @inner ℝ _ _ (dualHalfVec (σ m hm)) (toEuclid3 w₀) = (k : ℝ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial, dualHalfVec, toEuclid3, WithLp.ofLp_toLp]
    rcases hw₀ with ⟨s, hs⟩
    refine ⟨w₀ 0 * σ m hm 0 + w₀ 1 * σ m hm 1 + w₀ 2 * σ m hm 2 + s, ?_⟩
    have hsr : (w₀ 0 : ℝ) + (w₀ 1 : ℝ) + (w₀ 2 : ℝ) = (s : ℝ) + (s : ℝ) := by exact_mod_cast hs
    push_cast; linarith
  rcases hint_k with ⟨k, hk⟩
  rw [hk, show 2 * Real.pi * (k : ℝ) = (k : ℝ) * (2 * Real.pi) by ring]
  exact Real.cos_sub_int_mul_two_pi _ k

lemma gramHalf_periodic_shift (S : FCCStack) (m₀ : ℕ) (v₀ : EuclideanSpace ℝ (Fin 3))
    (hlayer : ∀ j : ℤ, S.layerSet (j + m₀) = (fun x => x + embedLayer v₀ (m₀ : ℝ)) '' S.layerSet j)
    {δ : ℝ} (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ) :
    gramHalf S 3 δ c (j + k * m₀) (j + k * m₀ + 1) =
      gramHalf S 3 δ (c - (k : ℝ) • v₀) j (j + 1) := by
  have hwave : ∀ (t : ℤ) (i : ℤ) (x : EuclideanSpace ℝ (Fin 3)),
      shellWaveHalf S 3 (i + t * m₀) x = shellWaveHalf S 3 i (x - (t : ℝ) • v₀) := by
    intro t
    induction t using Int.induction_on with
    | zero => intro i x; simp
    | succ n ih =>
      intro i x
      have hcast : i + ((n + 1 : ℤ)) * (m₀ : ℤ) = (i + (n : ℤ) * (m₀ : ℤ)) + (m₀ : ℤ) := by ring
      rw [hcast, shellWaveHalf_periodic_step S m₀ v₀ hlayer, ih]
      congr 1; push_cast; rw [add_smul, one_smul]; abel
    | pred n ih =>
      intro i x
      have hcast : i + (-(n : ℤ) - 1) * (m₀ : ℤ) + (m₀ : ℤ) = i + (-(n : ℤ)) * (m₀ : ℤ) := by ring
      have hstep := shellWaveHalf_periodic_step S m₀ v₀ hlayer (i + (-(n : ℤ) - 1) * (m₀ : ℤ)) (x + v₀)
      rw [hcast, add_sub_cancel_right] at hstep
      rw [← hstep, ih]
      congr 1; push_cast; rw [sub_smul, one_smul]; abel
  unfold gramHalf
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  have h1 := hwave k j (c - u)
  have h2 := hwave k (j + 1) (c - u)
  have hidx : j + k * (m₀ : ℤ) + 1 = (j + 1) + k * (m₀ : ℤ) := by ring
  rw [hidx, h1, h2]
  have hsub : c - u - (k : ℝ) • v₀ = (c - (k : ℝ) • v₀) - u := by abel
  rw [hsub]

/-! ### Section 5 `M`-block lower bound with vertical & horizontal excess (`a ≥ 1.3`) -/

/-- Exact `M`-block `D₄` reference energy sum (with diagonal included). -/
noncomputable def steepD4Block (a : ℝ) (M : ℕ) : ℝ :=
  (M : ℝ) * F_fcc a 0 +
    2 * ∑ n ∈ Finset.Ico 1 M, ((M - n : ℕ) : ℝ) *
      (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n

/-- Linearized gap term in the `M`-block lower bound (average over `j` tends to `0`). -/
noncomputable def steepGapLinear (S : FCCStack) (a : ℝ) (M : ℕ) (j : ℤ) : ℝ :=
  2 * ∑ n ∈ Finset.Ico 1 M,
    (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) *
      ∑ r ∈ Finset.range (M - n), ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))

/-- Nonnegative vertical-gap strict excess in the `M`-block lower bound. -/
noncomputable def steepVertExcess (S : FCCStack) (a θ : ℝ) (M : ℕ) (j : ℤ) : ℝ :=
  2 * θ * F_fcc a hShift *
    ∑ r ∈ Finset.range (M - 1),
      (vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r)))

lemma steepVertExcess_nonneg (S : FCCStack) {a θ : ℝ} (ha : 13 / 10 ≤ a) (hθ : 0 ≤ θ) (M : ℕ) (j : ℤ) :
    0 ≤ steepVertExcess S a θ M j := by
  unfold steepVertExcess
  refine mul_nonneg (mul_nonneg (by linarith) (F_fcc_hShift_pos ha).le) (Finset.sum_nonneg fun r _ => ?_)
  have hs : 0 ≤ S.z (j + r + 1) - S.z (j + r) := sub_nonneg.mpr (S.z_strictMono (by omega)).le
  linarith [vertT_le_vertV ha le_rfl hs]

/-- Choose a tiny `θ ∈ (0, 1/2)` leaving a strictly positive excess coefficient `c_exc > 0`. -/
lemma exists_steep_theta {a : ℝ} (ha : 13 / 10 ≤ a) :
    ∃ θ c_exc : ℝ, 0 < θ ∧ θ < 1 / 2 ∧ 0 < c_exc ∧
      (1 - θ) * (steepGamma a * steepL a) -
        steepK a * steepU a *
          ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) = c_exc := by
  have hpos := steep_excess_pos ha
  set A := steepGamma a * steepL a
  set B := steepK a * steepU a *
    ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
  have hA : 0 < A := mul_pos (steepGamma_pos a) (steepL_pos ha)
  set θ := min (1 / 4) ((A - B) / (2 * A))
  have hθ0 : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hθhalf : θ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθA : θ * A ≤ (A - B) / 2 := by
    have h1 := min_le_right (1 / 4 : ℝ) ((A - B) / (2 * A))
    have h2 := mul_le_mul_of_nonneg_right h1 hA.le
    have h3 : (A - B) / (2 * A) * A = (A - B) / 2 := by field_simp [hA.ne']
    linarith [h2, h3]
  refine ⟨θ, (1 - θ) * A - B, hθ0, hθhalf, by linarith, rfl⟩

/-- Elementary diagonal + off-diagonal-by-distance decomposition of an `M × M` sum. -/
private lemma block_double_sum_decomp (M : ℕ) (E : ℕ → ℕ → ℝ) :
    (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, E r s) =
    (∑ r ∈ Finset.range M, E r r) +
      ∑ n ∈ Finset.Ico 1 M, ∑ r ∈ Finset.range (M - n), (E r (r + n) + E (r + n) r) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hinner : ∑ r ∈ Finset.range M, ∑ s ∈ Finset.range (M + 1), E r s =
        (∑ r ∈ Finset.range M, ∑ s ∈ Finset.range M, E r s) + ∑ r ∈ Finset.range M, E r M := by
      simp_rw [Finset.sum_range_succ, Finset.sum_add_distrib]
    rw [hinner, ih, Finset.sum_range_succ (fun r => E r r)]
    cases M with
    | zero => simp
    | succ m =>
      have hM1 : 1 ≤ m + 1 := Nat.succ_pos m
      rw [Finset.sum_Ico_succ_top hM1]
      have htop : ∑ r ∈ Finset.range (m + 1 + 1 - (m + 1)), (E r (r + (m + 1)) + E (r + (m + 1)) r) =
          E 0 (m + 1) + E (m + 1) 0 := by
        have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
        rw [hsub, Finset.sum_range_one, zero_add]
      have hbody : ∑ n ∈ Finset.Ico 1 (m + 1), ∑ r ∈ Finset.range (m + 1 + 1 - n), (E r (r + n) + E (r + n) r) =
          (∑ n ∈ Finset.Ico 1 (m + 1), ∑ r ∈ Finset.range (m + 1 - n), (E r (r + n) + E (r + n) r)) +
          ∑ n ∈ Finset.Ico 1 (m + 1), (E (m + 1 - n) (m + 1) + E (m + 1) (m + 1 - n)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Ico] at hn
        have hsub : m + 1 + 1 - n = (m + 1 - n) + 1 := by omega
        have hadd : m + 1 - n + n = m + 1 := by omega
        rw [hsub, Finset.sum_range_succ, hadd]
      have hbij : ∑ n ∈ Finset.Ico 1 (m + 1), (E (m + 1 - n) (m + 1) + E (m + 1) (m + 1 - n)) +
            (E 0 (m + 1) + E (m + 1) 0) =
          (∑ r ∈ Finset.range (m + 1), E r (m + 1)) + ∑ s ∈ Finset.range (m + 1), E (m + 1) s := by
        rw [← Finset.sum_add_distrib]
        have hpeel : ∑ r ∈ Finset.range (m + 1), (E r (m + 1) + E (m + 1) r) =
            (E 0 (m + 1) + E (m + 1) 0) +
              ∑ r ∈ Finset.Ico 1 (m + 1), (E r (m + 1) + E (m + 1) r) := by
          have hunion : Finset.range (m + 1) = insert 0 (Finset.Ico 1 (m + 1)) := by
            ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
          rw [hunion, Finset.sum_insert (by simp)]
        rw [hpeel]
        have hrev : ∑ n ∈ Finset.Ico 1 (m + 1), (E (m + 1 - n) (m + 1) + E (m + 1) (m + 1 - n)) =
            ∑ r ∈ Finset.Ico 1 (m + 1), (E r (m + 1) + E (m + 1) r) := by
          refine Finset.sum_bij (fun n _ => m + 1 - n) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Ico] at hn ⊢; omega
          · intro n1 h1 n2 h2 heq; rw [Finset.mem_Ico] at h1 h2; omega
          · intro r hr; rw [Finset.mem_Ico] at hr
            exact ⟨m + 1 - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hrev]; ring
      rw [htop, hbody]; linarith only [hbij]

/-- Finite-sum `Tendsto` helper for real-valued functions. -/
private lemma tendsto_finset_sum_aux {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- **Core Section 5 `M`-Block Pointwise Lower Bound (`a ≥ 1.3`):**
For any `M ≥ 2`, span cutoff `H > 0`, `ε > 0`, and `θ, c_exc` from `exists_steep_theta`, for all sufficiently small `δ > 0`,
and EVERY `S, j, c` with `S.z (j + M - 1) - S.z j ≤ H`, `blockSmoothedEnergy S a M δ c j` dominates
`steepD4Block + steepGapLinear + steepVertExcess + 2 c_exc vertV(1) ∑_{r < M-1} (1 + gramHalf) - O_a(1) - ε`. -/
theorem steep_block_pointwise {a θ c_exc : ℝ} (ha : 13 / 10 ≤ a)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hc_exc : 0 < c_exc)
    (hθ_eq : (1 - θ) * (steepGamma a * steepL a) -
      steepK a * steepU a *
        ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1)) = c_exc)
    {M : ℕ} (hM : 2 ≤ M) {H ε : ℝ} (hH : 0 < H) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (S : FCCStack) (j : ℤ) (c : EuclideanSpace ℝ (Fin 3)),
        S.z (j + M - 1) - S.z j ≤ H →
        steepD4Block a M + steepGapLinear S a M j + steepVertExcess S a θ M j +
          2 * c_exc * vertV a 1 * ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) -
          2 * steepK a * steepU a *
            (∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))) *
            vertV a 1 -
          ε ≤
        blockSmoothedEnergy S a M δ c j := by
  have ha0 : 0 < a := by linarith
  have hsh3_ne : (shellHalf 3).Nonempty := Finset.card_pos.mp (by rw [shellHalf_three_card]; omega)
  set tailSum := ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
  have htail_nn : 0 ≤ tailSum := tsum_nonneg fun _ => by positivity
  have hF0_pos : 0 < F_fcc a 0 := F_fcc_zero_pos ha
  have hFh_pos : 0 < F_fcc a hShift := F_fcc_hShift_pos ha
  have hGL_pos : 0 < steepGamma a * steepL a := mul_pos (steepGamma_pos a) (steepL_pos ha)
  have hK_pos : 0 < steepK a := steepK_pos ha
  have hU_pos : 0 < steepU a := steepU_pos ha
  have hKU_pos : 0 < steepK a * steepU a := mul_pos hK_pos hU_pos
  -- Uniform finite Lipschitz constant `K_lin` for all `η`-errors in the `M × M` block!
  set K_lin : ℝ := (M : ℝ) * F_fcc a 0 +
    2 * (M : ℝ) ^ 2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
    4 * (M : ℝ) * (steepGamma a * steepL a) +
    4 * (M : ℝ) ^ 2 * (steepK a * steepU a) * (1 + tailSum) * (M : ℝ) + 1
  have hK_lin : 0 < K_lin := by dsimp [K_lin]; positivity
  set η := min 1 (ε / K_lin)
  have hη : 0 < η := lt_min one_pos (div_pos hε hK_lin)
  have hηK : K_lin * η ≤ ε := by
    have h1 := min_le_right (1 : ℝ) (ε / K_lin)
    have h2 := mul_le_mul_of_nonneg_left h1 hK_lin.le
    rwa [mul_div_cancel₀ _ hK_lin.ne'] at h2
  obtain ⟨δ₁, hδ₁, havg1⟩ := layerAvgOne_approx hη
  obtain ⟨δ₂, hδ₂, havgφ⟩ := layerAvgPhiHalf_approx hsh3_ne hη
  obtain ⟨δ₃, hδ₃, hdiag⟩ := gramHalf_diag_approx hsh3_ne hη
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun δ hδ0 hδlt S j c hspan => ?_⟩
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδ2 : δ < δ₂ := lt_of_lt_of_le hδlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ3 : δ < δ₃ := lt_of_lt_of_le hδlt (le_trans (min_le_right _ _) (min_le_right _ _))
  let E (r s : ℕ) : ℝ :=
    2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
      gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
        Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
          F_fcc a ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))
  have hsum_g : ∀ k : ℤ, Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
      gauss3D δ (S.O k (toEuclid3 v.1) + S.b k - c)) := by
    intro k
    have hZ : Summable (fun v : Fin 3 → ℤ => gauss3D δ (S.O k (toEuclid3 v) + S.b k - c)) := by
      have hrew : ∀ v : Fin 3 → ℤ, gauss3D δ (S.O k (toEuclid3 v) + S.b k - c) =
          (δ / Real.pi) ^ ((3 : ℝ) / 2) * ∏ i : Fin 3, Real.exp (-δ * ((v i : ℝ) - ((S.O k).symm (c - S.b k)) i) ^ 2) := by
        intro v; unfold gauss3D
        have hn : ‖S.O k (toEuclid3 v) + S.b k - c‖ ^ 2 = ‖toEuclid3 v - (S.O k).symm (c - S.b k)‖ ^ 2 := by
          have h1 : S.O k (toEuclid3 v) + S.b k - c = S.O k (toEuclid3 v - (S.O k).symm (c - S.b k)) := by
            simp [map_sub]; abel
          rw [h1, (S.O k).norm_map]
        rw [hn, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
        congr 1; refine Finset.prod_congr rfl fun i _ => by simp [toEuclid3]
      simp_rw [hrew]
      exact (summable_fin3_prod (f := fun i n => Real.exp (-δ * ((n : ℝ) - ((S.O k).symm (c - S.b k)) i) ^ 2))
        fun i => (summable_exp_neg_int_sq_shift hδ0 (((S.O k).symm (c - S.b k)) i)).congr fun _ => by
          simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]).mul_left _
    exact hZ.subtype (· ∈ D3)
  have hsum_E : ∀ r s : ℕ, Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
      gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
        Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
          F_fcc a ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))) := by
    intro r s
    refine ((hsum_g (j + r)).mul_right (F_fcc a 0)).of_nonneg_of_le
      (fun v => mul_nonneg (mul_nonneg (gauss3D_nonneg hδ0 _) (Real.exp_nonneg _)) (tsum_nonneg fun _ => Real.exp_nonneg _))
      fun v => by
        have hF := F_fcc_le_zero ha0 ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))
        have he : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (S.z (j + r) - S.z (j + s))])
        have h1 : Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2) *
            F_fcc a ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s))) ≤ F_fcc a 0 :=
          le_trans (mul_le_mul_of_nonneg_left hF (Real.exp_nonneg _)) (mul_le_of_le_one_left hF0_pos.le he)
        have := mul_le_mul_of_nonneg_left h1 (gauss3D_nonneg hδ0 (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c))
        linarith
  have hsum_phi : ∀ r s : ℕ, Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
      gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
        phiShellHalf 3 ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))) := by
    intro r s
    refine (hsum_g (j + r)).of_norm_bounded fun v => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ0 _), phiShellHalf_three_eq]
    exact mul_le_of_le_one_right (gauss3D_nonneg hδ0 _) (abs_phi_fcc_le_one _)
  have havg_bound : ∀ (r s : ℕ) (A B : ℝ),
      (∀ y : EuclideanSpace ℝ (Fin 3),
        A + B * phi_fcc y ≤ F_fcc a y * Real.exp (-a * (S.z (j + r) - S.z (j + s)) ^ 2)) →
      A * layerAvgOne S δ c (j + r) + B * layerAvgPhiHalf S 3 δ c (j + r) (j + s) ≤ E r s := by
    intro r s A B hpt
    have hts1 : A * layerAvgOne S δ c (j + r) =
        2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
          gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) * A := by
      rw [layerAvgOne_eq, tsum_mul_right]; ring
    have hts2 : B * layerAvgPhiHalf S 3 δ c (j + r) (j + s) =
        2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
          gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
            (B * phiShellHalf 3 ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))) := by
      unfold layerAvgPhiHalf
      have hrew : (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
          gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
            (B * phiShellHalf 3 ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s))))) =
          fun v => B * (gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
            phiShellHalf 3 ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))) := by
        ext v; ring
      rw [hrew, tsum_mul_left]; ring
    rw [hts1, hts2, ← mul_add]
    have hs1 : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
        gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) * A) := (hsum_g (j + r)).mul_right A
    have hs2 : Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
        gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
          (B * phiShellHalf 3 ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s))))) :=
      ((hsum_phi r s).mul_left B).congr fun v => by ring
    rw [← hs1.tsum_add hs2]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    refine (hs1.add hs2).tsum_le_tsum (fun v => ?_) (hsum_E r s)
    rw [phiShellHalf_three_eq]
    have h1 := hpt ((S.O (j + s)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + s)))
    have h2 := mul_le_mul_of_nonneg_left h1 (gauss3D_nonneg hδ0 (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c))
    linarith
  -- Helper: `F_fcc a (toEuclid3 v) = F_fcc a 0` for `v ∈ D3`
  have hF_D3 : ∀ v : Fin 3 → ℤ, v ∈ D3 → F_fcc a (toEuclid3 v) = F_fcc a 0 := by
    intro v hv
    unfold F_fcc
    let eSub : { n : Fin 3 → ℤ // n ∈ D3 } ≃ { n : Fin 3 → ℤ // n ∈ D3 } :=
      { toFun := fun w => ⟨v - w.1, by
          rcases hv with ⟨s1, hs1⟩; rcases w.2 with ⟨s2, hs2⟩
          exact ⟨s1 - s2, by simp only [Pi.sub_apply]; omega⟩⟩
        invFun := fun w => ⟨v - w.1, by
          rcases hv with ⟨s1, hs1⟩; rcases w.2 with ⟨s2, hs2⟩
          exact ⟨s1 - s2, by simp only [Pi.sub_apply]; omega⟩⟩
        left_inv := fun w => Subtype.ext (by ext i; simp)
        right_inv := fun w => Subtype.ext (by ext i; simp) }
    rw [← eSub.tsum_eq]
    refine tsum_congr fun w => ?_
    congr 2; dsimp [eSub]
    have h1 : toEuclid3 v - toEuclid3 (v - w.1) = toEuclid3 w.1 := by ext i; simp [toEuclid3]
    rw [h1, zero_sub, norm_neg]
  -- Helper: `A * layerAvgOne ≥ A - |A| * η` and `B * layerAvgPhiHalf ≥ B * gramHalf - |B| * η`
  have hrep1 : ∀ (k : ℤ) (A : ℝ), A - |A| * η ≤ A * layerAvgOne S δ c k := by
    intro k A
    have h1 := havg1 δ hδ0 hδ1 S c k
    have h2 : |A * (layerAvgOne S δ c k - 1)| ≤ |A| * η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg A)
    linarith only [(abs_le.mp h2).1]
  have hrepφ : ∀ (k₁ k₂ : ℤ) (B : ℝ), B * gramHalf S 3 δ c k₁ k₂ - |B| * η ≤ B * layerAvgPhiHalf S 3 δ c k₁ k₂ := by
    intro k₁ k₂ B
    have h1 := havgφ δ hδ0 hδ2 S c k₁ k₂
    have h2 : |B * (layerAvgPhiHalf S 3 δ c k₁ k₂ - gramHalf S 3 δ c k₁ k₂)| ≤ |B| * η := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg B)
    linarith only [(abs_le.mp h2).1]
  -- Step 1: Diagonal `E r r = F_fcc a 0 * layerAvgOne S δ c (j + r) ≥ F_fcc a 0 - F_fcc a 0 * η`
  have hE_diag : ∀ r ∈ Finset.range M, F_fcc a 0 - F_fcc a 0 * η ≤ E r r := by
    intro r _
    have hEq : E r r = F_fcc a 0 * layerAvgOne S δ c (j + r) := by
      dsimp only [E]
      have h1 : ∀ v : { n : Fin 3 → ℤ // n ∈ D3 },
          gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) *
            Real.exp (-a * (S.z (j + r) - S.z (j + r)) ^ 2) *
            F_fcc a ((S.O (j + r)).symm (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - S.b (j + r))) =
          gauss3D δ (S.O (j + r) (toEuclid3 v.1) + S.b (j + r) - c) * F_fcc a 0 := by
        intro v
        rw [sub_self, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one,
          add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply, hF_D3 v.1 v.2]
      simp_rw [h1]
      rw [layerAvgOne_eq, tsum_mul_right]; ring
    rw [hEq]
    have h := hrep1 (j + r) (F_fcc a 0)
    rwa [abs_of_pos hF0_pos] at h
  -- Step 2: Uniform bound on `|vertT a n Δ|` for `1 ≤ n < M`, `r < M - n`
  have hgap_H : ∀ (n : ℕ), 1 ≤ n → n < M → ∀ r ∈ Finset.range (M - n),
      0 ≤ S.z (j + r + n) - S.z (j + r) ∧ S.z (j + r + n) - S.z (j + r) ≤ H := by
    intro n hn1 hnM r hr
    rw [Finset.mem_range] at hr
    have h1 : S.z (j + r) ≤ S.z (j + r + n) := S.z_strictMono.monotone (by omega)
    have h2 : S.z j ≤ S.z (j + r) := S.z_strictMono.monotone (by omega)
    have h3 : S.z (j + r + n) ≤ S.z (j + M - 1) := S.z_strictMono.monotone (by omega)
    exact ⟨by linarith only [h1], by linarith only [h2, h3, hspan]⟩
  have hT_abs : ∀ (n : ℕ), 1 ≤ n → n < M → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ H →
      |vertT a n Δ| ≤ 1 + 2 * a * (M : ℝ) * ((M : ℝ) + H) := by
    intro n hn1 hnM Δ hΔ0 hΔH
    unfold vertT vertV
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have he1 : Real.exp (-a * (n : ℝ) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg (n : ℝ)])
    have habs : |1 + 2 * a * (n : ℝ) * ((n : ℝ) - Δ)| ≤ 1 + 2 * a * (M : ℝ) * ((M : ℝ) + H) := by
      have hnM' : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM.le
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : |(n : ℝ) - Δ| ≤ (M : ℝ) + H := by
        rw [abs_le]; constructor <;> linarith only [hn0, hnM', hΔ0, hΔH]
      have h2 : |2 * a * (n : ℝ) * ((n : ℝ) - Δ)| ≤ 2 * a * (M : ℝ) * ((M : ℝ) + H) := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * a * (n : ℝ))]
        exact mul_le_mul (by nlinarith only [ha0, hnM']) h1 (abs_nonneg _) (by positivity)
      exact (abs_add_le 1 _).trans (by rw [abs_of_pos zero_lt_one]; linarith only [h2])
    exact (mul_le_mul he1 habs (abs_nonneg _) zero_le_one).trans (by linarith only [habs])
  -- Step 3: Step `n = 1` bound for `E r (r + 1) + E (r + 1) r`!
  have hE_step1 : ∀ r ∈ Finset.range (M - 1),
      2 * F_fcc a hShift * vertT a 1 (S.z (j + r + 1) - S.z (j + r)) +
      2 * θ * F_fcc a hShift * (vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r))) +
      2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 * (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) -
      (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a)) * η ≤
      E r (r + 1) + E (r + 1) r := by
    intro r hr
    set Δ := S.z (j + r + 1) - S.z (j + r)
    have hΔ : 0 ≤ Δ ∧ Δ ≤ H := by simpa [Δ] using hgap_H 1 le_rfl (by omega) r hr
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 3),
        (F_fcc a hShift * vertT a 1 Δ + θ * F_fcc a hShift * (vertV a Δ - vertT a 1 Δ) +
          (1 - θ) * steepGamma a * steepL a * vertV a 1) +
        ((1 - θ) * steepGamma a * steepL a * vertV a 1) * phi_fcc y ≤
        F_fcc a y * vertV a Δ := by
      intro y
      have h1 := steep_vert_one ha hΔ.1 y
      have h2 := mul_le_mul_of_nonneg_right (F_fcc_hShift_le ha y) (Real.exp_nonneg (-a * Δ ^ 2))
      have h1m := mul_le_mul_of_nonneg_left h1 (by linarith only [hθ1] : 0 ≤ 1 - θ)
      have h2m := mul_le_mul_of_nonneg_left h2 hθ0.le
      change _ ≤ F_fcc a y * Real.exp (-a * Δ ^ 2)
      unfold vertV at h1m ⊢
      linarith only [h1m, h2m]
    have hidx : j + ((r + 1 : ℕ) : ℤ) = j + (r : ℤ) + 1 := by push_cast; ring
    have hsq1 : (S.z (j + r) - S.z (j + (r + 1 : ℕ))) ^ 2 = Δ ^ 2 := by rw [hidx]; dsimp [Δ]; ring
    have hsq2 : (S.z (j + (r + 1 : ℕ)) - S.z (j + r)) ^ 2 = Δ ^ 2 := by rw [hidx]
    set A := F_fcc a hShift * vertT a 1 Δ + θ * F_fcc a hShift * (vertV a Δ - vertT a 1 Δ) +
      (1 - θ) * steepGamma a * steepL a * vertV a 1
    set B := (1 - θ) * steepGamma a * steepL a * vertV a 1
    have h1 := havg_bound r (r + 1) A B (fun y => by rw [hsq1]; exact hpt y)
    have h2 := havg_bound (r + 1) r A B (fun y => by rw [hsq2]; exact hpt y)
    rw [hidx] at h1 h2
    have hsym : gramHalf S 3 δ c (j + r + 1) (j + r) = gramHalf S 3 δ c (j + r) (j + r + 1) :=
      gramHalf_symm S 3 δ c (j + r + 1) (j + r)
    have hr1a := hrep1 (j + r) A
    have hr1b := hrep1 (j + r + 1) A
    have hrφa := hrepφ (j + r) (j + r + 1) B
    have hrφb := hrepφ (j + r + 1) (j + r) B
    rw [hsym] at hrφb
    have hB_pos : 0 ≤ B :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith only [hθ1]) (steepGamma_pos a).le) (steepL_pos ha).le)
        (Real.exp_nonneg _)
    have hB_le : |B| ≤ steepGamma a * steepL a := by
      rw [abs_of_nonneg hB_pos]; dsimp [B]
      have hv1 : vertV a 1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha0])
      have h1m : (1 - θ) * steepGamma a * steepL a ≤ steepGamma a * steepL a := by
        nlinarith only [hθ0, hGL_pos]
      exact (mul_le_mul_of_nonneg_right h1m (Real.exp_nonneg _)).trans (mul_le_of_le_one_right hGL_pos.le hv1)
    have hA_le : |A| ≤ F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + steepGamma a * steepL a := by
      have hT1 := hT_abs 1 le_rfl (by omega) Δ hΔ.1 hΔ.2
      have hV1 : |vertV a Δ| ≤ 1 := by
        unfold vertV
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg Δ])
      have hA_rew : A = F_fcc a hShift * ((1 - θ) * vertT a 1 Δ + θ * vertV a Δ) + B := by dsimp [A, B]; ring
      rw [hA_rew]
      have hcomb : |(1 - θ) * vertT a 1 Δ + θ * vertV a Δ| ≤ 2 + 2 * a * (M : ℝ) * ((M : ℝ) + H) := by
        have h1' : (1 - θ) * |vertT a 1 Δ| ≤ 1 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) :=
          mul_le_mul (by linarith only [hθ0]) hT1 (abs_nonneg _) zero_le_one
        have h2' : θ * |vertV a Δ| ≤ 1 * 1 := mul_le_mul hθ1.le hV1 (abs_nonneg _) zero_le_one
        calc |(1 - θ) * vertT a 1 Δ + θ * vertV a Δ|
            ≤ |(1 - θ) * vertT a 1 Δ| + |θ * vertV a Δ| := abs_add_le _ _
          _ = (1 - θ) * |vertT a 1 Δ| + θ * |vertV a Δ| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [hθ1]), abs_of_pos hθ0]
          _ ≤ 1 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 1 * 1 := add_le_add h1' h2'
          _ = 2 + 2 * a * (M : ℝ) * ((M : ℝ) + H) := by ring
      calc |F_fcc a hShift * ((1 - θ) * vertT a 1 Δ + θ * vertV a Δ) + B|
          ≤ |F_fcc a hShift * ((1 - θ) * vertT a 1 Δ + θ * vertV a Δ)| + |B| := abs_add_le _ _
        _ = F_fcc a hShift * |(1 - θ) * vertT a 1 Δ + θ * vertV a Δ| + |B| := by rw [abs_mul, abs_of_pos hFh_pos]
        _ ≤ F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + steepGamma a * steepL a :=
            add_le_add (mul_le_mul_of_nonneg_left hcomb hFh_pos.le) hB_le
    have hAB_err : 2 * (|A| + |B|) * η ≤ (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a)) * η :=
      mul_le_mul_of_nonneg_right (by linarith only [hA_le, hB_le]) hη.le
    have hsum_AB : 2 * A + 2 * B * gramHalf S 3 δ c (j + r) (j + r + 1) - 2 * (|A| + |B|) * η ≤
        E r (r + 1) + E (r + 1) r := by
      linarith only [h1, h2, hr1a, hr1b, hrφa, hrφb]
    have hLHS_id :
        2 * A + 2 * B * gramHalf S 3 δ c (j + r) (j + r + 1) =
        2 * F_fcc a hShift * vertT a 1 Δ +
          2 * θ * F_fcc a hShift * (vertV a Δ - vertT a 1 Δ) +
          2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 * (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
      dsimp only [A, B]; ring
    linarith only [hsum_AB, hLHS_id, hAB_err]
  -- Step 4: Even `n ≥ 2` bound for `E r (r + n) + E (r + n) r`!
  have hE_even : ∀ n ∈ Finset.Ico 1 M, Even n → ∀ r ∈ Finset.range (M - n),
      2 * F_fcc a 0 * vertT a n (S.z (j + r + n) - S.z (j + r)) -
      2 * steepK a * steepU a * vertV a n * (1 - gramHalf S 3 δ c (j + r) (j + r + n)) -
      (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a * vertV a n) * η ≤
      E r (r + n) + E (r + n) r := by
    intro n hn heven r hr
    rw [Finset.mem_Ico] at hn
    have hn2 : 2 ≤ n := by rcases heven with ⟨k, rfl⟩; omega
    set Δ := S.z (j + r + n) - S.z (j + r)
    have hΔ := hgap_H n hn.1 hn.2 r hr
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 3),
        (F_fcc a 0 * vertT a n Δ - steepK a * steepU a * vertV a n) +
        (steepK a * steepU a * vertV a n) * phi_fcc y ≤
        F_fcc a y * vertV a Δ := by
      intro y; have h := steep_vert_ge_two ha hn2 hΔ.1 y; linarith only [h]
    have hidx : j + ((r + n : ℕ) : ℤ) = j + (r : ℤ) + (n : ℤ) := by push_cast; ring
    have hsq1 : (S.z (j + r) - S.z (j + (r + n : ℕ))) ^ 2 = Δ ^ 2 := by rw [hidx]; dsimp [Δ]; ring
    have hsq2 : (S.z (j + (r + n : ℕ)) - S.z (j + r)) ^ 2 = Δ ^ 2 := by rw [hidx]
    set A := F_fcc a 0 * vertT a n Δ - steepK a * steepU a * vertV a n
    set B := steepK a * steepU a * vertV a n
    have h1 := havg_bound r (r + n) A B (fun y => by rw [hsq1]; exact hpt y)
    have h2 := havg_bound (r + n) r A B (fun y => by rw [hsq2]; exact hpt y)
    rw [hidx] at h1 h2
    have hsym := gramHalf_symm S 3 δ c (j + r + n) (j + r)
    have hr1a := hrep1 (j + r) A
    have hr1b := hrep1 (j + r + n) A
    have hrφa := hrepφ (j + r) (j + r + n) B
    have hrφb := hrepφ (j + r + n) (j + r) B
    rw [hsym] at hrφb
    have hB_nn : 0 ≤ B := mul_nonneg hKU_pos.le (Real.exp_nonneg _)
    have hT_b := hT_abs n hn.1 hn.2 Δ hΔ.1 hΔ.2
    have hA_le : |A| ≤ F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + B := by
      calc |F_fcc a 0 * vertT a n Δ - B|
          ≤ |F_fcc a 0 * vertT a n Δ| + |B| := abs_sub _ _
        _ = F_fcc a 0 * |vertT a n Δ| + B := by rw [abs_mul, abs_of_pos hF0_pos, abs_of_nonneg hB_nn]
        _ ≤ F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + B :=
            add_le_add (mul_le_mul_of_nonneg_left hT_b hF0_pos.le) le_rfl
    have hAB_err : 2 * (|A| + |B|) * η ≤ (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * B) * η := by
      rw [abs_of_nonneg hB_nn]; exact mul_le_mul_of_nonneg_right (by linarith only [hA_le]) hη.le
    have hsum_AB : 2 * A + 2 * B * gramHalf S 3 δ c (j + r) (j + r + n) - 2 * (|A| + |B|) * η ≤
        E r (r + n) + E (r + n) r := by
      linarith only [h1, h2, hr1a, hr1b, hrφa, hrφb]
    have hLHS_id :
        2 * A + 2 * B * gramHalf S 3 δ c (j + r) (j + r + n) =
        2 * F_fcc a 0 * vertT a n Δ -
          2 * steepK a * steepU a * vertV a n * (1 - gramHalf S 3 δ c (j + r) (j + r + n)) := by
      dsimp only [A, B]; ring
    linarith only [hsum_AB, hLHS_id, hAB_err]
  -- Step 5: Odd `n ≥ 3` bound for `E r (r + n) + E (r + n) r`!
  have hE_odd : ∀ n ∈ Finset.Ico 1 M, ¬ Even n → n ≠ 1 → ∀ r ∈ Finset.range (M - n),
      2 * F_fcc a hShift * vertT a n (S.z (j + r + n) - S.z (j + r)) -
      (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) * η ≤
      E r (r + n) + E (r + n) r := by
    intro n hn _ _ r hr
    rw [Finset.mem_Ico] at hn
    set Δ := S.z (j + r + n) - S.z (j + r)
    have hΔ := hgap_H n hn.1 hn.2 r hr
    have hpt : ∀ y : EuclideanSpace ℝ (Fin 3),
        F_fcc a hShift * vertT a n Δ + 0 * phi_fcc y ≤ F_fcc a y * vertV a Δ := by
      intro y; rw [zero_mul, add_zero]
      exact (mul_le_mul_of_nonneg_left (vertT_le_vertV ha hn.1 hΔ.1) hFh_pos.le).trans
        (mul_le_mul_of_nonneg_right (F_fcc_hShift_le ha y) (Real.exp_nonneg _))
    have hidx : j + ((r + n : ℕ) : ℤ) = j + (r : ℤ) + (n : ℤ) := by push_cast; ring
    have hsq1 : (S.z (j + r) - S.z (j + (r + n : ℕ))) ^ 2 = Δ ^ 2 := by rw [hidx]; dsimp [Δ]; ring
    have hsq2 : (S.z (j + (r + n : ℕ)) - S.z (j + r)) ^ 2 = Δ ^ 2 := by rw [hidx]
    set A := F_fcc a hShift * vertT a n Δ
    have h1 := havg_bound r (r + n) A 0 (fun y => by rw [hsq1]; exact hpt y)
    have h2 := havg_bound (r + n) r A 0 (fun y => by rw [hsq2]; exact hpt y)
    simp only [zero_mul, add_zero] at h1 h2
    rw [hidx] at h2
    have hr1a := hrep1 (j + r) A
    have hr1b := hrep1 (j + r + n) A
    have hA_le : |A| ≤ F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) := by
      dsimp [A]; rw [abs_mul, abs_of_pos hFh_pos]
      exact mul_le_mul_of_nonneg_left (hT_abs n hn.1 hn.2 Δ hΔ.1 hΔ.2) hFh_pos.le
    have hA_err : 2 * |A| * η ≤ (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) * η :=
      mul_le_mul_of_nonneg_right (by linarith only [hA_le]) hη.le
    linarith only [h1, h2, hr1a, hr1b, hA_err]
  -- Step 6: Split `blockSmoothedEnergy = ∑_{r < M} E r r + ∑_{n ∈ Ico 1 M} ∑_{r < M - n} (E r (r + n) + E (r + n) r)`!
  have hdecomp : blockSmoothedEnergy S a M δ c j =
      (∑ r ∈ Finset.range M, E r r) +
      ∑ n ∈ Finset.Ico 1 M, ∑ r ∈ Finset.range (M - n), (E r (r + n) + E (r + n) r) := by
    unfold blockSmoothedEnergy
    exact block_double_sum_decomp M E
  -- Step 7: Fejér bound on every even `n ∈ Ico 1 M`!
  have hfejer_even : ∀ n ∈ Finset.Ico 1 M, Even n →
      ∑ r ∈ Finset.range (M - n), (1 - gramHalf S 3 δ c (j + r) (j + r + n)) ≤
      (n : ℝ) ^ 2 * (∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) + 1 + (M : ℝ) * η) +
      (M : ℝ) * η := by
    intro n hn heven
    rw [Finset.mem_Ico] at hn
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hf := gramHalf_fejer_even_bound S 3 hδ0 c j (show 0 < M by omega) heven (by omega) hn.2
    have hmul := mul_le_mul_of_nonneg_left hf hMpos.le
    have hcancelL : (M : ℝ) * ((1 / (M : ℝ)) * ∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p) -
        (1 / (M : ℝ)) * ∑ p ∈ Finset.range (M - n), gramHalf S 3 δ c (j + p) (j + p + n)) =
        (∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p)) -
          ∑ p ∈ Finset.range (M - n), gramHalf S 3 δ c (j + p) (j + p + n) := by
      field_simp [hMpos.ne']
    have hcancelR : (M : ℝ) * ((n : ℝ) ^ 2 *
        ((1 / (M : ℝ)) * ∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p) +
         (1 / (M : ℝ)) * ∑ p ∈ Finset.range (M - 1), gramHalf S 3 δ c (j + p) (j + p + 1))) =
        (n : ℝ) ^ 2 * ((∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p)) +
          ∑ p ∈ Finset.range (M - 1), gramHalf S 3 δ c (j + p) (j + p + 1)) := by
      field_simp [hMpos.ne']
    rw [hcancelL, hcancelR] at hmul
    have hdiag_lo : (M : ℝ) - (M : ℝ) * η ≤ ∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p) := by
      have h1 : ∑ p ∈ Finset.range M, (1 - η) ≤ ∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p) :=
        Finset.sum_le_sum fun p _ => by linarith [(abs_le.mp (hdiag δ hδ0 hδ3 S c (j + p))).1]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1; linarith
    have hdiag_hi : ∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p) ≤ (M : ℝ) + (M : ℝ) * η := by
      have h1 : ∑ p ∈ Finset.range M, gramHalf S 3 δ c (j + p) (j + p) ≤ ∑ p ∈ Finset.range M, (1 + η) :=
        Finset.sum_le_sum fun p _ => by linarith [(abs_le.mp (hdiag δ hδ0 hδ3 S c (j + p))).2]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1; linarith
    have hLHS_rew : ∑ r ∈ Finset.range (M - n), (1 - gramHalf S 3 δ c (j + r) (j + r + n)) =
        ((M - n : ℕ) : ℝ) - ∑ r ∈ Finset.range (M - n), gramHalf S 3 δ c (j + r) (j + r + n) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hRHS_rew : ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) =
        ((M - 1 : ℕ) : ℝ) + ∑ r ∈ Finset.range (M - 1), gramHalf S 3 δ c (j + r) (j + r + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hMn_le : ((M - n : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M n
    have hM1_eq : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ M)
    rw [hLHS_rew, hRHS_rew]
    nlinarith only [hmul, hdiag_lo, hdiag_hi, hMn_le, hM1_eq, sq_nonneg (n : ℝ)]
  -- Step 8: Sum over even `n ∈ Ico 1 M`!
  have heven_sum_le :
      (∑ n ∈ (Finset.Ico 1 M).filter Even, (n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) ≤ tailSum := by
    let fE : ℕ → ℝ := fun k => ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
    let S_k : Finset ℕ := ((Finset.Ico 1 M).filter Even).image (fun n => n / 2 - 1)
    have hsum_eq : ∑ n ∈ (Finset.Ico 1 M).filter Even, (n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1)) =
        ∑ k ∈ S_k, fE k := by
      refine Finset.sum_bij (fun n _ => n / 2 - 1) (fun n hn => Finset.mem_image_of_mem _ hn) ?_ ?_ ?_
      · intro n1 h1 n2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2
        rcases h1.2 with ⟨k1, rfl⟩; rcases h2.2 with ⟨k2, rfl⟩; omega
      · intro k hk; rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩; exact ⟨n, hn, rfl⟩
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Ico] at hn
        rcases hn.2 with ⟨k, rfl⟩
        have hkn : 2 * ((k + k) / 2 - 1 + 1) = k + k := by omega
        dsimp [fE]; rw [hkn]
    rw [hsum_eq]
    exact (steepEvenTail_summable ha0).sum_le_tsum S_k (fun _ _ => by positivity)
  -- Step 9: Combine ALL terms and compare against `K_lin * η ≤ ε`!
  -- First note `∑ r < M - 1, (1 + gramHalf) + (M - 1) * η ≥ 0` so `0 ≤ ∑ r < M - 1, (1 + gramHalf) + M * η`!
  have hgram_sum_lb : -((M : ℝ) * η) ≤ ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
    have h1 : ∑ r ∈ Finset.range (M - 1), (-η) ≤
        ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) :=
      Finset.sum_le_sum fun r _ => one_add_gramHalf_ge_neg_eps hδ0 (hdiag δ hδ0 hδ3 S c (j + r)) (hdiag δ hδ0 hδ3 S c (j + r + 1))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
    have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
    nlinarith
  -- Assemble the `n ∈ Ico 1 M` sum!
  have h1_mem : 1 ∈ Finset.Ico 1 M := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hmain_vert :
      steepD4Block a M + steepGapLinear S a M j =
      (M : ℝ) * F_fcc a 0 +
      ∑ n ∈ Finset.Ico 1 M, ∑ r ∈ Finset.range (M - n),
        2 * (if Even n then F_fcc a 0 else F_fcc a hShift) * vertT a n (S.z (j + r + n) - S.z (j + r)) := by
    unfold steepD4Block steepGapLinear vertT
    rw [add_assoc, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hconst : ((M - n : ℕ) : ℝ) * (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n =
        ∑ _r ∈ Finset.range (M - n), (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    rw [hconst, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Lower bound each `n ∈ Ico 1 M`:
  have hper_n : ∀ n ∈ Finset.Ico 1 M,
      (∑ r ∈ Finset.range (M - n), 2 * (if Even n then F_fcc a 0 else F_fcc a hShift) * vertT a n (S.z (j + r + n) - S.z (j + r))) +
      (if n = 1 then
        steepVertExcess S a θ M j +
        2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 *
          ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) -
        ((M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a))) * η
      else if Even n then
        -(2 * steepK a * steepU a * vertV a 1 * ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) *
          ((∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1))) + 1 + (M : ℝ) * η)) -
        2 * steepK a * steepU a * vertV a n * ((M : ℝ) * η) -
        ((M : ℝ) * (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a * vertV a n)) * η
      else
        -((M : ℝ) * (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)))) * η) ≤
      ∑ r ∈ Finset.range (M - n), (E r (r + n) + E (r + n) r) := by
    intro n hn
    by_cases h1 : n = 1
    · subst h1
      simp only [Nat.not_even_one, ↓reduceIte, Nat.cast_one]
      have hsum := Finset.sum_le_sum fun r hr => hE_step1 r hr
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      have hpull1 : ∑ r ∈ Finset.range (M - 1),
            2 * θ * F_fcc a hShift * (vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r))) =
          steepVertExcess S a θ M j := by
        unfold steepVertExcess; rw [Finset.mul_sum]
      have hpull2 : ∑ r ∈ Finset.range (M - 1),
            2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 * (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) =
          2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 *
            ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
        rw [Finset.mul_sum]
      rw [hpull1, hpull2] at hsum
      have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      have hcoeff_nn : 0 ≤ (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a)) * η := by
        positivity
      have hmul_M := mul_le_mul_of_nonneg_right hM1 hcoeff_nn
      rw [← mul_assoc (M : ℝ)] at hmul_M
      linarith only [hsum, hmul_M]
    · simp only [h1, ↓reduceIte]
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        have hsum := Finset.sum_le_sum fun r hr => hE_even n hn hev r hr
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        have hpull : ∑ r ∈ Finset.range (M - n),
              2 * steepK a * steepU a * vertV a n * (1 - gramHalf S 3 δ c (j + r) (j + r + n)) =
            2 * steepK a * steepU a * vertV a n *
              ∑ r ∈ Finset.range (M - n), (1 - gramHalf S 3 δ c (j + r) (j + r + n)) := by
          rw [Finset.mul_sum]
        rw [hpull] at hsum
        have hf := hfejer_even n hn hev
        have hv_eq : vertV a n = vertV a 1 * Real.exp (-a * ((n : ℝ) ^ 2 - 1)) := by
          unfold vertV; rw [← Real.exp_add]; congr 1; ring
        have hv_nn : 0 ≤ vertV a n := Real.exp_nonneg _
        have h2KUv_nn : 0 ≤ 2 * steepK a * steepU a * vertV a n :=
          mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hK_pos.le) hU_pos.le) hv_nn
        have hf_mul := mul_le_mul_of_nonneg_left hf h2KUv_nn
        have hM_le : ((M - n : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M n
        have hcoeff_nn : 0 ≤ (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a * vertV a n) * η := by
          unfold vertV; positivity
        have hrew : 2 * steepK a * steepU a * vertV a n *
            ((n : ℝ) ^ 2 * ((∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1))) + 1 + (M : ℝ) * η) + (M : ℝ) * η) =
            2 * steepK a * steepU a * vertV a 1 * ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) *
              ((∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1))) + 1 + (M : ℝ) * η) +
            2 * steepK a * steepU a * vertV a n * ((M : ℝ) * η) := by
          rw [hv_eq]; ring
        rw [hrew] at hf_mul
        have hmul_M := mul_le_mul_of_nonneg_right hM_le hcoeff_nn
        rw [← mul_assoc (M : ℝ)] at hmul_M
        linarith only [hsum, hf_mul, hmul_M]
      · simp only [hev, ↓reduceIte]
        have hsum := Finset.sum_le_sum fun r hr => hE_odd n hn hev h1 r hr
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
        have hM_le : ((M - n : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M n
        have hcoeff_nn : 0 ≤ (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) * η := by positivity
        have hmul_M := mul_le_mul_of_nonneg_right hM_le hcoeff_nn
        rw [← mul_assoc (M : ℝ)] at hmul_M
        linarith only [hsum, hmul_M]
  -- Sum `hper_n` over `n ∈ Ico 1 M` and `hE_diag` over `r ∈ range M`!
  have hsum_diag := Finset.sum_le_sum hE_diag
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul, nsmul_eq_mul] at hsum_diag
  have hsum_off := Finset.sum_le_sum hper_n
  rw [Finset.sum_add_distrib] at hsum_off
  -- Split the extra term of `hsum_off` into `n = 1` + `Even n` + `Odd n ≥ 3`!
  set Gsum := ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1))
  have hGsum_nn : 0 ≤ Gsum + 1 + (M : ℝ) * η := by linarith only [hgram_sum_lb]
  have hextra_lb :
      steepVertExcess S a θ M j +
      2 * c_exc * vertV a 1 * Gsum -
      2 * steepK a * steepU a * tailSum * vertV a 1 -
      (K_lin - (M : ℝ) * F_fcc a 0) * η ≤
      ∑ n ∈ Finset.Ico 1 M,
        (if n = 1 then
          steepVertExcess S a θ M j + 2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 * Gsum -
            ((M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a))) * η
        else if Even n then
          -(2 * steepK a * steepU a * vertV a 1 * ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) *
            (Gsum + 1 + (M : ℝ) * η)) -
          2 * steepK a * steepU a * vertV a n * ((M : ℝ) * η) -
          ((M : ℝ) * (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a * vertV a n)) * η
        else
          -((M : ℝ) * (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)))) * η) := by
    rw [← Finset.add_sum_erase _ _ h1_mem]
    simp only [↓reduceIte]
    have hsplit_er : ∀ n ∈ (Finset.Ico 1 M).erase 1,
        (if n = 1 then
          steepVertExcess S a θ M j + 2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 * Gsum -
            ((M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a))) * η
        else if Even n then
          -(2 * steepK a * steepU a * vertV a 1 * ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) *
            (Gsum + 1 + (M : ℝ) * η)) -
          2 * steepK a * steepU a * vertV a n * ((M : ℝ) * η) -
          ((M : ℝ) * (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a * vertV a n)) * η
        else
          -((M : ℝ) * (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)))) * η) ≥
        (if Even n then
          -(2 * steepK a * steepU a * vertV a 1 * ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) *
            (Gsum + 1 + (M : ℝ) * η))
         else 0) -
        ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
          6 * steepK a * steepU a)) * η := by
      intro n hn
      have hn1 : n ≠ 1 := (Finset.mem_erase.mp hn).1
      simp only [hn1, ↓reduceIte]
      have hv_le1 : vertV a n ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha0, sq_nonneg (n : ℝ)])
      by_cases hev : Even n
      · simp only [hev, ↓reduceIte]
        have h1 : 2 * steepK a * steepU a * vertV a n * ((M : ℝ) * η) ≤ (M : ℝ) * (2 * steepK a * steepU a) * η := by
          have hle1 := mul_le_mul_of_nonneg_left hv_le1 (by positivity : 0 ≤ 2 * steepK a * steepU a)
          have hle2 := mul_le_mul_of_nonneg_right hle1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) M) hη.le)
          linarith only [hle2, show (2 * steepK a * steepU a * 1) * ((M : ℝ) * η) = (M : ℝ) * (2 * steepK a * steepU a) * η by ring]
        have h2 : (M : ℝ) * (2 * F_fcc a 0 * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a * vertV a n) * η ≤
            (M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a) * η := by
          apply mul_le_mul_of_nonneg_right _ hη.le
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
          have hA1 : 0 ≤ 2 * a * (M : ℝ) * ((M : ℝ) + H) := by positivity
          have hA2 : 4 * steepK a * steepU a * vertV a n ≤ 4 * steepK a * steepU a := by
            have := mul_le_mul_of_nonneg_left hv_le1 (by positivity : 0 ≤ 4 * steepK a * steepU a)
            linarith only [this]
          nlinarith only [hFh_pos, hF0_pos, hA1, hA2]
        have hadd_id : (M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * steepK a * steepU a) * η +
            (M : ℝ) * (2 * steepK a * steepU a) * η =
            (M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 6 * steepK a * steepU a) * η := by ring
        linarith only [h1, h2, hadd_id]
      · simp only [hev, ↓reduceIte]
        have h2 : (M : ℝ) * (2 * F_fcc a hShift * (1 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) * η ≤
            (M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 6 * steepK a * steepU a) * η := by
          apply mul_le_mul_of_nonneg_right _ hη.le
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg M)
          have hA1 : 0 ≤ 2 * a * (M : ℝ) * ((M : ℝ) + H) := by positivity
          nlinarith only [hFh_pos, hF0_pos, hKU_pos, hA1]
        linarith only [h2]
    have hsum_er := Finset.sum_le_sum hsplit_er
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum_er
    have her_filt : ∑ n ∈ (Finset.Ico 1 M).erase 1,
        (if Even n then
          -(2 * steepK a * steepU a * vertV a 1 * ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) *
            (Gsum + 1 + (M : ℝ) * η))
         else 0) =
        -(2 * steepK a * steepU a * vertV a 1 * (Gsum + 1 + (M : ℝ) * η)) *
          ∑ n ∈ (Finset.Ico 1 M).filter Even, ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) := by
      rw [← Finset.sum_filter]
      have hf_eq : ((Finset.Ico 1 M).erase 1).filter Even = (Finset.Ico 1 M).filter Even := by
        ext n; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hn⟩, hev⟩; exact ⟨hn, hev⟩
        · rintro ⟨hn, hev⟩; exact ⟨⟨by rintro rfl; exact Nat.not_even_one hev, hn⟩, hev⟩
      rw [hf_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [her_filt] at hsum_er
    have htail_mul : -(2 * steepK a * steepU a * vertV a 1 * (Gsum + 1 + (M : ℝ) * η)) * tailSum ≤
        -(2 * steepK a * steepU a * vertV a 1 * (Gsum + 1 + (M : ℝ) * η)) *
          ∑ n ∈ (Finset.Ico 1 M).filter Even, ((n : ℝ) ^ 2 * Real.exp (-a * ((n : ℝ) ^ 2 - 1))) := by
      have hcoef_nn : 0 ≤ 2 * steepK a * steepU a * vertV a 1 * (Gsum + 1 + (M : ℝ) * η) :=
        mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) hGsum_nn
      nlinarith only [hcoef_nn, heven_sum_le]
    have hcard_er : (((Finset.Ico 1 M).erase 1).card : ℝ) ≤ (M : ℝ) - 1 := by
      have h1 : ((Finset.Ico 1 M).erase 1).card ≤ M - 1 := by
        have h2 : (Finset.Ico 1 M).card = M - 1 := by simp
        exact le_trans Finset.card_erase_le (by omega)
      have h2 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by
        have := Nat.cast_sub (R := ℝ) (show 1 ≤ M by omega); simpa using this
      rw [← h2]; exact_mod_cast h1
    have hcard_le_M : (((Finset.Ico 1 M).erase 1).card : ℝ) ≤ (M : ℝ) - 1 := hcard_er
    have hv1_le1 : vertV a 1 ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [ha0])
    -- Collect all `η`-errors and verify they fit inside `(K_lin - M * F_fcc a 0) * η`!
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hη_tot :
        ((M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a))) * η +
        2 * steepK a * steepU a * vertV a 1 * tailSum * ((M : ℝ) * η) +
        (((Finset.Ico 1 M).erase 1).card : ℝ) *
          ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
            6 * steepK a * steepU a) * η) ≤
        (K_lin - (M : ℝ) * F_fcc a 0) * η := by
      have hcoeff :
          (M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a)) +
          2 * steepK a * steepU a * vertV a 1 * tailSum * (M : ℝ) +
          (((Finset.Ico 1 M).erase 1).card : ℝ) *
            ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
              6 * steepK a * steepU a)) ≤
          K_lin - (M : ℝ) * F_fcc a 0 := by
        dsimp only [K_lin]
        have h1 : (((Finset.Ico 1 M).erase 1).card : ℝ) *
            ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 6 * steepK a * steepU a)) ≤
            ((M : ℝ) - 1) * ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 6 * steepK a * steepU a)) :=
          mul_le_mul_of_nonneg_right hcard_le_M (by positivity)
        have h2 : 2 * steepK a * steepU a * vertV a 1 * tailSum * (M : ℝ) ≤ 2 * (M : ℝ) * (steepK a * steepU a) * tailSum := by
          have hle1 := mul_le_mul_of_nonneg_left hv1_le1 (by positivity : 0 ≤ 2 * steepK a * steepU a)
          have hle2 := mul_le_mul_of_nonneg_right hle1 (mul_nonneg htail_nn (Nat.cast_nonneg (α := ℝ) M))
          have hL : (2 * steepK a * steepU a * vertV a 1) * (tailSum * (M : ℝ)) =
              2 * steepK a * steepU a * vertV a 1 * tailSum * (M : ℝ) := by ring
          have hR : (2 * steepK a * steepU a * 1) * (tailSum * (M : ℝ)) =
              2 * (M : ℝ) * (steepK a * steepU a) * tailSum := by ring
          linarith only [hle2, hL, hR]
        have h3 : (M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) ≤
            (M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) := by
          have hA1 : 0 ≤ 2 + 2 * a * (M : ℝ) * ((M : ℝ) + H) := by positivity
          have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hF0_pos]) hA1) hM0
        have h4 : 6 * (M : ℝ) ^ 2 * (steepK a * steepU a) + 2 * (M : ℝ) * (steepK a * steepU a) * tailSum ≤
            4 * (M : ℝ) ^ 2 * (steepK a * steepU a) * (1 + tailSum) * (M : ℝ) := by
          have hMsq : 4 ≤ (M : ℝ) ^ 2 := by nlinarith only [hM2]
          have hM3 : 6 * (M : ℝ) ^ 2 ≤ 4 * (M : ℝ) ^ 3 := by nlinarith only [hM2, hMsq]
          have htailM : 2 * (M : ℝ) * tailSum ≤ 4 * (M : ℝ) ^ 3 * tailSum := by
            have : 2 * (M : ℝ) ≤ 4 * (M : ℝ) ^ 3 := by nlinarith only [hM2, hMsq]
            exact mul_le_mul_of_nonneg_right this htail_nn
          have hsum_ku : 6 * (M : ℝ) ^ 2 + 2 * (M : ℝ) * tailSum ≤ 4 * (M : ℝ) ^ 3 * (1 + tailSum) := by
            linarith only [hM3, htailM]
          have hmul_ku := mul_le_mul_of_nonneg_right hsum_ku hKU_pos.le
          have hL : (6 * (M : ℝ) ^ 2 + 2 * (M : ℝ) * tailSum) * (steepK a * steepU a) =
              6 * (M : ℝ) ^ 2 * (steepK a * steepU a) + 2 * (M : ℝ) * (steepK a * steepU a) * tailSum := by ring
          have hR : 4 * (M : ℝ) ^ 3 * (1 + tailSum) * (steepK a * steepU a) =
              4 * (M : ℝ) ^ 2 * (steepK a * steepU a) * (1 + tailSum) * (M : ℝ) := by ring
          linarith only [hmul_ku, hL, hR]
        have h6M : 0 ≤ (M : ℝ) * (6 * steepK a * steepU a) := by positivity
        have hM_expand :
            ((M : ℝ) - 1) * ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 6 * steepK a * steepU a)) +
            (M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) =
            2 * (M : ℝ) ^ 2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
              6 * (M : ℝ) ^ 2 * (steepK a * steepU a) - (M : ℝ) * (6 * steepK a * steepU a) := by ring
        have hsplit_first :
            (M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a)) =
            (M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H))) +
              4 * (M : ℝ) * (steepGamma a * steepL a) := by ring
        linarith only [h1, h2, h3, h4, h6M, hM_expand, hsplit_first]
      have hmul := mul_le_mul_of_nonneg_right hcoeff hη.le
      have hmul_id :
          ((M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a)) +
            2 * steepK a * steepU a * vertV a 1 * tailSum * (M : ℝ) +
            (((Finset.Ico 1 M).erase 1).card : ℝ) *
              ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
                6 * steepK a * steepU a))) * η =
          ((M : ℝ) * (2 * F_fcc a hShift * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) + 4 * (steepGamma a * steepL a))) * η +
            2 * steepK a * steepU a * vertV a 1 * tailSum * ((M : ℝ) * η) +
            (((Finset.Ico 1 M).erase 1).card : ℝ) *
              ((M : ℝ) * (2 * (F_fcc a 0 + F_fcc a hShift) * (2 + 2 * a * (M : ℝ) * ((M : ℝ) + H)) +
                6 * steepK a * steepU a) * η) := by ring
      linarith only [hmul, hmul_id]
    have hc_rew : 2 * (1 - θ) * steepGamma a * steepL a * vertV a 1 * Gsum -
        2 * steepK a * steepU a * vertV a 1 * tailSum * Gsum =
        2 * c_exc * vertV a 1 * Gsum := by
      rw [← hθ_eq]; ring
    have htail_exp :
        -(2 * steepK a * steepU a * vertV a 1 * (Gsum + 1 + (M : ℝ) * η)) * tailSum =
        -(2 * steepK a * steepU a * vertV a 1 * tailSum * Gsum) -
          2 * steepK a * steepU a * tailSum * vertV a 1 -
          2 * steepK a * steepU a * vertV a 1 * tailSum * ((M : ℝ) * η) := by ring
    linarith only [hsum_er, htail_mul, htail_exp, hη_tot, hc_rew]
  rw [hdecomp]
  have hdiag_id : (M : ℝ) * (F_fcc a 0 * η) + (K_lin - (M : ℝ) * F_fcc a 0) * η = K_lin * η := by ring
  linarith only [hmain_vert, hsum_diag, hsum_off, hextra_lb, hηK, hdiag_id]

/-! ### Asymptotics of `steepD4Block a M / M → 1 + d4GaussianEnergy a` and slice-volume weighted averages -/

/-- The `M`-block `D₄` reference average `steepD4Block a M / M` converges to `1 + d4GaussianEnergy a`. -/
lemma steepD4Block_div_tendsto {a : ℝ} (ha : 13 / 10 ≤ a) :
    Tendsto (fun M : ℕ => steepD4Block a M / (M : ℝ)) atTop (nhds (1 + d4GaussianEnergy a)) := by
  have ha0 : 0 < a := by linarith
  rw [one_add_d4GaussianEnergy_eq_layer_sum ha0]
  -- Split `∑'_{n : ℤ} = n=0 + 2 * ∑'_{n ≥ 1}`!
  let g : ℤ → ℝ := fun n => Real.exp (-a * (n : ℝ) ^ 2) * (if Even n then F_fcc a 0 else F_fcc a hShift)
  have hsum_g : Summable g := by
    have hZ := (summable_exp_neg_int_sq ha0).mul_right (F_fcc a 0)
    refine hZ.of_nonneg_of_le (fun n => by
      dsimp [g]; split_ifs <;> exact mul_nonneg (Real.exp_nonneg _) (by first | exact (F_fcc_zero_pos ha).le | exact (F_fcc_hShift_pos ha).le))
      fun n => by
        dsimp [g]; split_ifs
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (F_fcc_le_zero ha0 hShift) (Real.exp_nonneg _)
  have hg_even : ∀ n : ℤ, g (-n) = g n := by
    intro n; dsimp [g]; simp [even_neg]
  have htsum_split : ∑' n : ℤ, g n =
      F_fcc a 0 + 2 * ∑' k : ℕ, g ((k + 1 : ℕ) : ℤ) := by
    have h1 := tsum_of_nat_of_neg_add_one (f := g)
      (hsum_g.comp_injective Int.ofNat_injective)
      (hsum_g.comp_injective fun _ _ h => by omega)
    rw [h1]
    have h0 : ∑' n : ℕ, g (n : ℤ) = g 0 + ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) :=
      (hsum_g.comp_injective Int.ofNat_injective).tsum_eq_zero_add
    rw [h0]
    have hg0 : g 0 = F_fcc a 0 := by simp [g]
    have hneg : (∑' n : ℕ, g (-((n : ℤ) + 1))) = ∑' n : ℕ, g ((n + 1 : ℕ) : ℤ) :=
      tsum_congr fun n => by rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, hg_even]
    rw [hg0, hneg]; ring
  rw [htsum_split]
  have hsum_nat : Summable (fun k : ℕ => g ((k + 1 : ℕ) : ℤ)) :=
    (summable_nat_add_iff 1).mpr (hsum_g.comp_injective Int.ofNat_injective)
  -- Show `(1/M) ∑_{n ∈ Ico 1 M} (M - n) g(n) → ∑' k, g(k + 1)` by dominated convergence!
  have hlim_tail : Tendsto (fun M : ℕ =>
      ∑' k : ℕ, (if k + 1 < M then (1 - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) * g ((k + 1 : ℕ) : ℤ) else 0))
      atTop (nhds (∑' k : ℕ, g ((k + 1 : ℕ) : ℤ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum_nat (fun k => ?_) ?_
    · have h1 : Tendsto (fun M : ℕ => (1 - ((k + 1 : ℕ) : ℝ) / (M : ℝ)) * g ((k + 1 : ℕ) : ℤ))
          atTop (nhds ((1 - 0) * g ((k + 1 : ℕ) : ℤ))) :=
        (tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat _)).mul tendsto_const_nhds
      rw [sub_zero, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (k + 2)] with M hM
      have hlt : k + 1 < M := by omega
      simp only [hlt, ↓reduceIte]
    · filter_upwards [Filter.eventually_ge_atTop 1] with M hM
      intro k
      have hg_nn : 0 ≤ g ((k + 1 : ℕ) : ℤ) := by
        dsimp [g]; split_ifs <;> exact mul_nonneg (Real.exp_nonneg _)
          (by first | exact (F_fcc_zero_pos ha).le | exact (F_fcc_hShift_pos ha).le)
      split_ifs with hlt
      · have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
        have hle1 : ((k + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hlt.le)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) hg_nn)]
        nlinarith [div_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) hMpos.le]
      · rw [norm_zero]; exact hg_nn
  have hcomb := tendsto_const_nhds (x := F_fcc a 0) |>.add (hlim_tail.const_mul 2)
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold steepD4Block
  rw [add_div, mul_div_cancel_left₀ _ hMpos.ne', mul_div_assoc]
  congr 2
  rw [tsum_eq_sum (s := Finset.range (M - 1)) (fun k hk => by
    rw [Finset.mem_range] at hk; exact if_neg (by omega))]
  rw [Finset.sum_div]
  refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
  · intro _ _ _ _ h; omega
  · intro n hn; simp only [Finset.mem_Ico] at hn
    exact ⟨n - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    have hlt : k + 1 < M := by omega
    simp only [hlt, ↓reduceIte]
    have hsub : ((M - (k + 1) : ℕ) : ℝ) / (M : ℝ) = 1 - ((k + 1 : ℕ) : ℝ) / (M : ℝ) := by
      rw [Nat.cast_sub (by omega : k + 1 ≤ M), sub_div, div_self hMpos.ne']
    have hev_iff : Even (k + 1 : ℕ) ↔ Even ((k : ℤ) + 1) := by
      rw [← Int.even_natCast]; push_cast; rfl
    dsimp [g, vertV]
    rw [← hsub]
    by_cases he : Even (k + 1 : ℕ)
    · simp only [he, hev_iff.mp he, ↓reduceIte]; push_cast; ring
    · simp only [he, mt hev_iff.mpr he, ↓reduceIte]; push_cast; ring

/-- Helper: `2 * |S.ballPoints T| / ((π²/2) * (T - C)⁴) → 1` as `T → ∞` for any fixed shift `C`. -/
lemma two_mul_card_div_shifted_vol_tendsto (S : FCCStack) (C : ℝ) :
    Tendsto (fun T : ℝ =>
      (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - C) ^ 4))
      atTop (nhds 1) := by
  have hd := (main_theorem_density_proof S).2
  have hvol_eq : ∀ T : ℝ, 0 ≤ T →
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T) = (Real.pi ^ 2 / 2) * T ^ 4 :=
    fun T hT => volume_real_closedBall_fin4 hT
  have h1 : Tendsto (fun T : ℝ => (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T ^ 4))
      atTop (nhds 1) := by
    have hmul := hd.const_mul 2
    norm_num at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    rw [hvol_eq T (by linarith)]; ring
  have hratio : Tendsto (fun T : ℝ => (T / (T - C)) ^ 4) atTop (nhds 1) := by
    have hinv : Tendsto (fun T : ℝ => 1 - C / T) atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [sub_zero] at hinv
    have hrec : Tendsto (fun T : ℝ => (1 - C / T)⁻¹ ^ 4) atTop (nhds ((1 : ℝ)⁻¹ ^ 4)) :=
      (hinv.inv₀ one_ne_zero).pow 4
    norm_num at hrec
    refine hrec.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (|C| + 1))] with T hT
    have hT0 : T ≠ 0 := by linarith [le_max_left (1 : ℝ) (|C| + 1)]
    have hTC : T - C ≠ 0 := by linarith [le_max_right (1 : ℝ) (|C| + 1), le_abs_self C]
    field_simp [hT0, hTC]
  have hprod := h1.mul hratio
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (|C| + 1))] with T hT
  have hT0 : T ≠ 0 := by linarith [le_max_left (1 : ℝ) (|C| + 1)]
  have hTC : T - C ≠ 0 := by linarith [le_max_right (1 : ℝ) (|C| + 1), le_abs_self C]
  field_simp [hT0, hTC, Real.pi_ne_zero]

/-- Shifted slice-volume normalized gap average `(∑ sliceVol(T - C_sh) * (z(j+k) - z(j))) / V₀ → k`. -/
private lemma shifted_sliceVol_gap_tendsto (S : FCCStack) (C_sh : ℝ) (k : ℕ) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
        sliceVol (T - C_sh) (S.z j) * (S.z (j + k) - S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds (k : ℝ)) := by
  have hT₀_top : Tendsto (fun T : ℝ => T - C_sh) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-C_sh) tendsto_id).congr fun T => (sub_eq_add_neg T C_sh).symm
  have hlim_vol : Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 1) :=
    (sum_sliceVol_tendsto S).comp hT₀_top
  have hw := (weighted_gap_tendsto S k).comp hT₀_top
  have hmul := hw.mul hlim_vol
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (C_sh + max 2 (|S.z 0| + 2))] with T hT
  have hsum_pos : 0 < ∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j) := by
    have h0mem : (0 : ℤ) ∈ (S.activeLayers_finite (T - C_sh)).toFinset := by
      simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]; linarith [le_max_right (2 : ℝ) (|S.z 0| + 2)]
    have h0pos : 0 < sliceVol (T - C_sh) (S.z 0) := by
      unfold sliceVol
      have hsq : 0 < (T - C_sh) ^ 2 - (S.z 0) ^ 2 := by
        have : |S.z 0| < T - C_sh := by linarith [le_max_right (2 : ℝ) (|S.z 0| + 2)]
        rw [← sq_abs (S.z 0)]; nlinarith [abs_nonneg (S.z 0)]
      rw [max_eq_right hsq.le]; positivity
    exact lt_of_lt_of_le h0pos (Finset.single_le_sum (fun j _ => sliceVol_nonneg _ _) h0mem)
  simp only [Function.comp_apply]
  field_simp [hsum_pos.ne']

/-- Shifted slice-volume average of `steepGapLinear` tends to `0`. -/
private lemma steepGapLinear_sliceVol_tendsto_zero (S : FCCStack) (a : ℝ) (M : ℕ) (C_sh : ℝ) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
        sliceVol (T - C_sh) (S.z j) * steepGapLinear S a M j) /
      ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 0) := by
  have hT₀_top : Tendsto (fun T : ℝ => T - C_sh) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-C_sh) tendsto_id).congr fun T => (sub_eq_add_neg T C_sh).symm
  have hlim_vol : Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 1) :=
    (sum_sliceVol_tendsto S).comp hT₀_top
  have hlim_shift_gap : ∀ r n : ℕ, Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
        sliceVol (T - C_sh) (S.z j) * (S.z (j + r + n) - S.z (j + r))) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds (n : ℝ)) := by
    intro r n
    have hsub := (shifted_sliceVol_gap_tendsto S C_sh (r + n)).sub (shifted_sliceVol_gap_tendsto S C_sh r)
    rw [show ((r + n : ℕ) : ℝ) - (r : ℝ) = (n : ℝ) by push_cast; ring] at hsub
    refine hsub.congr' ?_
    filter_upwards with T
    rw [← sub_div, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    have hcast : j + ((r + n : ℕ) : ℤ) = j + (r : ℤ) + (n : ℤ) := by push_cast; ring
    rw [hcast]; ring
  have hterm : ∀ n ∈ Finset.Ico 1 M, ∀ r ∈ Finset.range (M - n),
      Tendsto (fun T : ℝ =>
        (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
          sliceVol (T - C_sh) (S.z j) * ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 0) := by
    intro n _ r _
    have h := (hlim_vol.const_mul (n : ℝ)).sub (hlim_shift_gap r n)
    simp only [mul_one, sub_self] at h
    refine h.congr' ?_
    filter_upwards with T
    rw [mul_div_assoc', ← sub_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => by ring
  have hsum_lim : Tendsto (fun T : ℝ =>
      2 * ∑ n ∈ Finset.Ico 1 M,
        (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) *
          ∑ r ∈ Finset.range (M - n),
            ((∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
              sliceVol (T - C_sh) (S.z j) * ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))) /
            ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4))) atTop (nhds 0) := by
    have h1 : Tendsto (fun T : ℝ =>
        ∑ n ∈ Finset.Ico 1 M,
          (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) *
            ∑ r ∈ Finset.range (M - n),
              ((∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
                sliceVol (T - C_sh) (S.z j) * ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))) /
              ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4))) atTop (nhds (∑ _n ∈ Finset.Ico 1 M, (0 : ℝ))) :=
      tendsto_finset_sum_aux _ fun n hn => by
        have hinner : Tendsto (fun T : ℝ =>
            ∑ r ∈ Finset.range (M - n),
              ((∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
                sliceVol (T - C_sh) (S.z j) * ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))) /
              ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4))) atTop (nhds (∑ _r ∈ Finset.range (M - n), (0 : ℝ))) :=
          tendsto_finset_sum_aux _ fun r hr => hterm n hn r hr
        simp only [Finset.sum_const_zero] at hinner
        have hcm := hinner.const_mul ((if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)))
        rwa [mul_zero] at hcm
    simp only [Finset.sum_const_zero] at h1
    have h2 := h1.const_mul 2
    rwa [mul_zero] at h2
  refine hsum_lim.congr' ?_
  filter_upwards with T
  simp only [← Finset.sum_div, mul_div_assoc', steepGapLinear]
  congr 1
  rw [Finset.mul_sum]
  trans (∑ n ∈ Finset.Ico 1 M, ∑ r ∈ Finset.range (M - n), ∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
      2 * ((if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ))) *
        (sliceVol (T - C_sh) (S.z j) * ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))))
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  · trans (∑ n ∈ Finset.Ico 1 M, ∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, ∑ r ∈ Finset.range (M - n),
        2 * ((if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ))) *
          (sliceVol (T - C_sh) (S.z j) * ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))))
    · refine Finset.sum_congr rfl fun n _ => Finset.sum_comm
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring

/-- **Section 5 Universal Gaussian Lower Bound (`a ≥ 1.3`):**
For every `S : FCCStack`, every `a ≥ 13/10`, and every `ε > 0`,
eventually `d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T`. -/
theorem steep_gaussian_lower_bound (S : FCCStack) {a : ℝ} (ha : 13 / 10 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T := by
  suffices hsmall : ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 →
      ∀ᶠ T : ℝ in atTop, d4GaussianEnergy a - ε' ≤ orderedGaussianEnergy S a T by
    filter_upwards [hsmall (min ε 1) (lt_min hε zero_lt_one) (min_le_right _ _)] with T hT
    linarith [min_le_left ε 1]
  clear hε ε
  intro ε hε hε1
  have ha0 : 0 < a := by linarith
  obtain ⟨θ, c_exc, hθ0, hθhalf, hc_exc, hθ_eq⟩ := exists_steep_theta ha
  have hθ1 : θ < 1 := by linarith
  set tailSum := ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
  have htail_nn : 0 ≤ tailSum := tsum_nonneg fun _ => by positivity
  set C_bdry : ℝ := 2 * steepK a * steepU a * tailSum * vertV a 1
  have hC_bdry_nn : 0 ≤ C_bdry := by
    dsimp only [C_bdry]; unfold vertV
    have := steepK_pos ha; have := steepU_pos ha; positivity
  -- Step 1: Choose `M ≥ 2` large enough that `steepD4Block a M / M ≥ 1 + d4GaussianEnergy a - ε / 6` and `C_bdry / M ≤ ε / 6`!
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp (steepD4Block_div_tendsto ha) (ε / 6) (by linarith))
  set M : ℕ := max (max M₁ 2) (Nat.ceil (6 * C_bdry / ε) + 1)
  have hM2 : 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD4_M : 1 + d4GaussianEnergy a - ε / 6 ≤ steepD4Block a M / (M : ℝ) := by
    have h1 := hM₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hCbdry_M : C_bdry / (M : ℝ) ≤ ε / 6 := by
    rw [div_le_iff₀ hMpos]
    have h1 : 6 * C_bdry / ε ≤ (M : ℝ) := by
      have := Nat.le_ceil (6 * C_bdry / ε)
      have h2 : (Nat.ceil (6 * C_bdry / ε) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
      linarith
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
  -- Step 2: Compute the constant `D_M` governing the `1/H` Markov loss on bad layers `A \ G`!
  set D_M : ℝ := (|steepD4Block a M| + C_bdry + ε +
      2 * ∑ n ∈ Finset.Ico 1 M,
        (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ) + 1
  have hD_M_pos : 0 < D_M := by
    have hsum_nn : 0 ≤ ∑ n ∈ Finset.Ico 1 M,
        (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ) :=
      Finset.sum_nonneg fun n _ => by
        have hF : 0 ≤ (if Even n then F_fcc a 0 else F_fcc a hShift) := by
          split_ifs <;> [exact (F_fcc_zero_pos ha).le; exact (F_fcc_hShift_pos ha).le]
        unfold vertV; positivity
    have hnum : 0 ≤ |steepD4Block a M| + C_bdry + ε +
        2 * ∑ n ∈ Finset.Ico 1 M,
          (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ) := by
      linarith [abs_nonneg (steepD4Block a M), hC_bdry_nn]
    dsimp [D_M]; have : 0 ≤ _ / (M : ℝ) := div_nonneg hnum hMpos.le; linarith
  -- Choose `H > M` large enough that `((M : ℝ) / H) * D_M ≤ ε / 6`!
  set H : ℝ := max ((M : ℝ) + 1) (6 * (M : ℝ) * D_M / ε + 1)
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hMarkov_err : ((M : ℝ) / H) * D_M ≤ ε / 6 := by
    have hH_ge : 6 * (M : ℝ) * D_M / ε ≤ H := le_trans (by linarith) (le_max_right _ _)
    rw [div_mul_eq_mul_div, div_le_iff₀ hH_pos]
    have := mul_le_mul_of_nonneg_left hH_ge hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
  -- Step 3: Choose `δ > 0` small enough for `steep_block_pointwise` (with `ε_pt = (M : ℝ) * (ε / 12)`) AND `gramHalf_diag_approx`!
  set ε_diag := ε / (12 * (2 * c_exc * vertV a 1 + 1))
  have hε_diag : 0 < ε_diag := div_pos hε (by unfold vertV; positivity)
  obtain ⟨δ_pt, hδ_pt, hpt_bound⟩ := steep_block_pointwise ha hθ0 hθ1 hc_exc hθ_eq hM2 hH_pos
    (show 0 < (M : ℝ) * (ε / 12) by positivity)
  have hsh3_ne : (shellHalf 3).Nonempty := Finset.card_pos.mp (by rw [shellHalf_three_card]; omega)
  obtain ⟨δ_dg, hδ_dg, hdg_bound⟩ := gramHalf_diag_approx hsh3_ne hε_diag
  set δ := min δ_pt δ_dg / 2
  have hδ0 : 0 < δ := div_pos (lt_min hδ_pt hδ_dg) zero_lt_two
  have hδ_lt_pt : δ < δ_pt := by dsimp [δ]; linarith [min_le_left δ_pt δ_dg]
  have hδ_lt_dg : δ < δ_dg := by dsimp [δ]; linarith [min_le_right δ_pt δ_dg]
  -- Step 4: Choose `ρ > 0` large enough that `(M : ℝ) * blockTailErr a δ ρ ≤ ε / 6`!
  obtain ⟨ρ₁, hρ₁⟩ := (Metric.tendsto_atTop.mp (blockTailErr_tendsto_zero ha0 hδ0) (ε / (6 * (M : ℝ))) (by positivity))
  set ρ : ℝ := max ρ₁ 1
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_err : (M : ℝ) * blockTailErr a δ ρ ≤ ε / 6 := by
    have h1 := hρ₁ ρ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : blockTailErr a δ ρ ≤ ε / (6 * (M : ℝ)) := le_trans (le_abs_self _) h1.le
    have := mul_le_mul_of_nonneg_left h2 hMpos.le
    have hrew : (M : ℝ) * (ε / (6 * (M : ℝ))) = ε / 6 := by field_simp [hMpos.ne']
    linarith
  -- Step 5: Define the `c`-independent lower bound `Φ(j)` and verify `Φ j ≤ blockSmoothedEnergy S a M δ c j` on `G`!
  let Φ : ℤ → ℝ := fun j =>
    steepD4Block a M + steepGapLinear S a M j - C_bdry - (M : ℝ) * (ε / 12) -
      2 * c_exc * vertV a 1 * ((M : ℝ) * ε_diag)
  have hΦ_valid : ∀ j : ℤ, S.z (j + M - 1) - S.z j ≤ H →
      ∀ c : EuclideanSpace ℝ (Fin 3), Φ j ≤ blockSmoothedEnergy S a M δ c j := by
    intro j hspan c
    have h1 := hpt_bound δ hδ0 hδ_lt_pt S j c hspan
    have h2 := steepVertExcess_nonneg S ha hθ0.le M j
    have h3 : -((M : ℝ) * ε_diag) ≤ ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
      have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.range (M - 1)) =>
        one_add_gramHalf_ge_neg_eps hδ0 (hdg_bound δ hδ0 hδ_lt_dg S c (j + r)) (hdg_bound δ hδ0 hδ_lt_dg S c (j + r + 1))
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
      have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 (by unfold vertV; positivity : 0 ≤ 2 * c_exc * vertV a 1)
    dsimp only [Φ, C_bdry]
    linarith
  -- Step 6: Pass to `T → ∞` via `block_bridge_lower_bound`, `sum_sliceVol_tendsto`, `shifted_sliceVol_gap_tendsto`, and `steepGapLinear_sliceVol_tendsto_zero`!
  set C_sh := 2 * ρ + H
  have hT₀_top : Tendsto (fun T : ℝ => T - C_sh) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-C_sh) tendsto_id).congr fun T => (sub_eq_add_neg T C_sh).symm
  have hlim_vol : Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 1) :=
    (sum_sliceVol_tendsto S).comp hT₀_top
  have hlim_card : Tendsto (fun T : ℝ =>
      (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 1) :=
    two_mul_card_div_shifted_vol_tendsto S C_sh
  have hev_lin : ∀ᶠ T : ℝ in atTop,
      |((∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset,
          sliceVol (T - C_sh) (S.z j) * steepGapLinear S a M j) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4))| ≤ (M : ℝ) * (ε / 24) := by
    have hev := Filter.eventually_atTop.mpr
      (Metric.tendsto_atTop.mp (steepGapLinear_sliceVol_tendsto_zero S a M C_sh) ((M : ℝ) * (ε / 24)) (by positivity))
    filter_upwards [hev] with T hT
    rw [Real.dist_eq, sub_zero] at hT; exact hT.le
  -- Now combine `hlim_vol`, `hlim_card`, `shifted_sliceVol_gap_tendsto (M - 1)`, and `hev_lin`!
  have hev_vol := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_vol (min (1 / 4) (ε / (24 * D_M))) (lt_min (by norm_num) (by positivity)))
  have hev_gapM := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp (shifted_sliceVol_gap_tendsto S C_sh (M - 1)) 1 zero_lt_one)
  have hev_card := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_card (min (1 / 4) (ε / (24 * (1 + d4GaussianEnergy a + 1))))
    (lt_min (by norm_num) (div_pos hε (by have : 0 ≤ d4GaussianEnergy a := tsum_nonneg fun _ => Real.exp_nonneg _; positivity))))
  filter_upwards [eventually_gt_atTop (C_sh + 2), hev_vol, hev_gapM, hev_card, hev_lin] with T hT hvol hgapM hcard hlin
  set T₀ := T - C_sh
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
  have hV₀_pos : 0 < (Real.pi ^ 2 / 2) * T₀ ^ 4 := by positivity
  rw [Real.dist_eq] at hvol hgapM hcard
  have hcard_pos_nat : 0 < (S.ballPoints T).ncard := by
    have h1 : (3 / 4 : ℝ) ≤ (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) := by
      linarith [(abs_lt.mp hcard).1, min_le_left (1 / 4 : ℝ) (ε / (24 * (1 + d4GaussianEnergy a + 1)))]
    have h2 : (3 / 4 : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4) ≤ 2 * ((S.ballPoints T).ncard : ℝ) :=
      (le_div_iff₀ hV₀_pos).mp h1
    have h3 : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ) := by linarith only [h2, hV₀_pos]
    exact_mod_cast h3
  have hbridge := block_bridge_lower_bound S ha0 (show 0 < M by omega) hH_pos hδ0 hρ0
    (by dsimp [C_sh] at hT; linarith) hcard_pos_nat Φ (fun j hj c _ => hΦ_valid j (Finset.mem_filter.mp hj).2 c)
  have hT₀_eq : T - 2 * ρ - H = T₀ := by dsimp [T₀, C_sh]; ring
  dsimp only at hbridge
  rw [hT₀_eq] at hbridge
  set A := (S.activeLayers_finite T₀).toFinset
  set G := A.filter (fun j => S.z (j + M - 1) - S.z j ≤ H)
  set B := A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H))
  -- Markov bound on `B`: `∑_{j ∈ B} sliceVol ≤ (1 / H) * ∑_{j ∈ A} sliceVol * (z(j+M-1) - z(j))`!
  have hB_markov : (∑ j ∈ B, sliceVol T₀ (S.z j)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) ≤ (M : ℝ) / H := by
    rw [div_le_iff₀ hV₀_pos]
    have h1 : ∑ j ∈ B, sliceVol T₀ (S.z j) * H ≤
        ∑ j ∈ B, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j) :=
      Finset.sum_le_sum fun j hj => by
        have hgt : H < S.z (j + M - 1) - S.z j := not_le.mp (Finset.mem_filter.mp hj).2
        exact mul_le_mul_of_nonneg_left hgt.le (sliceVol_nonneg _ _)
    have h2 : ∑ j ∈ B, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j) ≤
        ∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun j _ _ =>
        mul_nonneg (sliceVol_nonneg _ _) (sub_nonneg.mpr (S.z_strictMono.monotone (by omega)))
    rw [← Finset.sum_mul] at h1
    have h3 : (∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j)) ≤ (M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4) := by
      have hcast : ∀ j : ℤ, j + ((M - 1 : ℕ) : ℤ) = j + (M : ℤ) - 1 := fun j => by omega
      simp_rw [← hcast]
      have hlt : (∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) < (M : ℝ) := by
        have hM1 : ((M - 1 : ℕ) : ℝ) + 1 = (M : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ M)
        linarith [(abs_lt.mp hgapM).2]
      exact ((div_lt_iff₀ hV₀_pos).mp hlt).le
    have h4 : (∑ j ∈ B, sliceVol T₀ (S.z j)) * H ≤ (M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4) := le_trans (h1.trans h2) h3
    have h5 : (∑ j ∈ B, sliceVol T₀ (S.z j)) ≤ ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) / H :=
      (le_div_iff₀ hH_pos).mpr h4
    linarith [show ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) / H = (M : ℝ) / H * ((Real.pi ^ 2 / 2) * T₀ ^ 4) by ring]
  -- Lower bound `∑_{j ∈ G} sliceVol * (Φ j - M² * blockTailErr) / (M * V₀)`!
  -- Notice `Φ j = const_Φ + steepGapLinear S a M j`, and on `j ∈ B`, `steepGapLinear S a M j ≤ 2 ∑ n * (M-n) * n` (dropping negative `-Δz`!)
  set const_Φ : ℝ := steepD4Block a M - C_bdry - (M : ℝ) * (ε / 12) -
    2 * c_exc * vertV a 1 * ((M : ℝ) * ε_diag) - (M : ℝ) ^ 2 * blockTailErr a δ ρ
  have hconst_lb : 1 + d4GaussianEnergy a - 2 * ε / 3 ≤ const_Φ / (M : ℝ) := by
    have hε_d : 2 * c_exc * vertV a 1 * ε_diag ≤ ε / 12 := by
      dsimp [ε_diag]
      have hpos : 0 < 2 * c_exc * vertV a 1 + 1 := by unfold vertV; positivity
      have hle : 2 * c_exc * vertV a 1 / (2 * c_exc * vertV a 1 + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hrew : 2 * c_exc * vertV a 1 * (ε / (12 * (2 * c_exc * vertV a 1 + 1))) =
          (2 * c_exc * vertV a 1 / (2 * c_exc * vertV a 1 + 1)) * (ε / 12) := by field_simp [hpos.ne']
      rw [hrew]; nlinarith
    have hrew : const_Φ / (M : ℝ) = steepD4Block a M / (M : ℝ) - C_bdry / (M : ℝ) - ε / 12 -
        2 * c_exc * vertV a 1 * ε_diag - (M : ℝ) * blockTailErr a δ ρ := by
      dsimp [const_Φ]; field_simp [hMpos.ne']
    rw [hrew]; linarith only [hD4_M, hCbdry_M, htail_err, hε_d]
  have hG_add_B : ∀ f : ℤ → ℝ, ∑ j ∈ A, f j = (∑ j ∈ G, f j) + ∑ j ∈ B, f j :=
    fun f => (Finset.sum_filter_add_sum_filter_not A (fun j => S.z (j + M - 1) - S.z j ≤ H) f).symm
  have hB_gap_ub : ∑ j ∈ B, sliceVol T₀ (S.z j) * steepGapLinear S a M j ≤
      (∑ j ∈ B, sliceVol T₀ (S.z j)) *
        (2 * ∑ n ∈ Finset.Ico 1 M,
          (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sliceVol_nonneg _ _)
    unfold steepGapLinear
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) zero_le_two
    have hcoeff_nn : 0 ≤ (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) := by
      have hF : 0 ≤ (if Even n then F_fcc a 0 else F_fcc a hShift) := by
        split_ifs <;> [exact (F_fcc_zero_pos ha).le; exact (F_fcc_hShift_pos ha).le]
      unfold vertV; positivity
    have hinner : ∑ r ∈ Finset.range (M - n), ((n : ℝ) - (S.z (j + r + n) - S.z (j + r))) ≤ ((M - n : ℕ) : ℝ) * (n : ℝ) := by
      calc ∑ r ∈ Finset.range (M - n), ((n : ℝ) - (S.z (j + r + n) - S.z (j + r)))
          ≤ ∑ _r ∈ Finset.range (M - n), (n : ℝ) := Finset.sum_le_sum fun r _ => by
            have := sub_nonneg.mpr (S.z_strictMono.monotone (by omega : j + r ≤ j + r + n))
            linarith
        _ = ((M - n : ℕ) : ℝ) * (n : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hinner hcoeff_nn
    linarith [show (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * (((M - n : ℕ) : ℝ) * (n : ℝ)) =
      (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ) by ring]
  have hconst_pos : 0 < const_Φ / (M : ℝ) := by
    have hd4_nn : 0 ≤ d4GaussianEnergy a := tsum_nonneg fun _ => Real.exp_nonneg _
    linarith [hconst_lb, hε1]
  have hconst_le_DM : const_Φ / (M : ℝ) +
      (2 * ∑ n ∈ Finset.Ico 1 M,
        (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ) ≤ D_M := by
    have hconst_le : const_Φ ≤ |steepD4Block a M| := by
      have hbt : 0 ≤ (M : ℝ) ^ 2 * blockTailErr a δ ρ := by
        unfold blockTailErr
        have : 0 ≤ 2 * F_fcc a 0 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * Real.exp (-(δ / 2) * ρ ^ 2) * F_fcc (δ / 2) 0 +
            2 * (δ / Real.pi) ^ ((3 : ℝ) / 2) * F_fcc δ 0 * Real.exp (-(a / 2) * ρ ^ 2) * F_fcc (a / 2) 0 :=
          add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (F_fcc_zero_pos ha).le) (by positivity)) (Real.exp_nonneg _)) (tsum_nonneg fun _ => Real.exp_nonneg _))
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (by positivity)) (tsum_nonneg fun _ => Real.exp_nonneg _)) (Real.exp_nonneg _)) (tsum_nonneg fun _ => Real.exp_nonneg _))
        positivity
      dsimp [const_Φ]; linarith only [le_abs_self (steepD4Block a M), hC_bdry_nn, hbt,
        show 0 ≤ (M : ℝ) * (ε / 12) by positivity,
        show 0 ≤ 2 * c_exc * vertV a 1 * ((M : ℝ) * ε_diag) by unfold vertV; positivity]
    dsimp [D_M]
    rw [← add_div]
    have h1 : (const_Φ + 2 * ∑ n ∈ Finset.Ico 1 M,
        (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ) ≤
        (|steepD4Block a M| + C_bdry + ε + 2 * ∑ n ∈ Finset.Ico 1 M,
          (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hconst_le, hC_bdry_nn, hε]) hMpos.le
    linarith only [h1]
  -- Compute `(∑_{j ∈ G} sliceVol * (Φ j - M² * blockTailErr)) / (M * V₀)`!
  have hnum_rew : ∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) =
      const_Φ * (∑ j ∈ A, sliceVol T₀ (S.z j)) +
      (∑ j ∈ A, sliceVol T₀ (S.z j) * steepGapLinear S a M j) -
      (const_Φ * (∑ j ∈ B, sliceVol T₀ (S.z j)) + ∑ j ∈ B, sliceVol T₀ (S.z j) * steepGapLinear S a M j) := by
    have h1 : ∀ j : ℤ, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) =
        const_Φ * sliceVol T₀ (S.z j) + sliceVol T₀ (S.z j) * steepGapLinear S a M j := fun j => by
      dsimp [Φ, const_Φ]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hA1 := hG_add_B (fun j => sliceVol T₀ (S.z j))
    have hA2 := hG_add_B (fun j => sliceVol T₀ (S.z j) * steepGapLinear S a M j)
    rw [hA1, hA2]; ring
  have hnum_div_lb : 1 + d4GaussianEnergy a - 11 * ε / 12 ≤
      (∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
        ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) := by
    rw [hnum_rew, sub_div, add_div, add_div]
    have hp1 : (const_Φ * ∑ j ∈ A, sliceVol T₀ (S.z j)) / ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) =
        (const_Φ / (M : ℝ)) * ((∑ j ∈ A, sliceVol T₀ (S.z j)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) := by
      field_simp [hMpos.ne', hV₀_pos.ne']
    have hp2 : (∑ j ∈ A, sliceVol T₀ (S.z j) * steepGapLinear S a M j) / ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) =
        ((∑ j ∈ A, sliceVol T₀ (S.z j) * steepGapLinear S a M j) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) / (M : ℝ) := by
      field_simp [hMpos.ne', hV₀_pos.ne']
    have hvol_lb : 1 - ε / (24 * D_M) ≤ (∑ j ∈ A, sliceVol T₀ (S.z j)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) := by
      linarith only [(abs_lt.mp hvol).1, min_le_right (1 / 4 : ℝ) (ε / (24 * D_M))]
    have hconst_le_D : const_Φ / (M : ℝ) ≤ D_M := by
      have hsum_nn : 0 ≤ (2 * ∑ n ∈ Finset.Ico 1 M,
          (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ) :=
        div_nonneg (mul_nonneg zero_le_two (Finset.sum_nonneg fun n _ => by
          have hF : 0 ≤ (if Even n then F_fcc a 0 else F_fcc a hShift) := by
            split_ifs <;> [exact (F_fcc_zero_pos ha).le; exact (F_fcc_hShift_pos ha).le]
          unfold vertV; positivity)) hMpos.le
      linarith only [hconst_le_DM, hsum_nn]
    have hterm1 : const_Φ / (M : ℝ) - ε / 24 ≤
        (const_Φ / (M : ℝ)) * ((∑ j ∈ A, sliceVol T₀ (S.z j)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) := by
      have h1 := mul_le_mul_of_nonneg_left hvol_lb hconst_pos.le
      have h2 : (const_Φ / (M : ℝ)) * (ε / (24 * D_M)) ≤ ε / 24 := by
        have hmul := mul_le_mul_of_nonneg_right hconst_le_D (by positivity : 0 ≤ ε / (24 * D_M))
        have hrew : D_M * (ε / (24 * D_M)) = ε / 24 := by field_simp [hD_M_pos.ne']
        linarith only [hmul, hrew]
      have hexp : (const_Φ / (M : ℝ)) * (1 - ε / (24 * D_M)) =
          const_Φ / (M : ℝ) - (const_Φ / (M : ℝ)) * (ε / (24 * D_M)) := by ring
      linarith only [h1, h2, hexp]
    have hterm2 : -(ε / 24) ≤
        ((∑ j ∈ A, sliceVol T₀ (S.z j) * steepGapLinear S a M j) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) / (M : ℝ) := by
      have h1 : -((M : ℝ) * (ε / 24)) ≤ (∑ j ∈ A, sliceVol T₀ (S.z j) * steepGapLinear S a M j) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) :=
        (abs_le.mp hlin).1
      rw [le_div_iff₀ hMpos]
      have hrew : -(ε / 24) * (M : ℝ) = -((M : ℝ) * (ε / 24)) := by ring
      linarith only [h1, hrew]
    have hterm3 : (const_Φ * ∑ j ∈ B, sliceVol T₀ (S.z j)) / ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) +
        (∑ j ∈ B, sliceVol T₀ (S.z j) * steepGapLinear S a M j) / ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) ≤
        ε / 6 := by
      have hB_tot : const_Φ * (∑ j ∈ B, sliceVol T₀ (S.z j)) + ∑ j ∈ B, sliceVol T₀ (S.z j) * steepGapLinear S a M j ≤
          (∑ j ∈ B, sliceVol T₀ (S.z j)) * ((M : ℝ) * D_M) := by
        have h1 : const_Φ + 2 * ∑ n ∈ Finset.Ico 1 M,
            (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ) ≤
            (M : ℝ) * D_M := by
          have hmul := mul_le_mul_of_nonneg_left hconst_le_DM hMpos.le
          have hrew : (M : ℝ) * (const_Φ / (M : ℝ) +
              (2 * ∑ n ∈ Finset.Ico 1 M,
                (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) / (M : ℝ)) =
              const_Φ + 2 * ∑ n ∈ Finset.Ico 1 M,
                (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ) := by
            rw [mul_add, mul_div_cancel₀ _ hMpos.ne', mul_div_cancel₀ _ hMpos.ne']
          linarith only [hmul, hrew]
        have hB_nn : 0 ≤ ∑ j ∈ B, sliceVol T₀ (S.z j) := Finset.sum_nonneg fun _ _ => sliceVol_nonneg _ _
        have h2 := mul_le_mul_of_nonneg_left h1 hB_nn
        have hexp : (∑ j ∈ B, sliceVol T₀ (S.z j)) * (const_Φ + 2 * ∑ n ∈ Finset.Ico 1 M,
            (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) =
            const_Φ * (∑ j ∈ B, sliceVol T₀ (S.z j)) + (∑ j ∈ B, sliceVol T₀ (S.z j)) *
              (2 * ∑ n ∈ Finset.Ico 1 M,
                (if Even n then F_fcc a 0 else F_fcc a hShift) * vertV a n * (2 * a * (n : ℝ)) * ((M - n : ℕ) : ℝ) * (n : ℝ)) := by ring
        linarith only [h2, hB_gap_ub, hexp]
      rw [← add_div]
      calc (const_Φ * ∑ j ∈ B, sliceVol T₀ (S.z j) + ∑ j ∈ B, sliceVol T₀ (S.z j) * steepGapLinear S a M j) /
            ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4))
          ≤ ((∑ j ∈ B, sliceVol T₀ (S.z j)) * ((M : ℝ) * D_M)) / ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4)) :=
            div_le_div_of_nonneg_right hB_tot (by positivity)
        _ = ((∑ j ∈ B, sliceVol T₀ (S.z j)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) * D_M := by field_simp [hMpos.ne', hV₀_pos.ne']
        _ ≤ ((M : ℝ) / H) * D_M := mul_le_mul_of_nonneg_right hB_markov hD_M_pos.le
        _ ≤ ε / 6 := hMarkov_err
    rw [hp1, hp2]; linarith only [hconst_lb, hterm1, hterm2, hterm3]
  -- Finally relate `2 * M * |S.ballPoints T|` to `M * V₀` using `hcard`!
  have hcard_ub : (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) ≤
      1 + ε / (24 * (1 + d4GaussianEnergy a + 1)) := by
    linarith [(abs_lt.mp hcard).2, min_le_right (1 / 4 : ℝ) (ε / (24 * (1 + d4GaussianEnergy a + 1)))]
  have hratio_eq :
      (∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
        (2 * (M : ℝ) * ((S.ballPoints T).ncard : ℝ)) =
      ((∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
        ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4))) /
      ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) := by
    have hcn : ((S.ballPoints T).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos_nat.ne'
    field_simp [hMpos.ne', hV₀_pos.ne', hcn]
  have hcard_rpos : 0 < (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) := by
    have : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ) := Nat.cast_pos.mpr hcard_pos_nat
    positivity
  have hL_nn : 0 ≤ 1 + d4GaussianEnergy a - 11 * ε / 12 := by
    have hd4_nn : 0 ≤ d4GaussianEnergy a := tsum_nonneg fun _ => Real.exp_nonneg _
    linarith
  have hfinal_div : 1 + d4GaussianEnergy a - ε ≤
      (1 + d4GaussianEnergy a - 11 * ε / 12) / (1 + ε / (24 * (1 + d4GaussianEnergy a + 1))) := by
    have hd4_nn : 0 ≤ d4GaussianEnergy a := tsum_nonneg fun _ => Real.exp_nonneg _
    have hden_pos : 0 < 1 + ε / (24 * (1 + d4GaussianEnergy a + 1)) := by positivity
    rw [le_div_iff₀ hden_pos]
    have h1 : (1 + d4GaussianEnergy a - ε) * (ε / (24 * (1 + d4GaussianEnergy a + 1))) ≤ ε / 24 := by
      have hle1 : (1 + d4GaussianEnergy a - ε) / (1 + d4GaussianEnergy a + 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; linarith
      have hrew : (1 + d4GaussianEnergy a - ε) * (ε / (24 * (1 + d4GaussianEnergy a + 1))) =
          ((1 + d4GaussianEnergy a - ε) / (1 + d4GaussianEnergy a + 1)) * (ε / 24) := by
        field_simp [show 1 + d4GaussianEnergy a + 1 ≠ 0 by linarith only [hd4_nn]]
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_right hle1 (by positivity : 0 ≤ ε / 24)
      linarith only [hmul]
    have hexp : (1 + d4GaussianEnergy a - ε) * (1 + ε / (24 * (1 + d4GaussianEnergy a + 1))) =
        (1 + d4GaussianEnergy a - ε) + (1 + d4GaussianEnergy a - ε) * (ε / (24 * (1 + d4GaussianEnergy a + 1))) := by ring
    linarith only [h1, hexp, hε]
  have hstep_div : (1 + d4GaussianEnergy a - 11 * ε / 12) / (1 + ε / (24 * (1 + d4GaussianEnergy a + 1))) ≤
      ((∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
        ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4))) /
      ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) := by
    calc (1 + d4GaussianEnergy a - 11 * ε / 12) / (1 + ε / (24 * (1 + d4GaussianEnergy a + 1)))
        ≤ (1 + d4GaussianEnergy a - 11 * ε / 12) / ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) :=
          div_le_div_of_nonneg_left hL_nn hcard_rpos hcard_ub
      _ ≤ ((∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
            ((M : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4))) /
          ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) :=
          div_le_div_of_nonneg_right hnum_div_lb hcard_rpos.le
  rw [hratio_eq] at hbridge
  linarith only [hfinal_div, hstep_div, hbridge]

/-- Helper: in any `Finset.range L`, the number of `r` with `(j + r - j₀) % m₀ = 0` is at least `L / m₀`. -/
lemma count_congr_mod_ge {m₀ : ℕ} (hm₀ : 0 < m₀) (L : ℕ) (j j₀ : ℤ) :
    L / m₀ ≤ ((Finset.range L).filter (fun r : ℕ => (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0)).card := by
  let r0 : ℕ := ((j₀ - j) % (m₀ : ℤ)).toNat
  have hr0_lt : r0 < m₀ := by
    have h1 : 0 ≤ (j₀ - j) % (m₀ : ℤ) := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm₀.ne')
    have h2 : (j₀ - j) % (m₀ : ℤ) < (m₀ : ℤ) := Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hm₀)
    omega
  have hr0_mod : ∃ k0 : ℤ, j + (r0 : ℤ) = j₀ + k0 * (m₀ : ℤ) := by
    have h1 : 0 ≤ (j₀ - j) % (m₀ : ℤ) := Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr hm₀.ne')
    have hcast : (r0 : ℤ) = (j₀ - j) % (m₀ : ℤ) := Int.toNat_of_nonneg h1
    have hdiv := Int.emod_add_mul_ediv (j₀ - j) (m₀ : ℤ)
    refine ⟨-((j₀ - j) / (m₀ : ℤ)), ?_⟩
    linarith
  let img := (Finset.range (L / m₀)).image (fun t : ℕ => r0 + t * m₀)
  have hsub : img ⊆ (Finset.range L).filter (fun r : ℕ => (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0) := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have h1 : (t + 1) * m₀ ≤ (L / m₀) * m₀ := Nat.mul_le_mul_right m₀ ht
      have h2 : (L / m₀) * m₀ ≤ L := Nat.div_mul_le_self L m₀
      have h3 : r0 + t * m₀ < (t + 1) * m₀ := by rw [add_mul, one_mul]; omega
      omega
    · rcases hr0_mod with ⟨k0, hk0⟩
      have hmul : j + ((r0 + t * m₀ : ℕ) : ℤ) - j₀ = (k0 + (t : ℤ)) * (m₀ : ℤ) := by
        push_cast; linarith
      rw [hmul, mul_comm, Int.mul_emod_right]
  have hinj : Set.InjOn (fun t : ℕ => r0 + t * m₀) (Finset.range (L / m₀)) := by
    intro t₁ _ t₂ _ heq
    dsimp only at heq
    have : t₁ * m₀ = t₂ * m₀ := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_right hm₀ this
  calc L / m₀ = (Finset.range (L / m₀)).card := (Finset.card_range _).symm
    _ = img.card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range L).filter (fun r : ℕ => (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0)).card :=
        Finset.card_le_card hsub

/-- **Section 5 Full-Rank Periodic Rigidity (`a ≥ 1.3`):**
If `S.points` is full-rank periodic and NOT a rigid copy of `D₄`, then there is a strictly
positive excess `η > 0` such that eventually `d4GaussianEnergy a + η ≤ orderedGaussianEnergy S a T`. -/
theorem steep_periodic_rigidity (S : FCCStack) {a : ℝ} (ha : 13 / 10 ≤ a)
    (hper : IsFullRankPeriodic S.points) (hnot : ¬ IsRigidCopyOfD4 S.points) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop, d4GaussianEnergy a + η ≤ orderedGaussianEnergy S a T := by
  classical
  have ha0 : 0 < a := by linarith
  obtain ⟨m₀, v₀, hm₀_pos, hz_shift, hlayer_shift⟩ := fullRankPeriodic_vertical_period S hper
  have hm₀_rpos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_pos
  -- Vertical shift by arbitrary integer multiple `k * m₀`:
  have hz_mul : ∀ (j k : ℤ), S.z (j + k * (m₀ : ℤ)) = S.z j + (k : ℝ) * (m₀ : ℝ) := by
    intro j k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have h1 : j + ((n + 1 : ℤ)) * (m₀ : ℤ) = (j + (n : ℤ) * (m₀ : ℤ)) + (m₀ : ℤ) := by ring
      rw [h1, hz_shift, ih]; push_cast; ring
    | pred n ih =>
      have h1 : j + (-(n : ℤ) - 1) * (m₀ : ℤ) + (m₀ : ℤ) = j + (-(n : ℤ)) * (m₀ : ℤ) := by ring
      have h2 := hz_shift (j + (-(n : ℤ) - 1) * (m₀ : ℤ))
      rw [h1, ih] at h2; push_cast at h2 ⊢; linarith
  -- Uniform span bound for any `M`: `S.z (j + M - 1) - S.z j ≤ (M / m₀ + 2) * m₀`!
  have hspan_unif : ∀ (M : ℕ) (j : ℤ), S.z (j + M - 1) - S.z j ≤ ((M / m₀ + 2 : ℕ) : ℝ) * (m₀ : ℝ) := by
    intro M j
    have hle : j + (M : ℤ) - 1 ≤ j + ((M / m₀ + 2 : ℕ) : ℤ) * (m₀ : ℤ) := by
      have h1 : M < (M / m₀ + 1) * m₀ := by
        have := Nat.lt_div_mul_add (a := M) hm₀_pos
        rw [add_mul, one_mul]; omega
      have h2 : (M / m₀ + 1) * m₀ ≤ (M / m₀ + 2) * m₀ := Nat.mul_le_mul_right m₀ (by omega)
      omega
    have hmono := S.z_strictMono.monotone hle
    rw [hz_mul, Int.cast_natCast] at hmono
    linarith
  obtain ⟨θ, c_exc, hθ0, hθhalf, hc_exc, hθ_eq⟩ := exists_steep_theta ha
  have hθ1 : θ < 1 := by linarith
  set tailSum := ∑' k : ℕ, ((2 * (k + 1) : ℕ) : ℝ) ^ 2 * Real.exp (-a * (((2 * (k + 1) : ℕ) : ℝ) ^ 2 - 1))
  have htail_nn : 0 ≤ tailSum := tsum_nonneg fun _ => by positivity
  set C_bdry : ℝ := 2 * steepK a * steepU a * tailSum * vertV a 1
  have hC_bdry_nn : 0 ≤ C_bdry := by
    dsimp only [C_bdry]; unfold vertV
    have := steepK_pos ha; have := steepU_pos ha; positivity
  -- Establish a uniform per-period strict excess `η_step > 0` in EITHER Case A (non-unit gap) or Case B (non-alternating cube)!
  have hstep_excess : ∃ (η_step : ℝ) (δ_exc : ℝ), 0 < η_step ∧ 0 < δ_exc ∧
      ∀ (M : ℕ), 2 ≤ M → ∀ (δ : ℝ), 0 < δ → δ < δ_exc → ∀ (ε_d : ℝ), 0 < ε_d →
        (∀ (j : ℤ) (c : EuclideanSpace ℝ (Fin 3)), |gramHalf S 3 δ c j j - 1| ≤ ε_d) →
        ∀ (j : ℤ) (c : EuclideanSpace ℝ (Fin 3)),
          (((M - 1) / m₀ : ℕ) : ℝ) * η_step - 2 * c_exc * vertV a 1 * ((M : ℝ) * ε_d) ≤
            steepVertExcess S a θ M j +
              2 * c_exc * vertV a 1 * ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
    by_cases hunit : ∀ j : ℤ, S.z (j + 1) - S.z j = 1
    · -- Case B: all gaps = 1, so alternating cube-shell condition fails at some `j₀`!
      have hnot_cube : ¬ (∀ j : ℤ, ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
          S.O j (dualHalfVec m₁) = S.O (j + 1) (dualHalfVec m₂) ∧
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (S.b (j + 1) - S.b j)) = -1) :=
        fun hc => hnot (isRigidCopyOfD4_of_alternating_cube S hunit hc)
      push Not at hnot_cube
      rcases hnot_cube with ⟨j₀, m₁_star, hm₁_star, hbad⟩
      have hnot_j₀ : ¬ (∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
          S.O j₀ (dualHalfVec m₁) = S.O (j₀ + 1) (dualHalfVec m₂) ∧
          Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (S.b (j₀ + 1) - S.b j₀)) = -1) := by
        intro hc; rcases hc m₁_star hm₁_star with ⟨m₂, hm₂, h1, h2⟩; exact hbad m₂ hm₂ h1 h2
      obtain ⟨η_c, hη_c, δ_c, hδ_c, hc_lb⟩ := one_add_gramHalf_pos_of_not_alternating_cube S j₀ hnot_j₀
      refine ⟨2 * c_exc * vertV a 1 * η_c, δ_c, by unfold vertV; positivity, hδ_c,
        fun M hM δ hδ0 hδlt ε_d hε_d hdg j c => ?_⟩
      have hv_nn := steepVertExcess_nonneg S ha hθ0.le M j
      let goodR := (Finset.range (M - 1)).filter (fun r : ℕ => (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0)
      have hsum_lb : (((M - 1) / m₀ : ℕ) : ℝ) * η_c - (M : ℝ) * ε_d ≤
          ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
        have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (M - 1))
          (fun r : ℕ => (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0)
          (fun r => 1 + gramHalf S 3 δ c (j + r) (j + r + 1))).symm
        rw [hsplit]
        have hgood : (((M - 1) / m₀ : ℕ) : ℝ) * η_c ≤
            ∑ r ∈ goodR, (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
          have h1 : ∑ _r ∈ goodR, η_c ≤ ∑ r ∈ goodR, (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hmod : (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0 := (Finset.mem_filter.mp hr).2
            set k : ℤ := (j + (r : ℤ) - j₀) / (m₀ : ℤ)
            have hk : j + (r : ℤ) = j₀ + k * (m₀ : ℤ) := by
              have hdiv := Int.emod_add_mul_ediv (j + (r : ℤ) - j₀) (m₀ : ℤ)
              rw [hmod, zero_add] at hdiv
              dsimp [k]; linarith
            rw [hk, gramHalf_periodic_shift S m₀ v₀ hlayer_shift]
            exact hc_lb δ hδ0 hδlt (c - (k : ℝ) • v₀)
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hcnt : (((M - 1) / m₀ : ℕ) : ℝ) ≤ (goodR.card : ℝ) := by
            exact_mod_cast count_congr_mod_ge hm₀_pos (M - 1) j j₀
          exact le_trans (mul_le_mul_of_nonneg_right hcnt hη_c.le) h1
        have hrest : -((M : ℝ) * ε_d) ≤
            ∑ r ∈ (Finset.range (M - 1)).filter (fun r : ℕ => ¬ ((j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0)),
              (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
          have h1 := Finset.sum_le_sum fun r
              (_ : r ∈ (Finset.range (M - 1)).filter (fun r : ℕ => ¬ ((j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0))) =>
            one_add_gramHalf_ge_neg_eps hδ0 (hdg (j + r) c) (hdg (j + r + 1) c)
          rw [Finset.sum_const, nsmul_eq_mul] at h1
          have hcard : (((Finset.range (M - 1)).filter (fun r : ℕ => ¬ ((j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0))).card : ℝ) ≤ (M : ℝ) := by
            have hle1 : ((Finset.range (M - 1)).filter (fun r : ℕ => ¬ ((j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0))).card ≤
                (Finset.range (M - 1)).card := Finset.card_filter_le _ _
            rw [Finset.card_range] at hle1; exact_mod_cast le_trans hle1 (Nat.sub_le M 1)
          nlinarith
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum_lb (by unfold vertV; positivity : 0 ≤ 2 * c_exc * vertV a 1)
      linarith
    · -- Case A: some adjacent gap `z(j₀ + 1) - z(j₀) ≠ 1`, giving strict vertical tangent excess!
      push Not at hunit
      rcases hunit with ⟨j₀, hj₀_ne⟩
      have hs0 : 0 ≤ S.z (j₀ + 1) - S.z j₀ := sub_nonneg.mpr (S.z_strictMono (by omega)).le
      have hgap_pos : 0 < vertV a (S.z (j₀ + 1) - S.z j₀) - vertT a 1 (S.z (j₀ + 1) - S.z j₀) :=
        sub_pos.mpr (vertT_lt_vertV ha le_rfl hs0 (by simpa using hj₀_ne))
      set η_v := 2 * θ * F_fcc a hShift * (vertV a (S.z (j₀ + 1) - S.z j₀) - vertT a 1 (S.z (j₀ + 1) - S.z j₀))
      refine ⟨η_v, 1, mul_pos (mul_pos (by linarith) (F_fcc_hShift_pos ha)) hgap_pos, zero_lt_one,
        fun M hM δ hδ0 _ ε_d hε_d hdg j c => ?_⟩
      -- Every `r` congruent to `j₀ - j (mod m₀)` gives `η_v` in `steepVertExcess`, and every `1 + gramHalf ≥ -ε_d`!
      let goodR := (Finset.range (M - 1)).filter (fun r : ℕ => (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0)
      have hv_lb : (((M - 1) / m₀ : ℕ) : ℝ) * η_v ≤ steepVertExcess S a θ M j := by
        unfold steepVertExcess
        have hsub_le : ∑ r ∈ goodR, (vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r))) ≤
            ∑ r ∈ Finset.range (M - 1), (vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r))) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun r _ _ => by
            have hs : 0 ≤ S.z (j + r + 1) - S.z (j + r) := sub_nonneg.mpr (S.z_strictMono (by omega)).le
            linarith [vertT_le_vertV ha le_rfl hs]
        have hgood_eq : ∑ r ∈ goodR, (vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r))) =
            (goodR.card : ℝ) * (vertV a (S.z (j₀ + 1) - S.z j₀) - vertT a 1 (S.z (j₀ + 1) - S.z j₀)) := by
          have hconst : ∀ r ∈ goodR,
              vertV a (S.z (j + r + 1) - S.z (j + r)) - vertT a 1 (S.z (j + r + 1) - S.z (j + r)) =
              vertV a (S.z (j₀ + 1) - S.z j₀) - vertT a 1 (S.z (j₀ + 1) - S.z j₀) := by
            intro r hr
            have hmod : (j + (r : ℤ) - j₀) % (m₀ : ℤ) = 0 := (Finset.mem_filter.mp hr).2
            set k : ℤ := (j + (r : ℤ) - j₀) / (m₀ : ℤ)
            have hk : j + (r : ℤ) = j₀ + k * (m₀ : ℤ) := by
              have hdiv := Int.emod_add_mul_ediv (j + (r : ℤ) - j₀) (m₀ : ℤ)
              rw [hmod, zero_add] at hdiv
              dsimp [k]; linarith
            have h1 : j + (r : ℤ) + 1 = (j₀ + 1) + k * (m₀ : ℤ) := by omega
            rw [h1, hk, hz_mul (j₀ + 1) k, hz_mul j₀ k]
            congr 2 <;> ring
          rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
        have hcnt : (((M - 1) / m₀ : ℕ) : ℝ) ≤ (goodR.card : ℝ) := by
          exact_mod_cast count_congr_mod_ge hm₀_pos (M - 1) j j₀
        have hmul := mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_right hcnt hgap_pos.le) (hgood_eq ▸ hsub_le))
          (mul_nonneg (mul_nonneg zero_le_two hθ0.le) (F_fcc_hShift_pos ha).le)
        dsimp [η_v]
        have hmul_id : 2 * θ * F_fcc a hShift * ((((M - 1) / m₀ : ℕ) : ℝ) *
            (vertV a (S.z (j₀ + 1) - S.z j₀) - vertT a 1 (S.z (j₀ + 1) - S.z j₀))) =
            (((M - 1) / m₀ : ℕ) : ℝ) *
              (2 * θ * F_fcc a hShift * (vertV a (S.z (j₀ + 1) - S.z j₀) - vertT a 1 (S.z (j₀ + 1) - S.z j₀))) := by ring
        linarith only [hmul, hmul_id]
      have hgram_lb : -((M : ℝ) * ε_d) ≤ ∑ r ∈ Finset.range (M - 1), (1 + gramHalf S 3 δ c (j + r) (j + r + 1)) := by
        have hs := Finset.sum_le_sum fun r (_ : r ∈ Finset.range (M - 1)) =>
          one_add_gramHalf_ge_neg_eps hδ0 (hdg (j + r) c) (hdg (j + r + 1) c)
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
        have hM1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        nlinarith
      have hmul2 := mul_le_mul_of_nonneg_left hgram_lb (by unfold vertV; positivity : 0 ≤ 2 * c_exc * vertV a 1)
      linarith
  rcases hstep_excess with ⟨η_step, δ_exc, hη_step, hδ_exc, hexcess_bound⟩
  -- Choose `η_target := min 1 (η_step / (4 * m₀))` and run the clean `G = A` bridge!
  set η_t := min 1 (η_step / (4 * (m₀ : ℝ)))
  have hη_t : 0 < η_t := lt_min zero_lt_one (div_pos hη_step (by positivity))
  refine ⟨η_t, hη_t, ?_⟩
  set ε := η_t / 4
  have hε : 0 < ε := by positivity
  -- Choose `M` large enough that `((M - 1) / m₀) / M ≥ 1 / (2 * m₀)`, `steepD4Block a M / M ≥ 1 + d4GaussianEnergy a - ε`, and `C_bdry / M ≤ ε`!
  obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (steepD4Block_div_tendsto ha) ε hε
  set M : ℕ := max (max M₁ (4 * m₀ + 2)) (Nat.ceil (C_bdry / ε) + 1)
  have hM2 : 2 ≤ M := le_trans (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD4_M : 1 + d4GaussianEnergy a - ε ≤ steepD4Block a M / (M : ℝ) := by
    have h1 := hM₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
    rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
  have hCbdry_M : C_bdry / (M : ℝ) ≤ ε := by
    rw [div_le_iff₀ hMpos]
    have h1 : C_bdry / ε ≤ (M : ℝ) := by
      have := Nat.le_ceil (C_bdry / ε)
      have h2 : (Nat.ceil (C_bdry / ε) : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (Nat.le_succ _) (le_max_right _ _)
      linarith
    have := mul_le_mul_of_nonneg_left h1 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at this; linarith
  have hq_ratio : (2 * η_t) ≤ (((M - 1) / m₀ : ℕ) : ℝ) * η_step / (M : ℝ) := by
    have hM4 : 4 * m₀ + 2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hdiv_ge : (M : ℝ) / (2 * (m₀ : ℝ)) ≤ (((M - 1) / m₀ : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hnat : M ≤ ((M - 1) / m₀) * (2 * m₀) := by
        have h1 := Nat.lt_div_mul_add (a := M - 1) hm₀_pos
        have h2 : M - 1 < ((M - 1) / m₀) * m₀ + m₀ := h1
        have h3 : 2 ≤ (M - 1) / m₀ := by
          have : 2 * m₀ ≤ M - 1 := by omega
          exact (Nat.le_div_iff_mul_le hm₀_pos).mpr this
        have h4 : m₀ + 1 ≤ ((M - 1) / m₀) * m₀ := by nlinarith
        have h5 : ((M - 1) / m₀) * (2 * m₀) = ((M - 1) / m₀) * m₀ + ((M - 1) / m₀) * m₀ := by ring
        omega
      have hcast : (M : ℝ) ≤ (((M - 1) / m₀ : ℕ) : ℝ) * (2 * (m₀ : ℝ)) := by exact_mod_cast hnat
      linarith
    have h1 : η_step / (2 * (m₀ : ℝ)) ≤ (((M - 1) / m₀ : ℕ) : ℝ) * η_step / (M : ℝ) := by
      rw [le_div_iff₀ hMpos]
      have := mul_le_mul_of_nonneg_right hdiv_ge hη_step.le
      linarith [show η_step / (2 * (m₀ : ℝ)) * (M : ℝ) = (M : ℝ) / (2 * (m₀ : ℝ)) * η_step by ring]
    have h2 : 2 * η_t ≤ η_step / (2 * (m₀ : ℝ)) := by
      have hmin := min_le_right (1 : ℝ) (η_step / (4 * (m₀ : ℝ)))
      have h2_eq : 2 * (η_step / (4 * (m₀ : ℝ))) = η_step / (2 * (m₀ : ℝ)) := by ring
      linarith [hmin, h2_eq]
    linarith
  set H : ℝ := ((M / m₀ + 2 : ℕ) : ℝ) * (m₀ : ℝ) + 1
  have hH_pos : 0 < H := by positivity
  have hspan_all : ∀ j : ℤ, S.z (j + M - 1) - S.z j ≤ H := fun j => by
    dsimp [H]; linarith [hspan_unif M j]
  -- Choose `δ > 0` small enough for `steep_block_pointwise`, `δ_exc`, and `gramHalf_diag_approx`!
  set ε_d := ε / (2 * (2 * c_exc * vertV a 1 + 1))
  have hε_d : 0 < ε_d := div_pos hε (by unfold vertV; positivity)
  obtain ⟨δ_pt, hδ_pt, hpt_bound⟩ := steep_block_pointwise ha hθ0 hθ1 hc_exc hθ_eq hM2 hH_pos
    (show 0 < (M : ℝ) * (ε / 2) by positivity)
  have hsh3_ne : (shellHalf 3).Nonempty := Finset.card_pos.mp (by rw [shellHalf_three_card]; omega)
  obtain ⟨δ_dg, hδ_dg, hdg_bound⟩ := gramHalf_diag_approx hsh3_ne hε_d
  set δ := min δ_exc (min δ_pt δ_dg) / 2
  have hδ0 : 0 < δ := div_pos (lt_min hδ_exc (lt_min hδ_pt hδ_dg)) zero_lt_two
  have hδ_lt_exc : δ < δ_exc := by dsimp [δ]; linarith [min_le_left δ_exc (min δ_pt δ_dg)]
  have hδ_lt_pt : δ < δ_pt := by dsimp [δ]; linarith [le_trans (min_le_right δ_exc _) (min_le_left δ_pt δ_dg)]
  have hδ_lt_dg : δ < δ_dg := by dsimp [δ]; linarith [le_trans (min_le_right δ_exc _) (min_le_right δ_pt δ_dg)]
  -- Choose `ρ > 0` so `(M : ℝ) * blockTailErr a δ ρ ≤ ε / 2`!
  obtain ⟨ρ₁, hρ₁⟩ := Metric.tendsto_atTop.mp (blockTailErr_tendsto_zero ha0 hδ0) (ε / (2 * (M : ℝ))) (by positivity)
  set ρ : ℝ := max ρ₁ 1
  have hρ0 : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htail_err : (M : ℝ) * blockTailErr a δ ρ ≤ ε / 2 := by
    have h1 := hρ₁ ρ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h1
    have h2 : blockTailErr a δ ρ ≤ ε / (2 * (M : ℝ)) := le_trans (le_abs_self _) h1.le
    have := mul_le_mul_of_nonneg_left h2 hMpos.le
    have hrew : (M : ℝ) * (ε / (2 * (M : ℝ))) = ε / 2 := by field_simp [hMpos.ne']
    linarith
  -- Define `Φ(j)` with the STRICT POSITIVE EXCESS `(((M - 1) / m₀ : ℕ) : ℝ) * η_step`!
  let Φ : ℤ → ℝ := fun j =>
    steepD4Block a M + steepGapLinear S a M j + (((M - 1) / m₀ : ℕ) : ℝ) * η_step -
      C_bdry - (M : ℝ) * (ε / 2) - 2 * c_exc * vertV a 1 * ((M : ℝ) * ε_d)
  have hΦ_valid : ∀ j : ℤ, ∀ c : EuclideanSpace ℝ (Fin 3), Φ j ≤ blockSmoothedEnergy S a M δ c j := by
    intro j c
    have h1 := hpt_bound δ hδ0 hδ_lt_pt S j c (hspan_all j)
    have h2 := hexcess_bound M hM2 δ hδ0 hδ_lt_exc ε_d hε_d (fun j' c' => hdg_bound δ hδ0 hδ_lt_dg S c' j') j c
    dsimp [Φ, C_bdry]; linarith
  -- Pass to `T → ∞` (with `G = A`, ZERO bad layers!!)!
  set C_sh := 2 * ρ + H
  have hT₀_top : Tendsto (fun T : ℝ => T - C_sh) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (-C_sh) tendsto_id).congr fun T => (sub_eq_add_neg T C_sh).symm
  have hlim_vol : Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 1) :=
    (sum_sliceVol_tendsto S).comp hT₀_top
  have hlim_card : Tendsto (fun T : ℝ =>
      (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) atTop (nhds 1) :=
    two_mul_card_div_shifted_vol_tendsto S C_sh
  have hlim_lin := steepGapLinear_sliceVol_tendsto_zero S a M C_sh
  set const_Φ : ℝ := steepD4Block a M + (((M - 1) / m₀ : ℕ) : ℝ) * η_step -
    C_bdry - (M : ℝ) * (ε / 2) - 2 * c_exc * vertV a 1 * ((M : ℝ) * ε_d) - (M : ℝ) ^ 2 * blockTailErr a δ ρ
  have hconst_lb : 1 + d4GaussianEnergy a + (9 / 8 : ℝ) * η_t ≤ const_Φ / (M : ℝ) := by
    have hε_d_le : 2 * c_exc * vertV a 1 * ε_d ≤ ε / 2 := by
      dsimp [ε_d]
      have hpos : 0 < 2 * c_exc * vertV a 1 + 1 := by unfold vertV; positivity
      have hle : 2 * c_exc * vertV a 1 / (2 * c_exc * vertV a 1 + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      have hrew : 2 * c_exc * vertV a 1 * (ε / (2 * (2 * c_exc * vertV a 1 + 1))) =
          (2 * c_exc * vertV a 1 / (2 * c_exc * vertV a 1 + 1)) * (ε / 2) := by field_simp [hpos.ne']
      rw [hrew]; nlinarith
    have hrew : const_Φ / (M : ℝ) = steepD4Block a M / (M : ℝ) +
        (((M - 1) / m₀ : ℕ) : ℝ) * η_step / (M : ℝ) - C_bdry / (M : ℝ) - ε / 2 -
        2 * c_exc * vertV a 1 * ε_d - (M : ℝ) * blockTailErr a δ ρ := by
      dsimp [const_Φ]; field_simp [hMpos.ne']
    rw [hrew]; dsimp [ε] at hD4_M hCbdry_M htail_err hε_d_le ⊢
    linarith only [hD4_M, hq_ratio, hCbdry_M, htail_err, hε_d_le]
  -- Now the limit of the bridge LHS as `T → ∞` is `const_Φ / M ≥ 1 + d4GaussianEnergy a + (9/8) η_t > 1 + d4GaussianEnergy a + η_t`!
  have hbridge_lim : Tendsto (fun T : ℝ =>
      ((const_Φ / (M : ℝ)) * ((∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) +
        ((∑ j ∈ (S.activeLayers_finite (T - C_sh)).toFinset, sliceVol (T - C_sh) (S.z j) * steepGapLinear S a M j) /
          ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)) / (M : ℝ)) /
      ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - C_sh) ^ 4)))
      atTop (nhds (const_Φ / (M : ℝ))) := by
    have hnum := (hlim_vol.const_mul (const_Φ / (M : ℝ))).add (hlim_lin.div_const (M : ℝ))
    simp only [mul_one, zero_div, add_zero] at hnum
    have hd := hnum.div hlim_card one_ne_zero
    rw [div_one] at hd
    exact hd.congr fun _ => rfl
  have hev_lim := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hbridge_lim (η_t / 8) (by positivity))
  have hev_card := Filter.eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim_card (1 / 4) (by norm_num))
  filter_upwards [eventually_gt_atTop (C_sh + 2), hev_lim, hev_card] with T hT hlim hcard
  set T₀ := T - C_sh
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
  have hV₀_pos : 0 < (Real.pi ^ 2 / 2) * T₀ ^ 4 := by positivity
  rw [Real.dist_eq] at hlim hcard
  have hcard_pos_nat : 0 < (S.ballPoints T).ncard := by
    have h1 : (3 / 4 : ℝ) < (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4) := by
      linarith [(abs_lt.mp hcard).1]
    have h2 : (3 / 4 : ℝ) * ((Real.pi ^ 2 / 2) * T₀ ^ 4) < 2 * ((S.ballPoints T).ncard : ℝ) :=
      (lt_div_iff₀ hV₀_pos).mp h1
    have h3 : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ) := by linarith only [h2, hV₀_pos]
    exact_mod_cast h3
  have hbridge := block_bridge_lower_bound S ha0 (show 0 < M by omega) hH_pos hδ0 hρ0
    (by dsimp [C_sh] at hT; linarith) hcard_pos_nat Φ (fun j _ c _ => hΦ_valid j c)
  have hT₀_eq : T - 2 * ρ - H = T₀ := by dsimp [T₀, C_sh]; ring
  dsimp only at hbridge
  rw [hT₀_eq] at hbridge
  have hGA : ((S.activeLayers_finite T₀).toFinset).filter (fun j => S.z (j + M - 1) - S.z j ≤ H) =
      (S.activeLayers_finite T₀).toFinset :=
    Finset.filter_true_of_mem fun j _ => hspan_all j
  rw [hGA] at hbridge
  have hLHS_eq :
      (∑ j ∈ (S.activeLayers_finite T₀).toFinset, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
        (2 * (M : ℝ) * ((S.ballPoints T).ncard : ℝ)) =
      ((const_Φ / (M : ℝ)) * ((∑ j ∈ (S.activeLayers_finite T₀).toFinset, sliceVol T₀ (S.z j)) /
          ((Real.pi ^ 2 / 2) * T₀ ^ 4)) +
        ((∑ j ∈ (S.activeLayers_finite T₀).toFinset, sliceVol T₀ (S.z j) * steepGapLinear S a M j) /
          ((Real.pi ^ 2 / 2) * T₀ ^ 4)) / (M : ℝ)) /
      ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * T₀ ^ 4)) := by
    have h1 : ∀ j : ℤ, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) =
        const_Φ * sliceVol T₀ (S.z j) + sliceVol T₀ (S.z j) * steepGapLinear S a M j := fun j => by
      dsimp [Φ, const_Φ]; ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hcn : ((S.ballPoints T).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos_nat.ne'
    field_simp [hMpos.ne', hV₀_pos.ne', hcn]
  rw [hLHS_eq] at hbridge
  linarith only [(abs_lt.mp hlim).1, hconst_lb, hbridge]

end D4LayerOptimality

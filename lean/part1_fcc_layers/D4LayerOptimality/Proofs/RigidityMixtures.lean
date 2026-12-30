-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.SteepRange
public import D4LayerOptimality.Proofs.SmallRange

@[expose] public section

open scoped Real ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Bridges between `ℝ` Gaussian energy and `ℝ≥0∞` pair energy -/

lemma d4PairEnergy_gaussian_eq_ofReal {a : ℝ} (ha : 0 < a) :
    d4PairEnergy (gaussianPot a) = ENNReal.ofReal (d4GaussianEnergy a) := by
  unfold d4PairEnergy d4GaussianEnergy gaussianPot
  have hsum := d4GaussianEnergy_summable ha
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => Real.exp_nonneg _) hsum]

lemma orderedPairEnergy_gaussian_eq_ofReal (S : FCCStack) (a T : ℝ) :
    orderedPairEnergy S (gaussianPot a) T = ENNReal.ofReal (orderedGaussianEnergy S a T) := by
  classical
  unfold orderedPairEnergy orderedGaussianEnergy gaussianPot
  have hfin := S.ballPoints_finite T
  let e : S.ballPoints T ≃ hfin.toFinset :=
    { toFun := fun p => ⟨p.1, hfin.mem_toFinset.mpr p.2⟩
      invFun := fun p => ⟨p.1, hfin.mem_toFinset.mp p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype (S.ballPoints T) := Fintype.ofEquiv hfin.toFinset e.symm
  simp_rw [tsum_fintype]
  have hnum_nn : 0 ≤ ∑ p : S.ballPoints T, ∑ q : S.ballPoints T,
      if p.1 ≠ q.1 then Real.exp (-a * ‖p.1 - q.1‖ ^ 2) else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]
  have hnum_eq :
      (∑ p : S.ballPoints T, ∑ q : S.ballPoints T,
        if p.1 ≠ q.1 then ENNReal.ofReal (Real.exp (-a * ‖p.1 - q.1‖ ^ 2)) else 0) =
      ENNReal.ofReal (∑ p : S.ballPoints T, ∑ q : S.ballPoints T,
        if p.1 ≠ q.1 then Real.exp (-a * ‖p.1 - q.1‖ ^ 2) else 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by
      split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by
      split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl])]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p.1 ≠ q.1 <;> simp [hpq]
  rw [hnum_eq]
  by_cases h0 : (S.ballPoints T).ncard = 0
  · have hemp : IsEmpty (S.ballPoints T) := by
      rw [← Fintype.card_eq_zero_iff, Fintype.card_congr e, Fintype.card_coe,
        ← Set.ncard_eq_toFinset_card (S.ballPoints T) hfin]
      exact h0
    simp [h0]
  · have hpos : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    rw [ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast]

private lemma le_liminf_of_eventually_ennreal' {α : Type*} {l : Filter α}
    {u : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᶠ x in l, c ≤ u x) :
    c ≤ liminf u l := by
  rw [Filter.liminf_eq]
  exact le_sSup h

/-! ### Main Theorem Parts 2, 3, 4a, 4b (Complete Proofs) -/

/-- **Main Theorem (Part 2 — Universal Gaussian optimality for all `a > 0`):** -/
theorem main_theorem_gaussian_lower_bound_proof (S : FCCStack) {a : ℝ} (ha : 0 < a) :
    Summable (fun v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 } =>
      Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)) ∧
    d4PairEnergy (gaussianPot a) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T := by
  have heps : ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
      d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T := by
    intro ε hε
    rcases le_or_gt (13 / 10 : ℝ) a with ha13 | ha13
    · exact steep_gaussian_lower_bound S ha13 hε
    · exact small_gaussian_lower_bound S ha ha13.le hε
  refine ⟨d4GaussianEnergy_summable ha, ?_, heps⟩
  rw [d4PairEnergy_gaussian_eq_ofReal ha]
  -- Deduce `ENNReal.ofReal (d4GaussianEnergy a) ≤ liminf` from `∀ ε > 0, ENNReal.ofReal (d4GaussianEnergy a - ε) ≤ liminf`!
  have hle_sub : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (d4GaussianEnergy a - ε) ≤
        liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop := by
    intro ε hε
    refine le_liminf_of_eventually_ennreal' ?_
    filter_upwards [heps ε hε] with T hT
    rw [orderedPairEnergy_gaussian_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal hT
  by_contra hlt
  push Not at hlt
  set L := liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop
  have hL_ne_top : L ≠ ⊤ := ne_top_of_lt hlt
  have hL_lt : L.toReal < d4GaussianEnergy a := by
    have h1 := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
    have hd4_nn : 0 ≤ d4GaussianEnergy a := tsum_nonneg fun _ => Real.exp_nonneg _
    rwa [ENNReal.toReal_ofReal hd4_nn] at h1
  set ε := (d4GaussianEnergy a - L.toReal) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hsub := hle_sub ε hε
  have htoR := ENNReal.toReal_mono hL_ne_top hsub
  have hd4_sub_nn : 0 ≤ d4GaussianEnergy a - ε := by
    dsimp [ε]; linarith [ENNReal.toReal_nonneg (a := L)]
  rw [ENNReal.toReal_ofReal hd4_sub_nn] at htoR
  dsimp [ε] at htoR; linarith

/-- **Main Theorem (Part 3 — Full-rank periodic rigidity for all `a > 0`):** -/
theorem main_theorem_periodic_rigidity_proof (S : FCCStack) {a : ℝ} (ha : 0 < a)
    (hper : IsFullRankPeriodic S.points)
    (heq : liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop =
      d4PairEnergy (gaussianPot a)) :
    IsRigidCopyOfD4 S.points := by
  by_contra hnot
  have hex : ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop,
      d4GaussianEnergy a + η ≤ orderedGaussianEnergy S a T := by
    rcases le_or_gt (13 / 10 : ℝ) a with ha13 | ha13
    · exact steep_periodic_rigidity S ha13 hper hnot
    · exact small_periodic_rigidity S ha ha13.le hper hnot
  rcases hex with ⟨η, hη, hev⟩
  have hlim_ge : ENNReal.ofReal (d4GaussianEnergy a + η) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop := by
    refine le_liminf_of_eventually_ennreal' ?_
    filter_upwards [hev] with T hT
    rw [orderedPairEnergy_gaussian_eq_ofReal]
    exact ENNReal.ofReal_le_ofReal hT
  rw [heq, d4PairEnergy_gaussian_eq_ofReal ha] at hlim_ge
  have htoR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hlim_ge
  have hd4_nn : 0 ≤ d4GaussianEnergy a := tsum_nonneg fun _ => Real.exp_nonneg _
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hd4_nn] at htoR
  linarith

/-- **Main Theorem (Part 4a — Positive Gaussian mixtures, unconditional):** -/
theorem main_theorem_positive_mixture_proof (S : FCCStack) {f : ℝ → ℝ≥0∞}
    (hf : IsPositiveGaussianMixture f) :
    d4PairEnergy f ≤ liminf (fun T : ℝ => orderedPairEnergy S f T) atTop :=
  positive_mixture_of_gaussian S (fun _ ha => (main_theorem_gaussian_lower_bound_proof S ha).2.1) hf

/-- **Main Theorem (Part 4b — Nonnegative completely monotone functions):** -/
theorem main_theorem_completely_monotone_proof (S : FCCStack) {f : ℝ → ℝ}
    (hf : IsCompletelyMonotoneOnIoi f) (hBW : BernsteinWidderHyp) :
    d4PairEnergy (fun r => ENNReal.ofReal (f r)) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (fun r => ENNReal.ofReal (f r)) T) atTop :=
  completely_monotone_of_mixture S
    (fun h => main_theorem_positive_mixture_proof S h) hf hBW

end D4LayerOptimality

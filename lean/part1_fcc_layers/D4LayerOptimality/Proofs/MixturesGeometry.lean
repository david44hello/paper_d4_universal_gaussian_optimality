-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Defs.Basic
public import D4LayerOptimality.Proofs.Poisson
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

@[expose] public section

open scoped Real ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Elementary helpers for `ℤ` induction, `liminf` in `ℝ≥0∞`, and `lintegral` -/

private lemma int_step_induction {P : ℤ → Prop}
    (h0 : P 0) (hup : ∀ j : ℤ, P j → P (j + 1)) (hdown : ∀ j : ℤ, P (j + 1) → P j) :
    ∀ j : ℤ, P j := by
  intro j
  cases j with
  | ofNat n =>
    induction n with
    | zero => exact h0
    | succ n ih =>
      have hsucc : Int.ofNat (n + 1) = Int.ofNat n + 1 := rfl
      rw [hsucc]
      exact hup _ ih
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : Int.negSucc 0 + 1 = 0 := by omega
      exact hdown (Int.negSucc 0) (by rwa [h1])
    | succ n ih =>
      have h1 : Int.negSucc (n + 1) + 1 = Int.negSucc n := by omega
      exact hdown (Int.negSucc (n + 1)) (by rwa [h1])

private lemma measurable_gaussianPot_nnreal (r : ℝ) :
    Measurable (fun a : NNReal => gaussianPot (a : ℝ) r) := by
  unfold gaussianPot
  exact (ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp ((NNReal.continuous_coe.neg).mul continuous_const))).measurable

private lemma measurable_finset_sum_ennreal {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    Measurable (fun a => ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using measurable_const
  | insert i s hi ih =>
    have hgi : Measurable (g i) := hg i (Finset.mem_insert_self i s)
    have hgs : Measurable (fun a => ∑ j ∈ s, g j a) :=
      ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hsum_eq : (fun a => ∑ j ∈ insert i s, g j a) = fun a => g i a + ∑ j ∈ s, g j a := by
      ext a; exact Finset.sum_insert hi
    rw [hsum_eq]
    exact hgi.add hgs

private lemma lintegral_finset_sum_ennreal {ι α : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) {g : ι → α → ℝ≥0∞} (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ a, ∑ i ∈ s, g i a ∂μ = ∑ i ∈ s, ∫⁻ a, g i a ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    have hgi : Measurable (g i) := hg i (Finset.mem_insert_self i s)
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [lintegral_add_left hgi, ih']

private lemma le_liminf_of_eventually_ennreal {α : Type*} {l : Filter α}
    {u : α → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ᶠ x in l, c ≤ u x) :
    c ≤ liminf u l := by
  rw [Filter.liminf_eq]
  exact le_sSup h

private lemma liminf_le_of_eventually_ennreal {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → ℝ≥0∞} {b : ℝ≥0∞} (h : ∀ᶠ x in l, u x ≤ b) :
    liminf u l ≤ b := by
  rw [Filter.liminf_eq]
  refine sSup_le ?_
  intro a ha
  rcases (ha.and h).exists with ⟨x, hax, hxb⟩
  exact le_trans hax hxb

private lemma liminf_le_liminf_comp_ennreal {α β : Type*} {l₁ : Filter α} {l₂ : Filter β}
    {u : β → ℝ≥0∞} {T : α → β} (hT : Tendsto T l₁ l₂) :
    liminf u l₂ ≤ liminf (fun n => u (T n)) l₁ := by
  rw [Filter.liminf_eq, Filter.liminf_eq]
  exact sSup_le_sSup fun c hc => hT.eventually hc

private lemma exists_ge_lt_of_liminf_lt_ennreal {u : ℝ → ℝ≥0∞} {b : ℝ≥0∞}
    (h : liminf u atTop < b) (M : ℝ) :
    ∃ t : ℝ, M ≤ t ∧ u t < b := by
  by_contra hnone
  push Not at hnone
  have hev : ∀ᶠ t : ℝ in atTop, b ≤ u t := Filter.eventually_atTop.mpr ⟨M, hnone⟩
  have hle : b ≤ liminf u atTop := le_liminf_of_eventually_ennreal hev
  exact not_le_of_gt h hle

private lemma ballPoints_ncard_eventually_ge (S : FCCStack) (M : ℕ) :
    ∀ᶠ T : ℝ in atTop, M + 1 ≤ (S.ballPoints T).ncard := by
  have hdens := (main_theorem_density_proof S).2
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hdens (1 / 4) (by norm_num)
  refine Filter.eventually_atTop.mpr ⟨max T₁ (max 1 ((M : ℝ) + 1)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTge1 : 1 ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTgeM : (M : ℝ) + 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 ≤ T := by linarith
  have hdist := hT₁ T hT1
  rw [Real.dist_eq, abs_lt] at hdist
  have hratio : (1 / 4 : ℝ) < ((S.ballPoints T).ncard : ℝ) /
      volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T) := by
    linarith [hdist.1]
  rw [volume_real_closedBall_fin4 hT0] at hratio
  have hvolpos : 0 < (Real.pi ^ 2 / 2) * T ^ 4 := by positivity
  have hcard_gt : (1 / 4 : ℝ) * ((Real.pi ^ 2 / 2) * T ^ 4) < ((S.ballPoints T).ncard : ℝ) :=
    (lt_div_iff₀ hvolpos).mp hratio
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcoef : (1 : ℝ) < (1 / 4 : ℝ) * (Real.pi ^ 2 / 2) := by nlinarith
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have hT3 : T ≤ T ^ 3 := by nlinarith
  have hT4 : T ≤ T ^ 4 := by nlinarith
  have hlt : (M : ℝ) + 1 < ((S.ballPoints T).ncard : ℝ) := by
    have hmul : T < (1 / 4 : ℝ) * ((Real.pi ^ 2 / 2) * T ^ 4) := by nlinarith
    linarith
  have hle : ((M + 1 : ℕ) : ℝ) ≤ ((S.ballPoints T).ncard : ℝ) := by
    push_cast
    exact hlt.le
  exact Nat.cast_le.mp hle

private lemma orderedPairEnergy_measurable_nnreal (S : FCCStack) (T : ℝ) :
    Measurable (fun a : NNReal => orderedPairEnergy S (gaussianPot (a : ℝ)) T) := by
  classical
  have hfin := S.ballPoints_finite T
  let e : S.ballPoints T ≃ hfin.toFinset :=
    { toFun := fun p => ⟨p.1, hfin.mem_toFinset.mpr p.2⟩
      invFun := fun p => ⟨p.1, hfin.mem_toFinset.mp p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype (S.ballPoints T) := Fintype.ofEquiv hfin.toFinset e.symm
  have hfun : (fun a : NNReal => orderedPairEnergy S (gaussianPot (a : ℝ)) T) =
      fun a : NNReal => ((S.ballPoints T).ncard : ℝ≥0∞)⁻¹ *
        ∑ p : S.ballPoints T, ∑ q : S.ballPoints T,
          if p.1 ≠ q.1 then gaussianPot (a : ℝ) (‖p.1 - q.1‖ ^ 2) else 0 := by
    ext a
    unfold orderedPairEnergy
    simp_rw [tsum_fintype]
    rw [div_eq_mul_inv, mul_comm]
  rw [hfun]
  refine (measurable_finset_sum_ennreal Finset.univ fun p _ =>
    measurable_finset_sum_ennreal Finset.univ fun q _ => ?_).const_mul _
  by_cases hpq : p.1 ≠ q.1
  · simp_rw [if_pos hpq]
    exact measurable_gaussianPot_nnreal (‖p.1 - q.1‖ ^ 2)
  · simp_rw [if_neg hpq]
    exact measurable_const

private lemma orderedPairEnergy_eq_lintegral (S : FCCStack) {f : ℝ → ℝ≥0∞}
    (μ : Measure NNReal)
    (hμ : ∀ r : ℝ, 0 < r → f r = ∫⁻ a : NNReal, gaussianPot (a : ℝ) r ∂μ)
    (T : ℝ) :
    orderedPairEnergy S f T =
      ∫⁻ a : NNReal, orderedPairEnergy S (gaussianPot (a : ℝ)) T ∂μ := by
  classical
  have hfin := S.ballPoints_finite T
  let e : S.ballPoints T ≃ hfin.toFinset :=
    { toFun := fun p => ⟨p.1, hfin.mem_toFinset.mpr p.2⟩
      invFun := fun p => ⟨p.1, hfin.mem_toFinset.mp p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  letI : Fintype (S.ballPoints T) := Fintype.ofEquiv hfin.toFinset e.symm
  have hpq_meas : ∀ p q : S.ballPoints T,
      Measurable (fun a : NNReal =>
        if p.1 ≠ q.1 then gaussianPot (a : ℝ) (‖p.1 - q.1‖ ^ 2) else 0) := by
    intro p q
    by_cases hpq : p.1 ≠ q.1
    · simp_rw [if_pos hpq]
      exact measurable_gaussianPot_nnreal (‖p.1 - q.1‖ ^ 2)
    · simp_rw [if_neg hpq]
      exact measurable_const
  have hpq_eq : ∀ p q : S.ballPoints T,
      (if p.1 ≠ q.1 then f (‖p.1 - q.1‖ ^ 2) else 0) =
      ∫⁻ a : NNReal, (if p.1 ≠ q.1 then gaussianPot (a : ℝ) (‖p.1 - q.1‖ ^ 2) else 0) ∂μ := by
    intro p q
    by_cases hpq : p.1 ≠ q.1
    · simp_rw [if_pos hpq]
      have hpos : 0 < ‖p.1 - q.1‖ ^ 2 := by
        have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hpq
        have hnorm : 0 < ‖p.1 - q.1‖ := norm_pos_iff.mpr hne
        positivity
      exact hμ _ hpos
    · simp_rw [if_neg hpq]
      simp
  have hsum_meas : Measurable (fun a : NNReal =>
      ∑ p : S.ballPoints T, ∑ q : S.ballPoints T,
        if p.1 ≠ q.1 then gaussianPot (a : ℝ) (‖p.1 - q.1‖ ^ 2) else 0) :=
    measurable_finset_sum_ennreal Finset.univ fun p _ =>
      measurable_finset_sum_ennreal Finset.univ fun q _ => hpq_meas p q
  unfold orderedPairEnergy
  simp_rw [tsum_fintype, div_eq_mul_inv]
  have hcomm : ∀ x : ℝ≥0∞,
      x * ((S.ballPoints T).ncard : ℝ≥0∞)⁻¹ = ((S.ballPoints T).ncard : ℝ≥0∞)⁻¹ * x :=
    fun x => mul_comm x _
  simp_rw [hcomm]
  rw [lintegral_const_mul _ hsum_meas]
  congr 1
  rw [lintegral_finset_sum_ennreal μ Finset.univ fun p _ =>
    measurable_finset_sum_ennreal Finset.univ fun q _ => hpq_meas p q]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [lintegral_finset_sum_ennreal μ Finset.univ fun q _ => hpq_meas p q]
  refine Finset.sum_congr rfl fun q _ => hpq_eq p q

private lemma d4PairEnergy_eq_lintegral {f : ℝ → ℝ≥0∞} (μ : Measure NNReal)
    (hμ : ∀ r : ℝ, 0 < r → f r = ∫⁻ a : NNReal, gaussianPot (a : ℝ) r ∂μ) :
    d4PairEnergy f = ∫⁻ a : NNReal, d4PairEnergy (gaussianPot (a : ℝ)) ∂μ := by
  unfold d4PairEnergy
  have hterm : ∀ v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 },
      f (‖toEuclid4 v.1‖ ^ 2) = ∫⁻ a : NNReal, gaussianPot (a : ℝ) (‖toEuclid4 v.1‖ ^ 2) ∂μ := by
    intro v
    have hne : toEuclid4 v.1 ≠ 0 := by
      intro h0
      apply v.2.2
      apply toEuclid4_injective
      rw [h0]
      ext i
      simp [toEuclid4]
    have hpos : 0 < ‖toEuclid4 v.1‖ ^ 2 := by
      have hnorm : 0 < ‖toEuclid4 v.1‖ := norm_pos_iff.mpr hne
      positivity
    exact hμ _ hpos
  simp_rw [hterm]
  exact (lintegral_tsum
    (f := fun (v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 }) (a : NNReal) =>
      gaussianPot (a : ℝ) (‖toEuclid4 v.1‖ ^ 2))
    fun v => (measurable_gaussianPot_nnreal (‖toEuclid4 v.1‖ ^ 2)).aemeasurable).symm

/-! ### Part 4a: Positive Gaussian mixtures from the Gaussian lower bound -/

/-- **Main Theorem Part 4a (Positive Gaussian Mixtures):**
Assuming the Gaussian lower bound for all `a > 0`, every positive Gaussian mixture
`f(r) = ∫_{[0,∞)} exp(-a r) dμ(a)` satisfies `d4PairEnergy f ≤ liminf_{T → ∞} orderedPairEnergy S f T`. -/
theorem positive_mixture_of_gaussian (S : FCCStack)
    (hgauss : ∀ a : ℝ, 0 < a →
      d4PairEnergy (gaussianPot a) ≤
        liminf (fun T : ℝ => orderedPairEnergy S (gaussianPot a) T) atTop)
    {f : ℝ → ℝ≥0∞} (hf : IsPositiveGaussianMixture f) :
    d4PairEnergy f ≤ liminf (fun T : ℝ => orderedPairEnergy S f T) atTop := by
  rcases hf with ⟨μ, hμ⟩
  have hμ' : ∀ r : ℝ, 0 < r → f r = ∫⁻ a : NNReal, gaussianPot (a : ℝ) r ∂μ := hμ
  by_cases h0 : μ ({0} : Set NNReal) = 0
  · let L : ℝ≥0∞ := liminf (fun T : ℝ => orderedPairEnergy S f T) atTop
    change d4PairEnergy f ≤ L
    by_cases hLtop : L = ⊤
    · rw [hLtop]
      exact le_top
    · have hex : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) ≤ t ∧
          orderedPairEnergy S f t < L + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        intro n
        have hlt : L < L + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
          ENNReal.lt_add_right hLtop (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1)))
        exact exists_ge_lt_of_liminf_lt_ennreal hlt (n : ℝ)
      let T : ℕ → ℝ := fun n => Classical.choose (hex n)
      have hT_ge : ∀ n : ℕ, (n : ℝ) ≤ T n := fun n => (Classical.choose_spec (hex n)).1
      have hT_lt : ∀ n : ℕ, orderedPairEnergy S f (T n) < L + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        fun n => (Classical.choose_spec (hex n)).2
      have hT_top : Tendsto T atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro B
        refine ⟨⌈B⌉₊, fun n hn => ?_⟩
        have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
        have h2 : (⌈B⌉₊ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        exact le_trans (le_trans h1 h2) (hT_ge n)
      have hliminf_sub_le :
          liminf (fun n : ℕ => orderedPairEnergy S f (T n)) atTop ≤ L := by
        let x : ℝ≥0∞ := liminf (fun n : ℕ => orderedPairEnergy S f (T n)) atTop
        change x ≤ L
        have hx_le : ∀ n : ℕ, x ≤ L + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          intro n
          refine liminf_le_of_eventually_ennreal (Filter.eventually_atTop.mpr ⟨n, fun k hk => ?_⟩)
          have hmono : ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.add_le_add_right hk 1))
          exact le_trans (hT_lt k).le (add_le_add le_rfl hmono)
        have hx_top : x ≠ ⊤ := by
          have hne : L + (((0 + 1 : ℕ) : ℝ≥0∞))⁻¹ ≠ ⊤ :=
            ENNReal.add_ne_top.mpr ⟨hLtop, ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero 0))⟩
          exact ne_top_of_le_ne_top hne (hx_le 0)
        have hx_real : x.toReal ≤ L.toReal := by
          by_contra hlt
          push Not at hlt
          have hdiff : 0 < x.toReal - L.toReal := sub_pos.mpr hlt
          let n : ℕ := ⌈(1 : ℝ) / (x.toReal - L.toReal)⌉₊
          have hinv_top : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≠ ⊤ :=
            ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
          have hle := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hLtop, hinv_top⟩) (hx_le n)
          rw [ENNReal.toReal_add hLtop hinv_top, ENNReal.toReal_inv, ENNReal.toReal_natCast] at hle
          have hn : 1 / (x.toReal - L.toReal) < ((n + 1 : ℕ) : ℝ) := by
            have hceil : 1 / (x.toReal - L.toReal) ≤ (n : ℝ) := Nat.le_ceil _
            push_cast
            linarith
          have hinv : ((n + 1 : ℕ) : ℝ)⁻¹ < x.toReal - L.toReal := by
            rw [inv_eq_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
            have hmul := (div_lt_iff₀ hdiff).mp hn
            linarith
          linarith
        rw [← ENNReal.ofReal_toReal hx_top, ← ENNReal.ofReal_toReal hLtop]
        exact ENNReal.ofReal_le_ofReal hx_real
      have hae_ne : ∀ᵐ a : NNReal ∂μ, a ≠ 0 := by
        rw [ae_iff]
        simpa using h0
      have hae_le : ∀ᵐ a : NNReal ∂μ,
          d4PairEnergy (gaussianPot (a : ℝ)) ≤
            liminf (fun n : ℕ => orderedPairEnergy S (gaussianPot (a : ℝ)) (T n)) atTop := by
        filter_upwards [hae_ne] with a ha
        have hapos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha)
        exact le_trans (hgauss (a : ℝ) hapos) (liminf_le_liminf_comp_ennreal hT_top)
      have hfatou :
          ∫⁻ a : NNReal,
              liminf (fun n : ℕ => orderedPairEnergy S (gaussianPot (a : ℝ)) (T n)) atTop ∂μ ≤
            liminf (fun n : ℕ =>
              ∫⁻ a : NNReal, orderedPairEnergy S (gaussianPot (a : ℝ)) (T n) ∂μ) atTop :=
        MeasureTheory.lintegral_liminf_le (fun n => orderedPairEnergy_measurable_nnreal S (T n))
      calc d4PairEnergy f
          = ∫⁻ a : NNReal, d4PairEnergy (gaussianPot (a : ℝ)) ∂μ :=
            d4PairEnergy_eq_lintegral μ hμ'
        _ ≤ ∫⁻ a : NNReal,
              liminf (fun n : ℕ => orderedPairEnergy S (gaussianPot (a : ℝ)) (T n)) atTop ∂μ :=
            lintegral_mono_ae hae_le
        _ ≤ liminf (fun n : ℕ =>
              ∫⁻ a : NNReal, orderedPairEnergy S (gaussianPot (a : ℝ)) (T n) ∂μ) atTop :=
            hfatou
        _ = liminf (fun n : ℕ => orderedPairEnergy S f (T n)) atTop := by
            simp_rw [← orderedPairEnergy_eq_lintegral S μ hμ']
        _ ≤ L := hliminf_sub_le
  · let c : ℝ≥0∞ := μ ({0} : Set NNReal)
    have hc_ne : c ≠ 0 := h0
    have hfr : ∀ r : ℝ, 0 < r → c ≤ f r := by
      intro r hr
      rw [hμ' r hr]
      have hle : ({0} : Set NNReal).indicator (fun _ => (1 : ℝ≥0∞)) ≤
          fun a : NNReal => gaussianPot (a : ℝ) r := by
        intro a
        by_cases ha : a = 0
        · subst ha
          rw [Set.indicator_of_mem (Set.mem_singleton (0 : NNReal))]
          simp [gaussianPot]
        · rw [Set.indicator_of_notMem (by simpa using ha)]
          exact zero_le
      calc c = 1 * μ ({0} : Set NNReal) := (one_mul c).symm
        _ = ∫⁻ a : NNReal, ({0} : Set NNReal).indicator (fun _ => (1 : ℝ≥0∞)) a ∂μ :=
            (lintegral_indicator_const (measurableSet_singleton (0 : NNReal)) (1 : ℝ≥0∞)).symm
        _ ≤ ∫⁻ a : NNReal, gaussianPot (a : ℝ) r ∂μ := lintegral_mono hle
    have hlower_T : ∀ (T : ℝ), 1 ≤ (S.ballPoints T).ncard →
        (((S.ballPoints T).ncard - 1 : ℕ) : ℝ≥0∞) * c ≤ orderedPairEnergy S f T := by
      classical
      intro T hcard_ge
      have hfin := S.ballPoints_finite T
      let e : S.ballPoints T ≃ hfin.toFinset :=
        { toFun := fun p => ⟨p.1, hfin.mem_toFinset.mpr p.2⟩
          invFun := fun p => ⟨p.1, hfin.mem_toFinset.mp p.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      letI : Fintype (S.ballPoints T) := Fintype.ofEquiv hfin.toFinset e.symm
      have hcard_eq : Fintype.card (S.ballPoints T) = (S.ballPoints T).ncard := by
        rw [Fintype.card_congr e, Fintype.card_coe, ← Set.ncard_eq_toFinset_card (S.ballPoints T) hfin]
      let N : ℕ := (S.ballPoints T).ncard
      have hN : N ≠ 0 := by omega
      have hsum_ge :
          (N : ℝ≥0∞) * (((N - 1 : ℕ) : ℝ≥0∞) * c) ≤
          ∑' p : S.ballPoints T, ∑' q : S.ballPoints T,
            if p.1 ≠ q.1 then f (‖p.1 - q.1‖ ^ 2) else 0 := by
        simp_rw [tsum_fintype]
        dsimp only [N]
        rw [← hcard_eq]
        calc (Fintype.card (S.ballPoints T) : ℝ≥0∞) *
              (((Fintype.card (S.ballPoints T) - 1 : ℕ) : ℝ≥0∞) * c)
            = ∑ _p : S.ballPoints T,
                (((Fintype.card (S.ballPoints T) - 1 : ℕ) : ℝ≥0∞) * c) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ ∑ p : S.ballPoints T, ∑ q : S.ballPoints T,
                if p.1 ≠ q.1 then f (‖p.1 - q.1‖ ^ 2) else 0 := by
              refine Finset.sum_le_sum fun p _ => ?_
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
                if_neg (not_not.mpr rfl), zero_add]
              have herase : (((Fintype.card (S.ballPoints T) - 1 : ℕ) : ℝ≥0∞) * c) =
                  ∑ _q ∈ Finset.univ.erase p, c := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p),
                  Finset.card_univ, nsmul_eq_mul]
              rw [herase]
              refine Finset.sum_le_sum fun q hq => ?_
              have hpq : p.1 ≠ q.1 := by
                intro heq
                exact (Finset.mem_erase.mp hq).1 (Subtype.ext heq.symm)
              rw [if_pos hpq]
              have hpos : 0 < ‖p.1 - q.1‖ ^ 2 := by
                have hne : p.1 - q.1 ≠ 0 := sub_ne_zero.mpr hpq
                have hnorm : 0 < ‖p.1 - q.1‖ := norm_pos_iff.mpr hne
                positivity
              exact hfr _ hpos
      unfold orderedPairEnergy
      calc (((N - 1 : ℕ) : ℝ≥0∞) * c)
          = ((N : ℝ≥0∞) * (((N - 1 : ℕ) : ℝ≥0∞) * c)) / (N : ℝ≥0∞) := by
            rw [div_eq_mul_inv, mul_comm (N : ℝ≥0∞), mul_assoc,
              ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hN) (ENNReal.natCast_ne_top N), mul_one]
        _ ≤ (∑' p : S.ballPoints T, ∑' q : S.ballPoints T,
              if p.1 ≠ q.1 then f (‖p.1 - q.1‖ ^ 2) else 0) / (N : ℝ≥0∞) :=
            ENNReal.div_le_div_right hsum_ge (N : ℝ≥0∞)
    let L : ℝ≥0∞ := liminf (fun T : ℝ => orderedPairEnergy S f T) atTop
    have hM : ∀ M : ℕ, (M : ℝ≥0∞) * c ≤ L := by
      intro M
      refine le_liminf_of_eventually_ennreal ?_
      filter_upwards [ballPoints_ncard_eventually_ge S M] with T hT
      have h1 : 1 ≤ (S.ballPoints T).ncard := by omega
      have hsub : M ≤ (S.ballPoints T).ncard - 1 := by omega
      have hmul : (M : ℝ≥0∞) * c ≤ (((S.ballPoints T).ncard - 1 : ℕ) : ℝ≥0∞) * c :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsub) zero_le
      exact le_trans hmul (hlower_T T h1)
    have hLtop : L = ⊤ := by
      by_contra hne
      by_cases hctop : c = ⊤
      · have h1 := hM 1
        rw [Nat.cast_one, one_mul, hctop, top_le_iff] at h1
        exact hne h1
      · have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc_ne hctop
        let M : ℕ := ⌈L.toReal / c.toReal⌉₊ + 1
        have hle := ENNReal.toReal_mono hne (hM M)
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hle
        have hMgt : L.toReal / c.toReal < (M : ℝ) := by
          have hceil : L.toReal / c.toReal ≤ (⌈L.toReal / c.toReal⌉₊ : ℝ) := Nat.le_ceil _
          push_cast [M]
          linarith
        have hmul : L.toReal < (M : ℝ) * c.toReal := (div_lt_iff₀ hc_pos).mp hMgt
        linarith
    change d4PairEnergy f ≤ L
    rw [hLtop]
    exact le_top

/-! ### Part 4b: Completely monotone functions from positive Gaussian mixtures -/

/-- **Main Theorem Part 4b (Completely Monotone Functions):**
Given the positive Gaussian mixture theorem and the Hausdorff–Bernstein–Widder representation,
every completely monotone function on `(0, ∞)` satisfies the `D₄` pair-energy lower bound. -/
theorem completely_monotone_of_mixture (S : FCCStack)
    (hmix : ∀ {f : ℝ → ℝ≥0∞}, IsPositiveGaussianMixture f →
      d4PairEnergy f ≤ liminf (fun T : ℝ => orderedPairEnergy S f T) atTop)
    {f : ℝ → ℝ} (hf : IsCompletelyMonotoneOnIoi f) (hBW : BernsteinWidderHyp) :
    d4PairEnergy (fun r => ENNReal.ofReal (f r)) ≤
      liminf (fun T : ℝ => orderedPairEnergy S (fun r => ENNReal.ofReal (f r)) T) atTop :=
  hmix (hBW f hf)

/-! ### Part 3a: Full-rank periodicity implies a vertical shift period -/

private lemma embedLayer_add (x₁ x₂ : EuclideanSpace ℝ (Fin 3)) (z₁ z₂ : ℝ) :
    embedLayer x₁ z₁ + embedLayer x₂ z₂ = embedLayer (x₁ + x₂) (z₁ + z₂) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change embedLayer x₁ z₁ (Fin.last 3) + embedLayer x₂ z₂ (Fin.last 3) =
      embedLayer (x₁ + x₂) (z₁ + z₂) (Fin.last 3)
    simp only [embedLayer_apply_last]
  · intro j
    change embedLayer x₁ z₁ j.castSucc + embedLayer x₂ z₂ j.castSucc =
      embedLayer (x₁ + x₂) (z₁ + z₂) j.castSucc
    simp only [embedLayer_apply_castSucc, PiLp.add_apply]

private lemma embedLayer_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    c • embedLayer x z = embedLayer (c • x) (c * z) := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · change c * embedLayer x z (Fin.last 3) = embedLayer (c • x) (c * z) (Fin.last 3)
    simp only [embedLayer_apply_last]
  · intro j
    change c * embedLayer x z j.castSucc = embedLayer (c • x) (c * z) j.castSucc
    simp only [embedLayer_apply_castSucc, PiLp.smul_apply, smul_eq_mul]

private noncomputable def proj3 (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 => x i.castSucc)

private lemma embedLayer_proj3 (x : EuclideanSpace ℝ (Fin 4)) :
    embedLayer (proj3 x) (x (Fin.last 3)) = x := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · exact embedLayer_apply_last (proj3 x) (x (Fin.last 3))
  · intro j
    rw [embedLayer_apply_castSucc]
    rfl

private lemma proj3_embedLayer (x : EuclideanSpace ℝ (Fin 3)) (z : ℝ) :
    proj3 (embedLayer x z) = x := by
  ext i
  change embedLayer x z i.castSucc = x i
  exact embedLayer_apply_castSucc x z i

private lemma proj3_add (x y : EuclideanSpace ℝ (Fin 4)) :
    proj3 (x + y) = proj3 x + proj3 y := by
  ext i; rfl

private lemma proj3_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    proj3 (c • x) = c • proj3 x := by
  ext i; rfl

/-- **Full-Rank Periodic Vertical Period:**
Any full-rank periodic `FCCStack` admits a positive integer layer period `m₀ > 0` and a
horizontal vector `v₀ ∈ ℝ³` such that `S.z (j + m₀) = S.z j + m₀` and
`S.layerSet (j + m₀) = (· + embedLayer v₀ m₀) '' S.layerSet j` for all `j : ℤ`. -/
theorem fullRankPeriodic_vertical_period (S : FCCStack) (hper : IsFullRankPeriodic S.points) :
    ∃ (m₀ : ℕ) (v₀ : EuclideanSpace ℝ (Fin 3)),
      0 < m₀ ∧
      (∀ j : ℤ, S.z (j + m₀) = S.z j + (m₀ : ℝ)) ∧
      (∀ j : ℤ, S.layerSet (j + m₀) =
        (fun p => p + embedLayer v₀ (m₀ : ℝ)) '' S.layerSet j) := by
  rcases hper with ⟨w, hli, htrans⟩
  have hex_nz : ∃ k : Fin 4, w k (Fin.last 3) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hli3 : LinearIndependent ℝ (fun k : Fin 4 => proj3 (w k)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      apply Fintype.linearIndependent_iff.mp hli c
      ext i
      refine Fin.lastCases ?_ ?_ i
      · change (∑ k : Fin 4, c k • w k) (Fin.last 3) = (0 : EuclideanSpace ℝ (Fin 4)) (Fin.last 3)
        simp only [PiLp.zero_apply]
        have hsum_eval : (∑ k : Fin 4, c k • w k) (Fin.last 3) =
            ∑ k : Fin 4, c k * w k (Fin.last 3) := by
          simp [Fin.sum_univ_four]
        rw [hsum_eval]
        have hall' : ∀ k : Fin 4, w k 3 = 0 := hall
        simp [hall']
      · intro j
        have hj := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) => y j) hc
        have hsum_eval4 : (∑ k : Fin 4, c k • w k) j.castSucc =
            ∑ k : Fin 4, c k * w k j.castSucc := by
          simp [Fin.sum_univ_four]
        have hsum_eval3 : (∑ k : Fin 4, c k • proj3 (w k)) j =
            ∑ k : Fin 4, c k * w k j.castSucc := by
          simp [proj3, Fin.sum_univ_four]
        rw [hsum_eval3] at hj
        change (∑ k : Fin 4, c k • w k) j.castSucc = (0 : EuclideanSpace ℝ (Fin 4)) j.castSucc
        rw [hsum_eval4]
        simpa using hj
    have hcard := hli3.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at hcard
    omega
  rcases hex_nz with ⟨k₀, hk₀⟩
  let t : EuclideanSpace ℝ (Fin 4) := if 0 < w k₀ (Fin.last 3) then w k₀ else -w k₀
  have ht_pos : 0 < t (Fin.last 3) := by
    dsimp [t]
    split_ifs with hpos
    · exact hpos
    · push Not at hpos
      have hlt : w k₀ (Fin.last 3) < 0 := lt_of_le_of_ne hpos hk₀
      change 0 < -(w k₀ (Fin.last 3))
      linarith
  have ht_pres : ∀ x : EuclideanSpace ℝ (Fin 4), x ∈ S.points ↔ x + t ∈ S.points := by
    intro x
    dsimp [t]
    split_ifs with hpos
    · exact htrans k₀ x
    · have hback := (htrans k₀ (x - w k₀)).symm
      simpa [sub_eq_add_neg, add_assoc] using hback
  let v₀ : EuclideanSpace ℝ (Fin 3) := proj3 t
  let h : ℝ := t (Fin.last 3)
  have ht_eq : t = embedLayer v₀ h := (embedLayer_proj3 t).symm
  have hzero_D3 : (0 : Fin 3 → ℤ) ∈ D3 := ⟨0, by simp⟩
  have hshift_fwd : ∀ j : ℤ, ∃ j' : ℤ, S.z j' = S.z j + h := by
    intro j
    let p : EuclideanSpace ℝ (Fin 4) := embedLayer (S.O j (toEuclid3 0) + S.b j) (S.z j)
    have hp : p ∈ S.points :=
      Set.mem_iUnion.mpr ⟨j, ⟨0, hzero_D3, rfl⟩⟩
    have hpt : p + t ∈ S.points := (ht_pres p).mp hp
    rcases Set.mem_iUnion.mp hpt with ⟨j', v', _, hpeq⟩
    refine ⟨j', ?_⟩
    have hlast := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) => y (Fin.last 3)) hpeq
    rw [embedLayer_apply_last] at hlast
    have hpl : p (Fin.last 3) = S.z j := embedLayer_apply_last _ _
    change p (Fin.last 3) + t (Fin.last 3) = S.z j' at hlast
    rw [hpl] at hlast
    exact hlast.symm
  have hshift_bwd : ∀ j' : ℤ, ∃ j : ℤ, S.z j' = S.z j + h := by
    intro j'
    let p : EuclideanSpace ℝ (Fin 4) := embedLayer (S.O j' (toEuclid3 0) + S.b j') (S.z j')
    have hp : p ∈ S.points :=
      Set.mem_iUnion.mpr ⟨j', ⟨0, hzero_D3, rfl⟩⟩
    have hpt : p - t ∈ S.points := (ht_pres (p - t)).mpr (by simpa [sub_add_cancel] using hp)
    rcases Set.mem_iUnion.mp hpt with ⟨j, v, _, hpeq⟩
    refine ⟨j, ?_⟩
    have hlast := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) => y (Fin.last 3)) hpeq
    have hpl : p (Fin.last 3) = S.z j' := embedLayer_apply_last _ _
    have hrl : embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j) (Fin.last 3) = S.z j :=
      embedLayer_apply_last _ _
    change p (Fin.last 3) - t (Fin.last 3) =
      embedLayer (S.O j (toEuclid3 v) + S.b j) (S.z j) (Fin.last 3) at hlast
    rw [hpl, hrl] at hlast
    change S.z j' - h = S.z j at hlast
    linarith
  let φ : ℤ → ℤ := fun j => Classical.choose (hshift_fwd j)
  have hφ_eq : ∀ j : ℤ, S.z (φ j) = S.z j + h := fun j => Classical.choose_spec (hshift_fwd j)
  have hφ_strictMono : StrictMono φ := by
    intro j₁ j₂ hj
    have h1 : S.z (φ j₁) < S.z (φ j₂) := by
      rw [hφ_eq, hφ_eq]
      linarith [S.z_strictMono hj]
    exact S.z_strictMono.lt_iff_lt.mp h1
  have hφ_surj : Function.Surjective φ := by
    intro j'
    rcases hshift_bwd j' with ⟨j, hj⟩
    refine ⟨j, S.z_strictMono.injective ?_⟩
    rw [hφ_eq, hj]
  have hφ_step : ∀ j : ℤ, φ (j + 1) = φ j + 1 := by
    intro j
    have hlt : φ j < φ (j + 1) := hφ_strictMono (by omega)
    by_contra hne
    have hgt : φ j + 1 < φ (j + 1) := by omega
    rcases hφ_surj (φ j + 1) with ⟨r, hr⟩
    have hr1 : j < r := hφ_strictMono.lt_iff_lt.mp (by omega)
    have hr2 : r < j + 1 := hφ_strictMono.lt_iff_lt.mp (by omega)
    omega
  have hφ_add : ∀ j : ℤ, φ j = j + φ 0 := by
    refine int_step_induction (by omega) ?_ ?_
    · intro j ih
      rw [hφ_step, ih]
      omega
    · intro j ih
      have hstep := hφ_step j
      omega
  have hφ0_pos : 0 < φ 0 := by
    have h1 : S.z 0 < S.z (φ 0) := by
      rw [hφ_eq]
      linarith
    exact S.z_strictMono.lt_iff_lt.mp h1
  let m₀ : ℕ := (φ 0).toNat
  have hm₀_pos : 0 < m₀ := by omega
  have hm₀_cast : (m₀ : ℤ) = φ 0 := by omega
  have hz_shift : ∀ j : ℤ, S.z (j + m₀) = S.z j + h := by
    intro j
    rw [hm₀_cast, ← hφ_add j, hφ_eq j]
  have hz_mul : ∀ n : ℕ, S.z ((n * m₀ : ℕ) : ℤ) = S.z 0 + (n : ℝ) * h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hcast : (((n + 1) * m₀ : ℕ) : ℤ) = ((n * m₀ : ℕ) : ℤ) + (m₀ : ℤ) := by
        push_cast
        ring
      rw [hcast, hz_shift, ih]
      push_cast
      ring
  have hh_eq : h = (m₀ : ℝ) := by
    let u : ℕ → ℤ := fun n => ((n * m₀ : ℕ) : ℤ)
    have hu_top : Tendsto u atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro B
      refine ⟨B.toNat, fun n hn => ?_⟩
      have h1 : B ≤ (B.toNat : ℤ) := by omega
      have h2 : (B.toNat : ℤ) ≤ (n : ℤ) := Int.ofNat_le.mpr hn
      have h3 : (n : ℤ) ≤ ((n * m₀ : ℕ) : ℤ) := by
        have : n ≤ n * m₀ := Nat.le_mul_of_pos_right n hm₀_pos
        exact Int.ofNat_le.mpr this
      exact le_trans (le_trans h1 h2) h3
    have ht1 : Tendsto (fun n : ℕ => S.z (u n) / (u n : ℝ)) atTop (nhds 1) :=
      S.z_asymptotic_top.comp hu_top
    have ht2 : Tendsto (fun n : ℕ => S.z (u n) / (u n : ℝ)) atTop (nhds (h / (m₀ : ℝ))) := by
      have hlim : Tendsto (fun n : ℕ => (S.z 0 / (m₀ : ℝ)) / (n : ℝ) + h / (m₀ : ℝ))
          atTop (nhds (0 + h / (m₀ : ℝ))) :=
        (tendsto_const_div_atTop_nhds_zero_nat (S.z 0 / (m₀ : ℝ))).add tendsto_const_nhds
      rw [zero_add] at hlim
      refine hlim.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hm0 : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [u]
      rw [hz_mul n]
      push_cast
      field_simp [hn0, hm0]
    have heq : (1 : ℝ) = h / (m₀ : ℝ) := tendsto_nhds_unique ht1 ht2
    have hm0 : (m₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmul := (eq_div_iff hm0).mp heq
    linarith
  have ht_eq' : t = embedLayer v₀ (m₀ : ℝ) := by
    rw [← hh_eq]
    exact ht_eq
  refine ⟨m₀, v₀, hm₀_pos, ?_, ?_⟩
  · intro j
    rw [hz_shift j, hh_eq]
  · intro j
    ext q
    constructor
    · intro hq
      have hq_pts : q ∈ S.points := Set.mem_iUnion.mpr ⟨j + m₀, hq⟩
      have hqt_pts : q - t ∈ S.points :=
        (ht_pres (q - t)).mpr (by simpa [sub_add_cancel] using hq_pts)
      rcases Set.mem_iUnion.mp hqt_pts with ⟨k, hk⟩
      have hk_eq : k = j := by
        rcases hq with ⟨v₁, _, hqeq⟩
        rcases hk with ⟨v₂, _, hkeq⟩
        have hlast := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) => y (Fin.last 3)) hkeq
        have hql : q (Fin.last 3) = S.z (j + m₀) := by
          rw [hqeq]
          exact embedLayer_apply_last _ _
        have hkl : embedLayer (S.O k (toEuclid3 v₂) + S.b k) (S.z k) (Fin.last 3) = S.z k :=
          embedLayer_apply_last _ _
        change q (Fin.last 3) - t (Fin.last 3) =
          embedLayer (S.O k (toEuclid3 v₂) + S.b k) (S.z k) (Fin.last 3) at hlast
        rw [hql, hkl] at hlast
        change S.z (j + m₀) - h = S.z k at hlast
        apply S.z_strictMono.injective
        linarith [hz_shift j]
      subst hk_eq
      refine ⟨q - t, hk, ?_⟩
      dsimp only
      rw [← ht_eq', sub_add_cancel]
    · rintro ⟨p, hp, rfl⟩
      rw [← ht_eq']
      have hp_pts : p ∈ S.points := Set.mem_iUnion.mpr ⟨j, hp⟩
      have hpt_pts : p + t ∈ S.points := (ht_pres p).mp hp_pts
      rcases Set.mem_iUnion.mp hpt_pts with ⟨k, hk⟩
      have hk_eq : k = j + m₀ := by
        rcases hp with ⟨v₁, _, hpeq⟩
        rcases hk with ⟨v₂, _, hkeq⟩
        have hlast := congr_arg (fun y : EuclideanSpace ℝ (Fin 4) => y (Fin.last 3)) hkeq
        have hpl : p (Fin.last 3) = S.z j := by
          rw [hpeq]
          exact embedLayer_apply_last _ _
        have hkl : embedLayer (S.O k (toEuclid3 v₂) + S.b k) (S.z k) (Fin.last 3) = S.z k :=
          embedLayer_apply_last _ _
        change p (Fin.last 3) + t (Fin.last 3) =
          embedLayer (S.O k (toEuclid3 v₂) + S.b k) (S.z k) (Fin.last 3) at hlast
        rw [hpl, hkl] at hlast
        change S.z j + h = S.z k at hlast
        apply S.z_strictMono.injective
        linarith [hz_shift j]
      rwa [← hk_eq]

/-! ### Part 3b: Cube-frequency rigidity yields a rigid copy of `D₄` -/

private lemma cos_two_pi_mul_eq_neg_one {t : ℝ} (h : Real.cos (2 * Real.pi * t) = -1) :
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
    · have hanti := Real.strictAntiOn_cos
        ⟨by nlinarith, hlt.le⟩ ⟨hpi.le, le_rfl⟩ hlt
      rw [hcos_u, Real.cos_pi] at hanti
      exact lt_irrefl _ hanti
    · have hmem1 : 2 * Real.pi - 2 * Real.pi * u ∈ Set.Icc 0 Real.pi :=
        ⟨by nlinarith, by linarith⟩
      have hlt2 : 2 * Real.pi - 2 * Real.pi * u < Real.pi := by linarith
      have hanti := Real.strictAntiOn_cos hmem1 ⟨hpi.le, le_rfl⟩ hlt2
      rw [Real.cos_two_pi_sub, hcos_u, Real.cos_pi] at hanti
      exact lt_irrefl _ hanti
  refine ⟨k, ?_⟩
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hu_half : u = 1 / 2 := by
    have : 2 * u = 1 := by
      apply mul_left_cancel₀ hpi_ne
      linarith
    linarith
  dsimp [u] at hu_half
  linarith

private lemma dualHalfVec_injective : Function.Injective dualHalfVec := by
  intro m₁ m₂ h
  ext i
  have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) => x i) h
  simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
  exact Int.cast_injective (by linarith : (m₁ i : ℝ) = (m₂ i : ℝ))

private lemma mem_shellHalf_three_iff (m : Fin 3 → ℤ) :
    m ∈ shellHalf 3 ↔ ∀ i : Fin 3, m i = -1 ∨ m i = 0 := by
  rw [shellHalf_three_eq, Fintype.mem_piFinset]
  simp

private noncomputable def stdBasis3 (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k : Fin 3 => if k = i then (1 : ℝ) else 0)

private lemma stdBasis3_norm_sq (i : Fin 3) : ‖stdBasis3 i‖ ^ 2 = 1 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  fin_cases i <;> simp [stdBasis3]

private lemma toEuclid3_eq_lincomb (v : Fin 3 → ℤ) :
    toEuclid3 v =
      (v 0 : ℝ) • stdBasis3 0 + (v 1 : ℝ) • stdBasis3 1 + (v 2 : ℝ) • stdBasis3 2 := by
  ext i
  fin_cases i <;> simp [toEuclid3, stdBasis3]

private lemma inner_stdBasis3_left (i : Fin 3) (d : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ (stdBasis3 i) d = d i := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases i <;> simp [stdBasis3, RCLike.inner_apply, conj_trivial]

private lemma dualHalfVec_sub_eq_toEuclid3 (a b : Fin 3 → ℤ) :
    dualHalfVec a - dualHalfVec b = toEuclid3 (fun i => a i - b i) := by
  ext i
  simp only [PiLp.sub_apply, dualHalfVec, toEuclid3, WithLp.ofLp_toLp, Int.cast_sub]
  ring

private lemma cube_preserving_symm
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hU : ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3, U (dualHalfVec m₁) = dualHalfVec m₂) :
    ∀ m₂ ∈ shellHalf 3, ∃ m₁ ∈ shellHalf 3, U.symm (dualHalfVec m₂) = dualHalfVec m₁ := by
  let T := { m : Fin 3 → ℤ // m ∈ shellHalf 3 }
  let f : T → T := fun m => ⟨Classical.choose (hU m.1 m.2), (Classical.choose_spec (hU m.1 m.2)).1⟩
  have hf_spec : ∀ m : T, U (dualHalfVec m.1) = dualHalfVec (f m).1 :=
    fun m => (Classical.choose_spec (hU m.1 m.2)).2
  have hf_inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    apply dualHalfVec_injective
    apply U.injective
    rw [hf_spec a, hf_spec b, hab]
  have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
  intro m₂ hm₂
  rcases hf_surj ⟨m₂, hm₂⟩ with ⟨m₁, hm₁⟩
  refine ⟨m₁.1, m₁.2, ?_⟩
  have h1 : U (dualHalfVec m₁.1) = dualHalfVec m₂ := by
    rw [hf_spec m₁, hm₁]
  have h2 := congr_arg U.symm h1
  simpa using h2.symm

private lemma cube_preserving_maps_toEuclid3_parity
    (U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hU : ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3, U (dualHalfVec m₁) = dualHalfVec m₂)
    (v : Fin 3 → ℤ) :
    ∃ v' : Fin 3 → ℤ,
      U (toEuclid3 v) = toEuclid3 v' ∧
      (Even (v' 0 + v' 1 + v' 2) ↔ Even (v 0 + v 1 + v 2)) := by
  let m0 : Fin 3 → ℤ := fun _ => 0
  have hm0 : m0 ∈ shellHalf 3 := (mem_shellHalf_three_iff m0).mpr fun _ => Or.inr rfl
  let mStep : Fin 3 → (Fin 3 → ℤ) := fun i k => if k = i then -1 else 0
  have hmStep : ∀ i : Fin 3, mStep i ∈ shellHalf 3 := by
    intro i
    rw [mem_shellHalf_three_iff]
    intro k
    dsimp [mStep]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdiff_std : ∀ i : Fin 3, dualHalfVec m0 - dualHalfVec (mStep i) = stdBasis3 i := by
    intro i
    ext k
    simp only [PiLp.sub_apply, dualHalfVec, stdBasis3, WithLp.ofLp_toLp, m0, mStep]
    split_ifs <;> norm_num
  have hbasis : ∀ i : Fin 3, ∃ w : Fin 3 → ℤ,
      U (stdBasis3 i) = toEuclid3 w ∧ Odd (w 0 + w 1 + w 2) := by
    intro i
    rcases hU m0 hm0 with ⟨a, _, ha⟩
    rcases hU (mStep i) (hmStep i) with ⟨b, _, hb⟩
    let w : Fin 3 → ℤ := fun k => a k - b k
    have hUw : U (stdBasis3 i) = toEuclid3 w := by
      rw [← hdiff_std i, map_sub, ha, hb, dualHalfVec_sub_eq_toEuclid3]
    have hnorm : ‖toEuclid3 w‖ ^ 2 = 1 := by
      rw [← hUw, U.norm_map, stdBasis3_norm_sq i]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
    simp only [toEuclid3, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs] at hnorm
    have hsq_int : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
      apply Int.cast_injective (α := ℝ)
      push_cast
      exact hnorm
    have hodd : Odd (w 0 + w 1 + w 2) := by
      rw [← Int.not_even_iff_odd]
      rintro ⟨k, hk⟩
      have h1 : (w 0 + w 1 + w 2) ^ 2 =
          (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 + 2 * (w 0 * w 1 + w 1 * w 2 + w 2 * w 0) := by ring
      have h2 : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      rw [hk, h2, hsq_int] at h1
      omega
    exact ⟨w, hUw, hodd⟩
  rcases hbasis 0 with ⟨w0, hw0, ho0⟩
  rcases hbasis 1 with ⟨w1, hw1, ho1⟩
  rcases hbasis 2 with ⟨w2, hw2, ho2⟩
  let v' : Fin 3 → ℤ := fun k => v 0 * w0 k + v 1 * w1 k + v 2 * w2 k
  refine ⟨v', ?_, ?_⟩
  · rw [toEuclid3_eq_lincomb v, map_add, map_add, map_smul, map_smul, map_smul, hw0, hw1, hw2]
    ext k
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclid3, WithLp.ofLp_toLp, v',
      Int.cast_add, Int.cast_mul]
  · rcases ho0 with ⟨q0, hq0⟩
    rcases ho1 with ⟨q1, hq1⟩
    rcases ho2 with ⟨q2, hq2⟩
    have hsum : v' 0 + v' 1 + v' 2 =
        (v 0 + v 1 + v 2) + 2 * (v 0 * q0 + v 1 * q1 + v 2 * q2) := by
      dsimp [v']
      calc (v 0 * w0 0 + v 1 * w1 0 + v 2 * w2 0) +
            (v 0 * w0 1 + v 1 * w1 1 + v 2 * w2 1) +
            (v 0 * w0 2 + v 1 * w1 2 + v 2 * w2 2)
          = v 0 * (w0 0 + w0 1 + w0 2) + v 1 * (w1 0 + w1 1 + w1 2) +
              v 2 * (w2 0 + w2 1 + w2 2) := by ring
        _ = v 0 * (2 * q0 + 1) + v 1 * (2 * q1 + 1) + v 2 * (2 * q2 + 1) := by
            rw [hq0, hq1, hq2]
        _ = (v 0 + v 1 + v 2) + 2 * (v 0 * q0 + v 1 * q1 + v 2 * q2) := by ring
    rw [hsum]
    constructor
    · rintro ⟨r, hr⟩
      exact ⟨r - (v 0 * q0 + v 1 * q1 + v 2 * q2), by omega⟩
    · rintro ⟨r, hr⟩
      exact ⟨r + (v 0 * q0 + v 1 * q1 + v 2 * q2), by omega⟩

private lemma shift_odd_of_cos_neg_one (d : EuclideanSpace ℝ (Fin 3))
    (hd : ∀ m ∈ shellHalf 3,
      Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) d) = -1) :
    ∃ n : Fin 3 → ℤ, d = toEuclid3 n ∧ Odd (n 0 + n 1 + n 2) := by
  let m0 : Fin 3 → ℤ := fun _ => 0
  have hm0 : m0 ∈ shellHalf 3 := (mem_shellHalf_three_iff m0).mpr fun _ => Or.inr rfl
  let mStep : Fin 3 → (Fin 3 → ℤ) := fun i k => if k = i then -1 else 0
  have hmStep : ∀ i : Fin 3, mStep i ∈ shellHalf 3 := by
    intro i
    rw [mem_shellHalf_three_iff]
    intro k
    dsimp [mStep]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdiff_std : ∀ i : Fin 3, dualHalfVec m0 - dualHalfVec (mStep i) = stdBasis3 i := by
    intro i
    ext k
    simp only [PiLp.sub_apply, dualHalfVec, stdBasis3, WithLp.ofLp_toLp, m0, mStep]
    split_ifs <;> norm_num
  rcases cos_two_pi_mul_eq_neg_one (hd m0 hm0) with ⟨k0, hk0⟩
  have hstep : ∀ i : Fin 3, ∃ k : ℤ, @inner ℝ _ _ (dualHalfVec (mStep i)) d = (k : ℝ) + 1 / 2 :=
    fun i => cos_two_pi_mul_eq_neg_one (hd (mStep i) (hmStep i))
  let ks : Fin 3 → ℤ := fun i => Classical.choose (hstep i)
  have hks : ∀ i : Fin 3, @inner ℝ _ _ (dualHalfVec (mStep i)) d = (ks i : ℝ) + 1 / 2 :=
    fun i => Classical.choose_spec (hstep i)
  let n : Fin 3 → ℤ := fun i => k0 - ks i
  have hd_eq : d = toEuclid3 n := by
    ext i
    have h1 : d i = @inner ℝ _ _ (dualHalfVec m0) d - @inner ℝ _ _ (dualHalfVec (mStep i)) d := by
      rw [← inner_stdBasis3_left i d, ← hdiff_std i, inner_sub_left]
    rw [h1, hk0, hks i]
    simp only [toEuclid3, WithLp.ofLp_toLp, n, Int.cast_sub]
    ring
  have hinner0 : @inner ℝ _ _ (dualHalfVec m0) d = ((n 0 : ℝ) + (n 1 : ℝ) + (n 2 : ℝ)) / 2 := by
    rw [hd_eq, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [dualHalfVec, toEuclid3, m0, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
      Int.cast_zero, zero_add]
    ring
  have hsum_real : ((n 0 + n 1 + n 2 : ℤ) : ℝ) = ((2 * k0 + 1 : ℤ) : ℝ) := by
    push_cast
    linarith [hk0, hinner0]
  have hsum_int : n 0 + n 1 + n 2 = 2 * k0 + 1 := Int.cast_injective hsum_real
  exact ⟨n, hd_eq, ⟨k0, hsum_int⟩⟩

private noncomputable def liftOrtho3To4
    (O : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toLinearEquiv := LinearEquiv.ofLinearMap
    { toFun := fun x => embedLayer (O (proj3 x)) (x (Fin.last 3))
      map_add' := fun x y => by
        rw [proj3_add, map_add, embedLayer_add]
        rfl
      map_smul' := fun c x => by
        rw [proj3_smul, map_smul]
        change embedLayer (c • O (proj3 x)) (c * x (Fin.last 3)) =
          c • embedLayer (O (proj3 x)) (x (Fin.last 3))
        exact (embedLayer_smul c (O (proj3 x)) (x (Fin.last 3))).symm }
    { toFun := fun y => embedLayer (O.symm (proj3 y)) (y (Fin.last 3))
      map_add' := fun x y => by
        rw [proj3_add, map_add, embedLayer_add]
        rfl
      map_smul' := fun c x => by
        rw [proj3_smul, map_smul]
        change embedLayer (c • O.symm (proj3 x)) (c * x (Fin.last 3)) =
          c • embedLayer (O.symm (proj3 x)) (x (Fin.last 3))
        exact (embedLayer_smul c (O.symm (proj3 x)) (x (Fin.last 3))).symm }
    (LinearMap.ext fun y => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        proj3_embedLayer, LinearIsometryEquiv.apply_symm_apply, embedLayer_apply_last,
        embedLayer_proj3])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        proj3_embedLayer, LinearIsometryEquiv.symm_apply_apply, embedLayer_apply_last,
        embedLayer_proj3])
  norm_map' := fun x => by
    change ‖embedLayer (O (proj3 x)) (x (Fin.last 3))‖ = ‖x‖
    have hsq : ‖embedLayer (O (proj3 x)) (x (Fin.last 3))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [embedLayer_norm_sq, O.norm_map, ← embedLayer_norm_sq, embedLayer_proj3]
    have h1 : 0 ≤ ‖embedLayer (O (proj3 x)) (x (Fin.last 3))‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith

/-- **Cube-Frequency Rigidity Implies Rigid Copy of `D₄`:**
If an `FCCStack` has unit vertical spacing `z_{j+1} - z_j = 1` and at every step the rotated
half-integer cube shell `{±1/2}³` aligns with alternating phase `cos(2π ⟨O_j η, b_{j+1} - b_j⟩) = -1`,
then `S.points` is a rigid copy of `D₄`. -/
theorem isRigidCopyOfD4_of_alternating_cube (S : FCCStack)
    (hz : ∀ j : ℤ, S.z (j + 1) - S.z j = 1)
    (hcube : ∀ j : ℤ, ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
      S.O j (dualHalfVec m₁) = S.O (j + 1) (dualHalfVec m₂) ∧
      Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (S.b (j + 1) - S.b j)) = -1) :
    IsRigidCopyOfD4 S.points := by
  have hz_eq : ∀ j : ℤ, S.z j = S.z 0 + (j : ℝ) := by
    refine int_step_induction (by simp) ?_ ?_
    · intro j ih
      have hstep := hz j
      push_cast
      linarith
    · intro j ih
      have hstep := hz j
      push_cast at ih
      linarith
  have hQ_step : ∀ j : ℤ, ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
      ((S.O j).trans (S.O (j + 1)).symm) (dualHalfVec m₁) = dualHalfVec m₂ := by
    intro j m₁ hm₁
    rcases hcube j m₁ hm₁ with ⟨m₂, hm₂, hOm, _⟩
    refine ⟨m₂, hm₂, ?_⟩
    simp only [LinearIsometryEquiv.trans_apply]
    have h1 := congr_arg (S.O (j + 1)).symm hOm
    simpa using h1
  have hQ_step_symm : ∀ j : ℤ, ∀ m₂ ∈ shellHalf 3, ∃ m₁ ∈ shellHalf 3,
      ((S.O (j + 1)).trans (S.O j).symm) (dualHalfVec m₂) = dualHalfVec m₁ := by
    intro j m₂ hm₂
    rcases cube_preserving_symm ((S.O j).trans (S.O (j + 1)).symm) (hQ_step j) m₂ hm₂ with
      ⟨m₁, hm₁, hEq⟩
    refine ⟨m₁, hm₁, ?_⟩
    have hsymm : ((S.O (j + 1)).trans (S.O j).symm) (dualHalfVec m₂) =
        ((S.O j).trans (S.O (j + 1)).symm).symm (dualHalfVec m₂) := by
      apply ((S.O j).trans (S.O (j + 1)).symm).injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
    rw [hsymm, hEq]
  let R : ℤ → (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
    fun j => (S.O j).trans (S.O 0).symm
  have hR_cube : ∀ j : ℤ, ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
      R j (dualHalfVec m₁) = dualHalfVec m₂ := by
    refine int_step_induction ?_ ?_ ?_
    · intro m₁ hm₁
      exact ⟨m₁, hm₁, by simp [R]⟩
    · intro j ih m₁ hm₁
      rcases hQ_step_symm j m₁ hm₁ with ⟨m', hm', h1⟩
      rcases ih m' hm' with ⟨m₂, hm₂, h2⟩
      refine ⟨m₂, hm₂, ?_⟩
      calc R (j + 1) (dualHalfVec m₁)
          = R j (((S.O (j + 1)).trans (S.O j).symm) (dualHalfVec m₁)) := by
            simp [R]
        _ = R j (dualHalfVec m') := by rw [h1]
        _ = dualHalfVec m₂ := h2
    · intro j ih m₁ hm₁
      rcases hQ_step j m₁ hm₁ with ⟨m', hm', h1⟩
      rcases ih m' hm' with ⟨m₂, hm₂, h2⟩
      refine ⟨m₂, hm₂, ?_⟩
      calc R j (dualHalfVec m₁)
          = R (j + 1) (((S.O j).trans (S.O (j + 1)).symm) (dualHalfVec m₁)) := by
            simp [R]
        _ = R (j + 1) (dualHalfVec m') := by rw [h1]
        _ = dualHalfVec m₂ := h2
  have hR_symm_cube : ∀ j : ℤ, ∀ m₂ ∈ shellHalf 3, ∃ m₁ ∈ shellHalf 3,
      (R j).symm (dualHalfVec m₂) = dualHalfVec m₁ :=
    fun j => cube_preserving_symm (R j) (hR_cube j)
  have hd_odd : ∀ j : ℤ, ∃ w : Fin 3 → ℤ,
      (S.O 0).symm (S.b (j + 1) - S.b j) = toEuclid3 w ∧ Odd (w 0 + w 1 + w 2) := by
    intro j
    let d : EuclideanSpace ℝ (Fin 3) := (S.O j).symm (S.b (j + 1) - S.b j)
    have hcos_d : ∀ m ∈ shellHalf 3,
        Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) d) = -1 := by
      intro m hm
      have hinner : @inner ℝ _ _ (dualHalfVec m) d =
          @inner ℝ _ _ (S.O j (dualHalfVec m)) (S.b (j + 1) - S.b j) := by
        rw [← (S.O j).inner_map_map (dualHalfVec m) d]
        simp [d]
      rw [hinner]
      rcases hcube j m hm with ⟨_, _, _, hcos⟩
      exact hcos
    rcases shift_odd_of_cos_neg_one d hcos_d with ⟨n, hn_eq, hn_odd⟩
    rcases cube_preserving_maps_toEuclid3_parity (R j) (hR_cube j) n with ⟨w, hw_eq, hw_par⟩
    refine ⟨w, ?_, ?_⟩
    · calc (S.O 0).symm (S.b (j + 1) - S.b j)
          = R j d := by simp [R, d]
        _ = R j (toEuclid3 n) := by rw [hn_eq]
        _ = toEuclid3 w := hw_eq
    · rw [← Int.not_even_iff_odd, hw_par, Int.not_even_iff_odd]
      exact hn_odd
  have hδ : ∀ j : ℤ, ∃ u : Fin 3 → ℤ,
      (S.O 0).symm (S.b j - S.b 0) = toEuclid3 u ∧ Even (u 0 + u 1 + u 2 + j) := by
    refine int_step_induction ?_ ?_ ?_
    · refine ⟨0, ?_, ⟨0, by simp⟩⟩
      rw [sub_self, map_zero]
      ext i
      simp [toEuclid3]
    · intro j ih
      rcases ih with ⟨u, hu_eq, hu_even⟩
      rcases hd_odd j with ⟨w, hw_eq, hw_odd⟩
      refine ⟨fun i => u i + w i, ?_, ?_⟩
      · have hsplit : S.b (j + 1) - S.b 0 = (S.b j - S.b 0) + (S.b (j + 1) - S.b j) := by abel
        rw [hsplit, map_add, hu_eq, hw_eq]
        ext i
        simp [toEuclid3]
      · rcases hu_even with ⟨p, hp⟩
        rcases hw_odd with ⟨q, hq⟩
        refine ⟨p + q + 1, ?_⟩
        dsimp
        omega
    · intro j ih
      rcases ih with ⟨u, hu_eq, hu_even⟩
      rcases hd_odd j with ⟨w, hw_eq, hw_odd⟩
      refine ⟨fun i => u i - w i, ?_, ?_⟩
      · have hsplit : S.b j - S.b 0 = (S.b (j + 1) - S.b 0) - (S.b (j + 1) - S.b j) := by abel
        rw [hsplit, map_sub, hu_eq, hw_eq]
        ext i
        simp [toEuclid3]
      · rcases hu_even with ⟨p, hp⟩
        rcases hw_odd with ⟨q, hq⟩
        refine ⟨p - q - 1, ?_⟩
        dsimp
        omega
  let Q₀ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) := liftOrtho3To4 (S.O 0)
  let c₀ : EuclideanSpace ℝ (Fin 4) := embedLayer (S.b 0) (S.z 0)
  refine ⟨Q₀, c₀, ?_⟩
  ext p
  simp only [FCCStack.points, FCCStack.layerSet, Set.mem_iUnion, Set.mem_ofPred_eq,
    Set.mem_image, D4Points]
  constructor
  · rintro ⟨j, v, hv, rfl⟩
    rcases cube_preserving_maps_toEuclid3_parity (R j) (hR_cube j) v with ⟨v₁, hv₁_eq, hv₁_par⟩
    have hv₁_D3 : v₁ ∈ D3 := hv₁_par.mpr hv
    rcases hδ j with ⟨u, hu_eq, hu_even⟩
    let w : Fin 4 → ℤ := ![v₁ 0 + u 0, v₁ 1 + u 1, v₁ 2 + u 2, j]
    refine ⟨toEuclid4 w, ⟨w, ?_, rfl⟩, ?_⟩
    · rcases hv₁_D3 with ⟨a, ha⟩
      rcases hu_even with ⟨b, hb⟩
      refine ⟨a + b, ?_⟩
      change (v₁ 0 + u 0) + (v₁ 1 + u 1) + (v₁ 2 + u 2) + j = (a + b) + (a + b)
      omega
    · have hproj : proj3 (toEuclid4 w) = toEuclid3 v₁ + toEuclid3 u := by
        ext i
        fin_cases i
        · change ((v₁ 0 + u 0 : ℤ) : ℝ) = (v₁ 0 : ℝ) + (u 0 : ℝ); push_cast; ring
        · change ((v₁ 1 + u 1 : ℤ) : ℝ) = (v₁ 1 : ℝ) + (u 1 : ℝ); push_cast; ring
        · change ((v₁ 2 + u 2 : ℤ) : ℝ) = (v₁ 2 : ℝ) + (u 2 : ℝ); push_cast; ring
      have hlast : toEuclid4 w (Fin.last 3) = (j : ℝ) := rfl
      have hQ0_app : Q₀ (toEuclid4 w) =
          embedLayer (S.O 0 (proj3 (toEuclid4 w))) (toEuclid4 w (Fin.last 3)) := rfl
      rw [hQ0_app, hproj, hlast]
      dsimp only [c₀]
      rw [embedLayer_add]
      congr 1
      · calc S.O 0 (toEuclid3 v₁ + toEuclid3 u) + S.b 0
            = S.O 0 (R j (toEuclid3 v)) + S.O 0 ((S.O 0).symm (S.b j - S.b 0)) + S.b 0 := by
              rw [map_add, hv₁_eq, hu_eq]
          _ = S.O j (toEuclid3 v) + (S.b j - S.b 0) + S.b 0 := by
              simp [R]
          _ = S.O j (toEuclid3 v) + S.b j := by abel
      · linarith [hz_eq j]
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    let j : ℤ := w 3
    rcases hδ j with ⟨u, hu_eq, hu_even⟩
    let v₁ : Fin 3 → ℤ := ![w 0 - u 0, w 1 - u 1, w 2 - u 2]
    have hv₁_D3 : v₁ ∈ D3 := by
      rcases hw with ⟨a, ha⟩
      rcases hu_even with ⟨b, hb⟩
      dsimp only [j] at hb
      refine ⟨a - b, ?_⟩
      change (w 0 - u 0) + (w 1 - u 1) + (w 2 - u 2) = (a - b) + (a - b)
      omega
    rcases cube_preserving_maps_toEuclid3_parity (R j).symm (hR_symm_cube j) v₁ with
      ⟨v, hv_eq, hv_par⟩
    have hv_D3 : v ∈ D3 := hv_par.mpr hv₁_D3
    refine ⟨j, v, hv_D3, ?_⟩
    have hproj : proj3 (toEuclid4 w) = toEuclid3 v₁ + toEuclid3 u := by
      ext i
      fin_cases i
      · change (w 0 : ℝ) = ((w 0 - u 0 : ℤ) : ℝ) + (u 0 : ℝ); push_cast; ring
      · change (w 1 : ℝ) = ((w 1 - u 1 : ℤ) : ℝ) + (u 1 : ℝ); push_cast; ring
      · change (w 2 : ℝ) = ((w 2 - u 2 : ℤ) : ℝ) + (u 2 : ℝ); push_cast; ring
    have hlast : toEuclid4 w (Fin.last 3) = (j : ℝ) := rfl
    have hQ0_app : Q₀ (toEuclid4 w) =
        embedLayer (S.O 0 (proj3 (toEuclid4 w))) (toEuclid4 w (Fin.last 3)) := rfl
    rw [hQ0_app, hproj, hlast]
    dsimp only [c₀]
    rw [embedLayer_add]
    congr 1
    · have hRv : R j (toEuclid3 v) = toEuclid3 v₁ := by
        rw [← hv_eq, LinearIsometryEquiv.apply_symm_apply]
      calc S.O 0 (toEuclid3 v₁ + toEuclid3 u) + S.b 0
          = S.O 0 (R j (toEuclid3 v)) + S.O 0 ((S.O 0).symm (S.b j - S.b 0)) + S.b 0 := by
            rw [map_add, hRv, hu_eq]
        _ = S.O j (toEuclid3 v) + (S.b j - S.b 0) + S.b 0 := by
            simp [R]
        _ = S.O j (toEuclid3 v) + S.b j := by abel
    · linarith [hz_eq j]

end D4LayerOptimality

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
public import Mathlib.Topology.MetricSpace.Sequences
public import Torus.Definitions

/-!
# Euclidean transfer for the checkerboard torus (Part VI)

Labels, including labels at the same position, are retained in every count.
All energies live in the extended nonnegative reals. Rates are strictly positive.
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory
open scoped Topology ENNReal FourierTransform RealInnerProductSpace

namespace Torus.Transfer

def twice (z : Period) : IntVec := fun i => (z.property.1 i).choose

theorem twice_spec (z : Period) (i : Fin 4) : 2 * z.val i = twice z i :=
  (z.property.1 i).choose_spec

theorem twice_injective : Function.Injective twice := by
  intro z w h
  apply Subtype.ext
  ext i
  have hi := twice_spec z i
  rw [h] at hi
  linarith [twice_spec w i]

instance : Countable Period := twice_injective.countable

attribute [instance] Cloud.countable

def exactList {m : ℕ} (p : Fin m → V) : Cloud :=
  ⟨Label m, fun l => p l.1 + gamma m l.2⟩

instance (X : Cloud) (s : ℝ) : Countable (Inside X s) := by unfold Inside; infer_instance

def GaussianTheorem : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ m, Valid m → ∀ X, Admissible m ε X → ∀ a, Comparison X a

section Mixtures

theorem measurable_gaussian (v : V) : Measurable (fun a : Rate => gaussian a v) := by
  unfold gaussian
  fun_prop

theorem measurable_pairSum (X : Cloud) (s : ℝ) :
    Measurable (fun a => pairSum X s (gaussian a)) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => measurable_gaussian _

theorem measurable_ballMean (X : Cloud) (s : ℝ) :
    Measurable (fun a => ballMean X s (gaussian a)) := by
  simp only [ballMean, div_eq_mul_inv]
  exact (measurable_pairSum X s).mul measurable_const

theorem mixture_lattice (μ : Measure Rate) :
    latticeEnergy (mixture μ) = ∫⁻ a, latticeEnergy (gaussian a) ∂μ := by
  unfold latticeEnergy mixture
  rw [lintegral_tsum (fun i => (measurable_gaussian _).aemeasurable)]

theorem mixture_ballMean (X : Cloud) (s : ℝ) (μ : Measure Rate) :
    ballMean X s (mixture μ) = ∫⁻ a, ballMean X s (gaussian a) ∂μ := by
  simp only [ballMean, div_eq_mul_inv]
  rw [lintegral_mul_const _ (measurable_pairSum X s)]
  unfold pairSum mixture
  rw [lintegral_tsum (fun i => (Measurable.tsum fun j =>
    measurable_gaussian _).aemeasurable)]
  congr 1
  apply tsum_congr
  intro i
  rw [lintegral_tsum (fun j => (measurable_gaussian _).aemeasurable)]

/-- The sequence of balls is chosen for the mixture. Its Gaussian lower
limits are measurable in the rate and dominate the full lower limits. -/
theorem fatou_balls (X : Cloud) (μ : Measure Rate) :
    ∃ g : Rate → ℝ≥0∞, Measurable g ∧
      (∀ a, energy X (gaussian a) ≤ g a) ∧ (∫⁻ a, g a ∂μ) ≤ energy X (mixture μ) := by
  obtain ⟨r, hlim, hr⟩ : ∃ r : ℕ → ℝ,
      Tendsto (fun n => ballMean X (r n) (mixture μ)) atTop (𝓝 (energy X (mixture μ))) ∧
      Tendsto r atTop atTop := exists_seq_tendsto_liminf
  let f := fun (n : ℕ) (a : Rate) => ballMean X (r n) (gaussian a)
  have hf : ∀ n, Measurable (f n) := fun n => measurable_ballMean X (r n)
  refine ⟨fun a => liminf (fun n => f n a) atTop, Measurable.liminf hf,
    fun a => hr.liminf_le_liminf_comp, (lintegral_liminf_le hf).trans_eq ?_⟩
  simp_rw [mixture_ballMean] at hlim
  exact hlim.liminf_eq

theorem mixture_le (X : Cloud) (μ : Measure Rate)
    (h : ∀ a, latticeEnergy (gaussian a) ≤ energy X (gaussian a)) :
    latticeEnergy (mixture μ) ≤ energy X (mixture μ) := by
  obtain ⟨g, -, h₁, h₂⟩ := fatou_balls X μ
  rw [mixture_lattice]
  exact (lintegral_mono fun a => (h a).trans (h₁ a)).trans h₂

theorem ae_gaussian_equality (X : Cloud) (μ : Measure Rate)
    (h : ∀ a, latticeEnergy (gaussian a) ≤ energy X (gaussian a))
    (hfin : latticeEnergy (mixture μ) ≠ ∞)
    (heq : energy X (mixture μ) = latticeEnergy (mixture μ)) :
    ∀ᵐ a ∂μ, energy X (gaussian a) = latticeEnergy (gaussian a) := by
  obtain ⟨g, hg, h₁, h₂⟩ := fatou_balls X μ
  rw [mixture_lattice] at hfin heq
  have hle : (fun a => latticeEnergy (gaussian a)) ≤ᵐ[μ] g :=
    ae_of_all μ fun a => (h a).trans (h₁ a)
  filter_upwards [ae_eq_of_ae_le_of_lintegral_le hle hfin hg.aemeasurable
    (h₂.trans_eq heq)] with a ha
  exact le_antisymm ((h₁ a).trans_eq ha.symm) (h a)

theorem mixture_of_gaussian {X : Cloud} (h : ∀ a, Comparison X a) (μ : Measure Rate) :
    MixtureComparison X μ := by
  refine ⟨mixture_le X μ (fun a => (h a).1), ?_⟩
  intro hp hμ hfin heq
  have := ae_neBot.mpr hμ
  obtain ⟨a, ha⟩ := (ae_gaussian_equality X μ (fun a => (h a).1) hfin heq).exists
  exact (h a).2 hp ha

theorem theorem3_of_gaussian (h : GaussianTheorem) : Theorem3 := by
  obtain ⟨ε, hε, H⟩ := h
  exact ⟨ε, hε, fun m hm X hX =>
    ⟨H m hm X hX, mixture_of_gaussian (H m hm X hX)⟩⟩

end Mixtures

/-! ## Inputs cited in Part I -/

def checkerDualImage (Q : Rotation) : Set V := Q '' (reciprocal : Set V)

/-- G, Section 6.3, in the dual normalization of Part VI. -/
def GLatticeBound : Prop :=
  ∀ (Λ : Submodule ℤ V) [DiscreteTopology Λ] [IsZLattice ℝ Λ],
    (∀ v : Λ, v ≠ 0 → 1 ≤ ‖v.val‖) →
    1 / 2 ≤ ZLattice.covolume Λ volume ∧
    (ZLattice.covolume Λ volume = 1 / 2 → ∃ Q, (Λ : Set V) = checkerDualImage Q)

/-! ## The collar in the local theorem -/

theorem volume_ratio (c : ℝ) :
    Tendsto (fun s => volume (Metric.ball (0 : V) (s - c)) /
      volume (Metric.ball (0 : V) s)) atTop (𝓝 1) := by
  have hr : Tendsto (fun s : ℝ => 1 - c / s) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := c) |>.div_atTop
      (tendsto_id (α := ℝ) (x := atTop))).const_sub 1
  have h := ENNReal.tendsto_ofReal (hr.pow (Module.finrank ℝ V))
  rw [one_pow, ENNReal.ofReal_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop c] with s hs hsc
  have e : (1 - c / s) * s = s - c := by rw [sub_mul, one_mul, div_mul_cancel₀ _ hs.ne']
  have hp : 0 < 1 - c / s := sub_pos.mpr ((div_lt_iff₀ hs).mpr (by simpa))
  change _ = volume (Metric.ball (0 : V) (s - c)) / volume (Metric.ball (0 : V) s)
  rw [← e, Measure.addHaar_ball_mul_of_pos volume _ hp,
    ENNReal.mul_div_cancel_right (Metric.measure_ball_pos volume _ hs).ne' measure_ball_ne_top]

theorem inner_fraction {X : Cloud} (hd : HalfDensity X) (c : ℝ) :
    Tendsto (fun s => population X (s - c) / population X s) atTop (𝓝 1) := by
  have ht : Tendsto (fun s : ℝ => s - c) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + c)] with s hs using le_sub_iff_add_le.mpr hs
  have h₀ : (1 / 2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h₁ : (1 / 2 : ℝ≥0∞) ≠ ∞ := by finiteness
  have h := ENNReal.Tendsto.mul (hd.2.comp ht) (.inl h₀) (volume_ratio c) (.inl one_ne_zero)
  rw [mul_one] at h
  have h' := ENNReal.Tendsto.div h (.inl h₀) hd.2 (.inl h₁)
  rw [ENNReal.div_self h₀ h₁] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop c] with s hs hsc
  simp only [Function.comp_apply, density]
  rw [← mul_div_assoc, ENNReal.div_mul_cancel
    (Metric.measure_ball_pos volume _ (sub_pos.mpr hsc)).ne' measure_ball_ne_top,
    div_eq_mul_inv (population X (s - c)), div_eq_mul_inv (population X s),
    ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.mpr measure_ball_ne_top)
      (ENNReal.inv_ne_top.mpr (Metric.measure_ball_pos volume _ hs).ne')]

theorem goodFraction_tendsto {X : Cloud} {η : ℝ} (hd : HalfDensity X) (hr : Regular X η) :
    Tendsto (fun s => goodFraction X s η) atTop (𝓝 1) := by
  let c := Real.sqrt 2 + η
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (inner_fraction hd c)
    tendsto_const_nhds ?_ ?_
  · intro s
    have hc : ∀ i : Inside X (s - c), ‖X.pt i.val‖ < s ∧
        RegularAt X η (fun j => ‖X.pt j‖ < s) i.val := by
      intro i
      obtain ⟨hl, f, hf⟩ := hr i.val
      have h : ‖X.pt i.val‖ < s - c := i.property
      have hpos := (norm_nonneg _).trans_lt (hf 0).2.2
      refine ⟨h.trans (sub_lt_self _ hpos), fun j _ hji => hl j trivial hji, f, fun k =>
        ⟨?_, (hf k).2⟩⟩
      have hk : ‖X.pt i.val - X.pt (f k)‖ < c := (hf k).2.2
      have htri := norm_sub_le (X.pt i.val) (X.pt i.val - X.pt (f k))
      rw [sub_sub_cancel] at htri
      linarith
    let g : Inside X (s - c) →
        {i : Inside X s // RegularAt X η (fun j => ‖X.pt j‖ < s) i.val} :=
      fun i => ⟨⟨i.val, (hc i).1⟩, (hc i).2⟩
    have hg : Function.Injective g := fun _ _ h =>
      Subtype.ext (congrArg (fun i => i.val.val) h)
    exact ENNReal.div_le_div_right
      (tsum_comp_le_tsum_of_injective hg (fun _ => (1 : ℝ≥0∞))) _
  · intro s
    exact (ENNReal.div_le_div_right
      (tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun _ : Inside X s => (1 : ℝ≥0∞))) _).trans ENNReal.div_self_le_one

theorem local_transfer (H : LocalTheorem) :
    ∃ η : ℝ, 0 < η ∧ ∀ X, HalfDensity X → Function.Injective X.pt → Regular X η →
      ∀ a, Comparison X a := by
  obtain ⟨η, hη, hfinite, heq⟩ := H
  refine ⟨η, hη, fun X hd hinj hr a => ⟨?_, fun hp => heq X hd hinj hp hr a⟩⟩
  obtain ⟨s, hs, ht⟩ : ∃ s : ℕ → ℝ,
      Tendsto (fun n => ballMean X (s n) (gaussian a)) atTop (𝓝 (energy X (gaussian a))) ∧
      Tendsto s atTop atTop := exists_seq_tendsto_liminf
  exact (hfinite (fun _ => X) s ht (fun n => hd.1 (s n))
    (fun _ => fun _ _ h => Subtype.ext (hinj h))
    (hd.2.comp ht).liminf_eq.ge ((goodFraction_tendsto hd hr).comp ht) a).trans_eq hs.liminf_eq

/-! ## Compactness, including arbitrary translations -/

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; split <;> positivity

theorem gamma_add (m : ℕ) (z w : Period) :
    gamma m (z + w) = gamma m z + gamma m w := by simp [gamma, smul_add]

theorem reduce_shift (m : ℕ) (p : V) :
    ∃ z : Period, ‖p - gamma m z‖ ≤ 2 * scale m := by
  let b : IntVec := fun i => ⌊p i / scale m⌋
  have hb : embed b ∈ reciprocal := by
    constructor
    · exact fun i => ⟨2 * b i, by simp [embed]⟩
    · exact fun i => ⟨b i - b 0, by simp [embed]⟩
  let z : Period := ⟨embed b, hb⟩
  have hd := scale_pos m
  have hi : ∀ i, ‖(p - gamma m z) i‖ ≤ scale m := by
    intro i
    have hl : (b i : ℝ) ≤ p i / scale m := Int.floor_le _
    have hu : p i / scale m < (b i : ℝ) + 1 := Int.lt_floor_add_one _
    simp only [gamma, z, embed, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(le_div_iff₀ hd).mp hl],
      by linarith [(div_lt_iff₀ hd).mp hu]⟩
  refine ⟨z, ?_⟩
  have hsq : ‖p - gamma m z‖ ^ 2 ≤ (2 * scale m) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin 4, (scale m) ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hi i) _
      _ = _ := by simp; ring
  nlinarith [norm_nonneg (p - gamma m z)]

theorem prepare {m : ℕ} {ε : ℝ} {X : Cloud} (h : Admissible m ε X) (t : V) :
    ∃ (F : Operator) (p : Fin m → V) (e : Label m ≃ X.Index),
      Metric.infDist F orthogonal ≤ ε ∧ ‖p‖ ≤ 2 * scale m ∧
      ∀ l, ‖X.pt (e l) + t - F ((exactList p).pt l)‖ ≤ ε := by
  obtain ⟨F, p, u, e, hdet, hF, hu, hx⟩ := h
  have hunit : IsUnit F.toLinearMap.det := isUnit_iff_ne_zero.mpr (by
    intro he
    simp [he] at hdet)
  obtain ⟨v, hv⟩ := (LinearMap.equivOfIsUnitDet hunit).surjective t
  rw [LinearMap.equivOfIsUnitDet_apply] at hv
  change F v = t at hv
  choose z hz using fun i => reduce_shift m (p i + v)
  let q := fun i => p i + v - gamma m (z i)
  let r : Label m ≃ Label m := Equiv.prodCongrRight fun i => Equiv.subRight (z i)
  refine ⟨F, q, r.trans e, hF, (pi_norm_le_iff_of_nonneg
    (by have := scale_pos m; positivity)).mpr hz, ?_⟩
  rintro ⟨i, w⟩
  change ‖X.pt (e (i, w - z i)) + t - F (q i + gamma m w)‖ ≤ ε
  have eq : q i + gamma m w = p i + gamma m (w - z i) + v := by
    simp only [q, gamma, AddSubgroup.coe_sub, smul_sub]
    abel
  rw [hx, eq, map_add F (_ + _) v, hv]
  dsimp only
  simpa [add_sub_add_right_eq_sub, add_sub_cancel_left] using hu (i, w - z i)

def asOp (Q : Rotation) : Operator := Q.toLinearIsometry.toContinuousLinearMap

theorem compact_operators {F : ℕ → Operator} {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (hF : ∀ n, Metric.infDist (F n) orthogonal ≤ ε n) :
    ∃ (Q : Rotation) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (F ∘ φ) atTop (𝓝 (asOp Q)) := by
  have hn : orthogonal.Nonempty := ⟨_, LinearIsometryEquiv.refl ℝ V, rfl⟩
  have hQ : ∀ n, ∃ Q : Rotation, dist (F n) (asOp Q) < ε n + ε n := by
    intro n
    obtain ⟨_, ⟨Q, rfl⟩, h⟩ := (Metric.infDist_lt_iff hn).mp
      ((hF n).trans_lt (lt_add_of_pos_right _ (hp n)))
    exact ⟨Q, h⟩
  choose Q hQ using hQ
  have hdist : Tendsto (fun n => dist (F n) (asOp (Q n))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using he.add he) (fun _ => dist_nonneg) (fun n => (hQ n).le)
  obtain ⟨A, -, φ, hφ, hA⟩ := (isCompact_closedBall (0 : Operator) 1).tendsto_subseq
    (x := asOp ∘ Q) (fun n => by simp [asOp])
  have hiso : ∀ v : V, ‖A v‖ = ‖v‖ := by
    intro v
    have hc : Continuous (fun B : Operator => ‖B v‖) := by fun_prop
    exact tendsto_nhds_unique ((hc.tendsto A).comp hA)
      (by simp [Function.comp_def, asOp])
  let I : V →ₗᵢ[ℝ] V := ⟨A.toLinearMap, hiso⟩
  let U : Rotation := LinearIsometryEquiv.ofSurjective I
    ((LinearMap.injective_iff_surjective (f := I.toLinearMap)).mp I.injective)
  exact ⟨U, φ, hφ, (tendsto_iff_of_dist (hdist.comp hφ.tendsto_atTop)).mpr hA⟩

/-- All labels have the same small absolute error after applying the varying
linear map to the fixed list. This is uniform even in the unbounded period label. -/
structure Alignment {m : ℕ} (X : ℕ → Cloud) (t : ℕ → V) (p : Fin m → V) where
  Q : Rotation
  F : ℕ → Operator
  ρ : ℕ → ℝ
  e : ∀ n, Label m ≃ (X n).Index
  hF : Tendsto F atTop (𝓝 (asOp Q))
  hρ : Tendsto ρ atTop (𝓝 0)
  bound : ∀ n l, ‖(X n).pt (e n l) + t n - F n ((exactList p).pt l)‖ ≤ ρ n

theorem compact_labels {m : ℕ} {X : ℕ → Cloud} {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (hp : ∀ n, 0 < ε n)
    (h : ∀ n, Admissible m (ε n) (X n)) (t : ℕ → V) :
    ∃ (φ : ℕ → ℕ) (p : Fin m → V), StrictMono φ ∧
      Nonempty (Alignment (X ∘ φ) (t ∘ φ) p) := by
  choose F q e hF hq hb using fun n => prepare (h n) (t n)
  obtain ⟨Q, ψ, hψ, hQ⟩ := compact_operators he hp hF
  obtain ⟨p, -, χ, hχ, hlim⟩ :=
    (isCompact_closedBall (0 : Fin m → V) (2 * scale m)).tendsto_subseq
      (x := q ∘ ψ) (fun n => by simpa using hq (ψ n))
  let φ := ψ ∘ χ
  have hφ : StrictMono φ := hψ.comp hχ
  have hA : Tendsto (F ∘ φ) atTop (𝓝 (asOp Q)) := hQ.comp hχ.tendsto_atTop
  let ρ := fun n => ε (φ n) + ‖F (φ n)‖ * ‖q (φ n) - p‖
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => ‖q (φ n) - p‖) atTop (𝓝 0) := by
      simpa only [dist_eq_norm, Function.comp_apply, φ] using tendsto_iff_dist_tendsto_zero.mp hlim
    simpa using (he.comp hφ.tendsto_atTop).add (hA.norm.mul h₁)
  refine ⟨φ, p, hφ, ⟨⟨Q, F ∘ φ, ρ, fun n => e (φ n), hA, hρ, ?_⟩⟩⟩
  intro n l
  refine (norm_sub_le_norm_sub_add_norm_sub _ (F (φ n) ((exactList (q (φ n))).pt l)) _).trans
    (add_le_add (hb (φ n) l) ?_)
  change ‖F (φ n) (q (φ n) l.1 + gamma m l.2) - F (φ n) (p l.1 + gamma m l.2)‖ ≤ _
  rw [← map_sub, add_sub_add_right_eq_sub]
  exact ((F (φ n)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm (q (φ n) - p) l.1) (norm_nonneg _))

/-! ## Regularity passes from a limiting list to all sites -/

def Contacted (X : Cloud) : Prop :=
  (∀ i j, i ≠ j → Real.sqrt 2 ≤ ‖X.pt i - X.pt j‖) ∧
  ∀ i, ∃ f : Fin 24 ↪ X.Index, ∀ k,
    f k ≠ i ∧ ‖X.pt i - X.pt (f k)‖ = Real.sqrt 2

namespace Alignment

variable {m : ℕ} {X : ℕ → Cloud} {t : ℕ → V} {p : Fin m → V}
    (A : Alignment X t p)

def error (n : ℕ) : ℝ := ‖A.F n - asOp A.Q‖

theorem tendsto_error : Tendsto A.error atTop (𝓝 0) := by
  simpa only [dist_eq_norm, error] using! tendsto_iff_dist_tendsto_zero.mp A.hF

theorem distortion (n : ℕ) (i j : Label m) :
    |‖(X n).pt (A.e n i) - (X n).pt (A.e n j)‖ -
      ‖(exactList p).pt i - (exactList p).pt j‖| ≤
    2 * A.ρ n + A.error n * ‖(exactList p).pt i - (exactList p).pt j‖ := by
  let d := (exactList p).pt i - (exactList p).pt j
  let u := fun l => (X n).pt (A.e n l) + t n - A.F n ((exactList p).pt l)
  have hu : ‖u i - u j‖ ≤ 2 * A.ρ n := (norm_sub_le _ _).trans
    ((add_le_add (A.bound n i) (A.bound n j)).trans_eq (two_mul _).symm)
  have h := (norm_add_le (u i - u j) ((A.F n - asOp A.Q) d)).trans
    (add_le_add hu ((A.F n - asOp A.Q).le_opNorm d))
  have e : u i - u j + (A.F n - asOp A.Q) d =
      (X n).pt (A.e n i) - (X n).pt (A.e n j) - A.Q d := by
    change u i - u j + (A.F n d - A.Q d) = _
    unfold u d
    rw [map_sub]
    abel
  rw [e] at h
  simpa only [LinearIsometryEquiv.norm_map] using!
    (abs_norm_sub_norm_le _ (A.Q d)).trans h

include A in
theorem eventually_regular (h : Contacted (exactList p)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, Function.Injective (X n).pt ∧ Regular (X n) η := by
  let r := Real.sqrt 2
  have hr : 0 < r := by unfold r; positivity
  have hlim : Tendsto (fun n => 2 * A.ρ n + A.error n * r) atTop (𝓝 0) := by
    simpa using (A.hρ.const_mul 2).add (A.tendsto_error.mul_const r)
  filter_upwards [A.tendsto_error.eventually (gt_mem_nhds zero_lt_one),
    hlim.eventually (gt_mem_nhds (lt_min hr hη))] with n he hb
  have hs : ∀ i j : (X n).Index, i ≠ j →
      0 < ‖(X n).pt i - (X n).pt j‖ ∧ r - η < ‖(X n).pt i - (X n).pt j‖ := by
    intro i j hij
    obtain ⟨i, rfl⟩ := (A.e n).surjective i
    obtain ⟨j, rfl⟩ := (A.e n).surjective j
    have hd : r ≤ ‖(exactList p).pt i - (exactList p).pt j‖ :=
      h.1 i j (fun h => hij (congrArg _ h))
    have hmul := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he.le)
    have hlow := (abs_le.mp (A.distortion n i j)).1
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hb
    constructor <;> linarith
  constructor
  · intro i j hij
    by_contra hne
    simpa [hij] using (hs i j hne).1
  · intro i
    obtain ⟨i, rfl⟩ := (A.e n).surjective i
    obtain ⟨f, hf⟩ := h.2 i
    refine ⟨fun j _ hji => (hs _ _ hji.symm).2, f.trans (A.e n).toEmbedding, fun k =>
      ⟨trivial, (A.e n).injective.ne (hf k).1, ?_⟩⟩
    have hk := (abs_le.mp (A.distortion n i (f k))).2
    rw [(hf k).2] at hk
    change ‖(X n).pt (A.e n i) - (X n).pt (A.e n (f k))‖ < r + η
    have hupper := (lt_min_iff.mp hb).2
    unfold r at *
    linarith

end Alignment

/-! ## A lower bound by complete rows, via finite subsets of relative pairs -/

/-- An ordered pair modulo simultaneous translation by a period. -/
structure Edge (m : ℕ) where
  src : Fin m
  dst : Fin m
  shift : Period
  ne : (src, (0 : Period)) ≠ (dst, shift)

namespace Edge

variable {m : ℕ}

def start (f : Edge m) (z : Period) : Label m := (f.src, z)
def stop (f : Edge m) (z : Period) : Label m := (f.dst, z + f.shift)
def diff (f : Edge m) (p : Fin m → V) := p f.src - (p f.dst + gamma m f.shift)

theorem distinct (f : Edge m) (z : Period) : f.start z ≠ f.stop z := by
  simp [start, stop, Prod.mk.injEq]
  intro h hs
  exact f.ne (Prod.ext h hs.symm)

theorem determine {f g : Edge m} {z w : Period} (h : f.start z = g.start w)
    (h' : f.stop z = g.stop w) : f = g ∧ z = w := by
  cases f
  cases g
  simp only [start, stop, Prod.mk.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, hs⟩ := h'
  obtain rfl := add_left_cancel hs
  exact ⟨rfl, rfl⟩

theorem diff_eq (f : Edge m) (p : Fin m → V) (z : Period) :
    (exactList p).pt (f.start z) - (exactList p).pt (f.stop z) = f.diff p := by
  simp only [exactList, start, stop, diff, gamma_add]
  abel

end Edge

def rowTotal {m : ℕ} (p : Fin m → V) (K : Kernel) : ℝ≥0∞ :=
  ∑' f : Edge m, K (f.diff p)

abbrev BallPair (X : Cloud) (s : ℝ) := Σ i : Inside X s, {j : Inside X s // j ≠ i}

def pairWeight (X : Cloud) (s : ℝ) (K : Kernel) (ij : BallPair X s) : ℝ≥0∞ :=
  K (X.pt ij.1.val - X.pt ij.2.val.val)

def SameCellBound {m : ℕ} {X : Cloud} (e : Label m ≃ X.Index) : Prop :=
  ∀ f : Edge m, ∃ C : ℝ, ∀ (i : Fin m) (z : Period),
    ‖X.pt (e (f.start z)) - X.pt (e (i, z))‖ ≤ C ∧
    ‖X.pt (e (f.stop z)) - X.pt (e (i, z))‖ ≤ C

/-- In the inner ball each occurrence can be used as the base cell of every
edge in S. Recording its family index makes this assignment injective. -/
theorem finite_row_count {m : ℕ} {X : Cloud} (e : Label m ≃ X.Index)
    (hb : SameCellBound e) (K : Kernel) (w : Edge m → ℝ≥0∞)
    (hw : ∀ f z, w f ≤ K (X.pt (e (f.start z)) - X.pt (e (f.stop z))))
    (S : Finset (Edge m)) :
    ∃ C : ℝ, ∀ s, (∑ f ∈ S, w f) * population X (s - C) ≤ m * pairSum X s K := by
  classical
  choose c hc using hb
  obtain ⟨C, hC⟩ := (S.finite_toSet.image c).bddAbove
  refine ⟨C, fun s => ?_⟩
  let base := fun a : Inside X (s - C) => e.symm a.val
  have hinside (f : S) (a : Inside X (s - C)) (b : Label m)
      (h : ‖X.pt (e b) - X.pt (e (base a))‖ ≤ c f) : ‖X.pt (e b)‖ < s := by
    have ha : ‖X.pt a.val‖ < s - C := a.property
    have hle : c f ≤ C := hC (Set.mem_image_of_mem _ f.property)
    simp only [base, Equiv.apply_symm_apply] at h
    linarith [norm_sub_norm_le (X.pt (e b)) (X.pt a.val)]
  let send : ↥S × Inside X (s - C) → Fin m × BallPair X s := fun ⟨f, a⟩ =>
    let l := base a
    let i : Inside X s := ⟨e (f.val.start l.2),
      hinside f a _ (hc f.val l.1 l.2).1⟩
    let j : Inside X s := ⟨e (f.val.stop l.2),
      hinside f a _ (hc f.val l.1 l.2).2⟩
    (l.1, ⟨i, j, fun h => f.val.distinct l.2 (e.injective (congrArg Subtype.val h.symm))⟩)
  have hinj : Function.Injective send := by
    rintro ⟨f, a⟩ ⟨g, b⟩ h
    have h₀ : (base a).1 = (base b).1 := congrArg (@Prod.fst (Fin m) (BallPair X s)) h
    have h₁ : e (f.val.start (base a).2) = e (g.val.start (base b).2) :=
      congrArg (fun x => x.2.1.val) h
    have h₂ : e (f.val.stop (base a).2) = e (g.val.stop (base b).2) :=
      congrArg (fun x => x.2.2.val.val) h
    obtain ⟨hfg, hz⟩ := Edge.determine (e.injective h₁) (e.injective h₂)
    exact Prod.ext (Subtype.ext hfg) (Subtype.ext (e.symm.injective (Prod.ext h₀ hz)))
  let W : Fin m × BallPair X s → ℝ≥0∞ := fun x => pairWeight X s K x.2
  calc
    _ = ∑' x : ↥S × Inside X (s - C), w x.1.val * 1 := by
      rw [tsum_prod', tsum_fintype]
      simp only [ENNReal.tsum_mul_left, ← Finset.sum_mul, population, Finset.sum_attach,
        Finset.univ_eq_attach]
    _ ≤ ∑' x, W (send x) := tsum_le_tsum fun x => by
      rw [mul_one]
      exact hw x.1.val (base x.2).2
    _ ≤ ∑' y, W y := tsum_comp_le_tsum_of_injective hinj W
    _ = _ := by
      rw [tsum_prod', tsum_fintype]
      simp [W, pairWeight, pairSum, BallPair, tsum_sigma']

theorem lower_rows {m : ℕ} {X : Cloud} (e : Label m ≃ X.Index) (hd : HalfDensity X)
    (hb : SameCellBound e) (K : Kernel) (w : Edge m → ℝ≥0∞)
    (hw : ∀ f z, w f ≤ K (X.pt (e (f.start z)) - X.pt (e (f.stop z)))) :
    (∑' f, w f) ≤ m * energy X K := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  obtain ⟨C, hC⟩ := finite_row_count e hb K w hw S
  have h := ENNReal.Tendsto.const_mul (a := ∑ f ∈ S, w f)
    (inner_fraction hd C) (.inl one_ne_zero)
  rw [mul_one] at h
  obtain ⟨s, hlim, hs⟩ : ∃ s : ℕ → ℝ, Tendsto (fun n => ballMean X (s n) K)
      atTop (𝓝 (energy X K)) ∧ Tendsto s atTop atTop := exists_seq_tendsto_liminf
  refine le_of_tendsto_of_tendsto' (h.comp hs)
    (ENNReal.Tendsto.const_mul hlim (.inr (ENNReal.natCast_ne_top m))) ?_
  intro n
  simp only [Function.comp_apply, ballMean, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (hC _) _

namespace Alignment

variable {m : ℕ} {X : ℕ → Cloud} {t : ℕ → V} {p : Fin m → V}
    (A : Alignment X t p)

def upper (n : ℕ) (d : ℝ) : ℝ := d + (2 * A.ρ n + A.error n * d)

theorem upper_limit (d : ℝ) : Tendsto (fun n => A.upper n d) atTop (𝓝 d) := by
  simpa [upper] using ((A.hρ.const_mul 2).add (A.tendsto_error.mul_const d)).const_add d

theorem upper_bound (n : ℕ) (i j : Label m) :
    ‖(X n).pt (A.e n i) - (X n).pt (A.e n j)‖ ≤
      A.upper n ‖(exactList p).pt i - (exactList p).pt j‖ := by
  unfold upper
  linarith [(abs_le.mp (A.distortion n i j)).2]

theorem cell_bound (n : ℕ) : SameCellBound (A.e n) := by
  intro f
  let b := fun i => max (A.upper n ‖p f.src - p i‖)
    (A.upper n ‖p f.dst + gamma m f.shift - p i‖)
  obtain ⟨C, hC⟩ := (Set.finite_range b).bddAbove
  refine ⟨C, fun i z => ?_⟩
  have h : b i ≤ C := hC (Set.mem_range_self i)
  have eq : (exactList p).pt (f.stop z) - (exactList p).pt (i, z) =
      p f.dst + gamma m f.shift - p i := by
    simp only [Edge.stop, exactList, gamma_add]
    abel
  refine ⟨(A.upper_bound n _ _).trans ?_, (A.upper_bound n _ _).trans ?_⟩
  · simp only [Edge.start, exactList, add_sub_add_right_eq_sub]
    exact (le_max_left _ _).trans h
  · rw [eq]
    exact (le_max_right _ _).trans h

def weight (n : ℕ) (a : Rate) (f : Edge m) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a.val * A.upper n ‖f.diff p‖ ^ 2))

theorem row_bound (n : ℕ) (hd : HalfDensity (X n)) (a : Rate) :
    (∑' f, A.weight n a f) ≤ m * energy (X n) (gaussian a) := by
  refine lower_rows (A.e n) hd (A.cell_bound n) _ _ fun f z => ?_
  have h := A.upper_bound n (f.start z) (f.stop z)
  rw [f.diff_eq] at h
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg _) h _)
      (neg_nonpos.mpr a.property.le)))

theorem weight_limit {a : ℕ → Rate} {r : Rate} (ha : Tendsto (fun n => (a n).val) atTop (𝓝 r.val))
    (f : Edge m) : Tendsto (fun n => A.weight n (a n) f) atTop (𝓝 (gaussian r (f.diff p))) :=
  ENNReal.tendsto_ofReal (ha.neg.mul ((A.upper_limit ‖f.diff p‖).pow 2)).rexp

include A in
theorem finite_limit {a : ℕ → Rate} {r : Rate}
    (ha : Tendsto (fun n => (a n).val) atTop (𝓝 r.val))
    (hd : ∀ n, HalfDensity (X n))
    (hbad : ∀ n, energy (X n) (gaussian (a n)) ≤ latticeEnergy (gaussian (a n)))
    (hL : Tendsto (fun n => latticeEnergy (gaussian (a n))) atTop
      (𝓝 (latticeEnergy (gaussian r)))) :
    rowTotal p (gaussian r) ≤ m * latticeEnergy (gaussian r) := by
  unfold rowTotal
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun S => ?_
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum S fun f _ => A.weight_limit ha f)
    (ENNReal.Tendsto.const_mul hL (.inr (ENNReal.natCast_ne_top m))) ?_
  exact fun n => (sum_le_tsum S).trans ((A.row_bound n (hd n) (a n)).trans
    (mul_le_mul_right (hbad n) _))

end Alignment

/-! ## Convergence and domination of the Gaussian sums -/

theorem line_summable (a : Rate) {b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    Summable fun z : ℤ => Real.exp (-a.val * (x - b * z) ^ 2) := by
  have ha : 0 < a.val := a.property
  have hpos : 0 < a.val * b ^ 2 / 2 := half_pos (mul_pos ha (sq_pos_of_ne_zero hb))
  have h := (summable_geometric_of_lt_one
    (Real.exp_pos (-(a.val * b ^ 2 / 2))).le (Real.exp_lt_one_iff.mpr
      (neg_neg_of_pos hpos))).mul_left (Real.exp (a.val * x ^ 2))
  have he (n : ℕ) (z : ℝ) (hz : z ^ 2 = (n : ℝ) ^ 2) :
      Real.exp (-a.val * (x - b * z) ^ 2) ≤
        Real.exp (a.val * x ^ 2) * Real.exp (-(a.val * b ^ 2 / 2)) ^ n := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow (by decide) n
    have hsq : b ^ 2 * (n : ℝ) ≤ 2 * (x - b * z) ^ 2 + 2 * x ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (hn.trans_eq hz.symm) (sq_nonneg b)).trans ?_
      nlinarith [sq_nonneg (2 * x - b * z)]
    nlinarith [mul_le_mul_of_nonneg_left hsq ha.le]
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (fun n => he n _ (by simp)) h
  · exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
      (fun n => he n _ (by simp)) h

def grid {d : ℕ} (a : Rate) (b : ℝ) (x : Fin d → ℝ) (z : Fin d → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-a.val * ∑ i, (x i - b * z i) ^ 2))

theorem grid_finite {d : ℕ} (a : Rate) {b : ℝ} (hb : b ≠ 0) (x : Fin d → ℝ) :
    ∑' z, grid a b x z ≠ ∞ := by
  induction d with
  | zero => simp [grid, tsum_fintype]
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).tsum_eq, tsum_prod']
    have eq (z : ℤ) (w : Fin d → ℤ) :
        grid a b x (Fin.cons z w) = ENNReal.ofReal (Real.exp (-a.val * (x 0 - b * z) ^ 2)) *
          grid a b (fun i => x i.succ) w := by
      simp only [grid, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    simp only [Fin.consEquiv_apply, eq, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    exact ENNReal.mul_ne_top (line_summable a hb _).tsum_ofReal_ne_top (ih _)

theorem grid_eq (a : Rate) (b : ℝ) (x : V) (z : IntVec) :
    grid a b x z = gaussian a (x - b • embed z) := by
  simp [grid, gaussian, embed, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem lattice_finite (a : Rate) : latticeEnergy (gaussian a) ≠ ∞ := by
  let i : {z : Checker // z.val ≠ 0} → IntVec := fun z => z.val.val
  have hi : Function.Injective i := fun _ _ h => Subtype.ext (Subtype.ext h)
  have h := ne_top_of_le_ne_top (grid_finite a (neg_ne_zero.mpr one_ne_zero) (0 : V))
    (tsum_comp_le_tsum_of_injective hi _)
  simpa only [grid_eq, neg_smul, one_smul, sub_neg_eq_add, zero_add, i, latticeEnergy,
    checkerPoint] using h

theorem row_finite {m : ℕ} (p : Fin m → V) (a : Rate) : rowTotal p (gaussian a) ≠ ∞ := by
  let i := fun f : Edge m => (f.src, f.dst, twice f.shift)
  have hi : Function.Injective i := by
    rintro ⟨s, d, z, h⟩ ⟨s', d', z', h'⟩ he
    simp only [i, Prod.mk.injEq, twice_injective.eq_iff] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    rfl
  let g := fun l : Fin m × Fin m × IntVec =>
    grid a (scale m / 2) (p l.1 - p l.2.1 : V) l.2.2
  have h : (∑' l, g l) ≠ ∞ := by
    rw [tsum_prod', tsum_fintype, ENNReal.sum_ne_top]
    intro j _
    rw [tsum_prod', tsum_fintype, ENNReal.sum_ne_top]
    exact fun k _ => grid_finite a (half_pos (scale_pos m)).ne' (p j - p k : V)
  have eq (f : Edge m) : g (i f) = gaussian a (f.diff p) := by
    have he : (scale m / 2) • embed (twice f.shift) = gamma m f.shift := by
      ext k
      simp only [embed, gamma, PiLp.smul_apply, smul_eq_mul, ← twice_spec]
      ring
    simp only [g, i, grid_eq, he, Edge.diff, sub_add_eq_sub_sub]
  simpa only [eq, rowTotal] using ne_top_of_le_ne_top h (tsum_comp_le_tsum_of_injective hi g)

theorem dominated_sum {ι : Type} {F : ℕ → ι → ℝ≥0∞} {f g : ι → ℝ≥0∞}
    (hg : (∑' i, g i) ≠ ∞) (hbound : ∀ᶠ n in atTop, ∀ i, F n i ≤ g i)
    (hlim : ∀ i, Tendsto (fun n => F n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => ∑' i, F n i) atTop (𝓝 (∑' i, f i)) := by
  let : MeasurableSpace ι := ⊤
  have hm (k : ι → ℝ≥0∞) : Measurable k := fun _ _ => trivial
  have h := tendsto_lintegral_filter_of_dominated_convergence' (μ := Measure.count)
    (l := atTop) (F := F) (f := f) g (.of_forall fun n => (hm _).aemeasurable)
    (hbound.mono fun _ hn => ae_of_all _ hn) (by rwa [lintegral_count' (hm _)]) (ae_of_all _ hlim)
  simpa only [lintegral_count' (hm _)] using h

theorem lattice_limit {a : ℕ → Rate} {r : Rate}
    (ha : Tendsto (fun n => (a n).val) atTop (𝓝 r.val)) :
    Tendsto (fun n => latticeEnergy (gaussian (a n))) atTop (𝓝 (latticeEnergy (gaussian r))) := by
  refine dominated_sum (lattice_finite ⟨r.val / 2, half_pos r.property⟩) ?_ ?_
  · filter_upwards [ha.eventually (lt_mem_nhds (half_lt_self r.property))] with n hn
    intro z
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg hn.le) (sq_nonneg _)))
  · intro z
    exact ENNReal.tendsto_ofReal (ha.neg.mul_const _).rexp

abbrev NonzeroChecker := {z : Checker // z.val ≠ 0}

theorem embed_add (z w : IntVec) : embed (z + w) = embed z + embed w := by
  ext
  simp [embed]

theorem embed_sub (z w : IntVec) : embed (z - w) = embed z - embed w := by
  ext
  simp [embed]

theorem embed_sq (z : IntVec) : ‖embed z‖ ^ 2 = ((∑ i, z i ^ 2 : ℤ) : ℝ) := by
  simp [embed, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]

theorem checker_min (z : NonzeroChecker) : Real.sqrt 2 ≤ ‖checkerPoint z.val‖ := by
  have he : Even (∑ i, z.val.val i ^ 2) := by
    simpa only [Fin.sum_univ_four, Int.even_add, Int.even_pow' (by decide : 2 ≠ 0)]
      using z.val.property
  have hp : 0 < ∑ i, z.val.val i ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp z.property
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
  unfold checkerPoint
  rw [embed_sq]
  obtain ⟨n, hn⟩ := he
  have : 2 ≤ ∑ i, z.val.val i ^ 2 := by omega
  exact_mod_cast this

def root : Fin 24 → IntVec :=
  ![![1,1,0,0], ![1,-1,0,0], ![-1,1,0,0], ![-1,-1,0,0],
    ![1,0,1,0], ![1,0,-1,0], ![-1,0,1,0], ![-1,0,-1,0],
    ![1,0,0,1], ![1,0,0,-1], ![-1,0,0,1], ![-1,0,0,-1],
    ![0,1,1,0], ![0,1,-1,0], ![0,-1,1,0], ![0,-1,-1,0],
    ![0,1,0,1], ![0,1,0,-1], ![0,-1,0,1], ![0,-1,0,-1],
    ![0,0,1,1], ![0,0,1,-1], ![0,0,-1,1], ![0,0,-1,-1]]

theorem root_spec : ∀ i, Even (∑ j, root i j) ∧ (∑ j, root i j ^ 2) = 2 ∧ root i ≠ 0 := by
  simp only [Int.even_iff, Fin.sum_univ_four]
  decide +kernel

theorem root_injective : Function.Injective root := by
  have h : ∀ i j, root i = root j → i = j := by decide +kernel
  exact fun i j => h i j

theorem root_norm (i : Fin 24) : ‖embed (root i)‖ = Real.sqrt 2 := by
  rw [← Real.sqrt_sq (norm_nonneg (embed (root i))), embed_sq, (root_spec i).2.1]
  norm_num

theorem congruent_contacted {X : Cloud} (h : Congruent X) : Contacted X := by
  obtain ⟨Q, t, e, he⟩ := h
  constructor
  · intro i j hij
    obtain ⟨v, rfl⟩ := e.surjective i
    obtain ⟨w, rfl⟩ := e.surjective j
    have hp : Even (∑ k, (v.val - w.val) k) := by
      simpa [Finset.sum_sub_distrib] using v.property.sub w.property
    have hn : v.val - w.val ≠ 0 := sub_ne_zero.mpr fun h => hij (congrArg e (Subtype.ext h))
    rw [he, he, add_sub_add_left_eq_sub, ← map_sub, Q.norm_map]
    unfold checkerPoint
    rw [← embed_sub]
    exact checker_min ⟨⟨_, hp⟩, hn⟩
  · intro i
    obtain ⟨v, rfl⟩ := e.surjective i
    let w : Fin 24 → Checker := fun k => ⟨v.val + root k, by
      simpa [Finset.sum_add_distrib] using v.property.add (root_spec k).1⟩
    have hw : Function.Injective w := fun _ _ h =>
      root_injective (add_left_cancel (congrArg Subtype.val h))
    refine ⟨(⟨w, hw⟩ : Fin 24 ↪ Checker).trans e.toEmbedding, fun k => ?_⟩
    change e (w k) ≠ e v ∧ ‖X.pt (e v) - X.pt (e (w k))‖ = _
    constructor
    · intro h
      have : v.val + root k = v.val := congrArg Subtype.val (e.injective h)
      exact (root_spec k).2.2 (add_eq_left.mp this)
    · rw [he, he, add_sub_add_left_eq_sub, ← map_sub, Q.norm_map, norm_sub_rev]
      change ‖embed (v.val + root k) - embed v.val‖ = _
      rw [embed_add, add_sub_cancel_left, root_norm]

/-! ## The diverging-rate branch -/

def boost (a : Rate) := ENNReal.ofReal (Real.exp (2 * a.val))
def rateOne : Rate := ⟨1, zero_lt_one⟩

theorem boost_eq (a : Rate) (d : ℝ) :
    boost a * ENNReal.ofReal (Real.exp (-a.val * d ^ 2)) =
      ENNReal.ofReal (Real.exp (a.val * (2 - d ^ 2))) := by
  rw [boost, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  ring_nf

theorem boost_mono {a : Rate} (ha : 1 ≤ a.val) {v : V} (hv : Real.sqrt 2 ≤ ‖v‖) :
    boost a * gaussian a v ≤ boost rateOne * gaussian rateOne v := by
  simp only [gaussian, boost_eq]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right ha (sub_nonpos.mpr (Real.sqrt_le_iff.mp hv).2)))

theorem boost_contact (a : Rate) {v : V} (h : ‖v‖ = Real.sqrt 2) :
    boost a * gaussian a v = 1 := by
  rw [gaussian, boost_eq, h, Real.sq_sqrt (by norm_num)]
  simp

theorem lattice_boost_bound {a : Rate} (ha : 1 ≤ a.val) :
    boost a * latticeEnergy (gaussian a) ≤ boost rateOne * latticeEnergy (gaussian rateOne) := by
  simp only [latticeEnergy, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun z => boost_mono ha (checker_min z)

theorem lattice_boost_lower (a : Rate) :
    24 ≤ boost a * latticeEnergy (gaussian a) := by
  let f : Fin 24 → NonzeroChecker := fun i =>
    ⟨⟨root i, (root_spec i).1⟩, (root_spec i).2.2⟩
  have hf : Function.Injective f := fun _ _ h =>
    root_injective (congrArg (fun v => v.val.val) h)
  unfold latticeEnergy
  rw [← ENNReal.tsum_mul_left]
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective hf _)
  have h (i : Fin 24) : boost a * gaussian a (checkerPoint (f i).val) = 1 :=
    boost_contact a (root_norm i)
  simp [h, tsum_fintype]

def Separated {m : ℕ} (p : Fin m → V) : Prop :=
  ∀ f : Edge m, Real.sqrt 2 ≤ ‖f.diff p‖

theorem Separated.all {m : ℕ} {p : Fin m → V} (h : Separated p) :
    ∀ i j : (exactList p).Index, i ≠ j → Real.sqrt 2 ≤ ‖(exactList p).pt i - (exactList p).pt j‖ := by
  rintro ⟨i, z⟩ ⟨j, w⟩ hij
  let f : Edge m := ⟨i, j, w - z, fun he => hij (Prod.ext (Prod.mk.inj he).1
    (sub_eq_zero.mp (Prod.mk.inj he).2.symm).symm)⟩
  have h' := h f
  rw [← f.diff_eq p z] at h'
  simpa only [Edge.start, Edge.stop, f, add_sub_cancel] using h'

theorem Alignment.infinity_limit {m : ℕ} {X : ℕ → Cloud} {t : ℕ → V} {p : Fin m → V}
    (A : Alignment X t p) {a : ℕ → Rate} (ha : Tendsto (fun n => (a n).val) atTop atTop)
    (hd : ∀ n, HalfDensity (X n))
    (hbad : ∀ n, energy (X n) (gaussian (a n)) ≤ latticeEnergy (gaussian (a n))) :
    Separated p := by
  intro f
  by_contra! h
  have hp : 0 < 2 - ‖f.diff p‖ ^ 2 := sub_pos.mpr ((Real.lt_sqrt (norm_nonneg _)).mp h)
  have hlim : Tendsto (fun n => boost (a n) * A.weight n (a n) f) atTop (𝓝 ∞) := by
    simp only [Alignment.weight, boost_eq]
    exact ENNReal.tendsto_ofReal_atTop.comp (Real.tendsto_exp_atTop.comp
      (ha.atTop_mul_pos hp (((A.upper_limit _).pow 2).const_sub 2)))
  have hfin : (m : ℝ≥0∞) * (boost rateOne * latticeEnergy (gaussian rateOne)) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (lattice_finite _))
  apply hfin
  apply top_unique
  refine le_of_tendsto hlim ?_
  filter_upwards [ha.eventually_ge_atTop 1] with n hn
  calc
    _ ≤ boost (a n) * (m * latticeEnergy (gaussian (a n))) :=
      mul_le_mul_right ((le_tsum _ f).trans ((A.row_bound n (hd n) _).trans
        (mul_le_mul_right (hbad n) _))) _
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_right (lattice_boost_bound hn) _

def contact (v : V) : ℝ≥0∞ := if ‖v‖ = Real.sqrt 2 then 1 else 0

theorem contact_limit {m : ℕ} {p : Fin m → V} (hs : Separated p)
    {a : ℕ → Rate} (ha : Tendsto (fun n => (a n).val) atTop atTop) :
    Tendsto (fun n => boost (a n) * rowTotal p (gaussian (a n))) atTop
      (𝓝 (rowTotal p contact)) := by
  have hf : boost rateOne * rowTotal p (gaussian rateOne) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (row_finite _ _)
  simp only [rowTotal, ← ENNReal.tsum_mul_left] at hf ⊢
  refine dominated_sum hf ?_ ?_
  · filter_upwards [ha.eventually_ge_atTop 1] with n hn f
    exact boost_mono hn (hs f)
  · intro f
    rcases (hs f).eq_or_lt with he | hl
    · simp only [boost_contact _ he.symm, contact, ite_eq_left he.symm]
      exact tendsto_const_nhds
    · have hn : 2 - ‖f.diff p‖ ^ 2 < 0 :=
        sub_neg.mpr ((Real.sqrt_lt (by norm_num) (norm_nonneg _)).mp hl)
      simp only [contact, ite_eq_right hl.ne', gaussian, boost_eq]
      simpa only [ENNReal.ofReal_zero, Function.comp_def] using ENNReal.tendsto_ofReal
        (Real.tendsto_exp_atBot.comp (ha.atTop_mul_neg hn tendsto_const_nhds))

/-- The form of the exact-period comparison needed by the limiting rows.
The constant self-interaction has already been omitted on both sides. -/
def ExactComparison (m : ℕ) : Prop :=
  ∀ (p : Fin m → V) (a : Rate),
    m * latticeEnergy (gaussian a) ≤ rowTotal p (gaussian a) ∧
    (rowTotal p (gaussian a) = m * latticeEnergy (gaussian a) → Congruent (exactList p))

theorem contact_lower {m : ℕ} {p : Fin m → V} (hs : Separated p) (H : ExactComparison m) :
    (m : ℝ≥0∞) * 24 ≤ rowTotal p contact := by
  let a : ℕ → Rate := fun n => ⟨(n : ℝ) + 1, add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one⟩
  have ha : Tendsto (fun n => (a n).val) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  refine ge_of_tendsto' (contact_limit hs ha) fun n => ?_
  calc
    _ ≤ m * (boost (a n) * latticeEnergy (gaussian (a n))) :=
      mul_le_mul_right (lattice_boost_lower _) _
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_right (H p (a n)).1 _

theorem kissing_card (K : KissingBound) {ι : Type} (S : Finset ι) (v : ι → V)
    (h : ∀ i ∈ S, ‖v i‖ = Real.sqrt 2)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Real.sqrt 2 ≤ ‖v i - v j‖) :
    S.card ≤ 24 := by
  classical
  let r := Real.sqrt 2
  have hr : 0 < r := by unfold r; positivity
  let u := fun i => r⁻¹ • v i
  have hu (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) :
      1 ≤ ‖u i - u j‖ := by
    rw [show u i - u j = r⁻¹ • (v i - v j) from (smul_sub _ _ _).symm,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
    simpa using hs i hi j hj hne
  have hi : Set.InjOn u S := by
    intro i hi j hj he
    by_contra hne
    obtain hh := hu i hi j hj hne
    norm_num [he] at hh
  rw [← Finset.card_image_of_injOn hi]
  refine K _ ?_ ?_
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    rw [show u i = r⁻¹ • v i from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), h i hi]
    exact inv_mul_cancel₀ hr.ne'
  · intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    exact hu i hi j hj (fun he => hne (congrArg _ he))

theorem contact_finset {m : ℕ} {p : Fin m → V} :
    ∃ S : Finset (Edge m), (∀ f, f ∈ S ↔ ‖f.diff p‖ = Real.sqrt 2) ∧
      rowTotal p contact = S.card := by
  classical
  have h : {f : Edge m | ‖f.diff p‖ = Real.sqrt 2}.Finite := by
    have hf : boost rateOne * rowTotal p (gaussian rateOne) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (row_finite _ _)
    rw [rowTotal, ← ENNReal.tsum_mul_left] at hf
    exact (ENNReal.finite_const_le_of_tsum_ne_top hf one_ne_zero).subset
      fun f he => (boost_contact _ he).ge
  refine ⟨h.toFinset, fun f => h.mem_toFinset, ?_⟩
  rw [rowTotal, tsum_eq_sum (s := h.toFinset)]
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ≥0∞))
      (fun f hf => by simp [contact, show ‖f.diff p‖ = Real.sqrt 2 from h.mem_toFinset.mp hf])]
    simp
  · exact fun f hf => by simp [contact, show ‖f.diff p‖ ≠ Real.sqrt 2 from
      fun he => hf (h.mem_toFinset.mpr he)]

theorem contact_rigidity {m : ℕ} {p : Fin m → V} (hs : Separated p)
    (H : ExactComparison m) (K : KissingBound) : Contacted (exactList p) := by
  classical
  obtain ⟨S, hS, hcard⟩ := contact_finset (p := p)
  let T := fun i => S.filter (fun f => f.src = i)
  have h₁ (i) (f : Edge m) (hf : f ∈ T i) : f.src = i := (Finset.mem_filter.mp hf).2
  have h₂ (i) (f : Edge m) (hf : f ∈ T i) : ‖f.diff p‖ = Real.sqrt 2 :=
    (hS f).mp (Finset.mem_filter.mp hf).1
  have h₃ (i) (z : Period) : Set.InjOn (fun f : Edge m => f.stop z) (T i) := by
    intro f hf g hg he
    exact (Edge.determine (Prod.ext ((h₁ i _ hf).trans (h₁ i _ hg).symm) rfl) he).1
  have hb (i) : (T i).card ≤ 24 := by
    refine kissing_card K _ (fun f => f.diff p) (h₂ i) ?_
    intro f hf g hg hne
    rw [← f.diff_eq p 0, ← g.diff_eq p 0,
      show f.start 0 = g.start 0 from Prod.ext ((h₁ i _ hf).trans (h₁ i _ hg).symm) rfl,
      sub_sub_sub_cancel_left]
    exact hs.all _ _ (fun h => hne (h₃ i 0 hf hg h.symm))
  have ht : ∑ i, (T i).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := Edge.src)
      (fun _ _ => Finset.mem_univ _)).symm
  have hlow := contact_lower hs H
  rw [hcard] at hlow
  have htop : m * 24 ≤ S.card := by exact_mod_cast hlow
  have he (i) : (T i).card = 24 := by
    refine (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun j _ => hb j)).mp ?_
      i (Finset.mem_univ _)
    exact le_antisymm (Finset.sum_le_sum fun j _ => hb j) (by simpa [ht] using htop)
  refine ⟨hs.all, ?_⟩
  rintro ⟨i, z⟩
  let e := (Finset.equivFinOfCardEq (he i)).symm
  let v := fun k => (e k).val.stop z
  have hv : Function.Injective v := fun k l h =>
    e.injective (Subtype.ext (h₃ i z (e k).property (e l).property h))
  refine ⟨⟨v, hv⟩, fun k => ?_⟩
  have eq : (e k).val.start z = (i, z) := Prod.ext (h₁ i _ (e k).property) rfl
  change v k ≠ (i, z) ∧ ‖(exactList p).pt (i, z) - (exactList p).pt (v k)‖ = _
  rw [← eq]
  exact ⟨((e k).val.distinct z).symm, (congrArg norm ((e k).val.diff_eq p z)).trans
    (h₂ i _ (e k).property)⟩

/-! ## One neighborhood for all rates -/

def tolerance (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem tolerance_pos (n : ℕ) : 0 < tolerance n := by unfold tolerance; positivity

theorem tolerance_limit : Tendsto tolerance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def family (m n : ℕ) : Cloud → Prop := Admissible m (tolerance n)

def DensityInput (m : ℕ) : Prop := ∀ n X, family m n X → HalfDensity X

theorem Admissible.mono {m : ℕ} {ε δ : ℝ} {X : Cloud} (h : Admissible m ε X)
    (hle : ε ≤ δ) : Admissible m δ X := by
  obtain ⟨F, p, u, e, hdet, hF, hu, hx⟩ := h
  exact ⟨F, p, u, e, hdet, hF.trans hle, fun l => (hu l).trans hle, hx⟩

theorem rate_subsequence (a : ℕ → Rate) {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, δ ≤ (a n).val) :
    Tendsto (fun n => (a n).val) atTop atTop ∨
    ∃ (φ : ℕ → ℕ) (r : Rate), StrictMono φ ∧
      Tendsto (fun n => (a (φ n)).val) atTop (𝓝 r.val) := by
  by_cases ht : Tendsto (fun n => (a n).val) atTop atTop
  · exact Or.inl ht
  right
  obtain ⟨B, hB⟩ := not_forall.mp (mt tendsto_atTop.mpr ht)
  have hb : ∃ᶠ n in atTop, (a n).val ∈ Set.Icc δ B :=
    ((not_eventually.mp hB).and_eventually h).mono fun _ hn => ⟨hn.2, le_of_not_ge hn.1⟩
  obtain ⟨r, hr, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc δ B) hb
  rw [isClosed_Icc.closure_eq] at hr
  exact ⟨φ, ⟨r, hδ.trans_le hr.1⟩, hφ, hlim⟩

theorem limiting_list {m : ℕ} {X : ℕ → Cloud} {t : ℕ → V} {p : Fin m → V}
    (A : Alignment X t p) {δ : ℝ} {a : ℕ → Rate} (h : ∀ᶠ n in atTop, δ ≤ (a n).val)
    (hδ : 0 < δ) (hd : ∀ n, HalfDensity (X n))
    (hb : ∀ n, energy (X n) (gaussian (a n)) ≤ latticeEnergy (gaussian (a n)))
    (H : ExactComparison m) (K : KissingBound) : Contacted (exactList p) := by
  rcases rate_subsequence a hδ h with ht | ⟨φ, r, hφ, hr⟩
  · exact contact_rigidity (A.infinity_limit ht hd hb) H K
  let B : Alignment (X ∘ φ) (t ∘ φ) p :=
    ⟨A.Q, A.F ∘ φ, A.ρ ∘ φ, fun n => A.e (φ n),
      A.hF.comp hφ.tendsto_atTop, A.hρ.comp hφ.tendsto_atTop, fun n => A.bound (φ n)⟩
  have hle := B.finite_limit (a := a ∘ φ) (r := r) hr (fun n => hd (φ n))
    (fun n => hb (φ n)) (lattice_limit (a := a ∘ φ) (r := r) hr)
  exact congruent_contacted ((H p r).2 (le_antisymm hle (H p r).1))

theorem uniform_for {m : ℕ} (G : GTheorem2) (L : LocalTheorem) (K : KissingBound)
    (D : DensityInput m) (gap : GapRigidity (family m)) (H : ExactComparison m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ X, Admissible m ε X → ∀ a, Comparison X a := by
  obtain ⟨δ, hδ, hsmall⟩ := G (family m) D gap
  obtain ⟨η, hη, hlocal⟩ := local_transfer L
  by_contra h
  have bad (n : ℕ) : ∃ X, family m n X ∧ ∃ a, ¬Comparison X a := by
    by_contra! hn
    exact h ⟨tolerance n, tolerance_pos n, hn⟩
  choose X hx a ha using bad
  have lower : ∀ᶠ n in atTop, δ ≤ (a n).val := by
    filter_upwards [hsmall] with n hn
    exact le_of_not_gt fun hlt => ha n (hn (X n) (hx n) (a n) hlt)
  have hbad (n : ℕ) : energy (X n) (gaussian (a n)) ≤ latticeEnergy (gaussian (a n)) := by
    by_contra! hn
    exact ha n ⟨hn.le, fun _ he => (hn.ne he.symm).elim⟩
  obtain ⟨φ, p, hφ, ⟨A⟩⟩ := compact_labels (m := m) tolerance_limit tolerance_pos hx (fun _ => 0)
  have hd (n : ℕ) := D (φ n) _ (hx (φ n))
  have hc := limiting_list A (a := a ∘ φ) (hφ.tendsto_atTop.eventually lower) hδ hd
    (fun n => hbad (φ n)) H K
  obtain ⟨n, hinj, hr⟩ := (A.eventually_regular hc hη).exists
  exact ha (φ n) (hlocal _ (hd n) hinj hr _)

theorem transfer_of_gapRigidity (G : GTheorem2) (L : LocalTheorem) (K : KissingBound)
    (D : ∀ m, Valid m → DensityInput m)
    (gap : ∀ m, Valid m → GapRigidity (family m))
    (H : ∀ m, Valid m → ExactComparison m) : Theorem3 := by
  apply theorem3_of_gaussian
  have h (m) (hm : Valid m) := uniform_for G L K (D m hm) (gap m hm) (H m hm)
  obtain ⟨ε, he, h₉⟩ := h 9 (Or.inl rfl)
  obtain ⟨δ, hd, h₄⟩ := h 4 (Or.inr rfl)
  refine ⟨min ε δ, lt_min he hd, fun m hm X hx => ?_⟩
  rcases hm with rfl | rfl
  · exact h₉ _ (hx.mono (min_le_left _ _))
  · exact h₄ _ (hx.mono (min_le_right _ _))

/-! ## Identifying translated vague limits as lists with multiplicities -/

theorem TranslationBounded.locallyFinite {X : Cloud} (h : TranslationBounded X) :
    LocallyFinite X := by
  obtain ⟨N, hN⟩ := h
  have hf (v : V) : {i | ‖X.pt i - v‖ < 1}.Finite := by
    by_contra hi
    have := Set.Infinite.to_subtype hi
    have hv := hN v
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hv
    exact ENNReal.natCast_ne_top N (top_unique hv)
  intro s
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : V) s).elim_finite_subcover
    (fun v => Metric.ball v 1) (fun _ => Metric.isOpen_ball)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self zero_lt_one⟩)
  have hfin := S.finite_toSet.biUnion (fun v _ => hf v)
  change Finite ↥{i | ‖X.pt i‖ < s}
  apply Set.finite_coe_iff.mpr
  refine hfin.subset fun i hi => ?_
  obtain ⟨v, hv, hvi⟩ := Set.mem_iUnion₂.mp
    (hS (show X.pt i ∈ Metric.closedBall 0 s by
      simpa [Metric.mem_closedBall] using (show ‖X.pt i‖ < s from hi).le))
  exact Set.mem_iUnion₂.mpr ⟨v, hv, by simpa [Metric.mem_ball, dist_eq_norm] using hvi⟩

def fiber (X : Cloud) (x : V) := {i : X.Index // X.pt i = x}

theorem fiber_finite {X : Cloud} (h : LocallyFinite X) (x : V) : Finite (fiber X x) := by
  have := h (‖x‖ + 1)
  let i : fiber X x → Inside X (‖x‖ + 1) := fun v => ⟨v.val, by simp [v.property]⟩
  exact Finite.of_injective i (fun _ _ he => Subtype.ext (congrArg (fun a : Inside X (‖x‖ + 1) => a.val) he))

theorem fiber_count {X : Cloud} (h : LocallyFinite X) (x : V) (f : V → ℝ)
    (hx : f x = 1) (hz : ∀ i, X.pt i ≠ x → f (X.pt i) = 0) :
    (∑' i, f (X.pt i)) = (Nat.card (fiber X x) : ℝ) := by
  have := fiber_finite h x
  let _ := Fintype.ofFinite (fiber X x)
  have hs : Function.support (fun i => f (X.pt i)) ⊆ {i | X.pt i = x} :=
    fun i hi => Classical.byContradiction fun he => hi (hz i he)
  rw [← tsum_subtype_eq_of_support_subset hs]
  change (∑' i : fiber X x, f (X.pt i.val)) = _
  simp [tsum_fintype, show ∀ i : fiber X x, f (X.pt i.val) = 1 from
    fun i => (congrArg f i.property).trans hx, Nat.card_eq_fintype_card]

theorem match_tests {X Y : Cloud} (hX : LocallyFinite X) (hY : LocallyFinite Y)
    (he : ∀ f : V → ℝ, Continuous f → HasCompactSupport f →
      (∑' i, f (X.pt i)) = ∑' j, f (Y.pt j)) :
    ∃ e : X.Index ≃ Y.Index, ∀ i, Y.pt (e i) = X.pt i := by
  classical
  have hmatch (x : V) : Nonempty (fiber X x ≃ fiber Y x) := by
    let r := ‖x‖ + 1
    have := hX r
    have := hY r
    let s := Set.range (fun i : Inside X r => X.pt i.val) ∪
      Set.range (fun i : Inside Y r => Y.pt i.val)
    have hs : s.Finite := (Set.finite_range _).union (Set.finite_range _)
    let t := (s \ {x}) ∪ (Metric.ball 0 r)ᶜ
    have ht : IsClosed t := (hs.sdiff.isClosed).union Metric.isOpen_ball.isClosed_compl
    have hd : Disjoint {x} t := by
      simp [t, Metric.mem_ball, r]
    obtain ⟨f, hx, hz, hc, -⟩ := exists_continuous_one_zero_of_isCompact
      isCompact_singleton ht hd
    have hx' : f x = 1 := hx (Set.mem_singleton x)
    have hu (v : V) (hne : v ≠ x) (hv : ‖v‖ < r → v ∈ s) : f v = 0 := by
      apply hz
      by_cases h : ‖v‖ < r
      · exact Or.inl ⟨hv h, hne⟩
      · exact Or.inr (by simpa [Metric.mem_ball] using h)
    have h := he f f.continuous hc
    rw [fiber_count hX x f hx' (fun i hi => hu _ hi fun h => Or.inl ⟨⟨i, h⟩, rfl⟩),
      fiber_count hY x f hx' (fun i hi => hu _ hi fun h => Or.inr ⟨⟨i, h⟩, rfl⟩)] at h
    have := fiber_finite hX x
    have := fiber_finite hY x
    let _ := Fintype.ofFinite (fiber X x)
    let _ := Fintype.ofFinite (fiber Y x)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
    exact ⟨Fintype.equivOfCardEq (by exact_mod_cast h)⟩
  let e : ∀ x, {i // X.pt i = x} ≃ {j // Y.pt j = x} := fun x => (hmatch x).some
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

def rotated {m : ℕ} (Q : Rotation) (p : Fin m → V) : Cloud :=
  ⟨Label m, fun l => Q ((exactList p).pt l)⟩

theorem exact_locallyFinite {m : ℕ} (D : DensityInput m) (p : Fin m → V) :
    LocallyFinite (exactList p) := by
  apply (D 0 (exactList p) ?_).1
  refine ⟨ContinuousLinearMap.id ℝ V, p, fun _ => 0, Equiv.refl _, by simp, ?_,
    fun _ => by simp [tolerance], fun _ => by simp [exactList]; rfl⟩
  have hm : ContinuousLinearMap.id ℝ V ∈ orthogonal :=
    ⟨LinearIsometryEquiv.refl ℝ V, rfl⟩
  simpa using (Metric.infDist_le_dist_of_mem
    (x := ContinuousLinearMap.id ℝ V) hm).trans (by simp [tolerance])

namespace Alignment

variable {m : ℕ} {X : ℕ → Cloud} {t : ℕ → V} {p : Fin m → V}
    (A : Alignment X t p)

theorem position_error (n : ℕ) (l : Label m) :
    dist ((X n).pt (A.e n l) + t n) (A.Q ((exactList p).pt l)) ≤
      A.ρ n + A.error n * ‖(exactList p).pt l‖ := by
  rw [dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A.F n ((exactList p).pt l)) _).trans
    (add_le_add (A.bound n l) ?_)
  exact (A.F n - asOp A.Q).le_opNorm _

theorem point_limit (l : Label m) :
    Tendsto (fun n => (X n).pt (A.e n l) + t n) atTop (𝓝 (A.Q ((exactList p).pt l))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using A.hρ.add (A.tendsto_error.mul_const ‖(exactList p).pt l‖))
    (fun _ => dist_nonneg) (fun n => A.position_error n l)

theorem vague (h : LocallyFinite (exactList p)) : VagueLimit X t (rotated A.Q p) := by
  classical
  intro f hf hc
  obtain ⟨K, hK, hzero⟩ := exists_compact_iff_hasCompactSupport.mpr hc
  obtain ⟨r, hr, hball⟩ := hK.isBounded.subset_ball_lt 0 0
  let R := 2 * (r + 1)
  have hfin : {l : Label m | ‖(exactList p).pt l‖ < R}.Finite :=
    Set.finite_coe_iff.mp (h R)
  let S := hfin.toFinset
  have hnorm (v : V) (hv : v ∈ K) : ‖v‖ < r := by simpa [Metric.mem_ball] using hball hv
  have ho (l) (hl : l ∉ S) : R ≤ ‖(exactList p).pt l‖ :=
    le_of_not_gt fun hlt => hl (hfin.mem_toFinset.mpr hlt)
  have hs : (∑' i, f ((rotated A.Q p).pt i)) = ∑ l ∈ S, f (A.Q ((exactList p).pt l)) := by
    apply tsum_eq_sum
    intro l hl
    apply hzero
    intro hk
    have hu := hnorm _ hk
    change ‖A.Q ((exactList p).pt l)‖ < r at hu
    rw [A.Q.norm_map] at hu
    have := ho l hl
    unfold R at this
    linarith
  rw [hs]
  refine (tendsto_finsetSum S fun l _ => (hf.tendsto _).comp (A.point_limit l)).congr' ?_
  filter_upwards [A.hρ.eventually (gt_mem_nhds zero_lt_one),
    A.tendsto_error.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hρ he
  rw [← (A.e n).tsum_eq]
  symm
  apply tsum_eq_sum
  intro l hl
  apply hzero
  intro hk
  have hu := hnorm _ hk
  have hle := A.position_error n l
  rw [dist_eq_norm, norm_sub_rev] at hle
  have hlow := norm_sub_norm_le (A.Q ((exactList p).pt l)) ((X n).pt (A.e n l) + t n)
  rw [A.Q.norm_map] at hlow
  have := ho l hl
  unfold R at this
  linarith [mul_le_mul_of_nonneg_right he.le (norm_nonneg ((exactList p).pt l))]

end Alignment

/-- The remaining Fourier calculation concerns only the exact periodic lists,
including arbitrary orientation. -/
def ExactGap (m : ℕ) : Prop :=
  ∀ (Q : Rotation) (p : Fin m → V), UnitGap (rotated Q p) → Congruent (rotated Q p)

theorem gap_of_exact {m : ℕ} (D : DensityInput m) (H : ExactGap m) :
    GapRigidity (family m) := by
  intro j X t Y hj hx hb hv hu
  obtain ⟨φ, p, hφ, ⟨A⟩⟩ := compact_labels (m := m) (tolerance_limit.comp hj)
    (fun n => tolerance_pos (j n)) hx t
  have hl := exact_locallyFinite D p
  have hrot : LocallyFinite (rotated A.Q p) := by
    intro s
    change Finite {i : Label m // ‖A.Q ((exactList p).pt i)‖ < s}
    simp only [LinearIsometryEquiv.norm_map]
    exact hl s
  obtain ⟨e, he⟩ := match_tests hrot hb.locallyFinite (fun f hf hc =>
    tendsto_nhds_unique (A.vague hl f hf hc) ((hv f hf hc).comp hφ.tendsto_atTop))
  have hgap : UnitGap (rotated A.Q p) := by
    intro g hg hc hs
    have h := e.hasSum_iff.mpr (hu g hg hc hs)
    simpa only [Function.comp_def, he] using h
  obtain ⟨Q, v, d, hd⟩ := H A.Q p hgap
  exact ⟨Q, v, d.trans e, fun z => (he (d z)).trans (hd z)⟩

theorem transfer (G : GTheorem2) (L : LocalTheorem) (K : KissingBound)
    (D : ∀ m, Valid m → DensityInput m)
    (gap : ∀ m, Valid m → ExactGap m)
    (H : ∀ m, Valid m → ExactComparison m) : Theorem3 :=
  transfer_of_gapRigidity G L K D (fun m hm => gap_of_exact (D m hm) (gap m hm)) H

/-! ## Centered density from lattice counting -/

section Counting

open scoped Pointwise
open Bornology

abbrev RVec := Fin 4 → ℝ
def gridCloud (F : Operator) : Cloud := ⟨IntVec, fun z => F (embed z)⟩

def region (F : Operator) : Set RVec :=
  (fun x : RVec => F (WithLp.toLp 2 x)) ⁻¹' Metric.ball 0 1

abbrev standardLattice := Submodule.span ℤ (Set.range (Pi.basisFun ℝ (Fin 4)))

theorem region_bounded {F : Operator} (hd : F.toLinearMap.det ≠ 0) :
    IsBounded (region F) := by
  let E := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)).toContinuousLinearEquiv
  let T := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm
  have h : (fun x : RVec => F (WithLp.toLp 2 x)) = T.trans E := by
    ext x
    simp [T, E]
  unfold region
  rw [h]
  exact (T.trans E).antilipschitzWith.isBounded_preimage Metric.isBounded_ball

theorem grid_volume {F : Operator} (hd : F.toLinearMap.det ≠ 0)
    {s : Set V} (hs : MeasurableSet s) :
    volume ((fun x : RVec => F (WithLp.toLp 2 x)) ⁻¹' s) =
      ENNReal.ofReal |F.toLinearMap.det⁻¹| * volume s := by
  exact ((PiLp.volume_preserving_toLp (Fin 4)).measure_preimage
    (hs.preimage F.measurable).nullMeasurableSet).trans
      (Measure.addHaar_preimage_linearMap volume hd s)

theorem region_dilate {F : Operator} {s : ℝ} (hs : 0 < s) {x : RVec} :
    x ∈ s • region F ↔ ‖F (WithLp.toLp 2 x)‖ < s := by
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hs.ne', region, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
  rw [show (WithLp.toLp 2 (s⁻¹ • x) : V) = s⁻¹ • WithLp.toLp 2 x from rfl,
    map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), inv_mul_lt_iff₀ hs,
    mul_one]

theorem real_grid_limit {F : Operator} (hd : F.toLinearMap.det ≠ 0) :
    Tendsto (fun s : ℝ => (Nat.card ↥(region F ∩ s⁻¹ • (standardLattice : Set RVec)) : ℝ)
      / s ^ Fintype.card (Fin 4)) atTop (𝓝 (volume.real (region F))) := by
  have hc : Continuous (fun x : RVec => F (WithLp.toLp 2 x)) :=
    F.continuous.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)).symm.continuous
  refine tendsto_card_div_pow_atTop_volume' _ (region_bounded hd)
    (Metric.isOpen_ball.measurableSet.preimage hc.measurable) ?_ ?_
  · apply measure_mono_null (hc.frontier_preimage_subset _)
    rw [frontier_ball _ one_ne_zero, grid_volume hd Metric.isClosed_sphere.measurableSet,
      Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero, mul_zero]
  · intro s t hs hst x hx
    exact (region_dilate (hs.trans_le hst)).mpr (((region_dilate hs).mp hx).trans_le hst)

def gridDilate (F : Operator) {s : ℝ} (hs : 0 < s) :
    ↥(region F ∩ s⁻¹ • (standardLattice : Set RVec)) ≃
      ↥(s • region F ∩ (standardLattice : Set RVec)) :=
  Equiv.subtypeEquiv (Equiv.smulRight hs.ne') (fun x => by
    simp_rw [Set.mem_inter_iff, Equiv.smulRight_apply, Set.smul_mem_smul_set_iff₀ hs.ne',
      ← Set.mem_inv_smul_set_iff₀ hs.ne'])

def gridLabels (F : Operator) {s : ℝ} (hs : 0 < s) :
    Inside (gridCloud F) s ≃ ↥(s • region F ∩ (standardLattice : Set RVec)) := by
  let i : Inside (gridCloud F) s → ↥(s • region F ∩ (standardLattice : Set RVec)) :=
    fun z => ⟨fun k => (z.val k : ℝ), (region_dilate hs).mpr z.property,
      ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mpr fun k => ⟨z.val k, rfl⟩⟩
  apply Equiv.ofBijective i
  constructor
  · intro a b h
    apply Subtype.ext
    funext k
    exact Int.cast_injective (α := ℝ) (congrArg (fun v => v.val k) h)
  · rintro ⟨x, hx, hz⟩
    have hh : ∀ k, ∃ n : ℤ, (n : ℝ) = x k :=
      ((Pi.basisFun ℝ (Fin 4)).mem_span_iff_repr_mem ℤ _).mp hz
    choose z h using hh
    have e : (fun k => (z k : ℝ)) = x := funext h
    subst x
    exact ⟨⟨z, (region_dilate hs).mp hx⟩, rfl⟩

theorem grid_locallyFinite {F : Operator} (hd : F.toLinearMap.det ≠ 0) :
    LocallyFinite (gridCloud F) := by
  intro s
  by_cases hs : 0 < s
  · have := Set.finite_coe_iff.mpr (ZSpan.setFinite_inter (Pi.basisFun ℝ (Fin 4))
      (IsBounded.smul₀ (region_bounded hd) s))
    exact Finite.of_injective _ (gridLabels F hs).injective
  · exact Finite.of_injective (fun v : Inside (gridCloud F) s =>
      (hs ((norm_nonneg _).trans_lt v.property)).elim : Inside (gridCloud F) s → Empty)
        (fun i => (hs ((norm_nonneg _).trans_lt i.property)).elim)

theorem population_eq {X : Cloud} (h : LocallyFinite X) (s : ℝ) :
    population X s = Nat.card (Inside X s) := by
  have := h s
  let _ := Fintype.ofFinite (Inside X s)
  simp [population, tsum_fintype, Nat.card_eq_fintype_card]

theorem grid_density {F : Operator} (hd : F.toLinearMap.det ≠ 0) :
    Tendsto (density (gridCloud F)) atTop (𝓝 (ENNReal.ofReal |F.toLinearMap.det⁻¹|)) := by
  let b := volume (Metric.ball (0 : V) 1)
  have hb : b ≠ 0 := (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hb' : b ≠ ∞ := measure_ball_ne_top
  have hv : ENNReal.ofReal (volume.real (region F)) = ENNReal.ofReal |F.toLinearMap.det⁻¹| * b := by
    rw [measureReal_def, ENNReal.ofReal_toReal (region_bounded hd).measure_lt_top.ne]
    exact grid_volume hd Metric.isOpen_ball.measurableSet
  have h := ENNReal.Tendsto.div (ENNReal.tendsto_ofReal (real_grid_limit hd)) (.inr hb)
    (tendsto_const_nhds (x := b)) (.inl hb')
  rw [hv, ENNReal.mul_div_cancel_right hb hb'] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [Nat.card_congr (gridDilate F hs), Nat.card_congr (gridLabels F hs).symm,
    ENNReal.ofReal_div_of_pos (pow_pos hs _), ENNReal.ofReal_natCast, density,
    population_eq (grid_locallyFinite hd), Measure.addHaar_ball volume _ hs.le,
    finrank_euclideanSpace]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
    ENNReal.mul_inv (.inr hb') (.inr hb)]

end Counting

def offset (b : Bool) : V :=
  WithLp.toLp 2 fun _ => if b then (1 / 2 : ℝ) else 0

def cosetPoint (u : Bool × IntVec) : Period :=
  ⟨embed u.2 + offset u.1, by
    constructor
    · intro i
      refine ⟨2 * u.2 i + (if u.1 then 1 else 0), ?_⟩
      cases u.1 <;> simp [embed, offset]
      ring
    · exact fun i => ⟨u.2 i - u.2 0, by simp [offset, embed]⟩⟩

theorem cosetPoint_bijective : Function.Bijective cosetPoint := by
  constructor
  · rintro ⟨b, z⟩ ⟨c, w⟩ he
    have hh (i : Fin 4) : (z i : ℝ) + (if b then 1 / 2 else 0) =
        w i + (if c then 1 / 2 else 0) := congrArg (fun a : Period => a.val i) he
    have hb : b = c := by
      have hk := hh 0
      cases b <;> cases c <;> norm_num at hk ⊢
      · have h : 2 * z 0 = 2 * w 0 + 1 := by
          exact_mod_cast (show 2 * (z 0 : ℝ) = 2 * w 0 + 1 by linarith)
        omega
      · have h : 2 * z 0 + 1 = 2 * w 0 := by
          exact_mod_cast (show 2 * (z 0 : ℝ) + 1 = 2 * w 0 by linarith)
        omega
    subst c
    exact Prod.ext rfl (funext fun i => Int.cast_injective (add_right_cancel (hh i)))
  · intro z
    obtain ⟨k, hk⟩ := Int.even_or_odd' (twice z 0)
    choose w hw using z.property.2
    have h₀ := twice_spec z 0
    rcases hk with h | h
    · refine ⟨(false, fun i => w i + k), Subtype.ext ?_⟩
      ext i
      rw [h, Int.cast_mul, Int.cast_ofNat] at h₀
      simp [cosetPoint, embed, offset]
      linarith [hw i]
    · refine ⟨(true, fun i => w i + k), Subtype.ext ?_⟩
      ext i
      rw [h, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat] at h₀
      simp [cosetPoint, embed, offset]
      linarith [hw i]

def cosetEquiv := Equiv.ofBijective cosetPoint cosetPoint_bijective

def copies (m : ℕ) (X : Cloud) : Cloud :=
  ⟨(Fin m × Bool) × X.Index, fun i => X.pt i.2⟩

theorem copies_inside (m : ℕ) (X : Cloud) (s : ℝ) :
    Nonempty (Inside (copies m X) s ≃ (Fin m × Bool) × Inside X s) :=
  ⟨⟨fun i => (i.val.1, ⟨i.val.2, i.property⟩), fun i => ⟨(i.1, i.2.val), i.2.property⟩,
    fun _ => rfl, fun _ => rfl⟩⟩

theorem copies_density (m : ℕ) (X : Cloud) (s : ℝ) :
    density (copies m X) s = ((m : ℝ≥0∞) * 2) * density X s := by
  unfold density population
  rw [← (copies_inside m X s).some.symm.tsum_eq, tsum_prod', tsum_fintype]
  simp [mul_div_assoc]

theorem scale_pow {m : ℕ} (hm : Valid m) : scale m ^ 4 = 4 * m := by
  rcases hm with rfl | rfl
  · norm_num [scale]
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  · norm_num [scale]

theorem copies_half {m : ℕ} (hm : Valid m) {F : Operator} (hd : |F.toLinearMap.det| = 1) :
    HalfDensity (copies m (gridCloud (scale m • F))) := by
  let A := scale m • F
  have hdet : |A.toLinearMap.det| = 4 * m := by
    change |LinearMap.det (scale m • F.toLinearMap)| = _
    rw [LinearMap.det_smul, abs_mul, hd, mul_one, abs_pow, abs_of_pos (scale_pos m),
      finrank_euclideanSpace, Fintype.card_fin, scale_pow hm]
  have hm' : (0 : ℝ) < m := by rcases hm with rfl | rfl <;> norm_num
  have hne : A.toLinearMap.det ≠ 0 := abs_pos.mp (hdet.trans_gt (by positivity))
  constructor
  · intro s
    have := grid_locallyFinite hne s
    exact Finite.of_injective _ (copies_inside m (gridCloud A) s).some.injective
  · have h := ENNReal.Tendsto.const_mul (a := (m : ℝ≥0∞) * 2) (grid_density hne) (.inr
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (by norm_num)))
    have heq : (m : ℝ≥0∞) * 2 * ENNReal.ofReal |A.toLinearMap.det⁻¹| = 1 / 2 := by
      rw [abs_inv, hdet, ← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
        ENNReal.toReal_div]
      rcases hm with rfl | rfl <;> norm_num
    rw [heq] at h
    change Tendsto (fun s => density (copies m (gridCloud A)) s) _ _
    simp only [copies_density]
    exact h

theorem shifted_density {X : Cloud} (h : HalfDensity X) (c : ℝ) :
    Tendsto (fun s => population X (s - c) / volume (Metric.ball (0 : V) s))
      atTop (𝓝 (1 / 2)) := by
  have ht : Tendsto (fun s : ℝ => s - c) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b + c)] with s hs using le_sub_iff_add_le.mpr hs
  have hl := ENNReal.Tendsto.mul (h.2.comp ht) (.inr ENNReal.one_ne_top)
    (volume_ratio c) (.inl one_ne_zero)
  rw [mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop c] with s hs
  simp only [Function.comp_apply, density]
  rw [← mul_div_assoc, ENNReal.div_mul_cancel
    (Metric.measure_ball_pos volume _ (sub_pos.mpr hs)).ne' measure_ball_ne_top]

theorem bounded_displacement {X Y : Cloud} (e : X.Index ≃ Y.Index) (h : HalfDensity X)
    (C : ℝ) (hb : ∀ i, ‖Y.pt (e i) - X.pt i‖ ≤ C) : HalfDensity Y := by
  have h₁ (s : ℝ) : Nonempty (Inside X (s - C) ↪ Inside Y s) := by
    let u : Inside X (s - C) → Inside Y s := fun i => ⟨e i.val, by
      have hi : ‖X.pt i.val‖ < s - C := i.property
      linarith [norm_sub_norm_le (Y.pt (e i.val)) (X.pt i.val), hb i.val]⟩
    exact ⟨⟨u, fun i j he => Subtype.ext (e.injective
      (congrArg (fun a : Inside Y s => a.val) he))⟩⟩
  have h₂ (s : ℝ) : Nonempty (Inside Y s ↪ Inside X (s - -C)) := by
    let u : Inside Y s → Inside X (s - -C) := fun i => ⟨e.symm i.val, by
      have hi : ‖Y.pt i.val‖ < s := i.property
      have hl := hb (e.symm i.val)
      rw [e.apply_symm_apply, norm_sub_rev] at hl
      linarith [norm_sub_norm_le (X.pt (e.symm i.val)) (Y.pt i.val)]⟩
    exact ⟨⟨u, fun i j he => Subtype.ext (e.symm.injective
      (congrArg (fun a : Inside X (s - -C) => a.val) he))⟩⟩
  constructor
  · intro s
    have := h.1 (s - -C)
    exact Finite.of_injective _ (h₂ s).some.injective
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (shifted_density h C) (shifted_density h (-C))
      (fun s => ENNReal.div_le_div_right
        (tsum_comp_le_tsum_of_injective (h₁ s).some.injective (fun _ => (1 : ℝ≥0∞))) _)
      (fun s => ENNReal.div_le_div_right
        (tsum_comp_le_tsum_of_injective (h₂ s).some.injective (fun _ => (1 : ℝ≥0∞))) _)

theorem admissible_density {m : ℕ} (hm : Valid m) {ε : ℝ} {X : Cloud}
    (h : Admissible m ε X) : HalfDensity X := by
  obtain ⟨F, p, u, e, hdet, -, hu, hx⟩ := h
  let A := scale m • F
  let d : ((Fin m × Bool) × IntVec) ≃ Label m :=
    (Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr cosetEquiv)
  let b := fun l : Fin m × Bool => ‖F (p l.1 + scale m • offset l.2)‖
  obtain ⟨C, hC⟩ := (Set.finite_range b).bddAbove
  refine bounded_displacement (d.trans e) (copies_half hm hdet) (C + ε) ?_
  rintro ⟨⟨i, k⟩, z⟩
  change ‖X.pt (e (i, cosetPoint (k, z))) - A (embed z)‖ ≤ C + ε
  rw [hx]
  have he : F (p i + gamma m (cosetPoint (k, z))) =
      F (p i + scale m • offset k) + A (embed z) := by
    change F (p i + scale m • (embed z + offset k)) =
      F (p i + scale m • offset k) + scale m • F (embed z)
    rw [smul_add, add_comm (scale m • embed z), ← add_assoc, map_add, map_smul]
  dsimp only
  rw [he, add_right_comm, add_sub_cancel_right]
  exact (norm_add_le _ _).trans (add_le_add (hC (Set.mem_range_self (i, k))) (hu _))

theorem density_input (m : ℕ) (hm : Valid m) : DensityInput m :=
  fun _ _ h => admissible_density hm h

theorem theorem3_of_exact (G : GTheorem2) (L : LocalTheorem) (K : KissingBound)
    (gap : ∀ m, Valid m → ExactGap m)
    (H : ∀ m, Valid m → ExactComparison m) : Theorem3 :=
  transfer G L K density_input gap H

/-! ## Reading a reciprocal frequency from the unit gap

Modulate a bump at zero, then translate it in frequency. The two gap tests
give an unweighted and a weighted sum of the same interaction rows.
Summing over the translates in the opposite order eliminates the rows.
-/

def phase (ξ v : V) : ℂ := (Real.fourierChar ⟪ξ, v⟫ : ℂ)

theorem phase_add (ξ v w : V) : phase ξ (v + w) = phase ξ v * phase ξ w := by
  simp only [phase, inner_add_right, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem phase_int {ξ v : V} (h : ∃ k : ℤ, ⟪ξ, v⟫ = (k : ℝ)) : phase ξ v = 1 := by
  obtain ⟨k, hk⟩ := h
  rw [phase, hk, Real.fourierChar_apply, ← Complex.exp_int_mul_two_pi_mul_I k]
  push_cast
  congr 1
  ring

def modulate (q : V) (f : V → ℂ) (x : V) := phase x (-q) * f x

theorem fourier_modulate (q : V) (f : V → ℂ) (x : V) :
    𝓕 (modulate q f) x = 𝓕 f (x + q) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  simp only [modulate, phase, Circle.smul_def, smul_eq_mul, ← mul_assoc, ← Circle.coe_mul,
    ← AddChar.map_add_eq_mul, inner_add_right, inner_neg_right, neg_add]

theorem fourier_shift (ξ : V) (g : V → ℂ) (x : V) :
    𝓕 (fun v => g (v + ξ)) x = phase ξ x * 𝓕 g x :=
  congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ V) g ξ) x

theorem modulate_smooth (q : V) {f : V → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ (⊤ : ℕ∞) (modulate q f) := by
  unfold modulate phase
  simp only [Real.fourierChar_apply]
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun x : V => (2 * Real.pi * ⟪x, -q⟫)) :=
    contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)
  exact (((Complex.ofRealCLM.contDiff.comp hc).mul contDiff_const).cexp).mul hf

theorem test_support {f : V → ℂ} {r : ℝ} (hz : ∀ x : V, r ≤ ‖x‖ → f x = 0)
    (q ξ : V) (hξ : ‖ξ‖ + r < 1) :
    HasCompactSupport (fun x => modulate q f (x + ξ)) ∧
    tsupport (fun x => modulate q f (x + ξ)) ⊆ Metric.ball (0 : V) 1 := by
  have h : Function.support (fun x => modulate q f (x + ξ)) ⊆ Metric.closedBall (0 : V) (‖ξ‖ + r) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! h
    have he : r ≤ ‖x + ξ‖ := by
      have ht := norm_sub_le (x + ξ) ξ
      rw [add_sub_cancel_right] at ht
      linarith
    exact hx (by simp [modulate, hz _ he])
  have ht := closure_minimal h Metric.isClosed_closedBall
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ht,
    ht.trans (Metric.closedBall_subset_ball hξ)⟩

theorem gap_tests {X : Cloud} (H : UnitGap X) (ξ : V) (h₀ : ξ ≠ 0) (h₁ : ‖ξ‖ < 1) :
    ∃ f : V → ℂ, ∀ q : V,
      HasSum (fun i => 𝓕 f (X.pt i + q)) (1 / 2) ∧
      HasSum (fun i => phase ξ (X.pt i) * 𝓕 f (X.pt i + q)) 0 := by
  let r := min ‖ξ‖ ((1 - ‖ξ‖) / 2)
  have hr : 0 < r := lt_min (norm_pos_iff.mpr h₀) (half_pos (sub_pos.mpr h₁))
  have hsmall : ‖ξ‖ + r < 1 := by
    have : r ≤ (1 - ‖ξ‖) / 2 := min_le_right _ _
    linarith
  let b : ContDiffBump (0 : V) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f := fun x => (b x : ℂ)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hf₀ : f 0 = 1 := by simp [f, b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
  have hz (x : V) (h : r ≤ ‖x‖) : f x = 0 := by
    unfold f
    rw [b.zero_of_le_dist (x := x) (by rw [dist_zero_right]; exact h), Complex.ofReal_zero]
  refine ⟨f, fun q => ?_⟩
  have ht (v : V) (hv : ‖v‖ + r < 1) :=
    H _ ((modulate_smooth q hf).comp (contDiff_id.add (contDiff_const (c := v))))
      (test_support hz q v hv).1 (test_support hz q v hv).2
  constructor
  · have hh := ht 0 (by linarith [norm_nonneg ξ, norm_zero (E := V)])
    simp only [Function.comp_def, id_eq, add_zero, fourier_modulate] at hh
    simpa [modulate, phase, hf₀] using hh
  · have hh := ht ξ hsmall
    simp only [Function.comp_def, id_eq, fourier_shift, fourier_modulate, zero_add] at hh
    simpa [show modulate q f ξ = 0 by simp [modulate, hz ξ (min_le_left _ _)]] using hh

theorem gap_character {m : ℕ} {Q : Rotation} {p : Fin m → V}
    (H : UnitGap (rotated Q p)) (ξ : V) (h₀ : ξ ≠ 0) (h₁ : ‖ξ‖ < 1)
    (hint : ∀ z : Period, ∃ n : ℤ, ⟪ξ, Q (gamma m z)⟫ = (n : ℝ)) :
    ∑ i, phase ξ (Q (p i)) = 0 := by
  obtain ⟨f, hf⟩ := gap_tests H ξ h₀ h₁
  let B := fun (i j : Fin m) => ∑' z : Period,
    𝓕 f (Q (p i) + Q (p j) + Q (gamma m z))
  let w := fun i => phase ξ (Q (p i))
  have hrow (j : Fin m) : ∑ i, B i j = 1 / 2 := by
    have h : HasSum (fun l : Label m => 𝓕 f (Q (p l.1 + gamma m l.2) + Q (p j))) (1 / 2) :=
      (hf (Q (p j))).1
    have e := h.tsum_eq
    rw [h.summable.tsum_prod, tsum_fintype] at e
    simpa only [B, map_add, add_right_comm (Q (p _)) (Q (gamma _ _))] using e
  have hcol (j : Fin m) : ∑ i, w i * B j i = 0 := by
    have h : HasSum (fun l : Label m => phase ξ (Q (p l.1 + gamma m l.2)) *
        𝓕 f (Q (p l.1 + gamma m l.2) + Q (p j))) 0 := (hf (Q (p j))).2
    have e := h.tsum_eq
    rw [h.summable.tsum_prod, tsum_fintype] at e
    simp only [map_add, phase_add, fun z => phase_int (hint z), mul_one, tsum_mul_left] at e
    simpa only [B, w, add_comm (Q (p j)), add_assoc] using e
  have e : (∑ i, w i) * (1 / 2) = 0 := by
    rw [Finset.sum_mul]
    calc
      _ = ∑ i, ∑ j, w i * B j i := Finset.sum_congr rfl fun i _ => by
        rw [← Finset.mul_sum, hrow]
      _ = _ := by rw [Finset.sum_comm]; simp [hcol]
  exact (mul_eq_zero.mp e).resolve_right (by norm_num)

/-- Torus point of a physical shift, using phases in cycles. -/
def projectPoint (m : ℕ) (p : V) : Torus.Point :=
  Torus.project (fun i => Complex.exp (((2 * Real.pi * (p i / scale m) : ℝ) : ℂ) * Complex.I))
    (fun _ => Complex.norm_exp_ofReal_mul_I _)

end Torus.Transfer

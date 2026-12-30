-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Defs.Basic
public import D4LayerOptimality.Proofs.Counting
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

open scoped Real Complex ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Horizontal FCC Gaussian sum, dual lattice `D₃*`, and shells -/

/-- Horizontal FCC Gaussian sum `F(a, y) = ∑_{v ∈ D₃} exp(-a ‖y - v‖²)`. -/
noncomputable def F_fcc (a : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑' v : { n : Fin 3 → ℤ // n ∈ D3 }, Real.exp (-a * ‖y - toEuclid3 v.1‖ ^ 2)

/-- Fundamental half-integer cosine character `φ(y) = cos(π y₀) cos(π y₁) cos(π y₂)`. -/
noncomputable def phi_fcc (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.cos (Real.pi * y 0) * Real.cos (Real.pi * y 1) * Real.cos (Real.pi * y 2)

/-- Embedding of an integer dual vector `m ∈ ℤ³` into `ℝ³`. -/
noncomputable def dualIntVec (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  toEuclid3 m

/-- Embedding of a half-integer dual vector `m + (1/2, 1/2, 1/2) ∈ (ℤ + 1/2)³` into `ℝ³`. -/
noncomputable def dualHalfVec (m : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i => (m i : ℝ) + 1 / 2)

/-- Four times the squared norm of an integer dual vector `m ∈ ℤ³`. -/
def fourNormInt (m : Fin 3 → ℤ) : ℕ :=
  4 * ((m 0).natAbs ^ 2 + (m 1).natAbs ^ 2 + (m 2).natAbs ^ 2)

/-- Four times the squared norm of a half-integer dual vector `m + 1/2 ∈ (ℤ + 1/2)³`. -/
def fourNormHalf (m : Fin 3 → ℤ) : ℕ :=
  (2 * m 0 + 1).natAbs ^ 2 + (2 * m 1 + 1).natAbs ^ 2 + (2 * m 2 + 1).natAbs ^ 2

lemma dualIntVec_norm_sq (m : Fin 3 → ℤ) :
    ‖dualIntVec m‖ ^ 2 = (fourNormInt m : ℝ) / 4 := by
  rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, fourNormInt]
  have hsq : ∀ z : ℤ, (z : ℝ) ^ 2 = (z.natAbs : ℝ) ^ 2 := fun z => by
    rw [← sq_abs (z : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs]; simp
  rw [hsq (m 0), hsq (m 1), hsq (m 2)]
  push_cast
  linarith

lemma dualHalfVec_norm_sq (m : Fin 3 → ℤ) :
    ‖dualHalfVec m‖ ^ 2 = (fourNormHalf m : ℝ) / 4 := by
  rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, fourNormHalf]
  have hsq : ∀ z : ℤ, ((z : ℝ) + 1 / 2) ^ 2 = (((2 * z + 1).natAbs : ℝ) ^ 2) / 4 := fun z => by
    have habs : (((2 * z + 1).natAbs : ℝ) ^ 2) = (2 * (z : ℝ) + 1) ^ 2 := by
      rw [← sq_abs (2 * (z : ℝ) + 1)]
      have hcast : ((2 * z + 1 : ℤ) : ℝ) = 2 * (z : ℝ) + 1 := by push_cast; ring
      rw [← hcast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [habs]; ring
  rw [hsq (m 0), hsq (m 1), hsq (m 2)]
  push_cast
  ring

lemma fourNormInt_ne_fourNormHalf (m₁ m₂ : Fin 3 → ℤ) :
    fourNormInt m₁ ≠ fourNormHalf m₂ := by
  unfold fourNormInt fourNormHalf
  have hodd : ∀ z : ℤ, (2 * z + 1).natAbs ^ 2 % 4 = 1 := by
    intro z
    have h1 : (2 * z + 1).natAbs % 2 = 1 := by omega
    have : (2 * z + 1).natAbs = 2 * ((2 * z + 1).natAbs / 2) + 1 := by omega
    rw [this]
    have h2 : (2 * ((2 * z + 1).natAbs / 2) + 1) ^ 2 =
        4 * (((2 * z + 1).natAbs / 2) ^ 2 + (2 * z + 1).natAbs / 2) + 1 := by ring
    omega
  have h0 := hodd (m₂ 0)
  have h1 := hodd (m₂ 1)
  have h2 := hodd (m₂ 2)
  omega

/-- Finite integer shell `{ m ∈ ℤ³ : 4 ‖m‖² = r }`. -/
def shellInt (r : ℕ) : Finset (Fin 3 → ℤ) :=
  let B : ℤ := r + 1
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-B) B).filter (fun m => fourNormInt m = r)

/-- Finite half-integer shell `{ m ∈ ℤ³ : 4 ‖m + 1/2‖² = r }`. -/
def shellHalf (r : ℕ) : Finset (Fin 3 → ℤ) :=
  let B : ℤ := r + 1
  (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-B) B).filter (fun m => fourNormHalf m = r)

lemma mem_shellInt_iff (r : ℕ) (m : Fin 3 → ℤ) : m ∈ shellInt r ↔ fourNormInt m = r := by
  simp only [shellInt, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h i
  have hsq : (m i).natAbs ^ 2 ≤ r := by
    unfold fourNormInt at h
    fin_cases i
    · change (m 0).natAbs ^ 2 ≤ r; omega
    · change (m 1).natAbs ^ 2 ≤ r; omega
    · change (m 2).natAbs ^ 2 ≤ r; omega
  have hle : (m i).natAbs ≤ r := le_trans (Nat.le_self_pow two_ne_zero _) hsq
  omega

lemma mem_shellHalf_iff (r : ℕ) (m : Fin 3 → ℤ) : m ∈ shellHalf r ↔ fourNormHalf m = r := by
  simp only [shellHalf, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
  intro h i
  have hsq : (2 * m i + 1).natAbs ^ 2 ≤ r := by
    unfold fourNormHalf at h
    fin_cases i
    · change (2 * m 0 + 1).natAbs ^ 2 ≤ r; omega
    · change (2 * m 1 + 1).natAbs ^ 2 ≤ r; omega
    · change (2 * m 2 + 1).natAbs ^ 2 ≤ r; omega
  have hle : (2 * m i + 1).natAbs ≤ r := le_trans (Nat.le_self_pow two_ne_zero _) hsq
  omega

/-- Normalized integer shell average `φ_{r/4}(y)` for `r = 4d`. -/
noncomputable def phiShellInt (r : ℕ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ m ∈ shellInt r, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) /
    ((shellInt r).card : ℝ)

/-- Normalized half-integer shell average `φ_{r/4}(y)` for `r = 4d`. -/
noncomputable def phiShellHalf (r : ℕ) (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ m ∈ shellHalf r, Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) /
    ((shellHalf r).card : ℝ)

lemma shellHalf_three_eq :
    shellHalf 3 = Fintype.piFinset (fun _ : Fin 3 => ({-1, 0} : Finset ℤ)) := by
  ext m
  rw [mem_shellHalf_iff, Fintype.mem_piFinset]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h i
    unfold fourNormHalf at h
    have hpos : ∀ z : ℤ, 1 ≤ (2 * z + 1).natAbs ^ 2 := fun z => by
      have : 1 ≤ (2 * z + 1).natAbs := by omega
      nlinarith
    have h0 := hpos (m 0); have h1 := hpos (m 1); have h2 := hpos (m 2)
    have hi : (2 * m i + 1).natAbs ^ 2 = 1 := by
      fin_cases i
      · change (2 * m 0 + 1).natAbs ^ 2 = 1; omega
      · change (2 * m 1 + 1).natAbs ^ 2 = 1; omega
      · change (2 * m 2 + 1).natAbs ^ 2 = 1; omega
    have hia : (2 * m i + 1).natAbs = 1 := by simpa [sq] using hi
    omega
  · intro h
    unfold fourNormHalf
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [h0, h1, h2]

lemma shellHalf_three_card : (shellHalf 3).card = 8 := by
  rw [shellHalf_three_eq, Fintype.card_piFinset]
  decide

lemma phiShellHalf_three_eq (y : EuclideanSpace ℝ (Fin 3)) :
    phiShellHalf 3 y = phi_fcc y := by
  rw [phiShellHalf, shellHalf_three_card, shellHalf_three_eq]
  have hsum : ∑ m ∈ Fintype.piFinset (fun _ : Fin 3 => ({-1, 0} : Finset ℤ)),
      Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y) =
      8 * phi_fcc y := by
    have hinner : ∀ m : Fin 3 → ℤ,
        2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y =
          (2 * (m 0 : ℝ) + 1) * (Real.pi * y 0) +
          (2 * (m 1 : ℝ) + 1) * (Real.pi * y 1) +
          (2 * (m 2 : ℝ) + 1) * (Real.pi * y 2) := by
      intro m
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [dualHalfVec, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]
      ring
    simp_rw [hinner]
    let S2 : Finset ℤ := {-1, 0}
    have hbij : ∑ m ∈ Fintype.piFinset (fun _ : Fin 3 => S2),
        Real.cos ((2 * (m 0 : ℝ) + 1) * (Real.pi * y 0) +
          (2 * (m 1 : ℝ) + 1) * (Real.pi * y 1) +
          (2 * (m 2 : ℝ) + 1) * (Real.pi * y 2)) =
        ∑ a ∈ S2, ∑ b ∈ S2, ∑ c ∈ S2,
          Real.cos ((2 * (a : ℝ) + 1) * (Real.pi * y 0) +
            (2 * (b : ℝ) + 1) * (Real.pi * y 1) +
            (2 * (c : ℝ) + 1) * (Real.pi * y 2)) := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      refine Finset.sum_bij (fun m _ => ((m 0, m 1), m 2)) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Fintype.mem_piFinset] at hm
        simp only [Finset.mem_product]
        exact ⟨⟨hm 0, hm 1⟩, hm 2⟩
      · intro m₁ _ m₂ _ h
        ext i; fin_cases i
        · exact congr_arg (fun t => t.1.1) h
        · exact congr_arg (fun t => t.1.2) h
        · exact congr_arg (fun t => t.2) h
      · rintro ⟨⟨a, b⟩, c⟩ h
        simp only [Finset.mem_product] at h
        refine ⟨![a, b, c], ?_, by simp⟩
        rw [Fintype.mem_piFinset]
        intro i; fin_cases i <;> simp [h]
      · intro _ _; rfl
    rw [hbij]
    simp only [S2, Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0} : Finset ℤ)),
      Finset.sum_singleton, Int.cast_neg, Int.cast_one, Int.cast_zero, phi_fcc]
    have htrig : ∀ u v w : ℝ,
        Real.cos (-u - v - w) + Real.cos (-u - v + w) +
        (Real.cos (-u + v - w) + Real.cos (-u + v + w)) +
        (Real.cos (u - v - w) + Real.cos (u - v + w) +
        (Real.cos (u + v - w) + Real.cos (u + v + w))) =
        8 * (Real.cos u * Real.cos v * Real.cos w) := by
      intro u v w
      simp only [Real.cos_add, Real.cos_sub, Real.cos_neg, Real.sin_neg]
      ring
    convert htrig (Real.pi * y 0) (Real.pi * y 1) (Real.pi * y 2) using 1
    simp only [mul_neg, neg_mul, one_mul, zero_mul, zero_add]
    ring_nf
  rw [hsum]
  push_cast
  ring

/-! ### Gaussian summability helpers -/

lemma summable_exp_neg_int_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℤ => Real.exp (-α * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-α * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-α)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_nonneg _) (Real.exp_lt_one_iff.mpr (by linarith))
    refine hgeom.of_nonneg_of_le (fun _ => Real.exp_nonneg _) fun n => ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases n with _ | n
      · simp
      · have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat, by simpa using hnat⟩

lemma summable_exp_neg_int_sq_shift {α : ℝ} (hα : 0 < α) (x : ℝ) :
    Summable (fun n : ℤ => Real.exp (-α * ((n : ℝ) - x) ^ 2)) := by
  have h1 : Summable (fun n : ℤ => Real.exp (-(α / 2) * (n : ℝ) ^ 2 + α * x ^ 2)) := by
    have hbase : Summable (fun n : ℤ => Real.exp (-(α / 2) * (n : ℝ) ^ 2)) :=
      summable_exp_neg_int_sq (by linarith)
    simpa [Real.exp_add] using hbase.mul_right (Real.exp (α * x ^ 2))
  refine h1.of_nonneg_of_le (fun _ => Real.exp_nonneg _) fun n => ?_
  apply Real.exp_le_exp.mpr
  have : 0 ≤ (α / 2) * ((n : ℝ) - 2 * x) ^ 2 := by positivity
  nlinarith

lemma summable_fin3_prod {f : Fin 3 → ℤ → ℝ} (hf : ∀ i, Summable (fun n => ‖f i n‖)) :
    Summable (fun m : Fin 3 → ℤ => ∏ i : Fin 3, f i (m i)) := by
  let e : ((ℤ × ℤ) × ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun t => ![t.1.1, t.1.2, t.2]
      invFun := fun m => ((m 0, m 1), m 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun m => by ext i; fin_cases i <;> rfl }
  rw [← e.summable_iff]
  have h01 : Summable (fun p : ℤ × ℤ => ‖f 0 p.1 * f 1 p.2‖) := by
    simp_rw [norm_mul]
    exact (hf 0).mul_of_nonneg (hf 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h012 : Summable (fun t : (ℤ × ℤ) × ℤ => ‖(f 0 t.1.1 * f 1 t.1.2) * f 2 t.2‖) := by
    refine (h01.mul_of_nonneg (hf 2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun t => ?_
    simp only [norm_mul]
  refine h012.of_norm.congr fun t => ?_
  simp [e, Fin.prod_univ_three]

lemma tsum_fin3_prod {f : Fin 3 → ℤ → ℝ} (hf : ∀ i, Summable (fun n => ‖f i n‖)) :
    (∏ i : Fin 3, ∑' n : ℤ, f i n) = ∑' m : Fin 3 → ℤ, ∏ i : Fin 3, f i (m i) := by
  let e : ((ℤ × ℤ) × ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun t => ![t.1.1, t.1.2, t.2]
      invFun := fun m => ((m 0, m 1), m 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun m => by ext i; fin_cases i <;> rfl }
  rw [← e.tsum_eq]
  have h01 : Summable (fun p : ℤ × ℤ => ‖f 0 p.1 * f 1 p.2‖) := by
    simp_rw [norm_mul]
    exact (hf 0).mul_of_nonneg (hf 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [Fin.prod_univ_three, tsum_mul_tsum_of_summable_norm (hf 0) (hf 1),
    tsum_mul_tsum_of_summable_norm h01 (hf 2)]
  refine tsum_congr fun t => ?_
  simp [e, Fin.prod_univ_three]

lemma summable_fin3_prod_complex {f : Fin 3 → ℤ → ℂ} (hf : ∀ i, Summable (fun n => ‖f i n‖)) :
    Summable (fun m : Fin 3 → ℤ => ∏ i : Fin 3, f i (m i)) := by
  let e : ((ℤ × ℤ) × ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun t => ![t.1.1, t.1.2, t.2]
      invFun := fun m => ((m 0, m 1), m 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun m => by ext i; fin_cases i <;> rfl }
  rw [← e.summable_iff]
  have h01 : Summable (fun p : ℤ × ℤ => ‖f 0 p.1 * f 1 p.2‖) := by
    simp_rw [norm_mul]
    exact (hf 0).mul_of_nonneg (hf 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have h012 : Summable (fun t : (ℤ × ℤ) × ℤ => ‖(f 0 t.1.1 * f 1 t.1.2) * f 2 t.2‖) := by
    refine (h01.mul_of_nonneg (hf 2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun t => ?_
    simp only [norm_mul]
  refine h012.of_norm.congr fun t => ?_
  simp [e, Fin.prod_univ_three]

lemma tsum_fin3_prod_complex {f : Fin 3 → ℤ → ℂ} (hf : ∀ i, Summable (fun n => ‖f i n‖)) :
    (∏ i : Fin 3, ∑' n : ℤ, f i n) = ∑' m : Fin 3 → ℤ, ∏ i : Fin 3, f i (m i) := by
  let e : ((ℤ × ℤ) × ℤ) ≃ (Fin 3 → ℤ) :=
    { toFun := fun t => ![t.1.1, t.1.2, t.2]
      invFun := fun m => ((m 0, m 1), m 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun m => by ext i; fin_cases i <;> rfl }
  rw [← e.tsum_eq]
  have h01 : Summable (fun p : ℤ × ℤ => ‖f 0 p.1 * f 1 p.2‖) := by
    simp_rw [norm_mul]
    exact (hf 0).mul_of_nonneg (hf 1) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  rw [Fin.prod_univ_three, tsum_mul_tsum_of_summable_norm (hf 0) (hf 1),
    tsum_mul_tsum_of_summable_norm h01 (hf 2)]
  refine tsum_congr fun t => ?_
  simp [e, Fin.prod_univ_three]

/-- Summability of the `D₄` Gaussian energy `∑_{0 ≠ v ∈ D₄} exp(-a ‖v‖²)` for `a > 0`. -/
theorem d4GaussianEnergy_summable {a : ℝ} (ha : 0 < a) :
    Summable (fun v : { w : Fin 4 → ℤ // w ∈ D4 ∧ w ≠ 0 } =>
      Real.exp (-a * ‖toEuclid4 v.1‖ ^ 2)) := by
  let e : ((ℤ × ℤ) × (ℤ × ℤ)) ≃ (Fin 4 → ℤ) :=
    { toFun := fun t => ![t.1.1, t.1.2, t.2.1, t.2.2]
      invFun := fun w => ((w 0, w 1), (w 2, w 3))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun w => by ext i; fin_cases i <;> rfl }
  have h1 := summable_exp_neg_int_sq ha
  have h2 : Summable (fun p : ℤ × ℤ => Real.exp (-a * (p.1 : ℝ) ^ 2) * Real.exp (-a * (p.2 : ℝ) ^ 2)) :=
    h1.mul_of_nonneg h1 (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  have h4 : Summable (fun t : (ℤ × ℤ) × (ℤ × ℤ) =>
      (Real.exp (-a * (t.1.1 : ℝ) ^ 2) * Real.exp (-a * (t.1.2 : ℝ) ^ 2)) *
      (Real.exp (-a * (t.2.1 : ℝ) ^ 2) * Real.exp (-a * (t.2.2 : ℝ) ^ 2))) :=
    h2.mul_of_nonneg h2 (fun _ => by positivity) (fun _ => by positivity)
  have hall : Summable (fun w : Fin 4 → ℤ => Real.exp (-a * ‖toEuclid4 w‖ ^ 2)) := by
    rw [← e.summable_iff]
    refine h4.congr fun t => ?_
    simp only [e, Equiv.coe_fn_mk, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, toEuclid4,
      Real.norm_eq_abs, sq_abs]
    simp only [← Real.exp_add]
    congr 1
    change -a * (t.1.1 : ℝ) ^ 2 + -a * (t.1.2 : ℝ) ^ 2 + (-a * (t.2.1 : ℝ) ^ 2 + -a * (t.2.2 : ℝ) ^ 2) =
      -a * ((t.1.1 : ℝ) ^ 2 + (t.1.2 : ℝ) ^ 2 + (t.2.1 : ℝ) ^ 2 + (t.2.2 : ℝ) ^ 2)
    ring
  exact hall.subtype _

/-! ### 1D and 3D Gaussian Poisson Summation -/

/-- Complex 1D Gaussian Poisson summation with shift `x` and frequency `ξ`:
`∑' n : ℤ, exp(-α (n - x)² + 2π i ξ n) = √(π/α) ∑' k : ℤ, exp(-(π²/α)(k - ξ)² - 2π i (k - ξ) x)`. -/
theorem poisson_1d_complex {α : ℝ} (hα : 0 < α) (x ξ : ℝ) :
    (∑' n : ℤ, Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 + 2 * Real.pi * Complex.I * ξ * n)) =
      (Real.sqrt (Real.pi / α) : ℂ) *
        ∑' k : ℤ, Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ξ) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ξ) * x) := by
  let a : ℂ := ((α / Real.pi : ℝ) : ℂ)
  have ha : 0 < a.re := by
    simp only [a, Complex.ofReal_re]
    exact div_pos hα Real.pi_pos
  let b : ℂ := ((α * x / Real.pi : ℝ) : ℂ) + Complex.I * (ξ : ℂ)
  have hq := Complex.tsum_exp_neg_quadratic ha b
  have hsqrt : (1 : ℂ) / a ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / α) : ℂ) := by
    have hpos : 0 < α / Real.pi := div_pos hα Real.pi_pos
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hhalf, show a = ((α / Real.pi : ℝ) : ℂ) from rfl, ← Complex.ofReal_cpow hpos.le]
    rw [← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_inj]
    rw [← Real.sqrt_eq_rpow, one_div, ← Real.sqrt_inv, inv_div]
  have hlhs : ∀ n : ℤ,
      Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 + 2 * Real.pi * Complex.I * ξ * n) =
      Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
    intro n
    rw [← Complex.exp_add]
    congr 1
    simp only [a, b]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  have hrhs : ∀ k : ℤ,
      Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2) =
      Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ξ) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ξ) * x) := by
    intro k
    rw [← Complex.exp_add]
    congr 1
    simp only [a, b]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    field_simp [hpi, hαc]
    ring_nf
    simp [Complex.I_sq]
  calc (∑' n : ℤ, Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 + 2 * Real.pi * Complex.I * ξ * n))
      = Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) *
          ∑' n : ℤ, Complex.exp (-Real.pi * a * (n : ℂ) ^ 2 + 2 * Real.pi * b * (n : ℂ)) := by
        simp_rw [hlhs, tsum_mul_left]
    _ = Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) *
          ((1 : ℂ) / a ^ (1 / 2 : ℂ) * ∑' k : ℤ, Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2)) := by
        rw [hq]
    _ = (Real.sqrt (Real.pi / α) : ℂ) *
          ∑' k : ℤ, (Complex.exp (-(α : ℂ) * (x : ℂ) ^ 2) *
            Complex.exp (-Real.pi / a * ((k : ℂ) + Complex.I * b) ^ 2)) := by
        rw [hsqrt, tsum_mul_left]
        ring
    _ = (Real.sqrt (Real.pi / α) : ℂ) *
          ∑' k : ℤ, Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ξ) ^ 2 -
            2 * Real.pi * Complex.I * ((k : ℂ) - ξ) * x) := by
        simp_rw [hrhs]

/-- Real 1D shifted Gaussian Poisson summation (`ξ = 0`). -/
theorem poisson_1d_real {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (∑' n : ℤ, Real.exp (-α * ((n : ℝ) - x) ^ 2)) =
      Real.sqrt (Real.pi / α) *
        ∑' k : ℤ, Real.exp (-(Real.pi ^ 2 / α) * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * k * x) := by
  have hc := poisson_1d_complex hα x 0
  have hre := congr_arg Complex.re hc
  have hlhs_re : (∑' n : ℤ, Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 +
      2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * n)).re =
      ∑' n : ℤ, Real.exp (-α * ((n : ℝ) - x) ^ 2) := by
    have heq : (fun n : ℤ => Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 +
        2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * n)) =
        (fun n : ℤ => (Real.exp (-α * ((n : ℝ) - x) ^ 2) : ℂ)) := by
      ext n; push_cast; simp
    rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs_re : ((Real.sqrt (Real.pi / α) : ℂ) *
      ∑' k : ℤ, Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ((0 : ℝ) : ℂ)) * x)).re =
      Real.sqrt (Real.pi / α) *
        ∑' k : ℤ, Real.exp (-(Real.pi ^ 2 / α) * (k : ℝ) ^ 2) * Real.cos (2 * Real.pi * k * x) := by
    rw [Complex.re_ofReal_mul]
    congr 1
    have hterm : ∀ k : ℤ,
        Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((0 : ℝ) : ℂ)) * x) =
        Complex.exp ((-(Real.pi ^ 2 / α) * (k : ℝ) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * (k : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
      intro k
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hsum : Summable (fun k : ℤ => Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ((0 : ℝ) : ℂ)) * x)) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ k : ℤ, ‖Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((0 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((0 : ℝ) : ℂ)) * x)‖ =
          Real.exp (-(Real.pi ^ 2 / α) * (k : ℝ) ^ 2) := by
        intro k
        rw [hterm k, norm_mul, Complex.norm_exp, Complex.norm_exp]
        simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
          mul_zero, zero_mul, sub_self, Real.exp_zero, mul_one]
      simp_rw [hnorm]
      exact summable_exp_neg_int_sq (by positivity)
    rw [Complex.re_tsum hsum]
    refine tsum_congr fun k => ?_
    rw [hterm k, ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hlhs_re, hrhs_re] at hre
  exact hre

/-- Real 1D alternating Gaussian Poisson summation (`ξ = 1/2`). -/
theorem poisson_1d_alt {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-α * ((n : ℝ) - x) ^ 2)) =
      Real.sqrt (Real.pi / α) *
        ∑' k : ℤ, Real.exp (-(Real.pi ^ 2 / α) * ((k : ℝ) + 1 / 2) ^ 2) *
          Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2) * x) := by
  have hc := poisson_1d_complex hα x (1 / 2)
  have hre := congr_arg Complex.re hc
  have hlhs_re : (∑' n : ℤ, Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 +
      2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * n)).re =
      ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-α * ((n : ℝ) - x) ^ 2) := by
    have heq : (fun n : ℤ => Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2 +
        2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * n)) =
        fun n : ℤ => (((-1 : ℝ) ^ n * Real.exp (-α * ((n : ℝ) - x) ^ 2) : ℝ) : ℂ) := by
      ext n
      rw [Complex.exp_add]
      have hphase : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
        have h1 : 2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) * (n : ℂ) = (n : ℂ) * (Real.pi * Complex.I) := by
          push_cast; ring
        rw [h1, Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
      have hexp : Complex.exp (-(α : ℂ) * ((n : ℂ) - x) ^ 2) =
          (Real.exp (-α * ((n : ℝ) - x) ^ 2) : ℂ) := by
        rw [Complex.ofReal_exp]; push_cast; ring_nf
      rw [hphase, hexp]
      push_cast; ring
    rw [heq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hrhs_re : ((Real.sqrt (Real.pi / α) : ℂ) *
      ∑' k : ℤ, Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) * x)).re =
      Real.sqrt (Real.pi / α) *
        ∑' k : ℤ, Real.exp (-(Real.pi ^ 2 / α) * ((k : ℝ) + 1 / 2) ^ 2) *
          Real.cos (2 * Real.pi * ((k : ℝ) + 1 / 2) * x) := by
    rw [Complex.re_ofReal_mul]
    congr 1
    have hterm : ∀ k : ℤ,
        Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) * x) =
        Complex.exp ((-(Real.pi ^ 2 / α) * ((k : ℝ) - 1 / 2) ^ 2 : ℝ) : ℂ) *
          Complex.exp (((-(2 * Real.pi * ((k : ℝ) - 1 / 2) * x) : ℝ) : ℂ) * Complex.I) := by
      intro k
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    have hsum : Summable (fun k : ℤ => Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 2 -
        2 * Real.pi * Complex.I * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) * x)) := by
      refine Summable.of_norm ?_
      have hnorm : ∀ k : ℤ, ‖Complex.exp (-(Real.pi ^ 2 / α : ℂ) * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) ^ 2 -
          2 * Real.pi * Complex.I * ((k : ℂ) - ((1 / 2 : ℝ) : ℂ)) * x)‖ =
          Real.exp (-(Real.pi ^ 2 / α) * ((k : ℝ) - 1 / 2) ^ 2) := by
        intro k
        rw [hterm k, norm_mul, Complex.norm_exp, Complex.norm_exp]
        simp only [Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im, Complex.I_im,
          mul_zero, zero_mul, sub_self, Real.exp_zero, mul_one]
      simp_rw [hnorm]
      exact summable_exp_neg_int_sq_shift (by positivity) (1 / 2)
    rw [Complex.re_tsum hsum]
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    simp only [Equiv.coe_addRight]
    rw [hterm (k + 1), ← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hk1 : ((k + 1 : ℤ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
    rw [hk1]
  rw [hlhs_re, hrhs_re] at hre
  exact hre

/-! ### 3D FCC Parity Splitting and Poisson Summation -/

/-- Exact 3D parity splitting of the FCC sum `F_fcc a y` into products of 1D sums:
`F(a, y) = (1/2) * (∏_i ∑_n exp(-a(n - y_i)²) + ∏_i ∑_n (-1)^n exp(-a(n - y_i)²))`. -/
theorem F_fcc_eq_half_sum_prod {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a y =
      (1 / 2 : ℝ) *
        ((∏ i : Fin 3, ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - y i) ^ 2)) +
         (∏ i : Fin 3, ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - y i) ^ 2))) := by
  unfold F_fcc
  have hnorm : ∀ v : Fin 3 → ℤ,
      Real.exp (-a * ‖y - toEuclid3 v‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-a * ((v i : ℝ) - y i) ^ 2) := by
    intro v
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2
    simp only [PiLp.sub_apply, toEuclid3, Real.norm_eq_abs, sq_abs]
    ring
  have hnorm1 : ∀ i : Fin 3, Summable (fun n : ℤ => ‖Real.exp (-a * ((n : ℝ) - y i) ^ 2)‖) := by
    intro i
    refine (summable_exp_neg_int_sq_shift ha (y i)).congr fun n => ?_
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hnorm2 : ∀ i : Fin 3, Summable (fun n : ℤ => ‖(-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - y i) ^ 2)‖) := by
    intro i
    refine (summable_exp_neg_int_sq_shift ha (y i)).congr fun n => ?_
    simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsum1 := summable_fin3_prod hnorm1
  have hsum2 := summable_fin3_prod hnorm2
  have hprod1 := tsum_fin3_prod hnorm1
  have hprod2 := tsum_fin3_prod hnorm2
  have hind : ∀ v : Fin 3 → ℤ,
      (1 / 2 : ℝ) * ((∏ i : Fin 3, Real.exp (-a * ((v i : ℝ) - y i) ^ 2)) +
        (∏ i : Fin 3, (-1 : ℝ) ^ (v i) * Real.exp (-a * ((v i : ℝ) - y i) ^ 2))) =
      D3.indicator (fun v => Real.exp (-a * ‖y - toEuclid3 v‖ ^ 2)) v := by
    intro v
    rw [Finset.prod_mul_distrib, ← hnorm v]
    have hsign : (∏ i : Fin 3, (-1 : ℝ) ^ (v i)) = (-1 : ℝ) ^ (v 0 + v 1 + v 2) := by
      rw [Fin.prod_univ_three, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
        ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [hsign]
    by_cases hv : v ∈ D3
    · rw [Set.indicator_of_mem hv]
      rcases hv with ⟨k, hk⟩
      have h1 : (-1 : ℝ) ^ (v 0 + v 1 + v 2) = 1 := by
        rw [hk, show k + k = 2 * k by ring, zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow]
      rw [h1]; ring
    · rw [Set.indicator_of_notMem hv]
      have hodd : Odd (v 0 + v 1 + v 2) := Int.not_even_iff_odd.mp hv
      rcases hodd with ⟨k, hk⟩
      have h1 : (-1 : ℝ) ^ (v 0 + v 1 + v 2) = -1 := by
        rw [hk, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_mul,
          show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num, one_zpow, zpow_one]
        norm_num
      rw [h1]; ring
  have hhalf : (1 / 2 : ℝ) *
      ((∏ i : Fin 3, ∑' n : ℤ, Real.exp (-a * ((n : ℝ) - y i) ^ 2)) +
       (∏ i : Fin 3, ∑' n : ℤ, (-1 : ℝ) ^ n * Real.exp (-a * ((n : ℝ) - y i) ^ 2))) =
      ∑' v : Fin 3 → ℤ, D3.indicator (fun v => Real.exp (-a * ‖y - toEuclid3 v‖ ^ 2)) v := by
    rw [hprod1, hprod2, ← Summable.tsum_add hsum1 hsum2, ← tsum_mul_left]
    exact tsum_congr hind
  rw [hhalf]
  exact tsum_subtype D3 (fun v : Fin 3 → ℤ => Real.exp (-a * ‖y - toEuclid3 v‖ ^ 2))

private lemma tsum_sin_zero_of_symm {β : ℝ} (hβ : 0 < β) (c x : ℝ) (σ : ℤ ≃ ℤ)
    (hσ : ∀ k : ℤ, ((σ k : ℤ) : ℝ) + c = -((k : ℝ) + c)) :
    ∑' k : ℤ, Real.exp (-β * ((k : ℝ) + c) ^ 2) * Real.sin (2 * Real.pi * ((k : ℝ) + c) * x) = 0 := by
  have hneg :
      (∑' k : ℤ, Real.exp (-β * ((k : ℝ) + c) ^ 2) * Real.sin (2 * Real.pi * ((k : ℝ) + c) * x)) =
      -(∑' k : ℤ, Real.exp (-β * ((k : ℝ) + c) ^ 2) * Real.sin (2 * Real.pi * ((k : ℝ) + c) * x)) := by
    rw [← tsum_neg]
    conv_lhs => rw [← σ.tsum_eq]
    refine tsum_congr fun k => ?_
    rw [hσ k]
    simp only [neg_sq, mul_neg, neg_mul, Real.sin_neg]
  linarith

private lemma prod_tsum_cos_eq_tsum_cos_sum {β : ℝ} (hβ : 0 < β) (c : ℝ) (σ : ℤ ≃ ℤ)
    (hσ : ∀ k : ℤ, ((σ k : ℤ) : ℝ) + c = -((k : ℝ) + c)) (y : EuclideanSpace ℝ (Fin 3)) :
    (∏ i : Fin 3, ∑' k : ℤ, Real.exp (-β * ((k : ℝ) + c) ^ 2) *
        Real.cos (2 * Real.pi * ((k : ℝ) + c) * y i)) =
    ∑' m : Fin 3 → ℤ,
      Real.exp (-β * ∑ i : Fin 3, ((m i : ℝ) + c) ^ 2) *
        Real.cos (2 * Real.pi * ∑ i : Fin 3, ((m i : ℝ) + c) * y i) := by
  let fC : Fin 3 → ℤ → ℂ := fun i k =>
    (Real.exp (-β * ((k : ℝ) + c) ^ 2) : ℂ) *
      Complex.exp (((2 * Real.pi * ((k : ℝ) + c) * y i : ℝ) : ℂ) * Complex.I)
  have hfC_norm : ∀ i : Fin 3, Summable (fun k : ℤ => ‖fC i k‖) := by
    intro i
    have hnorm : ∀ k : ℤ, ‖fC i k‖ = Real.exp (-β * ((k : ℝ) - (-c)) ^ 2) := by
      intro k
      simp only [fC, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
        Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, zero_mul, sub_self, Real.exp_zero, mul_one, sub_neg_eq_add]
    simp_rw [hnorm]
    exact summable_exp_neg_int_sq_shift hβ (-c)
  have h1d : ∀ i : Fin 3,
      ∑' k : ℤ, fC i k =
        ((∑' k : ℤ, Real.exp (-β * ((k : ℝ) + c) ^ 2) *
          Real.cos (2 * Real.pi * ((k : ℝ) + c) * y i) : ℝ) : ℂ) := by
    intro i
    apply Complex.ext
    · rw [Complex.re_tsum (hfC_norm i).of_norm, Complex.ofReal_re]
      refine tsum_congr fun k => ?_
      simp only [fC, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    · rw [Complex.im_tsum (hfC_norm i).of_norm, Complex.ofReal_im]
      have him : ∀ k : ℤ, (fC i k).im =
          Real.exp (-β * ((k : ℝ) + c) ^ 2) * Real.sin (2 * Real.pi * ((k : ℝ) + c) * y i) := by
        intro k
        simp only [fC, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      simp_rw [him]
      exact tsum_sin_zero_of_symm hβ c (y i) σ hσ
  have hprodC : (∏ i : Fin 3, ∑' k : ℤ, fC i k) = ∑' m : Fin 3 → ℤ, ∏ i : Fin 3, fC i (m i) :=
    tsum_fin3_prod_complex hfC_norm
  have hre := congr_arg Complex.re hprodC
  simp_rw [h1d, ← Complex.ofReal_prod, Complex.ofReal_re] at hre
  rw [hre, Complex.re_tsum (summable_fin3_prod_complex hfC_norm)]
  refine tsum_congr fun m => ?_
  have hterm : (∏ i : Fin 3, fC i (m i)) =
      (Real.exp (-β * ∑ i : Fin 3, ((m i : ℝ) + c) ^ 2) : ℂ) *
        Complex.exp (((2 * Real.pi * ∑ i : Fin 3, ((m i : ℝ) + c) * y i : ℝ) : ℂ) * Complex.I) := by
    simp only [fC, Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum,
      ← Complex.exp_sum]
    congr 2
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- **3D FCC Poisson Summation Formula:**
`F(a, y) = (1/2) (π/a)^(3/2) * (∑' m : ℤ³, exp(-(π²/a) ‖m‖²) cos(2π ⟨m, y⟩) + ∑' m : ℤ³, exp(-(π²/a) ‖m+1/2‖²) cos(2π ⟨m+1/2, y⟩))`. -/
theorem F_fcc_poisson {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a y =
      (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2) *
        ((∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualIntVec m‖ ^ 2) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualIntVec m) y)) +
         (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) := by
  rw [F_fcc_eq_half_sum_prod ha y]
  simp_rw [poisson_1d_real ha, poisson_1d_alt ha, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have hsqrt3 : Real.sqrt (Real.pi / a) ^ 3 = (Real.pi / a) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_pos Real.pi_pos ha).le]
    norm_num
  rw [hsqrt3, ← mul_add, ← mul_assoc]
  congr 1
  have hβ : 0 < Real.pi ^ 2 / a := by positivity
  have h1 := prod_tsum_cos_eq_tsum_cos_sum hβ 0 (Equiv.neg ℤ) (fun k => by simp) y
  let σHalf : ℤ ≃ ℤ :=
    { toFun := fun k => -1 - k
      invFun := fun k => -1 - k
      left_inv := fun k => by dsimp; omega
      right_inv := fun k => by dsimp; omega }
  have h2 := prod_tsum_cos_eq_tsum_cos_sum hβ (1 / 2) σHalf
    (fun k => by simp only [σHalf, Equiv.coe_fn_mk]; push_cast; ring) y
  simp only [add_zero] at h1
  rw [h1, h2]
  congr 1
  · refine tsum_congr fun m => ?_
    congr 1
    · congr 2
      rw [dualIntVec, toEuclid3, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp
    · congr 2
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => by simp [dualIntVec, toEuclid3]; ring
  · refine tsum_congr fun m => ?_
    congr 1
    · congr 2
      rw [dualHalfVec, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => by simp
    · congr 2
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => by simp [dualHalfVec]; ring

end D4LayerOptimality

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.AuxFunction
public import D4LayerOptimality.Proofs.BlockBridge
public import D4LayerOptimality.Proofs.MixturesGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

open scoped Real ENNReal NNReal
open MeasureTheory Filter

namespace D4LayerOptimality

/-! ### Normalization constant `normA` and `D₄` sharpness bridge -/

/-- Section 6 normalization factor `normA a = (1/2) * (π / a)^(3/2)` relating `F_fcc` and `W_fcc`. -/
noncomputable def normA (a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2)

private lemma normA_pos {a : ℝ} (ha : 0 < a) : 0 < normA a := by
  unfold normA; positivity

private lemma F_fcc_eq_normA_mul_W_fcc {a : ℝ} (ha : 0 < a) (y : EuclideanSpace ℝ (Fin 3)) :
    F_fcc a y = normA a * W_fcc a y := by
  unfold W_fcc normA
  have hne : (1 / 2 : ℝ) * (Real.pi / a) ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  exact (mul_div_cancel₀ _ hne).symm

private lemma one_add_d4GaussianEnergy_eq_sec6 {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) :
    1 + d4GaussianEnergy a = normA a * (H0_sec6_hat a 0 + D_star_sec6 a) := by
  rw [one_add_d4GaussianEnergy_eq_layer_sum ha0, ← d4_sharpness_sec6 ha0 ha13, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  split_ifs <;> rw [F_fcc_eq_normA_mul_W_fcc ha0] <;> ring

private lemma d4GaussianEnergy_nonneg (a : ℝ) : 0 ≤ d4GaussianEnergy a :=
  tsum_nonneg fun _ => Real.exp_nonneg _

/-! ### Elementary `1 / k⁴` summability and Cauchy–Schwarz helpers -/

private def intEquivNatBool : ℕ × Bool ≃ ℤ where
  toFun := fun p => if p.2 then (p.1 : ℤ) else -((p.1 : ℤ) + 1)
  invFun := fun n => if 0 ≤ n then (n.toNat, true) else ((-n - 1).toNat, false)
  left_inv := fun ⟨k, b⟩ => by
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hnot : ¬((0 : ℤ) ≤ -((k : ℤ) + 1)) := by omega
      simp only [hnot, ↓reduceIte, Prod.mk.injEq, and_true]; omega
    · simp only [↓reduceIte, Nat.cast_nonneg, Int.toNat_natCast]
  right_inv := fun n => by
    by_cases h : 0 ≤ n
    · simp only [h, ↓reduceIte]; omega
    · simp only [h, ↓reduceIte, Bool.false_eq_true]; omega

private lemma summable_and_tsum_inv_nat_succ_pow4 :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) ∧
    (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) ≤ 2 := by
  have hnat_range : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 ≤ 2 := by
    intro N
    have hle : ∀ n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 ≤
        -(2 / (((n + 1 : ℕ) : ℝ) + 1)) - -(2 / (((n : ℝ) + 1))) := by
      intro n
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hsq : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 4 := pow_le_pow_right₀ hn1 (by decide)
      have hprod : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ 2 * ((n : ℝ) + 1) ^ 4 := by nlinarith
      have hdiff : -(2 / (((n + 1 : ℕ) : ℝ) + 1)) - -(2 / ((n : ℝ) + 1)) =
          2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
        push_cast; field_simp; ring
      rw [hdiff]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    calc ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4
        ≤ ∑ n ∈ Finset.range N, (-(2 / (((n + 1 : ℕ) : ℝ) + 1)) - -(2 / ((n : ℝ) + 1))) :=
          Finset.sum_le_sum fun n _ => hle n
      _ = -(2 / ((N : ℝ) + 1)) - -(2 / ((0 : ℝ) + 1)) := by
          simpa using Finset.sum_range_sub (fun n : ℕ => -(2 / ((n : ℝ) + 1))) N
      _ ≤ 2 := by
          have hpos : 0 < 2 / ((N : ℝ) + 1) := by positivity
          have h0 : -(2 / ((0 : ℝ) + 1)) = -2 := by norm_num
          linarith
  have hnat_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4) :=
    summable_of_sum_range_le (fun _ => by positivity) hnat_range
  exact ⟨hnat_sum, le_of_tendsto hnat_sum.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall hnat_range)⟩

private lemma summable_and_tsum_inv_int_pow4 :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) ∧
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) ≤ 4 := by
  obtain ⟨hnat_sum, hnat_le⟩ := summable_and_tsum_inv_nat_succ_pow4
  let f : ℤ → ℝ := fun k => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4
  have hdom : Summable (fun p : ℕ × Bool => (16 : ℝ) / ((p.1 + 1 : ℕ) : ℝ) ^ 4) := by
    have hb : Summable (fun _ : Bool => (1 : ℝ)) := Summable.of_finite
    have hmul := (hnat_sum.mul_left 16).mul_of_nonneg hb (fun _ => by positivity) (fun _ => zero_le_one)
    refine hmul.congr fun p => by ring
  have hcomp_sum : Summable (fun p : ℕ × Bool => f (intEquivNatBool p)) := by
    refine hdom.of_nonneg_of_le (fun p => by dsimp only [f]; split_ifs <;> positivity) fun ⟨k, b⟩ => ?_
    dsimp only [f, intEquivNatBool, Equiv.coe_fn_mk]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hne : (-((k : ℤ) + 1)) ≠ 0 := by omega
      rw [if_neg hne]
      have hrew : ((-((k : ℤ) + 1) : ℤ) : ℝ) ^ 4 = ((k + 1 : ℕ) : ℝ) ^ 4 := by push_cast; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · simp only [↓reduceIte]
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hkz : (k : ℤ) ≠ 0 := by omega
        rw [if_neg hkz]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hk4 : ((k + 1 : ℕ) : ℝ) ^ 4 ≤ 16 * (k : ℝ) ^ 4 := by
          have h2 : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
          have hp := pow_le_pow_left₀ (by positivity) h2 4
          linarith [show (2 * (k : ℝ)) ^ 4 = 16 * (k : ℝ) ^ 4 by ring]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast at hk4 ⊢; linarith
  have hint_sum : Summable f := intEquivNatBool.summable_iff.mp hcomp_sum
  refine ⟨hint_sum, ?_⟩
  rw [← intEquivNatBool.tsum_eq, Summable.tsum_prod hcomp_sum]
  have hpair : ∀ k : ℕ, (∑' b : Bool, f (intEquivNatBool (k, b))) =
      f (k : ℤ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 4 := by
    intro k
    rw [tsum_bool, add_comm]
    dsimp only [intEquivNatBool, Equiv.coe_fn_mk]
    simp only [↓reduceIte, Bool.false_eq_true]
    congr 1
    dsimp only [f]
    have hne : (-((k : ℤ) + 1)) ≠ 0 := by omega
    rw [if_neg hne]
    congr 1; push_cast; ring
  simp_rw [hpair]
  have hpos_sum : Summable (fun k : ℕ => f (k : ℤ)) := by
    rw [← summable_nat_add_iff 1]
    refine hnat_sum.congr fun n => ?_
    dsimp only [f]
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [if_neg hne]; simp
  rw [hpos_sum.tsum_add hnat_sum]
  have hpos_eq : (∑' k : ℕ, f (k : ℤ)) = ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 4 := by
    rw [hpos_sum.tsum_eq_zero_add]
    have hf0 : f (0 : ℤ) = 0 := by simp [f]
    rw [Nat.cast_zero, hf0, zero_add]
    refine tsum_congr fun n => ?_
    dsimp only [f]
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    rw [if_neg hne]; simp
  rw [hpos_eq]
  linarith

private lemma finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (w L : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hL : ∀ i ∈ s, 0 < L i) :
    (∑ i ∈ s, w i) ^ 2 ≤ (∑ i ∈ s, w i / L i) * (∑ i ∈ s, w i * L i) := by
  set A := ∑ i ∈ s, w i / L i
  set B := ∑ i ∈ s, w i
  set C := ∑ i ∈ s, w i * L i
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * C := by
    intro t
    have hrew : A - 2 * t * B + t ^ 2 * C =
        ∑ i ∈ s, w i * (1 - t * L i) ^ 2 / L i := by
      dsimp [A, B, C]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hLi : L i ≠ 0 := (hL i hi).ne'
      field_simp [hLi]; ring
    rw [hrew]
    exact Finset.sum_nonneg fun i hi =>
      div_nonneg (mul_nonneg (hw i hi) (sq_nonneg _)) (hL i hi).le
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hL i hi).le
  rcases eq_or_lt_of_le hC0 with hCz | hCpos
  · have hBz : B = 0 := by
      dsimp [B]
      refine Finset.sum_eq_zero fun i hi => ?_
      have h0 : w i * L i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => mul_nonneg (hw j hj) (hL j hj).le)).mp hCz.symm i hi
      exact (mul_eq_zero.mp h0).resolve_right (hL i hi).ne'
    rw [hBz, ← hCz]; norm_num
  · have hq := hquad (B / C)
    have hcalc : A - 2 * (B / C) * B + (B / C) ^ 2 * C = A - B ^ 2 / C := by
      field_simp [hCpos.ne']; ring
    rw [hcalc] at hq
    have hdiv : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hCpos).mp hdiv

/-! ### Part 1: 1D Periodization lower bound for `H0_sec6` (§6.4) -/

private lemma sum_adjacent_intervalIntegrals {h : ℝ → ℝ} (hh : Continuous h) (K : ℕ) (a : ℝ) :
    ∑ k ∈ Finset.range K, ∫ u in (a + (k : ℝ))..(a + (k : ℝ) + 1), h u =
      ∫ u in a..(a + (K : ℝ)), h u := by
  induction K generalizing a with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih a]
    have hcast : a + ((K + 1 : ℕ) : ℝ) = a + (K : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hh.intervalIntegrable (μ := volume) _ _) (hh.intervalIntegrable (μ := volume) _ _)

/-- Summability of `k ↦ |H0_sec6 a (x + k * P)|` for any `a > 0`, `P > 0`, `x : ℝ`. -/
private lemma summable_abs_H0_sec6_shift {a P : ℝ} (ha0 : 0 < a) (hP : 0 < P) (x : ℝ) :
    Summable (fun k : ℤ => |H0_sec6 a (x + (k : ℝ) * P)|) := by
  obtain ⟨CH, hCH, hdec⟩ := H0_sec6_decay_x4 ha0
  set K₀ : ℕ := ⌈|x| / P⌉₊ + 1
  have hx_le : |x| ≤ (K₀ : ℝ) * P := by
    have h1 : |x| / P ≤ (K₀ : ℝ) := by
      have := Nat.le_ceil (|x| / P)
      dsimp [K₀]; push_cast; linarith
    exact (div_le_iff₀ hP).mp h1
  have hfin : Summable (fun k : ℤ =>
      if k ∈ Finset.Icc (-(2 * (K₀ : ℤ))) (2 * (K₀ : ℤ)) then CH else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc (-(2 * (K₀ : ℤ))) (2 * (K₀ : ℤ))) fun k hk => by simp [hk]
  have htail : Summable (fun k : ℤ =>
      (16 * CH / P ^ 4) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4)) :=
    summable_and_tsum_inv_int_pow4.1.mul_left _
  refine (hfin.add htail).of_nonneg_of_le (fun _ => abs_nonneg _) fun k => ?_
  by_cases hmem : k ∈ Finset.Icc (-(2 * (K₀ : ℤ))) (2 * (K₀ : ℤ))
  · rw [if_pos hmem]
    have h1 : |H0_sec6 a (x + (k : ℝ) * P)| ≤ CH := by
      have hd := hdec (x + (k : ℝ) * P)
      have hden : (1 : ℝ) ≤ (1 + |x + (k : ℝ) * P|) ^ 4 :=
        one_le_pow₀ (by linarith [abs_nonneg (x + (k : ℝ) * P)])
      exact hd.trans (div_le_self hCH.le hden)
    have hnn : 0 ≤ (16 * CH / P ^ 4) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) := by
      split_ifs <;> positivity
    linarith
  · rw [if_neg hmem, zero_add]
    rw [Finset.mem_Icc] at hmem
    have hk_ne : k ≠ 0 := by omega
    rw [if_neg hk_ne]
    have hk_ge : 2 * (K₀ : ℝ) ≤ |(k : ℝ)| := by
      have : 2 * (K₀ : ℤ) < k ∨ k < -(2 * (K₀ : ℤ)) := by omega
      rcases this with h | h
      · have h1 : 2 * (K₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 * (K₀ : ℤ) ≤ k by omega)
        exact h1.trans (le_abs_self _)
      · have h1 : 2 * (K₀ : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (show 2 * (K₀ : ℤ) ≤ -k by omega)
        exact h1.trans (neg_le_abs _)
    have habs_ge : |(k : ℝ)| * P / 2 ≤ |x + (k : ℝ) * P| := by
      have htri : |(k : ℝ) * P| - |x| ≤ |x + (k : ℝ) * P| := by
        have := abs_sub_abs_le_abs_sub ((k : ℝ) * P) (-x)
        simpa [sub_neg_eq_add, add_comm] using this
      rw [abs_mul, abs_of_pos hP] at htri
      nlinarith
    have hpos : 0 < |(k : ℝ)| * P / 2 := by
      have : (0 : ℝ) < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
      positivity
    have hden : (|(k : ℝ)| * P / 2) ^ 4 ≤ (1 + |x + (k : ℝ) * P|) ^ 4 :=
      pow_le_pow_left₀ hpos.le (by linarith) 4
    have hpow4 : (|(k : ℝ)| * P / 2) ^ 4 = (k : ℝ) ^ 4 * P ^ 4 / 16 := by
      rw [div_pow, mul_pow, show |(k : ℝ)| ^ 4 = (|(k : ℝ)| ^ 2) ^ 2 by ring, sq_abs]; ring
    calc |H0_sec6 a (x + (k : ℝ) * P)|
        ≤ CH / (1 + |x + (k : ℝ) * P|) ^ 4 := hdec _
      _ ≤ CH / (|(k : ℝ)| * P / 2) ^ 4 := div_le_div_of_nonneg_left hCH.le (by positivity) hden
      _ = (16 * CH / P ^ 4) * (1 / (k : ℝ) ^ 4) := by
          rw [hpow4]; have hkn : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
          field_simp [hP.ne', hkn]

/-- **1D Periodization Identity for `H0_sec6`:**
For any `a > 0`, `P > 0`, and `x : ℝ`, with `N := ⌈P⌉₊ + 2`:
`∑' k : ℤ, H0_sec6 a (x + k * P) = (1 / P) * ∑ m ∈ Icc (-N) N, H0_sec6_hat a (m / P) * cos(2π (m / P) x)`. -/
theorem H0_sec6_periodize_eq {a P : ℝ} (ha0 : 0 < a) (hP : 0 < P) (x : ℝ) :
    let N : ℕ := ⌈P⌉₊ + 2
    (∑' k : ℤ, H0_sec6 a (x + (k : ℝ) * P)) =
      (1 / P) * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        H0_sec6_hat a ((m : ℝ) / P) * Real.cos (2 * Real.pi * ((m : ℝ) / P) * x) := by
  intro N
  have hP_lt : P + 1 < (N : ℝ) := by
    dsimp [N]; push_cast; linarith [Nat.le_ceil P]
  -- Define compactly supported continuous `h(u) = (1/P) * H0_hat(u/P) * cos(2π (u/P) x)`
  let h : ℝ → ℝ := fun u =>
    (1 / P) * H0_sec6_hat a (u / P) * Real.cos (2 * Real.pi * (u / P) * x)
  have hh_cont : Continuous h :=
    (continuous_const.mul ((continuous_H0_sec6_hat ha0).comp (continuous_id.div_const P))).mul (by fun_prop)
  have hh_sup : ∀ u : ℝ, P ≤ |u| → h u = 0 := by
    intro u hu
    have h1 : 1 ≤ |u / P| := by rw [abs_div, abs_of_pos hP, one_le_div hP]; exact hu
    dsimp [h]; rw [H0_sec6_hat_support ha0 h1]; ring
  -- Fold `h` modulo `1` over `Icc (-N) N`
  let H : ℝ → ℝ := fun v => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), h (v + (m : ℝ))
  have hH_cont : Continuous H := by
    dsimp only [H]; fun_prop
  have hH_per : ∀ w ∈ Set.Icc (0 : ℝ) 1, H (w - 1) = H w := by
    intro w hw
    dsimp [H]
    have hshift : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), h (w - 1 + (m : ℝ)) =
        ∑ k ∈ Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1), h (w + (k : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro _ _ _ _ heq; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk
        exact ⟨k + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro m _; congr 1; push_cast; ring
    rw [hshift]
    have hI1 : Finset.Icc (-(N : ℤ) - 1) ((N : ℤ) - 1) =
        insert (-(N : ℤ) - 1) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hI2 : Finset.Icc (-(N : ℤ)) (N : ℤ) =
        insert (N : ℤ) (Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : (-(N : ℤ) - 1) ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    have hnot2 : (N : ℤ) ∉ Finset.Icc (-(N : ℤ)) ((N : ℤ) - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hI1, hI2, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hz1 : h (w + ((-(N : ℤ) - 1 : ℤ) : ℝ)) = 0 := by
      apply hh_sup
      have hle : w + ((-(N : ℤ) - 1 : ℤ) : ℝ) ≤ -P := by push_cast; linarith [hw.2]
      linarith [neg_le_abs (w + ((-(N : ℤ) - 1 : ℤ) : ℝ))]
    have hz2 : h (w + ((N : ℤ) : ℝ)) = 0 := by
      apply hh_sup
      have hge : P ≤ w + ((N : ℤ) : ℝ) := by push_cast; linarith [hw.1]
      exact hge.trans (le_abs_self _)
    rw [hz1, hz2]
  -- Tent-windowed `g(v) = (1 - |v|) * H(v)` on `[-1, 1]`
  let g : ℝ → ℝ := fun v => (1 - |v|) * H v
  have hg_cont : ContinuousOn g (Set.Icc (-1) 1) :=
    ((continuous_const.sub continuous_abs).mul hH_cont).continuousOn
  have hg_neg : g (-1) = 0 := by simp [g]
  have hg_pos : g 1 = 0 := by simp [g]
  -- Symmetrized target `f(t) = (H0(x + t P) + H0(x - t P)) / 2`
  let f : ℝ → ℝ := fun t => (H0_sec6 a (x + t * P) + H0_sec6 a (x - t * P)) / 2
  have hf_eq : ∀ n : ℤ,
      f (n : ℝ) = ∫ v in (-1 : ℝ)..1, g v * Real.cos (2 * Real.pi * v * (n : ℝ)) := by
    intro n
    -- Step A: `∫_{-1}^1 g(v) cos(2π v n) dv = ∫_0^1 H(w) cos(2π w n) dw`
    have hc_g : Continuous (fun v => g v * Real.cos (2 * Real.pi * v * (n : ℝ))) :=
      ((continuous_const.sub continuous_abs).mul hH_cont).mul (by fun_prop)
    have hsplit : ∫ v in (-1 : ℝ)..1, g v * Real.cos (2 * Real.pi * v * (n : ℝ)) =
        (∫ v in (-1 : ℝ)..0, g v * Real.cos (2 * Real.pi * v * (n : ℝ))) +
        (∫ v in (0 : ℝ)..1, g v * Real.cos (2 * Real.pi * v * (n : ℝ))) :=
      (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc_g.intervalIntegrable (μ := volume) (-1) 0) (hc_g.intervalIntegrable (μ := volume) 0 1)).symm
    have hleft : ∫ v in (-1 : ℝ)..0, g v * Real.cos (2 * Real.pi * v * (n : ℝ)) =
        ∫ w in (0 : ℝ)..1, w * H w * Real.cos (2 * Real.pi * w * (n : ℝ)) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun v => g v * Real.cos (2 * Real.pi * v * (n : ℝ))) (1 : ℝ) (a := (0 : ℝ)) (b := 1)
      norm_num at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le zero_le_one] at hw
      have habs : |w - 1| = 1 - w := by rw [abs_of_nonpos (by linarith [hw.2])]; ring
      have hcos : Real.cos (2 * Real.pi * (w - 1) * (n : ℝ)) = Real.cos (2 * Real.pi * w * (n : ℝ)) := by
        rw [show 2 * Real.pi * (w - 1) * (n : ℝ) = 2 * Real.pi * w * (n : ℝ) - (n : ℤ) * (2 * Real.pi) by ring,
          Real.cos_sub_int_mul_two_pi]
      dsimp only [g]
      rw [habs, hH_per w hw, hcos]; ring
    have hright : ∫ v in (0 : ℝ)..1, g v * Real.cos (2 * Real.pi * v * (n : ℝ)) =
        ∫ w in (0 : ℝ)..1, (1 - w) * H w * Real.cos (2 * Real.pi * w * (n : ℝ)) := by
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [Set.uIcc_of_le zero_le_one] at hw
      dsimp only [g]
      rw [abs_of_nonneg hw.1]
    have hstepA : ∫ v in (-1 : ℝ)..1, g v * Real.cos (2 * Real.pi * v * (n : ℝ)) =
        ∫ w in (0 : ℝ)..1, H w * Real.cos (2 * Real.pi * w * (n : ℝ)) := by
      have hi1 : IntervalIntegrable (fun w => w * H w * Real.cos (2 * Real.pi * w * (n : ℝ))) volume 0 1 :=
        (by fun_prop : Continuous fun w => w * H w * Real.cos (2 * Real.pi * w * (n : ℝ))).intervalIntegrable (μ := volume) 0 1
      have hi2 : IntervalIntegrable (fun w => (1 - w) * H w * Real.cos (2 * Real.pi * w * (n : ℝ))) volume 0 1 :=
        (by fun_prop : Continuous fun w => (1 - w) * H w * Real.cos (2 * Real.pi * w * (n : ℝ))).intervalIntegrable (μ := volume) 0 1
      rw [hsplit, hleft, hright, ← intervalIntegral.integral_add hi1 hi2]
      refine intervalIntegral.integral_congr fun w _ => by ring
    -- Step B: `∫_0^1 H(w) cos(2π w n) dw = ∫_{-N}^{N+1} h(u) cos(2π u n) du = ∫_{-P}^P h(u) cos(2π u n) du`
    have hstepB : ∫ w in (0 : ℝ)..1, H w * Real.cos (2 * Real.pi * w * (n : ℝ)) =
        ∫ u in (-P)..P, h u * Real.cos (2 * Real.pi * u * (n : ℝ)) := by
      have hrew : (fun w => H w * Real.cos (2 * Real.pi * w * (n : ℝ))) =
          fun w => ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            h (w + (m : ℝ)) * Real.cos (2 * Real.pi * (w + (m : ℝ)) * (n : ℝ)) := by
        ext w; dsimp only [H]; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcos : Real.cos (2 * Real.pi * (w + (m : ℝ)) * (n : ℝ)) =
            Real.cos (2 * Real.pi * w * (n : ℝ)) := by
          rw [show 2 * Real.pi * (w + (m : ℝ)) * (n : ℝ) =
              2 * Real.pi * w * (n : ℝ) + ((m * n : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi]
        rw [hcos]
      have hi_m : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          IntervalIntegrable (fun w => h (w + (m : ℝ)) * Real.cos (2 * Real.pi * (w + (m : ℝ)) * (n : ℝ))) volume 0 1 :=
        fun m _ => (by fun_prop : Continuous fun w => h (w + (m : ℝ)) * Real.cos (2 * Real.pi * (w + (m : ℝ)) * (n : ℝ))).intervalIntegrable (μ := volume) 0 1
      rw [hrew, intervalIntegral_finset_sum_aux (Finset.Icc (-(N : ℤ)) (N : ℤ)) hi_m]
      have hshift_m : ∀ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∫ w in (0 : ℝ)..1, h (w + (m : ℝ)) * Real.cos (2 * Real.pi * (w + (m : ℝ)) * (n : ℝ)) =
          ∫ u in (m : ℝ)..((m : ℝ) + 1), h u * Real.cos (2 * Real.pi * u * (n : ℝ)) := by
        intro m _
        have hadd := intervalIntegral.integral_comp_add_right
          (fun u => h u * Real.cos (2 * Real.pi * u * (n : ℝ))) (m : ℝ) (a := (0 : ℝ)) (b := 1)
        simpa [zero_add, add_comm (1 : ℝ)] using hadd
      rw [Finset.sum_congr rfl hshift_m]
      -- Reindex `Icc (-N) N` as `k ∈ range (2*N + 1)`
      have hbij : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∫ u in (m : ℝ)..((m : ℝ) + 1), h u * Real.cos (2 * Real.pi * u * (n : ℝ)) =
          ∑ k ∈ Finset.range (2 * N + 1),
            ∫ u in (-(N : ℝ) + (k : ℝ))..(-(N : ℝ) + (k : ℝ) + 1),
              h u * Real.cos (2 * Real.pi * u * (n : ℝ)) := by
        refine (Finset.sum_bij (fun (k : ℕ) _ => -(N : ℤ) + (k : ℤ)) ?_ ?_ ?_ ?_).symm
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ heq; omega
        · intro m hm; rw [Finset.mem_Icc] at hm
          exact ⟨(m + (N : ℤ)).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; push_cast; rfl
      rw [hbij, sum_adjacent_intervalIntegrals (h := fun u => h u * Real.cos (2 * Real.pi * u * (n : ℝ))) (by fun_prop)]
      have hend : -(N : ℝ) + ((2 * N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      rw [hend]
      -- Trim `[-(N:ℝ), -P]` and `[P, N + 1]` where `h = 0`
      have hcu : Continuous (fun u => h u * Real.cos (2 * Real.pi * u * (n : ℝ))) :=
        hh_cont.mul (by fun_prop)
      have hsp1 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcu.intervalIntegrable (μ := volume) (-(N : ℝ)) (-P))
        (hcu.intervalIntegrable (μ := volume) (-P) ((N : ℝ) + 1))).symm
      have hsp2 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hcu.intervalIntegrable (μ := volume) (-P) P)
        (hcu.intervalIntegrable (μ := volume) P ((N : ℝ) + 1))).symm
      have hzL : ∫ u in (-(N : ℝ))..(-P), h u * Real.cos (2 * Real.pi * u * (n : ℝ)) = 0 := by
        rw [← intervalIntegral.integral_zero (a := -(N : ℝ)) (b := -P) (μ := volume)]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        rw [hh_sup u (by linarith [neg_le_abs u, hu.2]), zero_mul]
      have hzR : ∫ u in P..((N : ℝ) + 1), h u * Real.cos (2 * Real.pi * u * (n : ℝ)) = 0 := by
        rw [← intervalIntegral.integral_zero (a := P) (b := (N : ℝ) + 1) (μ := volume)]
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le (by linarith)] at hu
        rw [hh_sup u (by linarith [le_abs_self u, hu.1]), zero_mul]
      rw [hsp1, hsp2, hzL, hzR, zero_add, add_zero]
    -- Step C: Rescale `u = P * ξ` back to `[-1, 1]` and match `f n`!
    rw [hstepA, hstepB]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun u => h u * Real.cos (2 * Real.pi * u * (n : ℝ)))
      (a := (-1 : ℝ)) (b := 1) (c := P) hP.ne'
    have hPneg : P * (-1 : ℝ) = -P := by ring
    have hPpos : P * (1 : ℝ) = P := by ring
    rw [hPneg, hPpos, smul_eq_mul] at hcomp
    have hmul : ∫ u in (-P)..P, h u * Real.cos (2 * Real.pi * u * (n : ℝ)) =
        ∫ ξ in (-1 : ℝ)..1,
          H0_sec6_hat a ξ * (Real.cos (2 * Real.pi * ξ * x) * Real.cos (2 * Real.pi * ξ * ((n : ℝ) * P))) := by
      have h1 : P * ∫ ξ in (-1 : ℝ)..1, h (P * ξ) * Real.cos (2 * Real.pi * (P * ξ) * (n : ℝ)) =
          ∫ u in (-P)..P, h u * Real.cos (2 * Real.pi * u * (n : ℝ)) := by
        have := congr_arg (P * ·) hcomp
        rw [← mul_assoc, mul_inv_cancel₀ hP.ne', one_mul] at this
        exact this
      rw [← h1, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ξ _ => ?_
      dsimp only [h]
      rw [mul_div_cancel_left₀ ξ hP.ne']
      have harg : 2 * Real.pi * (P * ξ) * (n : ℝ) = 2 * Real.pi * ξ * ((n : ℝ) * P) := by ring
      rw [harg]
      field_simp [hP.ne']
    rw [hmul]
    dsimp only [f]
    rw [H0_sec6_eq_fourier ha0 (x + (n : ℝ) * P), H0_sec6_eq_fourier ha0 (x - (n : ℝ) * P)]
    have hi_p : IntervalIntegrable (fun ξ => H0_sec6_hat a ξ * Real.cos (2 * Real.pi * ξ * (x + (n : ℝ) * P))) volume (-1) 1 :=
      ((continuous_H0_sec6_hat ha0).mul (by fun_prop)).intervalIntegrable (μ := volume) (-1) 1
    have hi_m : IntervalIntegrable (fun ξ => H0_sec6_hat a ξ * Real.cos (2 * Real.pi * ξ * (x - (n : ℝ) * P))) volume (-1) 1 :=
      ((continuous_H0_sec6_hat ha0).mul (by fun_prop)).intervalIntegrable (μ := volume) (-1) 1
    rw [← intervalIntegral.integral_add hi_p hi_m, ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun ξ _ => ?_
    have hc1 := Real.cos_add (2 * Real.pi * ξ * x) (2 * Real.pi * ξ * ((n : ℝ) * P))
    have hc2 := Real.cos_sub (2 * Real.pi * ξ * x) (2 * Real.pi * ξ * ((n : ℝ) * P))
    have ha1 : 2 * Real.pi * ξ * (x + (n : ℝ) * P) =
        2 * Real.pi * ξ * x + 2 * Real.pi * ξ * ((n : ℝ) * P) := by ring
    have ha2 : 2 * Real.pi * ξ * (x - (n : ℝ) * P) =
        2 * Real.pi * ξ * x - 2 * Real.pi * ξ * ((n : ℝ) * P) := by ring
    rw [ha1, ha2, hc1, hc2]; ring
  -- Summability of `|f n|`
  have hf_abs : Summable (fun n : ℤ => |f (n : ℝ)|) := by
    have hs1 := summable_abs_H0_sec6_shift ha0 hP x
    have hs2 : Summable (fun n : ℤ => |H0_sec6 a (x - (n : ℝ) * P)|) := by
      have hneg := (Equiv.neg ℤ).summable_iff.mpr hs1
      exact hneg.congr fun n => by
        simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]
        congr 2; ring
    refine ((hs1.add hs2).mul_right (1 / 2 : ℝ)).of_nonneg_of_le (fun _ => abs_nonneg _) fun n => ?_
    dsimp only [f]
    rw [abs_div, abs_two]
    have hle := div_le_div_of_nonneg_right (abs_add_le (H0_sec6 a (x + (n : ℝ) * P)) (H0_sec6 a (x - (n : ℝ) * P))) zero_le_two
    linarith
  -- Apply `tsum_int_eq_fourier_zero`!
  have hfejer := tsum_int_eq_fourier_zero hg_cont hg_neg hg_pos hf_eq hf_abs
  -- Relate `∑' n, f n` to `∑' k, H0_sec6 a (x + k * P)`
  have hsum_pos : Summable (fun k : ℤ => H0_sec6 a (x + (k : ℝ) * P)) :=
    (summable_abs_H0_sec6_shift ha0 hP x).of_norm_bounded fun k => le_of_eq (Real.norm_eq_abs _)
  have hsum_neg : Summable (fun k : ℤ => H0_sec6 a (x - (k : ℝ) * P)) := by
    have h := (Equiv.neg ℤ).summable_iff.mpr hsum_pos
    exact h.congr fun k => by
      simp only [Function.comp_apply, Equiv.neg_apply, Int.cast_neg]; congr 1; ring
  have htsum_eq : (∑' k : ℤ, H0_sec6 a (x - (k : ℝ) * P)) = ∑' k : ℤ, H0_sec6 a (x + (k : ℝ) * P) := by
    conv_rhs => rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => by simp only [Equiv.neg_apply, Int.cast_neg]; congr 1; ring
  have hf_sum : (∑' n : ℤ, f (n : ℝ)) = ∑' k : ℤ, H0_sec6 a (x + (k : ℝ) * P) := by
    have hrew : (fun n : ℤ => f (n : ℝ)) =
        fun n : ℤ => (H0_sec6 a (x + (n : ℝ) * P) + H0_sec6 a (x - (n : ℝ) * P)) * (1 / 2 : ℝ) := by
      ext n; dsimp only [f]; ring
    rw [hrew, tsum_mul_right, hsum_pos.tsum_add hsum_neg, htsum_eq]; ring
  rw [← hf_sum, hfejer]
  simp only [g, H, h, abs_zero, sub_zero, one_mul, zero_add, ← Finset.mul_sum, mul_assoc]

/-- **Section 6.4 1D Periodization Lower Bound for `H0_sec6`:**
For every `a ∈ (0, 1.3]`, there is a constant `C_per > 0` (depending ONLY on `a`) such that for any
`M ≥ 1` and any `z : ℕ → ℝ` with `z 0 ≤ z p ≤ z (M - 1)` for all `p < M`:
`(M² / (z (M - 1) - z 0 + √M)) * H0_sec6_hat a 0 - C_per ≤ ∑_{p, q < M} H0_sec6 a (z p - z q)`. -/
theorem H0_sec6_block_lower_bound {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) :
    ∃ C_per : ℝ, 0 < C_per ∧
      ∀ (M : ℕ), 1 ≤ M → ∀ (z : ℕ → ℝ),
        (∀ p < M, z 0 ≤ z p ∧ z p ≤ z (M - 1)) →
        ((M : ℝ) ^ 2 / (z (M - 1) - z 0 + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 - C_per ≤
          ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, H0_sec6 a (z p - z q) := by
  obtain ⟨CH, hCH, hdec⟩ := H0_sec6_decay_x4 ha0
  refine ⟨4 * CH, by positivity, fun M hM z hz => ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hspan_nn : 0 ≤ z (M - 1) - z 0 := by
    have := (hz (M - 1) (by omega)).1; linarith
  set P : ℝ := z (M - 1) - z 0 + Real.sqrt (M : ℝ)
  have hP_ge : Real.sqrt (M : ℝ) ≤ P := by dsimp [P]; linarith
  have hP_pos : 0 < P := lt_of_lt_of_le hsqrt_pos hP_ge
  set N : ℕ := ⌈P⌉₊ + 2
  -- Step 1: Periodized double sum is `≥ (M² / P) * H0_sec6_hat a 0`
  have hper_lower : ((M : ℝ) ^ 2 / P) * H0_sec6_hat a 0 ≤
      ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, ∑' k : ℤ, H0_sec6 a (z p - z q + (k : ℝ) * P) := by
    have hrew : ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          ∑' k : ℤ, H0_sec6 a (z p - z q + (k : ℝ) * P) =
        (1 / P) * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          H0_sec6_hat a ((m : ℝ) / P) *
            ((∑ p ∈ Finset.range M, Real.cos (2 * Real.pi * ((m : ℝ) / P) * z p)) ^ 2 +
             (∑ p ∈ Finset.range M, Real.sin (2 * Real.pi * ((m : ℝ) / P) * z p)) ^ 2) := by
      have hterm : ∀ p ∈ Finset.range M, ∀ q ∈ Finset.range M,
          ∑' k : ℤ, H0_sec6 a (z p - z q + (k : ℝ) * P) =
            (1 / P) * ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              H0_sec6_hat a ((m : ℝ) / P) * Real.cos (2 * Real.pi * ((m : ℝ) / P) * (z p - z q)) :=
        fun p _ q _ => H0_sec6_periodize_eq ha0 hP_pos (z p - z q)
      rw [Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun q hq => hterm p hp q hq]
      simp_rw [← Finset.mul_sum]
      congr 1
      -- Swap `p, q` inside `m`
      have hswap : ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              H0_sec6_hat a ((m : ℝ) / P) * Real.cos (2 * Real.pi * ((m : ℝ) / P) * (z p - z q)) =
          ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
              H0_sec6_hat a ((m : ℝ) / P) * Real.cos (2 * Real.pi * ((m : ℝ) / P) * (z p - z q)) := by
        trans (∑ p ∈ Finset.range M, ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ∑ q ∈ Finset.range M,
            H0_sec6_hat a ((m : ℝ) / P) * Real.cos (2 * Real.pi * ((m : ℝ) / P) * (z p - z q)))
        · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hcos : Real.cos (2 * Real.pi * ((m : ℝ) / P) * (z p - z q)) =
          Real.cos (2 * Real.pi * ((m : ℝ) / P) * z p) * Real.cos (2 * Real.pi * ((m : ℝ) / P) * z q) +
          Real.sin (2 * Real.pi * ((m : ℝ) / P) * z p) * Real.sin (2 * Real.pi * ((m : ℝ) / P) * z q) := by
        rw [mul_sub, Real.cos_sub]
      rw [hcos]
    rw [hrew]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by rw [Finset.mem_Icc]; omega
    have hsingle := Finset.single_le_sum
      (f := fun m : ℤ => H0_sec6_hat a ((m : ℝ) / P) *
        ((∑ p ∈ Finset.range M, Real.cos (2 * Real.pi * ((m : ℝ) / P) * z p)) ^ 2 +
         (∑ p ∈ Finset.range M, Real.sin (2 * Real.pi * ((m : ℝ) / P) * z p)) ^ 2))
      (fun m _ => mul_nonneg (H0_sec6_hat_nonneg ha0 ha13 _) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
      h0mem
    have h0val : H0_sec6_hat a (((0 : ℤ) : ℝ) / P) *
        ((∑ p ∈ Finset.range M, Real.cos (2 * Real.pi * (((0 : ℤ) : ℝ) / P) * z p)) ^ 2 +
         (∑ p ∈ Finset.range M, Real.sin (2 * Real.pi * (((0 : ℤ) : ℝ) / P) * z p)) ^ 2) =
        H0_sec6_hat a 0 * (M : ℝ) ^ 2 := by
      simp
    rw [h0val] at hsingle
    have hmul := mul_le_mul_of_nonneg_left hsingle (one_div_nonneg.mpr hP_pos.le)
    linarith [show (1 / P) * (H0_sec6_hat a 0 * (M : ℝ) ^ 2) = ((M : ℝ) ^ 2 / P) * H0_sec6_hat a 0 by ring]
  -- Step 2: Bound the `k ≠ 0` tail for each pair `(p, q)` by `4 * CH / M²`
  have hpair_tail : ∀ p ∈ Finset.range M, ∀ q ∈ Finset.range M,
      (∑' k : ℤ, H0_sec6 a (z p - z q + (k : ℝ) * P)) - H0_sec6 a (z p - z q) ≤
        4 * CH / (M : ℝ) ^ 2 := by
    intro p hp q hq
    have hp' := hz p (Finset.mem_range.mp hp)
    have hq' := hz q (Finset.mem_range.mp hq)
    have hdiff_le : |z p - z q| ≤ P - Real.sqrt (M : ℝ) := by
      rw [abs_le]; dsimp [P]; constructor <;> linarith
    have hs_all : Summable (fun k : ℤ => H0_sec6 a (z p - z q + (k : ℝ) * P)) :=
      (summable_abs_H0_sec6_shift ha0 hP_pos (z p - z q)).of_norm_bounded fun k => le_of_eq (Real.norm_eq_abs _)
    have hsplit := hs_all.tsum_eq_add_tsum_ite (0 : ℤ)
    simp only [Int.cast_zero, zero_mul, add_zero] at hsplit
    have hsub_eq : (∑' k : ℤ, H0_sec6 a (z p - z q + (k : ℝ) * P)) - H0_sec6 a (z p - z q) =
        ∑' k : ℤ, if k = 0 then (0 : ℝ) else H0_sec6 a (z p - z q + (k : ℝ) * P) := by linarith
    rw [hsub_eq]
    have hdom_sum := summable_and_tsum_inv_int_pow4.1.mul_left (CH / (M : ℝ) ^ 2)
    have hpt : ∀ k : ℤ,
        (if k = 0 then (0 : ℝ) else H0_sec6 a (z p - z q + (k : ℝ) * P)) ≤
        (CH / (M : ℝ) ^ 2) * (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 4) := by
      intro k
      by_cases hk : k = 0
      · simp [hk]
      · rw [if_neg hk, if_neg hk]
        have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast this
        have habs_ge : |(k : ℝ)| * Real.sqrt (M : ℝ) ≤ |z p - z q + (k : ℝ) * P| := by
          have htri : |(k : ℝ) * P| - |z p - z q| ≤ |z p - z q + (k : ℝ) * P| := by
            have h1 := norm_add_le (z p - z q + (k : ℝ) * P) (-(z p - z q))
            rw [add_neg_cancel_comm, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg] at h1
            linarith
          rw [abs_mul, abs_of_pos hP_pos] at htri
          nlinarith
        have hpos : 0 < |(k : ℝ)| * Real.sqrt (M : ℝ) := by positivity
        have hden4 : (|(k : ℝ)| * Real.sqrt (M : ℝ)) ^ 4 ≤ (1 + |z p - z q + (k : ℝ) * P|) ^ 4 :=
          pow_le_pow_left₀ hpos.le (by linarith) 4
        have hpow4 : (|(k : ℝ)| * Real.sqrt (M : ℝ)) ^ 4 = (k : ℝ) ^ 4 * (M : ℝ) ^ 2 := by
          rw [mul_pow, show |(k : ℝ)| ^ 4 = (|(k : ℝ)| ^ 2) ^ 2 by ring, sq_abs,
            show Real.sqrt (M : ℝ) ^ 4 = (Real.sqrt (M : ℝ) ^ 2) ^ 2 by ring,
            Real.sq_sqrt hMpos.le]
          ring
        have h1 : H0_sec6 a (z p - z q + (k : ℝ) * P) ≤ |H0_sec6 a (z p - z q + (k : ℝ) * P)| :=
          le_abs_self _
        calc H0_sec6 a (z p - z q + (k : ℝ) * P)
            ≤ CH / (1 + |z p - z q + (k : ℝ) * P|) ^ 4 := h1.trans (hdec _)
          _ ≤ CH / (|(k : ℝ)| * Real.sqrt (M : ℝ)) ^ 4 :=
              div_le_div_of_nonneg_left hCH.le (by positivity) hden4
          _ = (CH / (M : ℝ) ^ 2) * (1 / (k : ℝ) ^ 4) := by
              rw [hpow4]; have hkn : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
              field_simp [hMpos.ne', hkn]
    have hs_nz : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else H0_sec6 a (z p - z q + (k : ℝ) * P)) :=
      (summable_abs_H0_sec6_shift ha0 hP_pos (z p - z q)).of_norm_bounded fun k => by
        split_ifs
        · simp [abs_nonneg]
        · exact le_of_eq (Real.norm_eq_abs _)
    have hts := hs_nz.tsum_le_tsum hpt hdom_sum
    rw [tsum_mul_left] at hts
    have h4 := summable_and_tsum_inv_int_pow4.2
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ CH / (M : ℝ) ^ 2)
    linarith [show CH / (M : ℝ) ^ 2 * 4 = 4 * CH / (M : ℝ) ^ 2 by ring]
  have hsum_tail := Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_tail p hp q hq
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_tail
  have hcancel : (M : ℝ) * ((M : ℝ) * (4 * CH / (M : ℝ) ^ 2)) = 4 * CH := by
    field_simp [hMpos.ne']
  rw [hcancel] at hsum_tail
  linarith

/-! ### Part 2: Unified `M`-Block Pointwise Lower Bound (`J_sec6` PSD + `H0_sec6` periodization) -/

private lemma W_fcc_add_D3 {a : ℝ} (v : { n : Fin 3 → ℤ // n ∈ D3 }) :
    W_fcc a (toEuclid3 v.1) = W_fcc a 0 := by
  unfold W_fcc F_fcc
  congr 1
  let eShift : { n : Fin 3 → ℤ // n ∈ D3 } ≃ { n : Fin 3 → ℤ // n ∈ D3 } :=
    { toFun := fun w => ⟨fun i => v.1 i - w.1 i, by
        rcases v.2 with ⟨s1, hs1⟩; rcases w.2 with ⟨s2, hs2⟩
        exact ⟨s1 - s2, by dsimp; omega⟩⟩
      invFun := fun w => ⟨fun i => v.1 i - w.1 i, by
        rcases v.2 with ⟨s1, hs1⟩; rcases w.2 with ⟨s2, hs2⟩
        exact ⟨s1 - s2, by dsimp; omega⟩⟩
      left_inv := fun w => by apply Subtype.ext; ext i; dsimp; omega
      right_inv := fun w => by apply Subtype.ext; ext i; dsimp; omega }
  rw [← eShift.tsum_eq]
  refine tsum_congr fun w => ?_
  congr 2
  have hnorm : ‖toEuclid3 v.1 - toEuclid3 (eShift w).1‖ = ‖(0 : EuclideanSpace ℝ (Fin 3)) - toEuclid3 w.1‖ := by
    have h1 : toEuclid3 v.1 - toEuclid3 (eShift w).1 = toEuclid3 w.1 := by
      ext i; simp [toEuclid3, eShift]
    rw [h1, zero_sub, norm_neg]
  rw [hnorm]

private lemma J_sec6_mul_phiShellHalf_D3 (a : ℝ) (r : ℕ) (x : ℝ)
    (v : { n : Fin 3 → ℤ // n ∈ D3 }) :
    J_sec6 a r x * phiShellHalf r (toEuclid3 v.1) = J_sec6 a r x := by
  by_cases hc : (shellHalf r).card = 0
  · have hne3 : r ≠ 3 := by intro h; subst h; rw [shellHalf_three_card] at hc; norm_num at hc
    unfold J_sec6 halfShellWeight
    rw [hc, if_neg hne3]; simp
  · have hphi : phiShellHalf r (toEuclid3 v.1) = 1 := by
      unfold phiShellHalf
      have hcongr : ∑ m ∈ shellHalf r,
            Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) (toEuclid3 v.1)) =
          ∑ _m ∈ shellHalf r, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rcases v.2 with ⟨s, hs⟩
        have hinner : @inner ℝ _ _ (dualHalfVec m) (toEuclid3 v.1) =
            ((m 0 * v.1 0 + m 1 * v.1 1 + m 2 * v.1 2 + s : ℤ) : ℝ) := by
          rw [PiLp.inner_apply, Fin.sum_univ_three]
          simp only [RCLike.inner_apply, conj_trivial, dualHalfVec, toEuclid3, WithLp.ofLp_toLp]
          have hsr : (v.1 0 : ℝ) + (v.1 1 : ℝ) + (v.1 2 : ℝ) = (s : ℝ) + (s : ℝ) := by exact_mod_cast hs
          push_cast; linarith
        rw [hinner, show 2 * Real.pi * ((m 0 * v.1 0 + m 1 * v.1 1 + m 2 * v.1 2 + s : ℤ) : ℝ) =
            0 + ((m 0 * v.1 0 + m 1 * v.1 1 + m 2 * v.1 2 + s : ℤ) : ℝ) * (2 * Real.pi) by ring,
          Real.cos_add_int_mul_two_pi, Real.cos_zero]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact div_self (Nat.cast_ne_zero.mpr hc)
    rw [hphi, mul_one]

/-- Helper: finite simultaneous `δ₀ > 0` for `layerAvgPhiHalf_approx` across all nonempty shells `< R`. -/
private lemma exists_delta_shellHalf_range (R : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ r ∈ Finset.range R, (shellHalf r).Nonempty →
        ∀ (S : FCCStack) (c : EuclideanSpace ℝ (Fin 3)) (j k : ℤ),
          |layerAvgPhiHalf S r δ c j k - gramHalf S r δ c j k| ≤ η := by
  induction R with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ r hr => absurd hr (by simp)⟩
  | succ R ih =>
    rcases ih with ⟨δ₁, hδ₁, h1⟩
    by_cases hne : (shellHalf R).Nonempty
    · obtain ⟨δ₂, hδ₂, h2⟩ := layerAvgPhiHalf_approx hne hη
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ0 hδlt r hr hrne S c j k => ?_⟩
      rw [Finset.mem_range] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact h1 δ hδ0 (lt_of_lt_of_le hδlt (min_le_left _ _)) r (Finset.mem_range.mpr hlt) hrne S c j k
      · exact h2 δ hδ0 (lt_of_lt_of_le hδlt (min_le_right _ _)) S c j k
    · refine ⟨δ₁, hδ₁, fun δ hδ0 hδlt r hr hrne S c j k => ?_⟩
      rw [Finset.mem_range] at hr
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · exact h1 δ hδ0 hδlt r (Finset.mem_range.mpr hlt) hrne S c j k
      · exact absurd hrne hne

/-- Helper: uniform bound on `|J_sec6 a r x|` across `r ∈ Finset.range R`. -/
private lemma exists_J_sec6_bound_range {a : ℝ} (ha0 : 0 < a) (R : ℕ) :
    ∃ C_J : ℕ → ℝ, (∀ r ∈ Finset.range R, 0 ≤ C_J r) ∧
      ∀ r ∈ Finset.range R, ∀ x : ℝ, |J_sec6 a r x| ≤ C_J r := by
  classical
  have hall : ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |J_sec6 a r x| ≤ C := by
    intro r
    obtain ⟨C, hC, hdec⟩ := J_sec6_decay_x4 ha0 r
    refine ⟨C, hC, fun x => ?_⟩
    have hden : (1 : ℝ) ≤ (1 + |x|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg x])
    exact (hdec x).trans (div_le_self hC.le hden)
  choose C hCpos hC using hall
  exact ⟨C, fun r _ => (hCpos r).le, fun r _ x => hC r x⟩

/-- Helper: summability of the Gaussian layer density `v ↦ gauss3D δ (O_k v + b_k - c)`. -/
private lemma summable_gauss3D_layer (S : FCCStack) {δ : ℝ} (hδ : 0 < δ)
    (c : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    Summable (fun v : { n : Fin 3 → ℤ // n ∈ D3 } =>
      gauss3D δ (S.O k (toEuclid3 v.1) + S.b k - c)) := by
  have hZ : Summable (fun v : Fin 3 → ℤ => gauss3D δ (S.O k (toEuclid3 v) + S.b k - c)) := by
    have hrew : ∀ v : Fin 3 → ℤ, gauss3D δ (S.O k (toEuclid3 v) + S.b k - c) =
        (δ / Real.pi) ^ ((3 : ℝ) / 2) *
          ∏ i : Fin 3, Real.exp (-δ * ((v i : ℝ) - ((S.O k).symm (c - S.b k)) i) ^ 2) := by
      intro v; unfold gauss3D
      have hn : ‖S.O k (toEuclid3 v) + S.b k - c‖ ^ 2 =
          ‖toEuclid3 v - (S.O k).symm (c - S.b k)‖ ^ 2 := by
        have h1 : S.O k (toEuclid3 v) + S.b k - c =
            S.O k (toEuclid3 v - (S.O k).symm (c - S.b k)) := by simp [map_sub]; abel
        rw [h1, (S.O k).norm_map]
      rw [hn, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      congr 1; refine Finset.prod_congr rfl fun i _ => by simp [toEuclid3]
    simp_rw [hrew]
    exact (summable_fin3_prod (f := fun i n => Real.exp (-δ * ((n : ℝ) - ((S.O k).symm (c - S.b k)) i) ^ 2))
      fun i => (summable_exp_neg_int_sq_shift hδ (((S.O k).symm (c - S.b k)) i)).congr fun _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]).mul_left _
  exact hZ.subtype (· ∈ D3)

/-- **Unified Section 6.4 `M`-Block Pointwise Lower Bound:**
Combines `H0_sec6_block_lower_bound`, `J_sec6` tail truncation, `layerAvgOne_approx`,
`layerAvgPhiHalf_approx`, and `gramHalf_kernel_psd` into a single `c`-independent (modulo `exPhi`)
lower bound on `blockSmoothedEnergy S a M δ c j`. -/
theorem small_block_pointwise {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (C_per : ℝ)
    (hH0 : ∀ (M : ℕ), 1 ≤ M → ∀ (z : ℕ → ℝ),
      (∀ p < M, z 0 ≤ z p ∧ z p ≤ z (M - 1)) →
      ((M : ℝ) ^ 2 / (z (M - 1) - z 0 + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 - C_per ≤
        ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, H0_sec6 a (z p - z q))
    {M : ℕ} (hM : 1 ≤ M) {B_ex ε : ℝ} (hB_ex : 0 ≤ B_ex) (hε : 0 < ε) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ (S : FCCStack) (j : ℤ) (c : EuclideanSpace ℝ (Fin 3))
        (exConst exPhi : ℕ → ℕ → ℝ),
        (∀ p < M, ∀ q < M, |exConst p q| ≤ B_ex ∧ |exPhi p q| ≤ B_ex) →
        (∀ p < M, ∀ q < M, p ≠ q → ∀ y : EuclideanSpace ℝ (Fin 3),
          H0_sec6 a (S.z (j + p) - S.z (j + q)) +
            (∑' r : ℕ, J_sec6 a r (S.z (j + p) - S.z (j + q)) * phiShellHalf r y) +
            exConst p q + exPhi p q * phi_fcc y ≤
          Real.exp (-a * (S.z (j + p) - S.z (j + q)) ^ 2) * W_fcc a y) →
        normA a *
          (((M : ℝ) ^ 2 / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 +
            (M : ℝ) * D_star_sec6 a - C_per +
            ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
              (if p = q then 0 else exConst p q + exPhi p q * gramHalf S 3 δ c (j + p) (j + q))) -
          ε ≤
        blockSmoothedEnergy S a M δ c j := by
  have hNa : 0 < normA a := normA_pos ha0
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsh3_ne : (shellHalf 3).Nonempty := Finset.card_pos.mp (by rw [shellHalf_three_card]; omega)
  -- Uniform bounds on `|H0_sec6 a x|` and `|h_func (4 * a) (x / 2)|`
  obtain ⟨CH, hCH, hH_dec⟩ := H0_sec6_decay_x4 ha0
  have hH_le : ∀ x : ℝ, |H0_sec6 a x| ≤ CH := fun x => by
    have hden : (1 : ℝ) ≤ (1 + |x|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg x])
    exact (hH_dec x).trans (div_le_self hCH.le hden)
  obtain ⟨Ch, hCh, hh_dec⟩ := h_func_decay_x4 (by linarith : 0 < 4 * a)
  have hh_le : ∀ x : ℝ, |h_func (4 * a) (x / 2)| ≤ Ch := fun x => by
    have hden : (1 : ℝ) ≤ (1 + |x / 2|) ^ 4 := one_le_pow₀ (by linarith [abs_nonneg (x / 2)])
    exact (hh_dec (x / 2)).trans (div_le_self hCh.le hden)
  -- Choose finite shell cutoff `R ≥ 4` so the `J_sec6` tail is tiny
  have htail_lim : Tendsto (fun R : ℕ =>
      (∑' r : ℕ, halfShellWeight a r) - ∑ r ∈ Finset.range R, halfShellWeight a r)
      atTop (nhds 0) := by
    have h := (tendsto_const_nhds (x := ∑' r : ℕ, halfShellWeight a r)).sub
      (summable_halfShellWeight ha0).hasSum.tendsto_sum_nat
    rwa [sub_self] at h
  set ε_tail : ℝ := ε / (6 * normA a * (M : ℝ) ^ 2 * Ch)
  have hε_tail : 0 < ε_tail := by positivity
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp htail_lim ε_tail hε_tail)
  set R : ℕ := max R₀ 4
  have hR4 : 4 ≤ R := le_max_right _ _
  have htail_small : (∑' r : ℕ, halfShellWeight a r) - ∑ r ∈ Finset.range R, halfShellWeight a r ≤ ε_tail := by
    have hdist := hR₀ R (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans hdist.le
  set tailVal : ℝ := Ch * ((∑' r : ℕ, halfShellWeight a r) - ∑ r ∈ Finset.range R, halfShellWeight a r)
  have htailVal_nn : 0 ≤ tailVal := by
    dsimp [tailVal]
    refine mul_nonneg hCh.le ?_
    have hle := (summable_halfShellWeight ha0).sum_le_tsum (Finset.range R) (fun r _ => halfShellWeight_nonneg a r)
    linarith
  have htailVal_le : normA a * (2 * (M : ℝ) ^ 2 * tailVal) ≤ ε / 3 := by
    have h1 : tailVal ≤ Ch * ε_tail := mul_le_mul_of_nonneg_left htail_small hCh.le
    have h2 : normA a * (2 * (M : ℝ) ^ 2 * (Ch * ε_tail)) = ε / 3 := by
      dsimp [ε_tail]; field_simp [hNa.ne', hMpos.ne', hCh.ne']; ring
    have h3 : normA a * (2 * (M : ℝ) ^ 2 * tailVal) ≤ normA a * (2 * (M : ℝ) ^ 2 * (Ch * ε_tail)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by positivity)) hNa.le
    linarith
  -- Uniform bounds on `|J_sec6 a r x|` for `r < R`
  obtain ⟨C_J, hCJ_nn, hCJ⟩ := exists_J_sec6_bound_range ha0 R
  set L_err : ℝ := normA a * (M : ℝ) ^ 2 *
    (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) + 1
  have hL_err : 0 < L_err := by
    have : 0 ≤ ∑ r ∈ Finset.range R, C_J r := Finset.sum_nonneg hCJ_nn
    dsimp [L_err]; positivity
  set η : ℝ := min 1 (ε / (3 * L_err))
  have hη : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηL : L_err * η ≤ ε / 3 := by
    have h1 := min_le_right (1 : ℝ) (ε / (3 * L_err))
    have hmul := mul_le_mul_of_nonneg_left h1 hL_err.le
    have h2 : L_err * (ε / (3 * L_err)) = ε / 3 := by field_simp [hL_err.ne']
    linarith
  obtain ⟨δ₁, hδ₁, havg1⟩ := layerAvgOne_approx hη
  obtain ⟨δ₂, hδ₂, havgR⟩ := exists_delta_shellHalf_range R hη
  obtain ⟨δ₃, hδ₃, havg3⟩ := layerAvgPhiHalf_approx hsh3_ne hη
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
    fun δ hδ0 hδlt S j c exConst exPhi hex_bd hex_pt => ?_⟩
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδlt (min_le_left _ _)
  have hδ2 : δ < δ₂ := lt_of_lt_of_le hδlt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ3 : δ < δ₃ := lt_of_lt_of_le hδlt (le_trans (min_le_right _ _) (min_le_right _ _))
  -- Pointwise tail bound for `∑' r, J_sec6 a r x * phiShellHalf r y`
  have hJ_trunc : ∀ (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      (∑ r ∈ Finset.range R, J_sec6 a r x * phiShellHalf r y) - tailVal ≤
        ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y := by
    intro x y
    have hsJ := summable_J_sec6_mul_phi ha0 x y
    have hs_fin : Summable (fun r : ℕ => if r < R then J_sec6 a r x * phiShellHalf r y else 0) :=
      summable_of_ne_finset_zero (s := Finset.range R) fun r hr => by
        rw [Finset.mem_range] at hr; simp [hr]
    have hs_tail : Summable (fun r : ℕ => if r < R then 0 else J_sec6 a r x * phiShellHalf r y) := by
      have hsub := hsJ.sub hs_fin
      refine hsub.congr fun r => by split_ifs <;> ring
    have hsplit : (∑' r : ℕ, J_sec6 a r x * phiShellHalf r y) =
        (∑ r ∈ Finset.range R, J_sec6 a r x * phiShellHalf r y) +
        (∑' r : ℕ, if r < R then 0 else J_sec6 a r x * phiShellHalf r y) := by
      have hadd := hs_fin.tsum_add hs_tail
      have hcongr : (fun r : ℕ => (if r < R then J_sec6 a r x * phiShellHalf r y else 0) +
          (if r < R then 0 else J_sec6 a r x * phiShellHalf r y)) =
          fun r => J_sec6 a r x * phiShellHalf r y := by ext r; split_ifs <;> ring
      rw [hcongr] at hadd
      rw [hadd, tsum_eq_sum (s := Finset.range R) (fun r hr => by
        rw [Finset.mem_range] at hr; simp [hr])]
      congr 1; refine Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
    have htail_bd : -(tailVal) ≤ ∑' r : ℕ, if r < R then 0 else J_sec6 a r x * phiShellHalf r y := by
      have hdom : Summable (fun r : ℕ => if r < R then (0 : ℝ) else Ch * halfShellWeight a r) := by
        have h1 : Summable (fun r : ℕ => Ch * halfShellWeight a r) := (summable_halfShellWeight ha0).mul_left Ch
        refine h1.of_nonneg_of_le (fun r => by split_ifs <;> [exact le_rfl; exact mul_nonneg hCh.le (halfShellWeight_nonneg a r)])
          (fun r => by split_ifs <;> [exact mul_nonneg hCh.le (halfShellWeight_nonneg a r); exact le_rfl])
      have hpt_bd : ∀ r : ℕ,
          -(if r < R then (0 : ℝ) else Ch * halfShellWeight a r) ≤
          (if r < R then 0 else J_sec6 a r x * phiShellHalf r y) := by
        intro r
        by_cases hr : r < R
        · simp [hr]
        · rw [if_neg hr, if_neg hr]
          have hr3 : r ≠ 3 := by omega
          have hJr : J_sec6 a r x = halfShellWeight a r * h_func (4 * a) (x / 2) := by
            unfold J_sec6; rw [if_neg hr3, add_zero]
          rw [hJr]
          have habs : |halfShellWeight a r * h_func (4 * a) (x / 2) * phiShellHalf r y| ≤
              Ch * halfShellWeight a r := by
            rw [abs_mul, abs_mul, abs_of_nonneg (halfShellWeight_nonneg a r)]
            have h1 : |h_func (4 * a) (x / 2)| * |phiShellHalf r y| ≤ Ch := by
              calc |h_func (4 * a) (x / 2)| * |phiShellHalf r y|
                  ≤ Ch * 1 := mul_le_mul (hh_le x) (abs_phiShellHalf_le_one r y) (abs_nonneg _) hCh.le
                _ = Ch := mul_one Ch
            calc halfShellWeight a r * |h_func (4 * a) (x / 2)| * |phiShellHalf r y|
                = halfShellWeight a r * (|h_func (4 * a) (x / 2)| * |phiShellHalf r y|) := by ring
              _ ≤ halfShellWeight a r * Ch := mul_le_mul_of_nonneg_left h1 (halfShellWeight_nonneg a r)
              _ = Ch * halfShellWeight a r := by ring
          linarith [(abs_le.mp habs).1]
      have hts := hdom.neg.tsum_le_tsum hpt_bd hs_tail
      rw [tsum_neg] at hts
      have hdom_val : (∑' r : ℕ, if r < R then (0 : ℝ) else Ch * halfShellWeight a r) = tailVal := by
        have hfin_w : Summable (fun r : ℕ => if r < R then Ch * halfShellWeight a r else 0) :=
          summable_of_ne_finset_zero (s := Finset.range R) fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
        have hadd := hfin_w.tsum_add hdom
        have hcongr : (fun r : ℕ => (if r < R then Ch * halfShellWeight a r else 0) +
            (if r < R then 0 else Ch * halfShellWeight a r)) = fun r => Ch * halfShellWeight a r := by
          ext r; split_ifs <;> ring
        rw [hcongr, tsum_mul_left] at hadd
        have hfin_eq : (∑' r : ℕ, if r < R then Ch * halfShellWeight a r else 0) =
            Ch * ∑ r ∈ Finset.range R, halfShellWeight a r := by
          rw [tsum_eq_sum (s := Finset.range R) (fun r hr => by rw [Finset.mem_range] at hr; simp [hr])]
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun r hr => by rw [Finset.mem_range] at hr; simp [hr]
        dsimp [tailVal]; linarith
      rw [hdom_val] at hts; exact hts
    linarith
  -- Pairwise smoothed lower bound for each `(p, q) ∈ range M × range M`
  have hpair_smooth : ∀ p ∈ Finset.range M, ∀ q ∈ Finset.range M,
      let x := S.z (j + p) - S.z (j + q)
      normA a *
        (((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * layerAvgOne S δ c (j + p) +
          (∑ r ∈ Finset.range R, J_sec6 a r x * layerAvgPhiHalf S r δ c (j + p) (j + q)) +
          (if p = q then 0 else exPhi p q) * layerAvgPhiHalf S 3 δ c (j + p) (j + q)) ≤
      2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
        gauss3D δ (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - c) *
          Real.exp (-a * (S.z (j + p) - S.z (j + q)) ^ 2) *
            F_fcc a ((S.O (j + q)).symm (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - S.b (j + q))) := by
    intro p hp q hq
    dsimp only
    set x := S.z (j + p) - S.z (j + q)
    let gD (v : { n : Fin 3 → ℤ // n ∈ D3 }) : ℝ :=
      gauss3D δ (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - c)
    let yV (v : { n : Fin 3 → ℤ // n ∈ D3 }) : EuclideanSpace ℝ (Fin 3) :=
      (S.O (j + q)).symm (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - S.b (j + q))
    have hsum_gD : Summable gD := summable_gauss3D_layer S hδ0 c (j + p)
    have hsum_phi : ∀ r : ℕ, Summable (fun v => gD v * phiShellHalf r (yV v)) := fun r =>
      hsum_gD.of_norm_bounded fun v => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gauss3D_nonneg hδ0 _)]
        exact mul_le_of_le_one_right (gauss3D_nonneg hδ0 _) (abs_phiShellHalf_le_one r _)
    have hsum_rhs : Summable (fun v => gD v * (Real.exp (-a * x ^ 2) * W_fcc a (yV v))) := by
      refine (hsum_gD.mul_right (W_fcc a 0)).of_nonneg_of_le
        (fun v => mul_nonneg (gauss3D_nonneg hδ0 _)
          (mul_nonneg (Real.exp_nonneg _) (div_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) hNa.le)))
        (fun v => by
          have he1 : Real.exp (-a * x ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
          have hWle : W_fcc a (yV v) ≤ W_fcc a 0 := div_le_div_of_nonneg_right (F_fcc_le_zero ha0 _) hNa.le
          have hW0 : 0 ≤ W_fcc a 0 := div_nonneg (tsum_nonneg fun _ => Real.exp_nonneg _) hNa.le
          have h1 : Real.exp (-a * x ^ 2) * W_fcc a (yV v) ≤ W_fcc a 0 :=
            (mul_le_mul_of_nonneg_left hWle (Real.exp_nonneg _)).trans (mul_le_of_le_one_left hW0 he1)
          exact mul_le_mul_of_nonneg_left h1 (gauss3D_nonneg hδ0 _))
    -- Pointwise inequality for every `v : D3`
    have hpt_v : ∀ v : { n : Fin 3 → ℤ // n ∈ D3 },
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * gD v +
          (∑ r ∈ Finset.range R, J_sec6 a r x * (gD v * phiShellHalf r (yV v))) +
          (if p = q then 0 else exPhi p q) * (gD v * phiShellHalf 3 (yV v)) ≤
        gD v * (Real.exp (-a * x ^ 2) * W_fcc a (yV v)) := by
      intro v
      have hbase : ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) +
          (∑ r ∈ Finset.range R, J_sec6 a r x * phiShellHalf r (yV v)) +
          (if p = q then 0 else exPhi p q) * phiShellHalf 3 (yV v) ≤
          Real.exp (-a * x ^ 2) * W_fcc a (yV v) := by
        have htr := hJ_trunc x (yV v)
        by_cases hpq : p = q
        · subst hpq
          have hx0 : x = 0 := by dsimp [x]; ring
          have hy_eq : yV v = toEuclid3 v.1 := by
            dsimp [yV]; simp
          rw [if_pos rfl, if_pos rfl, if_pos rfl, hx0, hy_eq, W_fcc_add_D3 v]
          simp only [zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul, add_zero, zero_mul]
          have hJ0 : ∑' r : ℕ, J_sec6 a r 0 * phiShellHalf r (toEuclid3 v.1) = ∑' r : ℕ, J_sec6 a r 0 :=
            tsum_congr fun r => J_sec6_mul_phiShellHalf_D3 a r 0 v
          rw [hx0, hy_eq, hJ0] at htr
          unfold D_star_sec6; linarith
        · rw [if_neg hpq, if_neg hpq, if_neg hpq, zero_add, phiShellHalf_three_eq]
          have h1 := hex_pt p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq) hpq (yV v)
          linarith
      have hmul := mul_le_mul_of_nonneg_left hbase
        (gauss3D_nonneg hδ0 (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - c))
      have hrew_l : gD v * (((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) +
          (∑ r ∈ Finset.range R, J_sec6 a r x * phiShellHalf r (yV v)) +
          (if p = q then 0 else exPhi p q) * phiShellHalf 3 (yV v)) =
          ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * gD v +
          (∑ r ∈ Finset.range R, J_sec6 a r x * (gD v * phiShellHalf r (yV v))) +
          (if p = q then 0 else exPhi p q) * (gD v * phiShellHalf 3 (yV v)) := by
        rw [mul_add, mul_add, Finset.mul_sum]
        congr 1; · congr 1; · ring
                   · refine Finset.sum_congr rfl fun r _ => by ring
        · ring
      linarith
    have hsum_lhs : Summable (fun v =>
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * gD v +
          (∑ r ∈ Finset.range R, J_sec6 a r x * (gD v * phiShellHalf r (yV v))) +
          (if p = q then 0 else exPhi p q) * (gD v * phiShellHalf 3 (yV v))) :=
      ((hsum_gD.mul_left _).add (summable_sum fun r _ => (hsum_phi r).mul_left _)).add
        ((hsum_phi 3).mul_left _)
    have hts := hsum_lhs.tsum_le_tsum hpt_v hsum_rhs
    rw [Summable.tsum_add ((hsum_gD.mul_left _).add (summable_sum fun r _ => (hsum_phi r).mul_left _))
        ((hsum_phi 3).mul_left _),
      Summable.tsum_add (hsum_gD.mul_left _) (summable_sum fun r _ => (hsum_phi r).mul_left _),
      Summable.tsum_finsetSum (fun r _ => (hsum_phi r).mul_left _),
      tsum_mul_left, tsum_mul_left] at hts
    simp_rw [tsum_mul_left] at hts
    have hmul2 := mul_le_mul_of_nonneg_left hts (by positivity : 0 ≤ 2 * normA a)
    have hL_eq : (2 * normA a) *
        ((((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * ∑' v, gD v) +
          (∑ r ∈ Finset.range R, J_sec6 a r x * ∑' v, gD v * phiShellHalf r (yV v)) +
          (if p = q then 0 else exPhi p q) * ∑' v, gD v * phiShellHalf 3 (yV v)) =
        normA a *
          (((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
              (if p = q then 0 else exConst p q) - tailVal) * layerAvgOne S δ c (j + p) +
            (∑ r ∈ Finset.range R, J_sec6 a r x * layerAvgPhiHalf S r δ c (j + p) (j + q)) +
            (if p = q then 0 else exPhi p q) * layerAvgPhiHalf S 3 δ c (j + p) (j + q)) := by
      have h1 : 2 * ∑' v, gD v = layerAvgOne S δ c (j + p) := (layerAvgOne_eq S δ c (j + p)).symm
      have h2 : ∀ r : ℕ, 2 * ∑' v, gD v * phiShellHalf r (yV v) =
          layerAvgPhiHalf S r δ c (j + p) (j + q) := fun _ => rfl
      rw [← h1]
      simp_rw [← h2]
      rw [mul_add, mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1; · congr 1; · ring
                 · refine Finset.sum_congr rfl fun r _ => by ring
      · ring
    have hR_eq : (2 * normA a) * (∑' v, gD v * (Real.exp (-a * x ^ 2) * W_fcc a (yV v))) =
        2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
          gauss3D δ (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - c) *
            Real.exp (-a * (S.z (j + p) - S.z (j + q)) ^ 2) *
              F_fcc a ((S.O (j + q)).symm (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - S.b (j + q))) := by
      rw [mul_assoc, ← tsum_mul_left]
      congr 1; refine tsum_congr fun v => ?_
      rw [F_fcc_eq_normA_mul_W_fcc ha0]; dsimp only [gD, yV, x]; ring
    linarith
  -- Step 3: Replace `layerAvgOne` with `1` and `layerAvgPhiHalf` with `gramHalf` on every `(p, q)`!
  have hpair_gram : ∀ p ∈ Finset.range M, ∀ q ∈ Finset.range M,
      let x := S.z (j + p) - S.z (j + q)
      normA a *
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
          (∑ r ∈ Finset.range R, J_sec6 a r x * gramHalf S r δ c (j + p) (j + q)) +
          (if p = q then 0 else exConst p q + exPhi p q * gramHalf S 3 δ c (j + p) (j + q))) -
      normA a * (2 * tailVal + (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η) ≤
      2 * ∑' v : { n : Fin 3 → ℤ // n ∈ D3 },
        gauss3D δ (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - c) *
          Real.exp (-a * (S.z (j + p) - S.z (j + q)) ^ 2) *
            F_fcc a ((S.O (j + q)).symm (S.O (j + p) (toEuclid3 v.1) + S.b (j + p) - S.b (j + q))) := by
    intro p hp q hq
    dsimp only
    set x := S.z (j + p) - S.z (j + q)
    have hsm := hpair_smooth p hp q hq
    dsimp only at hsm
    have h1 := havg1 δ hδ0 hδ1 S c (j + p)
    have h1_le2 : layerAvgOne S δ c (j + p) ≤ 2 := by linarith [(abs_le.mp h1).2]
    have h3 := havg3 δ hδ0 hδ3 S c (j + p) (j + q)
    have hexp := hex_bd p (Finset.mem_range.mp hp) q (Finset.mem_range.mp hq)
    -- Error from `layerAvgOne - 1`
    set A0 := (if p = q then D_star_sec6 a else 0) + H0_sec6 a x + (if p = q then 0 else exConst p q)
    have hA0_abs : |A0| ≤ |D_star_sec6 a| + CH + B_ex := by
      dsimp [A0]
      have hd : |if p = q then D_star_sec6 a else 0| ≤ |D_star_sec6 a| := by split_ifs <;> simp
      have he : |if p = q then 0 else exConst p q| ≤ B_ex := by
        split_ifs
        · simpa using hB_ex
        · exact hexp.1
      calc |(if p = q then D_star_sec6 a else 0) + H0_sec6 a x + (if p = q then 0 else exConst p q)|
          ≤ |(if p = q then D_star_sec6 a else 0) + H0_sec6 a x| + |if p = q then 0 else exConst p q| :=
            abs_add_le _ _
        _ ≤ |if p = q then D_star_sec6 a else 0| + |H0_sec6 a x| + |if p = q then 0 else exConst p q| :=
            add_le_add (abs_add_le _ _) le_rfl
        _ ≤ |D_star_sec6 a| + CH + B_ex := by linarith [hH_le x]
    have herr_A0 : |A0 * (layerAvgOne S δ c (j + p) - 1)| ≤ (|D_star_sec6 a| + CH + B_ex) * η := by
      rw [abs_mul]; exact mul_le_mul hA0_abs h1 (abs_nonneg _) (by positivity)
    -- Error from `∑_{r < R} J_sec6 a r x * (layerAvgPhiHalf - gramHalf)`
    have herr_J : |∑ r ∈ Finset.range R,
        J_sec6 a r x * (layerAvgPhiHalf S r δ c (j + p) (j + q) - gramHalf S r δ c (j + p) (j + q))| ≤
        (∑ r ∈ Finset.range R, C_J r) * η := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      by_cases hrne : (shellHalf r).Nonempty
      · rw [abs_mul]
        exact mul_le_mul (hCJ r hr x) (havgR δ hδ0 hδ2 r hr hrne S c (j + p) (j + q))
          (abs_nonneg _) (hCJ_nn r hr)
      · have hcard0 : (shellHalf r).card = 0 := by
          by_contra h; exact hrne (Finset.card_pos.mp (Nat.pos_of_ne_zero h))
        have hr3 : r ≠ 3 := by intro h; subst h; rw [shellHalf_three_card] at hcard0; norm_num at hcard0
        have hJ0 : J_sec6 a r x = 0 := by unfold J_sec6 halfShellWeight; rw [hcard0, if_neg hr3]; simp
        rw [hJ0, zero_mul, abs_zero]
        exact mul_nonneg (hCJ_nn r hr) hη.le
    -- Error from `exPhi * (layerAvgPhiHalf 3 - gramHalf 3)`
    have herr_ex : |(if p = q then 0 else exPhi p q) *
        (layerAvgPhiHalf S 3 δ c (j + p) (j + q) - gramHalf S 3 δ c (j + p) (j + q))| ≤ B_ex * η := by
      rw [abs_mul]
      have hbe : |if p = q then 0 else exPhi p q| ≤ B_ex := by
        split_ifs
        · simpa using hB_ex
        · exact hexp.2
      exact mul_le_mul hbe h3 (abs_nonneg _) hB_ex
    -- Tail term `- tailVal * layerAvgOne ≥ - 2 * tailVal`
    have htail_ge : -(2 * tailVal) ≤ -(tailVal * layerAvgOne S δ c (j + p)) := by
      nlinarith
    have hdiff_inner :
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * layerAvgOne S δ c (j + p) +
          (∑ r ∈ Finset.range R, J_sec6 a r x * layerAvgPhiHalf S r δ c (j + p) (j + q)) +
          (if p = q then 0 else exPhi p q) * layerAvgPhiHalf S 3 δ c (j + p) (j + q) -
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
          (∑ r ∈ Finset.range R, J_sec6 a r x * gramHalf S r δ c (j + p) (j + q)) +
          (if p = q then 0 else exConst p q + exPhi p q * gramHalf S 3 δ c (j + p) (j + q))) =
        A0 * (layerAvgOne S δ c (j + p) - 1) - tailVal * layerAvgOne S δ c (j + p) +
          (∑ r ∈ Finset.range R, J_sec6 a r x *
            (layerAvgPhiHalf S r δ c (j + p) (j + q) - gramHalf S r δ c (j + p) (j + q))) +
          (if p = q then 0 else exPhi p q) *
            (layerAvgPhiHalf S 3 δ c (j + p) (j + q) - gramHalf S 3 δ c (j + p) (j + q)) := by
      have hJsub : (∑ r ∈ Finset.range R, J_sec6 a r x * layerAvgPhiHalf S r δ c (j + p) (j + q)) -
          (∑ r ∈ Finset.range R, J_sec6 a r x * gramHalf S r δ c (j + p) (j + q)) =
          ∑ r ∈ Finset.range R, J_sec6 a r x *
            (layerAvgPhiHalf S r δ c (j + p) (j + q) - gramHalf S r δ c (j + p) (j + q)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ => by ring
      dsimp [A0]
      split_ifs <;> linarith
    have hinner_ge :
        -(2 * tailVal + (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η) ≤
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
            (if p = q then 0 else exConst p q) - tailVal) * layerAvgOne S δ c (j + p) +
          (∑ r ∈ Finset.range R, J_sec6 a r x * layerAvgPhiHalf S r δ c (j + p) (j + q)) +
          (if p = q then 0 else exPhi p q) * layerAvgPhiHalf S 3 δ c (j + p) (j + q) -
        ((if p = q then D_star_sec6 a else 0) + H0_sec6 a x +
          (∑ r ∈ Finset.range R, J_sec6 a r x * gramHalf S r δ c (j + p) (j + q)) +
          (if p = q then 0 else exConst p q + exPhi p q * gramHalf S 3 δ c (j + p) (j + q))) := by
      rw [hdiff_inner]
      linarith [(abs_le.mp herr_A0).1, (abs_le.mp herr_J).1, (abs_le.mp herr_ex).1, htail_ge]
    have hmul := mul_le_mul_of_nonneg_left hinner_ge hNa.le
    linarith
  -- Step 4: Sum over `p, q ∈ Finset.range M`!
  have hsum_all := Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hpair_gram p hp q hq
  -- Drop nonnegative `J_sec6` PSD sums for each `r ∈ Finset.range R`!
  have hJ_psd : ∀ r ∈ Finset.range R,
      0 ≤ ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q) := by
    intro r _
    let ι : Finset ℤ := (Finset.range M).image (fun p : ℕ => j + (p : ℤ))
    have hinj : ∀ p₁ ∈ Finset.range M, ∀ p₂ ∈ Finset.range M,
        j + (p₁ : ℤ) = j + (p₂ : ℤ) → p₁ = p₂ := fun _ _ _ _ h => by omega
    have hsum_eq : ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q) =
        ∑ u ∈ ι, ∑ v ∈ ι, J_sec6 a r (S.z u - S.z v) * gramHalf S r δ c u v := by
      symm
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_image hinj
    rw [hsum_eq]
    refine gramHalf_kernel_psd S r hδ0 c ι S.z (J_sec6 a r) (J_sec6_hat a r) (L := 1 / 2)
      (by simpa [neg_div] using (continuousOn_J_sec6_hat ha0 r).integrableOn_compact isCompact_Icc)
      (fun ξ _ => J_sec6_hat_nonneg ha0 ha13 r ξ)
      (fun t => ?_)
    rw [J_sec6_eq_fourier ha0 r t, neg_div,
      intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
      integral_Icc_eq_integral_Ioc]
  have hJ_sum_nn : 0 ≤ ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
      ∑ r ∈ Finset.range R,
        J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q) := by
    have hswap : ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, ∑ r ∈ Finset.range R,
          J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q) =
        ∑ r ∈ Finset.range R, ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q) := by
      trans (∑ p ∈ Finset.range M, ∑ r ∈ Finset.range R, ∑ q ∈ Finset.range M,
          J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q))
      · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · exact Finset.sum_comm
    rw [hswap]
    exact Finset.sum_nonneg hJ_psd
  -- Lower bound the `H0_sec6` double sum via `hH0`!
  have hH0_sum : ((M : ℝ) ^ 2 / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 - C_per ≤
      ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, H0_sec6 a (S.z (j + p) - S.z (j + q)) := by
    have hz_mon : ∀ p < M, S.z (j + (0 : ℕ)) ≤ S.z (j + (p : ℕ)) ∧
        S.z (j + (p : ℕ)) ≤ S.z (j + ((M - 1 : ℕ) : ℤ)) := fun p hp =>
      ⟨S.z_strictMono.monotone (by omega), S.z_strictMono.monotone (by omega)⟩
    have h := hH0 M hM (fun p => S.z (j + (p : ℕ))) hz_mon
    have h0 : j + ((0 : ℕ) : ℤ) = j := by simp
    have hM1 : j + ((M - 1 : ℕ) : ℤ) = j + (M : ℤ) - 1 := by omega
    rwa [h0, hM1] at h
  -- Diagonal `D_star_sec6` sum
  have hD_sum : ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
      (if p = q then D_star_sec6 a else 0) = (M : ℝ) * D_star_sec6 a := by
    have h1 : ∀ p ∈ Finset.range M,
        ∑ q ∈ Finset.range M, (if p = q then D_star_sec6 a else 0) = D_star_sec6 a := by
      intro p hp
      rw [Finset.sum_ite_eq, if_pos hp]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Total error bound
  have herr_tot :
      (M : ℝ) ^ 2 * (normA a * (2 * tailVal + (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η)) ≤
        ε := by
    have h1 : (M : ℝ) ^ 2 * (normA a * (2 * tailVal)) = normA a * (2 * (M : ℝ) ^ 2 * tailVal) := by ring
    have h2 : (M : ℝ) ^ 2 * (normA a * ((|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η)) ≤
        L_err * η := by
      have hLle : normA a * (M : ℝ) ^ 2 * (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) ≤ L_err := by
        dsimp [L_err]; linarith
      have := mul_le_mul_of_nonneg_right hLle hη.le
      linarith [show (M : ℝ) ^ 2 * (normA a * ((|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η)) =
          normA a * (M : ℝ) ^ 2 * (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η by ring]
    linarith [htailVal_le, hηL]
  -- Assemble all sums
  change _ ≤ blockSmoothedEnergy S a M δ c j
  unfold blockSmoothedEnergy
  set c_err : ℝ := normA a * (2 * tailVal +
    (|D_star_sec6 a| + CH + 2 * B_ex + ∑ r ∈ Finset.range R, C_J r) * η)
  have hsum_split :
      (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
        (normA a *
          ((if p = q then D_star_sec6 a else 0) + H0_sec6 a (S.z (j + p) - S.z (j + q)) +
            (∑ r ∈ Finset.range R, J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q)) +
            (if p = q then 0 else exConst p q + exPhi p q * gramHalf S 3 δ c (j + p) (j + q))) -
          c_err)) =
      normA a *
        ((∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, if p = q then D_star_sec6 a else 0) +
         (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M, H0_sec6 a (S.z (j + p) - S.z (j + q))) +
         (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            ∑ r ∈ Finset.range R, J_sec6 a r (S.z (j + p) - S.z (j + q)) * gramHalf S r δ c (j + p) (j + q)) +
         (∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
            if p = q then 0 else exConst p q + exPhi p q * gramHalf S 3 δ c (j + p) (j + q))) -
      (M : ℝ) ^ 2 * c_err := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    · simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_add_distrib]
    · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [hsum_split, hD_sum] at hsum_all
  nlinarith [hNa, hH0_sum, hJ_sum_nn, herr_tot, hsum_all]

/-! ### Part 3: Asymptotic volume/ball-count helpers and `small_gaussian_lower_bound` (§6.4) -/

private lemma tendsto_sub_const_atTop (c : ℝ) : Tendsto (fun T : ℝ => T - c) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun B => ⟨B + c, fun T hT => by linarith⟩

private lemma ballPoints_ratio_tendsto (S : FCCStack) (c : ℝ) :
    Tendsto (fun T : ℝ =>
      (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c) ^ 4))
      atTop (nhds 1) := by
  have hdens := (main_theorem_density_proof S).2
  have hratio_T : Tendsto (fun T : ℝ => (1 - c / T) ^ 4) atTop (nhds 1) := by
    have hcT : Tendsto (fun T : ℝ => c / T) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hcT).pow 4
    simpa using h1
  have hprod : Tendsto (fun T : ℝ =>
      (2 * (((S.ballPoints T).ncard : ℝ) /
        volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) T))) /
      (1 - c / T) ^ 4) atTop (nhds 1) := by
    have h2 := hdens.const_mul (2 : ℝ)
    have hdiv := h2.div hratio_T one_ne_zero
    rw [show (2 : ℝ) * (1 / 2) / 1 = 1 by norm_num] at hdiv
    exact hdiv
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (c + 1))] with T hT
  have hT1 : 1 < T := lt_of_le_of_lt (le_max_left _ _) hT
  have hTc : c + 1 < T := lt_of_le_of_lt (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hTsub : 0 < T - c := by linarith
  rw [volume_real_closedBall_fin4 hT0.le]
  have h1c : 1 - c / T = (T - c) / T := by field_simp [hT0.ne']
  rw [h1c, div_pow]
  have hvol : (Real.pi ^ 2 / 2) * T ^ 4 ≠ 0 := by positivity
  field_simp [hT0.ne', hTsub.ne', Real.pi_ne_zero]

private lemma sum_sliceVol_gap_div_vol_tendsto (S : FCCStack) (m : ℕ) :
    Tendsto (fun T : ℝ =>
      (∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j) * (S.z (j + m) - S.z j)) /
        ((Real.pi ^ 2 / 2) * T ^ 4))
      atTop (nhds (m : ℝ)) := by
  have hmul := (weighted_gap_tendsto S m).mul (sum_sliceVol_tendsto S)
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  have hpos := (sum_sliceVol_tendsto S).eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [hpos, eventually_gt_atTop (1 : ℝ)] with T hvol hT
  have hden : 0 < (Real.pi ^ 2 / 2) * T ^ 4 := by positivity
  have hsum_pos : 0 < ∑ j ∈ (S.activeLayers_finite T).toFinset, sliceVol T (S.z j) :=
    (div_pos_iff_of_pos_right hden).mp hvol
  field_simp [hsum_pos.ne', hden.ne']

/-- Factored algebraic step for `small_gaussian_lower_bound`: keeps `M, H, δ, ρ, T` as plain
variables so `isDefEq`/`linarith` stay instantaneous. -/
private lemma small_gaussian_step (S : FCCStack) {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    {ε C_per : ℝ} (hε : 0 < ε) (hC_per : 0 < C_per)
    {M : ℕ} (hM2 : 2 ≤ M) {H δ ρ T : ℝ}
    (hH_gt : 4 * (M : ℝ) ≤ H) (hδ : 0 < δ) (hρ : 0 < ρ) (hT : 2 * ρ + H + 1 < T)
    (hCper_small : 2 * normA a * C_per / (M : ℝ) ≤ ε / 16)
    (hH0_M_small : normA a * H0_sec6_hat a 0 / Real.sqrt (M : ℝ) ≤ ε / 16)
    (hH0_H_small : normA a * H0_sec6_hat a 0 * (2 * (M : ℝ) / H) ≤ ε / 16)
    (hDv_H_small : normA a * |D_star_sec6 a| * ((M : ℝ) / H) ≤ ε / 16)
    (htail_small : 2 * (M : ℝ) * blockTailErr a δ ρ ≤ ε / 16)
    (hΦ : ∀ j ∈ ((S.activeLayers_finite (T - 2 * ρ - H)).toFinset).filter
        (fun j => S.z (j + M - 1) - S.z j ≤ H),
      ∀ c ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3))
        (Real.sqrt ((T - 2 * ρ - H) ^ 2 - (S.z j) ^ 2)),
      normA a * (((M : ℝ) ^ 2 / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 +
            (M : ℝ) * D_star_sec6 a - C_per) - ε / 16 ≤
        blockSmoothedEnergy S a M δ c j)
    (hr_pos : (1 / 2 : ℝ) <
      (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4))
    (hdiv_ge : (1 + d4GaussianEnergy a) - ε ≤
      ((1 + d4GaussianEnergy a) - 3 * ε / 8) /
        ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4)))
    (hWA_lo : 1 - 1 / (4 * H) ≤
      (∑ j ∈ (S.activeLayers_finite (T - 2 * ρ - H)).toFinset, sliceVol (T - 2 * ρ - H) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4))
    (hWA_hi : (∑ j ∈ (S.activeLayers_finite (T - 2 * ρ - H)).toFinset, sliceVol (T - 2 * ρ - H) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4) ≤ 1 + 1 / (4 * H))
    (hSgap_le : (∑ j ∈ (S.activeLayers_finite (T - 2 * ρ - H)).toFinset,
        sliceVol (T - 2 * ρ - H) (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) /
      ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4) ≤ (M : ℝ) - 1 / 2)
    (hSplus_le : ((∑ j ∈ (S.activeLayers_finite (T - 2 * ρ - H)).toFinset,
        sliceVol (T - 2 * ρ - H) (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) /
      ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4)) +
      Real.sqrt (M : ℝ) *
        ((∑ j ∈ (S.activeLayers_finite (T - 2 * ρ - H)).toFinset, sliceVol (T - 2 * ρ - H) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - 2 * ρ - H) ^ 4)) ≤ (M : ℝ) + Real.sqrt (M : ℝ)) :
    d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T := by
  have hM1 : 1 ≤ M := by omega
  have hM1r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hM2r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hH_pos : 0 < H := by linarith
  have hNa : 0 < normA a := normA_pos ha0
  have hH0v : 0 ≤ H0_sec6_hat a 0 := H0_sec6_hat_nonneg ha0 ha13 0
  have hL_eq := one_add_d4GaussianEnergy_eq_sec6 ha0 ha13
  set T₀ : ℝ := T - 2 * ρ - H
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
  set V_tot : ℝ := (Real.pi ^ 2 / 2) * T₀ ^ 4
  have hV_pos : 0 < V_tot := by dsimp [V_tot]; positivity
  have hcard_pos : 0 < (S.ballPoints T).ncard := by
    have h1 : 0 < 2 * ((S.ballPoints T).ncard : ℝ) := by
      have := (lt_div_iff₀ hV_pos).mp hr_pos; linarith
    exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ))
  let Φ : ℤ → ℝ := fun j =>
    normA a * (((M : ℝ) ^ 2 / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 +
          (M : ℝ) * D_star_sec6 a - C_per) - ε / 16
  have hbridge := block_bridge_lower_bound S ha0 (by omega : 0 < M) hH_pos hδ hρ hT hcard_pos Φ hΦ
  dsimp only at hbridge
  set A := (S.activeLayers_finite T₀).toFinset
  set G := A.filter (fun j => S.z (j + M - 1) - S.z j ≤ H)
  set WA := (∑ j ∈ A, sliceVol T₀ (S.z j)) / V_tot
  set WG := (∑ j ∈ G, sliceVol T₀ (S.z j)) / V_tot
  set Sgap := (∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) / V_tot
  set rT := (2 * ((S.ballPoints T).ncard : ℝ)) / V_tot
  have hWG_ge : 1 - (M : ℝ) / H ≤ WG := by
    have hdiff_sum : (∑ j ∈ A, sliceVol T₀ (S.z j)) - (∑ j ∈ G, sliceVol T₀ (S.z j)) =
        ∑ j ∈ A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H)), sliceVol T₀ (S.z j) := by
      have := Finset.sum_filter_add_sum_filter_not A (fun j => S.z (j + M - 1) - S.z j ≤ H)
        (fun j => sliceVol T₀ (S.z j))
      linarith
    have hmarkov : H * (∑ j ∈ A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H)), sliceVol T₀ (S.z j)) ≤
        ∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H)), H * sliceVol T₀ (S.z j)
          ≤ ∑ j ∈ A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H)),
              sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hgt : H < S.z (j + M - 1) - S.z j := not_le.mp (Finset.mem_filter.mp hj).2
            have hM1' : j + ((M - 1 : ℕ) : ℤ) = j + (M : ℤ) - 1 := by omega
            rw [hM1']; nlinarith [sliceVol_nonneg T₀ (S.z j)]
        _ ≤ ∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun j _ _ => ?_
            exact mul_nonneg (sliceVol_nonneg T₀ (S.z j))
              (sub_nonneg.mpr (S.z_strictMono.monotone (by omega)))
    have hWA_WG : WA - WG ≤ Sgap / H := by
      dsimp [WA, WG, Sgap]
      rw [← sub_div, hdiff_sum, div_le_div_iff₀ hV_pos hH_pos]
      have h1 : (∑ j ∈ A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H)), sliceVol T₀ (S.z j)) * H =
          H * ∑ j ∈ A.filter (fun j => ¬ (S.z (j + M - 1) - S.z j ≤ H)), sliceVol T₀ (S.z j) := by ring
      have h2 : (∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) / V_tot * V_tot =
          ∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j) :=
        div_mul_cancel₀ _ hV_pos.ne'
      rw [h1, h2]; exact hmarkov
    have hSgap_H : Sgap / H ≤ ((M : ℝ) - 1 / 2) / H := div_le_div_of_nonneg_right hSgap_le hH_pos.le
    have hdiff_H : 1 / (4 * H) + ((M : ℝ) - 1 / 2) / H ≤ (M : ℝ) / H := by
      have : 1 / (4 * H) + ((M : ℝ) - 1 / 2) / H = ((M : ℝ) - 1 / 4) / H := by field_simp [hH_pos.ne']; ring
      rw [this]; exact div_le_div_of_nonneg_right (by linarith) hH_pos.le
    linarith
  have hWG_le_WA : WG ≤ WA :=
    div_le_div_of_nonneg_right
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun j _ _ => sliceVol_nonneg T₀ (S.z j))
      hV_pos.le
  have hWG_pos : 0 ≤ 1 - (M : ℝ) / H := by
    have : (M : ℝ) / H ≤ 1 / 4 := by rw [div_le_iff₀ hH_pos]; linarith
    linarith
  have hWG_le2 : WG ≤ 2 := by
    have : 1 / (4 * H) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hWG_abs : |WG - 1| ≤ (M : ℝ) / H := by
    have h14 : 1 / (4 * H) ≤ (M : ℝ) / H := by rw [div_le_div_iff₀ (by positivity) hH_pos]; nlinarith
    rw [abs_le]; constructor <;> linarith
  have hCS : (1 - (M : ℝ) / H) ^ 2 / ((M : ℝ) + Real.sqrt (M : ℝ)) ≤
      (∑ j ∈ G, sliceVol T₀ (S.z j) / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot := by
    have hcs := finset_cauchy_schwarz G (fun j => sliceVol T₀ (S.z j))
      (fun j => S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))
      (fun j _ => sliceVol_nonneg T₀ (S.z j))
      (fun j _ => by
        have h1 : 0 ≤ S.z (j + M - 1) - S.z j := sub_nonneg.mpr (S.z_strictMono.monotone (by omega))
        linarith)
    have hGL_le : (∑ j ∈ G, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot ≤
        (M : ℝ) + Real.sqrt (M : ℝ) := by
      have h1 : ∑ j ∈ G, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ)) ≤
          ∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j) +
          Real.sqrt (M : ℝ) * ∑ j ∈ A, sliceVol T₀ (S.z j) := by
        have hsub : ∑ j ∈ G, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ)) ≤
            ∑ j ∈ A, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ A) fun j _ _ =>
            mul_nonneg (sliceVol_nonneg T₀ (S.z j)) (by
              have : 0 ≤ S.z (j + M - 1) - S.z j := sub_nonneg.mpr (S.z_strictMono.monotone (by omega))
              linarith)
        refine hsub.trans_eq ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hM1' : j + ((M - 1 : ℕ) : ℤ) = j + (M : ℤ) - 1 := by omega
        rw [hM1']; ring
      have h2 := div_le_div_of_nonneg_right h1 hV_pos.le
      rw [add_div, mul_div_assoc] at h2
      exact h2.trans hSplus_le
    have hV2 : 0 < V_tot ^ 2 := by positivity
    have hcs_div : WG ^ 2 ≤
        ((∑ j ∈ G, sliceVol T₀ (S.z j) / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot) *
        ((∑ j ∈ G, sliceVol T₀ (S.z j) * (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot) := by
      dsimp [WG]; rw [div_pow, div_mul_div_comm, ← sq]
      exact div_le_div_of_nonneg_right hcs hV2.le
    have hinv_nn : 0 ≤ (∑ j ∈ G, sliceVol T₀ (S.z j) /
        (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot :=
      div_nonneg (Finset.sum_nonneg fun j _ => div_nonneg (sliceVol_nonneg T₀ (S.z j)) (by
        have : 0 ≤ S.z (j + M - 1) - S.z j := sub_nonneg.mpr (S.z_strictMono.monotone (by omega))
        linarith)) hV_pos.le
    have hstep1 : WG ^ 2 ≤
        ((∑ j ∈ G, sliceVol T₀ (S.z j) / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot) *
        ((M : ℝ) + Real.sqrt (M : ℝ)) :=
      hcs_div.trans (mul_le_mul_of_nonneg_left hGL_le hinv_nn)
    have hstep2 : (1 - (M : ℝ) / H) ^ 2 ≤ WG ^ 2 := pow_le_pow_left₀ hWG_pos hWG_ge 2
    exact (div_le_iff₀ (by positivity : 0 < (M : ℝ) + Real.sqrt (M : ℝ))).mpr (hstep2.trans hstep1)
  have hnum_ge : (1 + d4GaussianEnergy a) - 3 * ε / 8 ≤
      (∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) / ((M : ℝ) * V_tot) := by
    have hsplit : (∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) / ((M : ℝ) * V_tot) =
        normA a * H0_sec6_hat a 0 * (M : ℝ) *
          ((∑ j ∈ G, sliceVol T₀ (S.z j) / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot) +
        normA a * D_star_sec6 a * WG -
        (normA a * C_per / (M : ℝ) + (ε / 16) / (M : ℝ) + (M : ℝ) * blockTailErr a δ ρ) * WG := by
      have hrew : ∀ j ∈ G,
          sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ) =
          (normA a * H0_sec6_hat a 0 * (M : ℝ) ^ 2) *
            (sliceVol T₀ (S.z j) / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) +
          (normA a * D_star_sec6 a * (M : ℝ) -
            (normA a * C_per + ε / 16 + (M : ℝ) ^ 2 * blockTailErr a δ ρ)) * sliceVol T₀ (S.z j) := by
        intro j _; dsimp [Φ]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [WG]
      field_simp [hMpos.ne', hV_pos.ne']
      ring
    rw [hsplit]
    have hp1 : normA a * H0_sec6_hat a 0 - ε / 8 ≤
        normA a * H0_sec6_hat a 0 * (M : ℝ) *
          ((∑ j ∈ G, sliceVol T₀ (S.z j) / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) / V_tot) := by
      have h1 := mul_le_mul_of_nonneg_left hCS (by positivity : 0 ≤ normA a * H0_sec6_hat a 0 * (M : ℝ))
      have hM_ratio : 1 - 1 / Real.sqrt (M : ℝ) ≤ (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) := by
        have h1' : Real.sqrt (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) ≤ 1 / Real.sqrt (M : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hsqrt_pos, one_mul, Real.mul_self_sqrt hMpos.le]
          linarith
        have h2' : (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) =
            1 - Real.sqrt (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) := by
          field_simp [(by positivity : (M : ℝ) + Real.sqrt (M : ℝ) ≠ 0)]; ring
        linarith
      have hsq_ge : 1 - 2 * (M : ℝ) / H ≤ (1 - (M : ℝ) / H) ^ 2 := by
        have hid : (1 - (M : ℝ) / H) ^ 2 = 1 - 2 * (M : ℝ) / H + ((M : ℝ) / H) ^ 2 := by ring
        linarith only [hid, sq_nonneg ((M : ℝ) / H)]
      have hprod_ge : 1 - 1 / Real.sqrt (M : ℝ) - 2 * (M : ℝ) / H ≤
          ((M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ))) * (1 - (M : ℝ) / H) ^ 2 := by
        have hu0 : 0 ≤ 1 / Real.sqrt (M : ℝ) := by positivity
        have hv0 : 0 ≤ 2 * (M : ℝ) / H := by positivity
        have h1m : 0 ≤ 1 - 2 * (M : ℝ) / H := by
          have : 2 * (M : ℝ) / H ≤ 1 / 2 := by rw [div_le_iff₀ hH_pos]; linarith
          linarith
        have hmul := mul_le_mul hM_ratio hsq_ge h1m (by positivity)
        have hprod_id : (1 - 1 / Real.sqrt (M : ℝ)) * (1 - 2 * (M : ℝ) / H) =
            1 - 1 / Real.sqrt (M : ℝ) - 2 * (M : ℝ) / H +
              (1 / Real.sqrt (M : ℝ)) * (2 * (M : ℝ) / H) := by ring
        linarith only [hmul, hprod_id, mul_nonneg hu0 hv0]
      have h2 := mul_le_mul_of_nonneg_left hprod_ge (by positivity : 0 ≤ normA a * H0_sec6_hat a 0)
      have hrew : normA a * H0_sec6_hat a 0 * (M : ℝ) * ((1 - (M : ℝ) / H) ^ 2 / ((M : ℝ) + Real.sqrt (M : ℝ))) =
          normA a * H0_sec6_hat a 0 * (((M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ))) * (1 - (M : ℝ) / H) ^ 2) := by ring
      have hrew2 : normA a * H0_sec6_hat a 0 * (1 - 1 / Real.sqrt (M : ℝ) - 2 * (M : ℝ) / H) =
          normA a * H0_sec6_hat a 0 - normA a * H0_sec6_hat a 0 / Real.sqrt (M : ℝ) -
            normA a * H0_sec6_hat a 0 * (2 * (M : ℝ) / H) := by ring
      linarith only [h1, h2, hrew, hrew2, hH0_M_small, hH0_H_small]
    have hp2 : normA a * D_star_sec6 a - ε / 16 ≤ normA a * D_star_sec6 a * WG := by
      have h1 : |normA a * D_star_sec6 a * (WG - 1)| ≤ normA a * |D_star_sec6 a| * ((M : ℝ) / H) := by
        rw [abs_mul, abs_mul, abs_of_pos hNa]
        exact mul_le_mul_of_nonneg_left hWG_abs (by positivity)
      linarith only [(abs_le.mp h1).1, hDv_H_small]
    have hp3 : (normA a * C_per / (M : ℝ) + (ε / 16) / (M : ℝ) + (M : ℝ) * blockTailErr a δ ρ) * WG ≤ 3 * ε / 16 := by
      have herr_nn : 0 ≤ normA a * C_per / (M : ℝ) + (ε / 16) / (M : ℝ) + (M : ℝ) * blockTailErr a δ ρ := by
        have hbt_nn : 0 ≤ blockTailErr a δ ρ := by
          unfold blockTailErr
          have h1 : 0 ≤ F_fcc a 0 := tsum_nonneg fun _ => Real.exp_nonneg _
          have h2 : 0 ≤ F_fcc (δ / 2) 0 := tsum_nonneg fun _ => Real.exp_nonneg _
          have h3 : 0 ≤ F_fcc δ 0 := tsum_nonneg fun _ => Real.exp_nonneg _
          have h4 : 0 ≤ F_fcc (a / 2) 0 := tsum_nonneg fun _ => Real.exp_nonneg _
          positivity
        positivity
      have hεblk_small : 2 * ((ε / 16) / (M : ℝ)) ≤ ε / 16 := by
        have : (ε / 16) / (M : ℝ) ≤ (ε / 16) / 2 := div_le_div_of_nonneg_left (by positivity) zero_lt_two hM2r
        linarith only [this]
      have hmul := mul_le_mul_of_nonneg_left hWG_le2 herr_nn
      have h1 : (normA a * C_per / (M : ℝ)) * 2 = 2 * normA a * C_per / (M : ℝ) := by ring
      have h2 : ((M : ℝ) * blockTailErr a δ ρ) * 2 = 2 * (M : ℝ) * blockTailErr a δ ρ := by ring
      linarith only [hmul, h1, h2, hCper_small, hεblk_small, htail_small]
    rw [hL_eq]
    linarith only [hp1, hp2, hp3]
  have hbridge_rew : (∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
      (2 * (M : ℝ) * ((S.ballPoints T).ncard : ℝ)) =
      ((∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) / ((M : ℝ) * V_tot)) / rT := by
    dsimp [rT]
    have hcard_ne : ((S.ballPoints T).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    field_simp [hMpos.ne', hV_pos.ne', hcard_ne]
  rw [hbridge_rew] at hbridge
  have hdiv_mono : ((1 + d4GaussianEnergy a) - 3 * ε / 8) / rT ≤
      ((∑ j ∈ G, sliceVol T₀ (S.z j) * (Φ j - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) / ((M : ℝ) * V_tot)) / rT :=
    div_le_div_of_nonneg_right hnum_ge (by linarith : 0 ≤ rT)
  linarith

/-- **Section 6.4 Universal Gaussian Lower Bound (`0 < a ≤ 1.3`):**
For every `FCCStack`, every `a ∈ (0, 1.3]`, and every `ε > 0`,
`orderedGaussianEnergy S a T ≥ d4GaussianEnergy a - ε` for all sufficiently large `T`. -/
theorem small_gaussian_lower_bound (S : FCCStack) {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, d4GaussianEnergy a - ε ≤ orderedGaussianEnergy S a T := by
  obtain ⟨C_per, hC_per, hH0⟩ := H0_sec6_block_lower_bound ha0 ha13
  have hNa : 0 < normA a := normA_pos ha0
  have hH0v : 0 ≤ H0_sec6_hat a 0 := H0_sec6_hat_nonneg ha0 ha13 0
  let M : ℕ := max 2 (max (⌈32 * normA a * C_per / ε⌉₊ + 1) (⌈(16 * normA a * H0_sec6_hat a 0 / ε) ^ 2⌉₊ + 1))
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM1 : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hCper_small : 2 * normA a * C_per / (M : ℝ) ≤ ε / 16 := by
    have h1 : 32 * normA a * C_per / ε ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (32 * normA a * C_per / ε)
      have hle : ⌈32 * normA a * C_per / ε⌉₊ + 1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have : (⌈32 * normA a * C_per / ε⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hMpos]; have := (div_le_iff₀ hε).mp h1; linarith
  have hH0_M_small : normA a * H0_sec6_hat a 0 / Real.sqrt (M : ℝ) ≤ ε / 16 := by
    have h1 : (16 * normA a * H0_sec6_hat a 0 / ε) ^ 2 ≤ (M : ℝ) := by
      have hc := Nat.le_ceil ((16 * normA a * H0_sec6_hat a 0 / ε) ^ 2)
      have hle : ⌈(16 * normA a * H0_sec6_hat a 0 / ε) ^ 2⌉₊ + 1 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have : (⌈(16 * normA a * H0_sec6_hat a 0 / ε) ^ 2⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : 16 * normA a * H0_sec6_hat a 0 / ε ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by positivity) hMpos.le]; exact h1
    rw [div_le_iff₀ hsqrt_pos]; have := (div_le_iff₀ hε).mp h2; linarith
  let H : ℝ := max (4 * (M : ℝ)) (max (32 * normA a * H0_sec6_hat a 0 * (M : ℝ) / ε + 1)
    (16 * normA a * |D_star_sec6 a| * (M : ℝ) / ε + 1))
  have hH_gt : 4 * (M : ℝ) ≤ H := le_max_left _ _
  have hH_pos : 0 < H := by linarith
  have hH0_H_small : normA a * H0_sec6_hat a 0 * (2 * (M : ℝ) / H) ≤ ε / 16 := by
    have h1 : 32 * normA a * H0_sec6_hat a 0 * (M : ℝ) / ε ≤ H := by
      have hle : 32 * normA a * H0_sec6_hat a 0 * (M : ℝ) / ε + 1 ≤ H := le_trans (le_max_left _ _) (le_max_right _ _)
      linarith
    have h2 := (div_le_iff₀ hε).mp h1
    have h4 := (div_le_iff₀ hH_pos).mpr (show normA a * H0_sec6_hat a 0 * (2 * (M : ℝ)) ≤ (ε / 16) * H by linarith)
    linarith [show normA a * H0_sec6_hat a 0 * (2 * (M : ℝ) / H) = normA a * H0_sec6_hat a 0 * (2 * (M : ℝ)) / H by ring]
  have hDv_H_small : normA a * |D_star_sec6 a| * ((M : ℝ) / H) ≤ ε / 16 := by
    have h1 : 16 * normA a * |D_star_sec6 a| * (M : ℝ) / ε ≤ H := by
      have hle : 16 * normA a * |D_star_sec6 a| * (M : ℝ) / ε + 1 ≤ H := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have h2 := (div_le_iff₀ hε).mp h1
    have h4 := (div_le_iff₀ hH_pos).mpr (show normA a * |D_star_sec6 a| * (M : ℝ) ≤ (ε / 16) * H by linarith)
    linarith [show normA a * |D_star_sec6 a| * ((M : ℝ) / H) = normA a * |D_star_sec6 a| * (M : ℝ) / H by ring]
  obtain ⟨δ₀, hδ₀, hblk⟩ := small_block_pointwise ha0 ha13 C_per hH0 hM1 (le_refl (0 : ℝ)) (by positivity : 0 < ε / 16)
  let δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
  obtain ⟨ρ₀, hρ₀⟩ := Metric.tendsto_atTop.mp (blockTailErr_tendsto_zero ha0 hδ)
    (ε / (32 * (M : ℝ))) (by positivity)
  let ρ : ℝ := max 1 ρ₀
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htail_small : 2 * (M : ℝ) * blockTailErr a δ ρ ≤ ε / 16 := by
    have hdist := hρ₀ ρ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    have hle : blockTailErr a δ ρ ≤ ε / (32 * (M : ℝ)) := (le_abs_self _).trans hdist.le
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * (M : ℝ))
    have hcalc : 2 * (M : ℝ) * (ε / (32 * (M : ℝ))) = ε / 16 := by field_simp [hMpos.ne']; ring
    linarith
  let c_shift : ℝ := 2 * ρ + H
  have hshift := tendsto_sub_const_atTop c_shift
  have hWA_lim := (sum_sliceVol_tendsto S).comp hshift
  have hSgap_lim := (sum_sliceVol_gap_div_vol_tendsto S (M - 1)).comp hshift
  have hr_lim := ballPoints_ratio_tendsto S c_shift
  have hSgap_plus_lim : Tendsto (fun T : ℝ =>
      ((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset,
          sliceVol (T - c_shift) (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) +
      Real.sqrt (M : ℝ) *
        ((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)))
      atTop (nhds (((M - 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ))) := by
    simpa using hSgap_lim.add (hWA_lim.const_mul (Real.sqrt (M : ℝ)))
  let L_bound : ℝ := (1 + d4GaussianEnergy a) - 3 * ε / 8
  have hdiv_lim : Tendsto (fun T : ℝ =>
      L_bound / ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)))
      atTop (nhds L_bound) := by
    have h := (tendsto_const_nhds (x := L_bound)).div hr_lim one_ne_zero
    rwa [div_one] at h
  have h4H : 0 < 1 / (4 * H) := by positivity
  have hev_T : ∀ᶠ T : ℝ in atTop, 2 * ρ + H + 1 < T := eventually_gt_atTop _
  have hev_r : ∀ᶠ T : ℝ in atTop,
      (1 / 2 : ℝ) < (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4) :=
    hr_lim.eventually (Ioi_mem_nhds (by norm_num))
  have hev_div : ∀ᶠ T : ℝ in atTop,
      (1 + d4GaussianEnergy a) - ε ≤
        L_bound / ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) :=
    hdiv_lim.eventually (Ici_mem_nhds (by dsimp [L_bound]; linarith))
  have hev_WA : ∀ᶠ T : ℝ in atTop,
      1 - 1 / (4 * H) ≤
        (∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4) ∧
      (∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4) ≤ 1 + 1 / (4 * H) :=
    (hWA_lim.eventually (Ici_mem_nhds (by linarith))).and (hWA_lim.eventually (Iic_mem_nhds (by linarith)))
  have hev_Sgap : ∀ᶠ T : ℝ in atTop,
      (∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset,
          sliceVol (T - c_shift) (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4) ≤ (M : ℝ) - 1 / 2 := by
    have hlt : ((M - 1 : ℕ) : ℝ) < (M : ℝ) - 1 / 2 := by
      rw [Nat.cast_sub hM1, Nat.cast_one]; linarith
    exact hSgap_lim.eventually (Iic_mem_nhds hlt)
  have hev_Splus : ∀ᶠ T : ℝ in atTop,
      ((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset,
          sliceVol (T - c_shift) (S.z j) * (S.z (j + ((M - 1 : ℕ) : ℤ)) - S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) +
      Real.sqrt (M : ℝ) *
        ((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) ≤
      (M : ℝ) + Real.sqrt (M : ℝ) := by
    have hlt : ((M - 1 : ℕ) : ℝ) + Real.sqrt (M : ℝ) < (M : ℝ) + Real.sqrt (M : ℝ) := by
      rw [Nat.cast_sub hM1, Nat.cast_one]; linarith
    exact hSgap_plus_lim.eventually (Iic_mem_nhds hlt)
  filter_upwards [hev_T, hev_r, hev_div, hev_WA, hev_Sgap, hev_Splus] with
    T hT hr_pos hdiv_ge hWA_bd hSgap_le hSplus_le
  have hT₀_eq : T - 2 * ρ - H = T - c_shift := by dsimp [c_shift]; ring
  rw [← hT₀_eq] at hr_pos hdiv_ge hWA_bd hSgap_le hSplus_le
  refine small_gaussian_step S ha0 ha13 hε hC_per hM2 hH_gt hδ hρ hT
    hCper_small hH0_M_small hH0_H_small hDv_H_small htail_small ?_
    hr_pos hdiv_ge hWA_bd.1 hWA_bd.2 hSgap_le hSplus_le
  intro j _ c _
  have h := hblk δ hδ hδ_lt S j c (fun _ _ => 0) (fun _ _ => 0)
    (fun _ _ _ _ => by simp)
    (fun p _ q _ _ y => by simpa using pointwise_aux_10 ha0 ha13 (S.z (j + p) - S.z (j + q)) y)
  simpa using h

/-! ### Part 4: Pointwise strict-excess lemmas for periodic rigidity (§6.4) -/

/-- Lower bound `(W_- / D₀) * R_a(x) ≥ V_a(x) * s(x)²` (self-contained copy from Section 6.2). -/
private lemma small_W_minus_div_D0_mul_R_ge_V {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (x : ℝ) :
    V_func a x * sincPi x ^ 2 ≤ (W_minus a / D0_sec6 a) * R_func a x := by
  have hW := W_minus_gt_096 ha0 ha13
  have hD0 := D0_sec6_pos a
  have hR8 := R_func_integral_lower_8 ha0 (by linarith) x
  have hc1 := c_func_ge_first_term ha0
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hB0_lt : (986 / 100 : ℝ) / a < Real.pi ^ 2 / a := div_lt_div_of_pos_right (by nlinarith) ha0
  have hB0_sub : 0 < (986 / 100 : ℝ) / a - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / a := by rw [lt_div_iff₀ ha0]; linarith
    linarith
  have hβ_sub : 0 < Real.pi ^ 2 / a - 3 / 2 := by linarith
  have hbranch : 1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2)) ≤
      1 / (1 + a * x ^ 2 / (Real.pi ^ 2 / a - 3 / 2)) := by
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ a * x ^ 2) hB0_sub
      (show (986 / 100 : ℝ) / a - 3 / 2 ≤ Real.pi ^ 2 / a - 3 / 2 by linarith)
    linarith
  have hcoef_num : (55 / 10 : ℝ) ≤ (96 / 100 : ℝ) / (121 / 10 : ℝ) * (4 * Real.pi ^ ((5 : ℝ) / 2)) := by
    have hsqrt_pi : (177 / 100 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith
    have hp52 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 2, ← Real.rpow_add Real.pi_pos]; norm_num
    rw [hp52]
    have hpi2 : (985 / 100 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
    nlinarith
  have hcoef : (55 / 10 : ℝ) / a ^ ((3 : ℝ) / 2) ≤ (W_minus a / D0_sec6 a) * c_func a := by
    have h1 : (96 / 100 : ℝ) / D0_sec6 a * (4 * Real.pi ^ ((5 : ℝ) / 2) / a ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / a))) ≤
        (W_minus a / D0_sec6 a) * c_func a :=
      mul_le_mul (div_le_div_of_nonneg_right hW.le hD0.le) hc1 (by positivity) (div_nonneg (by linarith) hD0.le)
    have hsimp : (96 / 100 : ℝ) / D0_sec6 a * (4 * Real.pi ^ ((5 : ℝ) / 2) / a ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / a))) =
        ((96 / 100 : ℝ) / (121 / 10 : ℝ) * (4 * Real.pi ^ ((5 : ℝ) / 2))) / a ^ ((3 : ℝ) / 2) := by
      unfold D0_sec6
      field_simp [(Real.exp_pos _).ne', (Real.rpow_pos_of_pos ha0 _).ne']
    rw [hsimp] at h1
    exact le_trans (div_le_div_of_nonneg_right hcoef_num (Real.rpow_nonneg ha0.le _)) h1
  unfold V_func R_func; dsimp only
  have hstep1 : (55 / 10 : ℝ) / (a ^ ((3 : ℝ) / 2) * (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2))) ≤
      (W_minus a / D0_sec6 a) * ∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u := by
    have hdiv : (55 / 10 : ℝ) / (a ^ ((3 : ℝ) / 2) * (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2))) =
        ((55 / 10 : ℝ) / a ^ ((3 : ℝ) / 2)) * (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2))) := by
      rw [div_mul_div_comm, mul_one]
    rw [hdiv]
    calc ((55 / 10 : ℝ) / a ^ ((3 : ℝ) / 2)) * (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a - 3 / 2)))
        ≤ ((W_minus a / D0_sec6 a) * c_func a) *
            max (1 / (1 + a * x ^ 2 / (Real.pi ^ 2 / a - 3 / 2))) (Real.exp (-a * x ^ 2 / (Real.pi ^ 2 / a))) :=
          mul_le_mul hcoef (hbranch.trans (le_max_left _ _)) (by positivity)
            (mul_nonneg (div_nonneg (by linarith) hD0.le) (c_func_pos ha0).le)
      _ = (W_minus a / D0_sec6 a) *
            (c_func a * max (1 / (1 + a * x ^ 2 / (Real.pi ^ 2 / a - 3 / 2))) (Real.exp (-a * x ^ 2 / (Real.pi ^ 2 / a)))) := by
          ring
      _ ≤ (W_minus a / D0_sec6 a) * ∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u :=
          mul_le_mul_of_nonneg_left hR8 (div_nonneg (by linarith) hD0.le)
  have hmul := mul_le_mul_of_nonneg_right hstep1 (sq_nonneg (sincPi x))
  linarith [show (W_minus a / D0_sec6 a) * (∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u) * sincPi x ^ 2 =
      (W_minus a / D0_sec6 a) * (sincPi x ^ 2 * ∫ u in (0 : ℝ)..a, Real.exp (-(a - u) * x ^ 2) * c_deriv u) by ring]

/-- Lower bound `(B_{3/4} / D₀) * R_{4a}(x/2) ≥ U_a(x) * sin²(π x / 2)` for `x > 0`. -/
private lemma small_B3_div_D0_mul_R_ge_U {a x : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (hx : 0 < x) :
    U_func a x * Real.sin (Real.pi * x / 2) ^ 2 ≤
      (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (x / 2) := by
  have hD0 := D0_sec6_pos a
  have h4a0 : 0 < 4 * a := by linarith
  have hR8 := R_func_integral_lower_8 h4a0 (by linarith) (x / 2)
  have hc1 := c_func_ge_first_term h4a0
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hax2 : 4 * a * (x / 2) ^ 2 = a * x ^ 2 := by ring
  have hB0_lt : (986 / 100 : ℝ) / a / 4 < Real.pi ^ 2 / (4 * a) := by
    rw [show (986 / 100 : ℝ) / a / 4 = (986 / 100 : ℝ) / (4 * a) by ring]
    exact div_lt_div_of_pos_right (by nlinarith) h4a0
  have hB0_sub : 0 < (986 / 100 : ℝ) / a / 4 - 3 / 2 := by
    have : (3 / 2 : ℝ) < (986 / 100 : ℝ) / (4 * a) := by rw [lt_div_iff₀ h4a0]; linarith
    linarith [show (986 / 100 : ℝ) / a / 4 = (986 / 100 : ℝ) / (4 * a) by ring]
  have hβ4_sub : 0 < Real.pi ^ 2 / (4 * a) - 3 / 2 := by linarith
  have hbr1 : 1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2)) ≤
      1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)) := by
    rw [hax2]
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    have := div_le_div_of_nonneg_left (by positivity : 0 ≤ a * x ^ 2) hB0_sub
      (show (986 / 100 : ℝ) / a / 4 - 3 / 2 ≤ Real.pi ^ 2 / (4 * a) - 3 / 2 by linarith)
    linarith
  have hbr2 : Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a)) ≤
      Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a))) := by
    apply Real.exp_le_exp.mpr
    have h1 : -4 * a * x ^ 2 / ((986 / 100 : ℝ) / a) = -(4 * a ^ 2 * x ^ 2) / (986 / 100 : ℝ) := by
      field_simp [ha0.ne']
    have h2 : -(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)) = -(4 * a ^ 2 * x ^ 2) / Real.pi ^ 2 := by
      field_simp [ha0.ne', Real.pi_ne_zero]; ring
    rw [h1, h2, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
  have hmax := max_le_max hbr1 hbr2
  have hcoef_num : (234 / 100 : ℝ) ≤ (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi := by
    have hsqrt_pi : (177 / 100 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; nlinarith
    nlinarith
  have hB3_val : halfShellWeight a 3 = 8 * Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) := by
    unfold halfShellWeight; rw [shellHalf_three_card]; norm_num
  have h4pow : (4 * a) ^ ((3 : ℝ) / 2) = 8 * a ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num) ha0.le]
    have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
      have : (4 : ℝ) ^ ((3 : ℝ) / 2) = (4 : ℝ) * Real.sqrt 4 := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by norm_num) (by norm_num)]; norm_num
      rw [this, show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      norm_num
    rw [h4]
  have hp52 : Real.pi ^ ((5 : ℝ) / 2) = Real.pi ^ 2 * Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast Real.pi 2, ← Real.rpow_add Real.pi_pos]; norm_num
  have hB3c : (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 ≤
      (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) := by
    have hsinc : sincPi (x / 2) ^ 2 = (4 / (Real.pi ^ 2 * x ^ 2)) * Real.sin (Real.pi * x / 2) ^ 2 := by
      unfold sincPi
      rw [if_neg (div_ne_zero hx.ne' two_ne_zero), show Real.pi * (x / 2) = Real.pi * x / 2 by ring]
      field_simp [Real.pi_ne_zero, hx.ne']; ring
    have hcalc : (halfShellWeight a 3 / D0_sec6 a) *
        (sincPi (x / 2) ^ 2 * (4 * Real.pi ^ ((5 : ℝ) / 2) / (4 * a) ^ ((3 : ℝ) / 2) * Real.exp (-(Real.pi ^ 2 / (4 * a))))) =
        (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 := by
      rw [hB3_val, hsinc, h4pow, hp52]
      unfold D0_sec6
      have hexp : Real.exp (-(Real.pi ^ 2 / a)) ≠ 0 := (Real.exp_pos _).ne'
      have hAp : a ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha0 _).ne'
      have hre : Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) * Real.exp (-(Real.pi ^ 2 / (4 * a))) =
          Real.exp (-(Real.pi ^ 2 / a)) := by rw [← Real.exp_add]; congr 1; ring
      calc 8 * Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) / ((121 / 10 : ℝ) * Real.exp (-(Real.pi ^ 2 / a))) *
            (4 / (Real.pi ^ 2 * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 *
              (4 * (Real.pi ^ 2 * Real.sqrt Real.pi) / (8 * a ^ ((3 : ℝ) / 2)) * Real.exp (-(Real.pi ^ 2 / (4 * a)))))
          = (Real.exp (-(3 : ℝ) / 4 * (Real.pi ^ 2 / a)) * Real.exp (-(Real.pi ^ 2 / (4 * a)))) /
              Real.exp (-(Real.pi ^ 2 / a)) *
            ((16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2) := by
            field_simp [hexp, hAp, Real.pi_ne_zero, hx.ne']; ring
        _ = (16 / (121 / 10 : ℝ)) * Real.sqrt Real.pi / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 := by
            rw [hre, div_self hexp, one_mul]
    rw [← hcalc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc1 (sq_nonneg _))
      (div_nonneg (halfShellWeight_nonneg a 3) hD0.le)
  unfold U_func R_func; dsimp only
  have h1 : (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 ≤
      (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) :=
    le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcoef_num (by positivity)) (sq_nonneg _)) hB3c
  have hmul := mul_le_mul h1 hmax (le_max_of_le_right (Real.exp_nonneg _))
    (mul_nonneg (div_nonneg (halfShellWeight_nonneg a 3) hD0.le) (mul_nonneg (sq_nonneg _) (c_func_pos h4a0).le))
  have hstep2 : (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) *
        max (1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)))
            (Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)))) ≤
      (halfShellWeight a 3 / D0_sec6 a) *
        (sincPi (x / 2) ^ 2 * ∫ u in (0 : ℝ)..(4 * a), Real.exp (-(4 * a - u) * (x / 2) ^ 2) * c_deriv u) := by
    have hre : (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 * c_func (4 * a)) *
          max (1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)))
              (Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)))) =
        (halfShellWeight a 3 / D0_sec6 a) * (sincPi (x / 2) ^ 2 *
          (c_func (4 * a) * max (1 / (1 + 4 * a * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a) - 3 / 2)))
              (Real.exp (-(4 * a) * (x / 2) ^ 2 / (Real.pi ^ 2 / (4 * a)))))) := by ring
    rw [hre]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR8 (sq_nonneg _))
      (div_nonneg (halfShellWeight_nonneg a 3) hD0.le)
  linarith [show (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) *
      max (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2))) (Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a))) *
      Real.sin (Real.pi * x / 2) ^ 2 =
    (234 / 100 : ℝ) / (a ^ ((3 : ℝ) / 2) * x ^ 2) * Real.sin (Real.pi * x / 2) ^ 2 *
      max (1 / (1 + a * x ^ 2 / ((986 / 100 : ℝ) / a / 4 - 3 / 2))) (Real.exp (-4 * a * x ^ 2 / ((986 / 100 : ℝ) / a))) by ring]

/-- Equation (11) piecewise-affine gap function `gapS a x t`. -/
private noncomputable def gapS (a x t : ℝ) : ℝ :=
  (W_minus a / D0_sec6 a) * R_func a x +
    (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (x / 2) * (1 + t) -
    Real.exp (-a * x ^ 2) * (1 - |t|) +
    G_sec6 a x * (Real.cos (Real.pi * x) - t)

private lemma pointwise_gap_ge_D0_mul_gapS {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (x : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    D0_sec6 a * gapS a x (phi_fcc y) ≤
      Real.exp (-a * x ^ 2) * W_fcc a y - (H0_sec6 a x + ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y) := by
  have hW6 := W_fcc_ge_section6 ha0 ha13 y
  dsimp only at hW6
  have hsum_half : Summable (fun m : Fin 3 → ℤ => Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2)) := by
    have hβ : 0 < Real.pi ^ 2 / a := by positivity
    have hrew : ∀ m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) =
        ∏ i : Fin 3, Real.exp (-(Real.pi ^ 2 / a) * ((m i : ℝ) + 1 / 2) ^ 2) := by
      intro m; rw [dualHalfVec, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => by simp
    simp_rw [hrew]
    have hs1 : Summable (fun n : ℤ => Real.exp (-(Real.pi ^ 2 / a) * ((n : ℝ) + 1 / 2) ^ 2)) :=
      (summable_exp_neg_int_sq_shift hβ (-1 / 2)).congr fun n => by congr 1; ring
    exact summable_fin3_prod (f := fun _ n => Real.exp (-(Real.pi ^ 2 / a) * ((n : ℝ) + 1 / 2) ^ 2))
      fun _ => hs1.congr fun _ => by simp [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  have hsum_half_cos : Summable (fun m : Fin 3 → ℤ =>
      Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) :=
    hsum_half.of_norm_bounded fun m => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_cos_le_one _)
  have hsum_half_1add :
      (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
        (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
      ∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y) := by
    have hL : (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          (1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y))) =
        (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2)) +
        (∑' m : Fin 3 → ℤ, Real.exp (-(Real.pi ^ 2 / a) * ‖dualHalfVec m‖ ^ 2) *
          Real.cos (2 * Real.pi * @inner ℝ _ _ (dualHalfVec m) y)) := by
      rw [← hsum_half.tsum_add hsum_half_cos]; exact tsum_congr fun m => by ring
    have hR : (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) =
        (∑' r : ℕ, halfShellWeight a r) + (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) := by
      rw [← (summable_halfShellWeight ha0).tsum_add (halfShellWeight_mul_phi_summable ha0 y)]
      exact tsum_congr fun r => by ring
    rw [hL, hR, halfShellWeight_tsum_eq ha0, halfShellWeight_mul_phi_tsum_eq ha0 y]
  rw [hsum_half_1add] at hW6
  have hJsum : ∑' r : ℕ, J_sec6 a r x * phiShellHalf r y =
      (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) * h_func (4 * a) (x / 2) +
        D0_sec6 a * G_sec6 a x * phi_fcc y := by
    have hs1 : Summable (fun r : ℕ => halfShellWeight a r * phiShellHalf r y * h_func (4 * a) (x / 2)) :=
      (halfShellWeight_mul_phi_summable ha0 y).mul_right _
    have hs2 : Summable (fun r : ℕ => if r = 3 then D0_sec6 a * G_sec6 a x * phiShellHalf r y else 0) :=
      summable_of_ne_finset_zero (s := {3}) fun r hr => by simp only [Finset.mem_singleton] at hr; simp [hr]
    have hcongr : (fun r : ℕ => J_sec6 a r x * phiShellHalf r y) =
        fun r => halfShellWeight a r * phiShellHalf r y * h_func (4 * a) (x / 2) +
          (if r = 3 then D0_sec6 a * G_sec6 a x * phiShellHalf r y else 0) := by
      ext r; unfold J_sec6; split_ifs <;> ring
    rw [hcongr, hs1.tsum_add hs2, tsum_mul_right, tsum_ite_eq, phiShellHalf_three_eq]
  have hR_def1 : Real.exp (-a * x ^ 2) - h_func a x = R_func a x := by unfold h_func; ring
  have hR_def2 : Real.exp (-a * x ^ 2) - h_func (4 * a) (x / 2) = R_func (4 * a) (x / 2) := by
    unfold h_func
    have : -(4 * a) * (x / 2) ^ 2 = -a * x ^ 2 := by ring
    rw [this]; ring
  have hsum_1add : Summable (fun r : ℕ => halfShellWeight a r * (1 + phiShellHalf r y)) :=
    ((summable_halfShellWeight ha0).add (halfShellWeight_mul_phi_summable ha0 y)).congr fun r => by ring
  have hterm3 : halfShellWeight a 3 * (1 + phi_fcc y) ≤
      ∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y) := by
    have h0 := hsum_1add.le_tsum 3 fun r _ =>
      mul_nonneg (halfShellWeight_nonneg a r) (by linarith [(abs_le.mp (abs_phiShellHalf_le_one r y)).1])
    rwa [phiShellHalf_three_eq] at h0
  have hR4_nn : 0 ≤ R_func (4 * a) (x / 2) := R_func_nonneg (by linarith) (by linarith) (x / 2)
  have hterm3_mul := mul_le_mul_of_nonneg_right hterm3 hR4_nn
  have hWmul := mul_le_mul_of_nonneg_left hW6 (Real.exp_nonneg (-a * x ^ 2))
  have hsum_split : ∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y) =
      (∑' r : ℕ, halfShellWeight a r) + (∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) := by
    rw [← (summable_halfShellWeight ha0).tsum_add (halfShellWeight_mul_phi_summable ha0 y)]
    exact tsum_congr fun r => by ring
  have hD0_eq : D0_sec6 a = (121 / 10 : ℝ) * Real.exp (-(Real.pi ^ 2 / a)) := rfl
  unfold gapS H0_sec6
  rw [hJsum]
  have hexp_gap : D0_sec6 a * ((W_minus a / D0_sec6 a) * R_func a x +
      (halfShellWeight a 3 / D0_sec6 a) * R_func (4 * a) (x / 2) * (1 + phi_fcc y) -
      Real.exp (-a * x ^ 2) * (1 - |phi_fcc y|) + G_sec6 a x * (Real.cos (Real.pi * x) - phi_fcc y)) =
      W_minus a * R_func a x + halfShellWeight a 3 * (1 + phi_fcc y) * R_func (4 * a) (x / 2) -
      D0_sec6 a * Real.exp (-a * x ^ 2) * (1 - |phi_fcc y|) +
      D0_sec6 a * G_sec6 a x * (Real.cos (Real.pi * x) - phi_fcc y) := by
    field_simp [(D0_sec6_pos a).ne']
  rw [hexp_gap]; rw [← hD0_eq] at hWmul
  have hid :
      Real.exp (-a * x ^ 2) *
        (W_minus a + (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) - D0_sec6 a * (1 - |phi_fcc y|)) -
      (W_minus a * h_func a x + (∑' r : ℕ, halfShellWeight a r) * h_func (4 * a) (x / 2) -
        D0_sec6 a * Real.cos (Real.pi * x) * G_sec6 a x +
        ((∑' r : ℕ, halfShellWeight a r * phiShellHalf r y) * h_func (4 * a) (x / 2) +
          D0_sec6 a * G_sec6 a x * phi_fcc y)) =
      W_minus a * R_func a x + (∑' r : ℕ, halfShellWeight a r * (1 + phiShellHalf r y)) * R_func (4 * a) (x / 2) -
      D0_sec6 a * Real.exp (-a * x ^ 2) * (1 - |phi_fcc y|) +
      D0_sec6 a * G_sec6 a x * (Real.cos (Real.pi * x) - phi_fcc y) := by
    rw [← hR_def1, ← hR_def2, hsum_split]; ring
  linarith only [hWmul, hterm3_mul, hid]

private lemma gapS_zero_pos {a x : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (hx : 0 < x) :
    0 < gapS a x 0 := by
  unfold gapS
  simp only [add_zero, abs_zero, sub_zero, mul_one]
  have hcert := (scalar_cert_12 ha0 ha13 hx).2
  have hV := small_W_minus_div_D0_mul_R_ge_V ha0 ha13 x
  have hU := small_B3_div_D0_mul_R_ge_U ha0 ha13 hx
  change Real.exp (-a * x ^ 2) <
    V_func a x * sincPi x ^ 2 + U_func a x * Real.sin (Real.pi * x / 2) ^ 2 +
      G_sec6 a x * Real.cos (Real.pi * x) at hcert
  linarith

private lemma gapS_neg_one_nonneg {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) (x : ℝ) :
    0 ≤ gapS a x (-1) := by
  unfold gapS
  simp only [add_neg_cancel, mul_zero, add_zero, abs_neg, abs_one, sub_self, sub_zero, sub_neg_eq_add]
  have h1 : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
    mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
      (R_func_nonneg ha0 (by linarith) x)
  have h2 : 0 ≤ G_sec6 a x * (Real.cos (Real.pi * x) + 1) :=
    mul_nonneg (G_sec6_pos ha0 x).le (by linarith [Real.neg_one_le_cos (Real.pi * x)])
  linarith

private lemma gapS_eq_convex_neg {a x t : ℝ} (ht : t ≤ 0) :
    gapS a x t = (-t) * gapS a x (-1) + (1 + t) * gapS a x 0 := by
  unfold gapS; rw [abs_of_nonpos ht]
  simp only [add_neg_cancel, mul_zero, add_zero, abs_neg, abs_one, sub_self, sub_zero, abs_zero, mul_one]
  ring

private lemma gapS_eq_convex_pos {a x t : ℝ} (ht : 0 ≤ t) :
    gapS a x t = (1 - t) * gapS a x 0 + t * gapS a x 1 := by
  unfold gapS; rw [abs_of_nonneg ht]
  simp only [add_zero, abs_zero, sub_zero, mul_one, abs_one, sub_self, mul_zero]
  ring

/-- **Strict excess for non-integer `x ∈ (0, 1)` (Case 1 of periodic rigidity):**
There exists `η₁ > 0` independent of `y : ℝ³` such that
`H0_sec6 a x + ∑'_r J_sec6 a r x * phiShellHalf r y + η₁ ≤ exp(-a x²) W_fcc a y`. -/
private lemma pointwise_aux_10_strict_nonint {a x : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (hx0 : 0 < x) (hx1 : x < 1) :
    ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
      H0_sec6 a x + (∑' r : ℕ, J_sec6 a r x * phiShellHalf r y) + η₁ ≤
        Real.exp (-a * x ^ 2) * W_fcc a y := by
  have hg0 : 0 < gapS a x 0 := gapS_zero_pos ha0 ha13 hx0
  have hgm1 : 0 < gapS a x (-1) := by
    unfold gapS
    simp only [add_neg_cancel, mul_zero, add_zero, abs_neg, abs_one, sub_self, sub_zero, sub_neg_eq_add]
    have h1 : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
      mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
        (R_func_nonneg ha0 (by linarith) x)
    have hcos_gt : -1 < Real.cos (Real.pi * x) := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos
        ⟨by positivity, by nlinarith [Real.pi_pos]⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by nlinarith [Real.pi_pos])
    have h2 : 0 < G_sec6 a x * (Real.cos (Real.pi * x) + 1) :=
      mul_pos (G_sec6_pos ha0 x) (by linarith)
    linarith
  have hgp1 : 0 < gapS a x 1 := by
    unfold gapS
    simp only [abs_one, sub_self, mul_zero, sub_zero]
    have h1 : 0 ≤ (W_minus a / D0_sec6 a) * R_func a x :=
      mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
        (R_func_nonneg ha0 (by linarith) x)
    have htrig : Real.cos (Real.pi * x) - 1 = -2 * Real.sin (Real.pi * x / 2) ^ 2 := by
      have := Real.cos_two_mul (Real.pi * x / 2)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * x / 2)
      rw [show 2 * (Real.pi * x / 2) = Real.pi * x by ring] at this; linarith
    rw [htrig]
    have hcert := (scalar_cert_12 ha0 ha13 hx0).1
    change 2 * G_sec6 a x < U_func a x at hcert
    have hU := small_B3_div_D0_mul_R_ge_U ha0 ha13 hx0
    have hsin_pos : 0 < Real.sin (Real.pi * x / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
    have hsin2 : 0 < Real.sin (Real.pi * x / 2) ^ 2 := sq_pos_of_pos hsin_pos
    have hG0 := G_sec6_pos ha0 x
    nlinarith
  set m := min (gapS a x (-1)) (min (gapS a x 0) (gapS a x 1))
  have hm : 0 < m := lt_min hgm1 (lt_min hg0 hgp1)
  refine ⟨D0_sec6 a * m, mul_pos (D0_sec6_pos a) hm, fun y => ?_⟩
  have hgap := pointwise_gap_ge_D0_mul_gapS ha0 ha13 x y
  have hphi := abs_le.mp (abs_phi_fcc_le_one y)
  have hm_le : m ≤ gapS a x (phi_fcc y) := by
    rcases le_total (phi_fcc y) 0 with ht | ht
    · rw [gapS_eq_convex_neg ht]
      have h1 : m ≤ gapS a x (-1) := min_le_left _ _
      have h2 : m ≤ gapS a x 0 := le_trans (min_le_right _ _) (min_le_left _ _)
      nlinarith [hphi.1]
    · rw [gapS_eq_convex_pos ht]
      have h1 : m ≤ gapS a x 0 := le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 : m ≤ gapS a x 1 := le_trans (min_le_right _ _) (min_le_right _ _)
      nlinarith [hphi.2]
  have hmul := mul_le_mul_of_nonneg_left hm_le (D0_sec6_pos a).le
  linarith

/-- **Strict horizontal excess at `x = 1` (Case 2 of periodic rigidity):**
There exists `c₁ > 0` such that for all `y : ℝ³`:
`H0_sec6 a 1 + ∑'_r J_sec6 a r 1 * phiShellHalf r y + c₁ * (1 + phi_fcc y) ≤ exp(-a) W_fcc a y`. -/
private lemma pointwise_aux_10_strict_at_one {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ y : EuclideanSpace ℝ (Fin 3),
      H0_sec6 a 1 + (∑' r : ℕ, J_sec6 a r 1 * phiShellHalf r y) + c₁ * (1 + phi_fcc y) ≤
        Real.exp (-a * (1 : ℝ) ^ 2) * W_fcc a y := by
  have hg0 : 0 < gapS a 1 0 := gapS_zero_pos ha0 ha13 zero_lt_one
  have hgm1 : 0 ≤ gapS a 1 (-1) := gapS_neg_one_nonneg ha0 ha13 1
  have hgp1 : 0 < gapS a 1 1 := by
    unfold gapS
    simp only [abs_one, sub_self, mul_zero, sub_zero, mul_one, Real.cos_pi]
    have h1 : 0 ≤ (W_minus a / D0_sec6 a) * R_func a 1 :=
      mul_nonneg (div_nonneg (by linarith [W_minus_gt_096 ha0 ha13]) (D0_sec6_pos a).le)
        (R_func_nonneg ha0 (by linarith) 1)
    have hcert := (scalar_cert_12 ha0 ha13 zero_lt_one).1
    change 2 * G_sec6 a 1 < U_func a 1 at hcert
    have hU := small_B3_div_D0_mul_R_ge_U ha0 ha13 zero_lt_one
    rw [mul_one, Real.sin_pi_div_two, one_pow, mul_one] at hU
    have hG0 := G_sec6_pos ha0 1
    linarith
  set m₁ := min (gapS a 1 0) (gapS a 1 1 / 2)
  have hm₁ : 0 < m₁ := lt_min hg0 (by linarith)
  refine ⟨D0_sec6 a * m₁, mul_pos (D0_sec6_pos a) hm₁, fun y => ?_⟩
  have hgap := pointwise_gap_ge_D0_mul_gapS ha0 ha13 1 y
  have hphi := abs_le.mp (abs_phi_fcc_le_one y)
  have hm_le : m₁ * (1 + phi_fcc y) ≤ gapS a 1 (phi_fcc y) := by
    rcases le_total (phi_fcc y) 0 with ht | ht
    · rw [gapS_eq_convex_neg ht]
      have h1 : m₁ ≤ gapS a 1 0 := min_le_left _ _
      nlinarith [hphi.1, hgm1]
    · rw [gapS_eq_convex_pos ht]
      have h1 : m₁ ≤ gapS a 1 0 := min_le_left _ _
      have h2 : 2 * m₁ ≤ gapS a 1 1 := by linarith [min_le_right (gapS a 1 0) (gapS a 1 1 / 2)]
      nlinarith [hphi.2]
  have hmul := mul_le_mul_of_nonneg_left hm_le (D0_sec6_pos a).le
  linarith [show D0_sec6 a * (m₁ * (1 + phi_fcc y)) = (D0_sec6 a * m₁) * (1 + phi_fcc y) by ring]

/-! ### Part 5: Alternating-cube Gram positivity, shift invariance, and `small_periodic_rigidity` -/

/-- Uniform positive lower bound for a strictly positive function on any `Finset` (avoids unfolding). -/
private lemma small_exists_pos_lb_finset {α : Type*} (s : Finset α) (f : α → ℝ)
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

/-- Abstract-Finset helper so `shellHalf 3` is never unfolded during elaboration or kernel checking. -/
private lemma small_one_add_gramHalf_pos_aux (S : FCCStack) (j₀ : ℤ)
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
  rcases hnot with ⟨m₁s, hm₁s, hbad⟩
  let nzPairs := (s.product s).filter (fun p => S.O j₀ (dualHalfVec p.1) ≠ S.O (j₀ + 1) (dualHalfVec p.2))
  obtain ⟨d, hd_pos, hd_le⟩ := small_exists_pos_lb_finset nzPairs
    (fun p => ‖S.O j₀ (dualHalfVec p.1) - S.O (j₀ + 1) (dualHalfVec p.2)‖ ^ 2)
    (fun p hp => sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.mem_filter.mp hp).2)))
  have hrow_gap : ∃ gap : ℝ, 0 < gap ∧ ∀ (δ : ℝ) (hδ : 0 < δ) (c : EuclideanSpace ℝ (Fin 3)),
      -1 + gap - 8 * Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
        ∑ m₂ ∈ s,
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
    by_cases hex : ∃ m₂ ∈ s, S.O j₀ (dualHalfVec m₁s) = S.O (j₀ + 1) (dualHalfVec m₂)
    · rcases hex with ⟨m₂s, hm₂s, hOm⟩
      have hcos_ne : Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (S.b (j₀ + 1) - S.b j₀)) ≠ -1 :=
        hbad m₂s hm₂s hOm
      have hcos_gt : -1 < Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (S.b (j₀ + 1) - S.b j₀)) :=
        lt_of_le_of_ne (Real.neg_one_le_cos _) hcos_ne.symm
      set gap := 1 + Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (S.b (j₀ + 1) - S.b j₀))
      refine ⟨gap, by dsimp [gap]; linarith, fun δ hδ c => ?_⟩
      rw [← Finset.add_sum_erase _ _ hm₂s]
      have hdiag_term :
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂s)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂s)) (c - S.b (j₀ + 1)))) =
          -1 + gap := by
        rw [hOm, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul,
          ← inner_sub_right]
        have hsub : (c - S.b j₀) - (c - S.b (j₀ + 1)) = S.b (j₀ + 1) - S.b j₀ := by abel
        rw [hsub, ← hOm]; dsimp [gap]; ring
      rw [hdiag_term]
      have hoff : -(8 * Real.exp (-(Real.pi ^ 2 / δ) * d)) ≤
          ∑ m₂ ∈ s.erase m₂s,
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        have hterm : ∀ m₂ ∈ s.erase m₂s,
            -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
              Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
                Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
          intro m₂ hm₂
          have hm₂_ne : m₂ ≠ m₂s := (Finset.mem_erase.mp hm₂).1
          have hm₂_mem : m₂ ∈ s := (Finset.mem_erase.mp hm₂).2
          have hne_vec : S.O j₀ (dualHalfVec m₁s) ≠ S.O (j₀ + 1) (dualHalfVec m₂) := by
            intro heq
            have h1 : dualHalfVec m₂s = dualHalfVec m₂ := (S.O (j₀ + 1)).injective (hOm.symm.trans heq)
            apply hm₂_ne; ext i
            have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h1
            simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
            exact (Int.cast_injective (by linarith : (m₂s i : ℝ) = (m₂ i : ℝ))).symm
          have hd_m2 := hd_le (m₁s, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁s, hm₂_mem⟩, hne_vec⟩)
          have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
              Real.exp (-(Real.pi ^ 2 / δ) * d) :=
            Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
          have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                            @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
          nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
        have hsum := Finset.sum_le_sum hterm
        rw [Finset.sum_const, nsmul_eq_mul] at hsum
        have hcard : ((s.erase m₂s).card : ℝ) ≤ 8 := by
          have h1 : (s.erase m₂s).card ≤ s.card := Finset.card_erase_le
          rw [hs_card] at h1; exact_mod_cast h1
        nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * d)]
      linarith
    · push Not at hex
      refine ⟨1, zero_lt_one, fun δ hδ c => ?_⟩
      have hterm : ∀ m₂ ∈ s,
          -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        intro m₂ hm₂
        have hd_m2 := hd_le (m₁s, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁s, hm₂⟩, hex m₂ hm₂⟩)
        have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * d) :=
          Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
        have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁s)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
        nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁s) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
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
    · rcases hex with ⟨m₂s, hm₂s, hOm⟩
      rw [← Finset.add_sum_erase _ _ hm₂s]
      have hmatch : -1 ≤
          Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂s)‖ ^ 2) *
            Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                      @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂s)) (c - S.b (j₀ + 1)))) := by
        rw [hOm, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, one_mul]
        exact Real.neg_one_le_cos _
      have hterm : ∀ m₂ ∈ s.erase m₂s,
          -Real.exp (-(Real.pi ^ 2 / δ) * d) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) *
              Real.cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                        @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1)))) := by
        intro m₂ hm₂
        have hm₂_ne : m₂ ≠ m₂s := (Finset.mem_erase.mp hm₂).1
        have hm₂_mem : m₂ ∈ s := (Finset.mem_erase.mp hm₂).2
        have hne_vec : S.O j₀ (dualHalfVec m₁) ≠ S.O (j₀ + 1) (dualHalfVec m₂) := by
          intro heq
          have h1 : dualHalfVec m₂s = dualHalfVec m₂ := (S.O (j₀ + 1)).injective (hOm.symm.trans heq)
          apply hm₂_ne; ext i
          have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) => v i) h1
          simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
          exact (Int.cast_injective (by linarith : (m₂s i : ℝ) = (m₂ i : ℝ))).symm
        have hd_m2 := hd_le (m₁, m₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm₁, hm₂_mem⟩, hne_vec⟩)
        have hexp : Real.exp (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2) ≤
            Real.exp (-(Real.pi ^ 2 / δ) * d) :=
          Real.exp_le_exp.mpr (by nlinarith [div_pos (sq_pos_of_pos Real.pi_pos) hδ])
        have hcos := Real.neg_one_le_cos (2 * Real.pi * (@inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (c - S.b j₀) -
                                          @inner ℝ _ _ (S.O (j₀ + 1) (dualHalfVec m₂)) (c - S.b (j₀ + 1))))
        nlinarith [Real.exp_nonneg (-(Real.pi ^ 2 / δ) * ‖S.O j₀ (dualHalfVec m₁) - S.O (j₀ + 1) (dualHalfVec m₂)‖ ^ 2)]
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      have hcard : ((s.erase m₂s).card : ℝ) ≤ 8 := by
        have h1 : (s.erase m₂s).card ≤ s.card := Finset.card_erase_le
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
  rw [hs_card, ← Finset.add_sum_erase _ _ hm₁s]
  have hsum_other := Finset.sum_le_sum (s := s.erase m₁s) fun m₁ hm₁ => hother_row m₁ (Finset.mem_erase.mp hm₁).2 δ hδ0 c
  rw [Finset.sum_const, Finset.card_erase_of_mem hm₁s, hs_card, nsmul_eq_mul] at hsum_other
  have hstar := hrow_star δ hδ0 c
  norm_num at hsum_other hstar hexp_le ⊢
  dsimp [ε_e] at hexp_le
  linarith

/-- Private copy (independent of `SteepRange`): if step `(j₀, j₀ + 1)` fails the alternating
cube-shell condition, then `1 + gramHalf S 3 δ c j₀ (j₀ + 1) ≥ η > 0` uniformly in `c` for small `δ`. -/
private lemma small_one_add_gramHalf_pos_of_not_alternating_cube (S : FCCStack) (j₀ : ℤ)
    (hnot : ¬ (∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
      S.O j₀ (dualHalfVec m₁) = S.O (j₀ + 1) (dualHalfVec m₂) ∧
      Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (S.b (j₀ + 1) - S.b j₀)) = -1)) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∀ c : EuclideanSpace ℝ (Fin 3), η ≤ 1 + gramHalf S 3 δ c j₀ (j₀ + 1) := by
  obtain ⟨η, hη, δ₀, hδ₀, h⟩ :=
    small_one_add_gramHalf_pos_aux S j₀ (shellHalf 3) shellHalf_three_card hnot
  refine ⟨η, hη, δ₀, hδ₀, fun δ hδ0 hδlt c => ?_⟩
  rw [gramHalf_eq_sum S 3 hδ0 c j₀ (j₀ + 1)]
  exact h δ hδ0 hδlt c

private lemma small_ortho_preserves_D3_preserves_shellHalf3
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
  have hpair_int : ∀ (i j : Fin 3), i ≠ j →
      (∃ k : ℤ, w i + w j = (k : ℝ)) ∧ (∃ k : ℤ, w i - w j = (k : ℝ)) := by
    intro i j hij
    let vp : Fin 3 → ℤ := fun t => if t = i then 1 else if t = j then 1 else 0
    let vm : Fin 3 → ℤ := fun t => if t = i then 1 else if t = j then -1 else 0
    have hvp : vp ∈ D3 := by
      simp only [D3, Set.mem_ofPred_eq, vp]
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
    have hvm : vm ∈ D3 := by
      simp only [D3, Set.mem_ofPred_eq, vm]
      fin_cases i <;> fin_cases j <;> simp_all <;> decide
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
    have hj : ∃ j : Fin 3, i ≠ j := by
      fin_cases i <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    rcases hj with ⟨j, hij⟩
    rcases hpair_int i j hij with ⟨⟨kp, hkp⟩, ⟨km, hkm⟩⟩
    exact ⟨kp + km, by push_cast; linarith⟩
  choose z hz using h2w_int
  have hz_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 3 := by
    have h4 : (2 * w 0) ^ 2 + (2 * w 1) ^ 2 + (2 * w 2) ^ 2 = 3 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hw_norm
      simp only [Real.norm_eq_abs, sq_abs] at hw_norm; linarith
    have h4z : ((z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 : ℤ) : ℝ) = (3 : ℤ) := by
      push_cast; rw [← hz 0, ← hz 1, ← hz 2]; exact h4
    exact Int.cast_injective h4z
  have hz_odd : ∀ i : Fin 3, z i = 1 ∨ z i = -1 := by
    intro i
    have hsq1 : z i ^ 2 = 1 := by
      have hne0 : ∀ k : Fin 3, z k ^ 2 ≠ 0 := by
        intro k hk
        have hsum2 : ∀ a b : ℤ, a ^ 2 + b ^ 2 ≠ 3 := by
          intro a b hab
          have ha2 : a ^ 2 ≤ 3 := by nlinarith [sq_nonneg b]
          have hb2 : b ^ 2 ≤ 3 := by nlinarith [sq_nonneg a]
          have ha : a = -1 ∨ a = 0 ∨ a = 1 := by
            by_contra h; push Not at h
            have hge2 : 2 ≤ a ∨ a ≤ -2 := by omega
            rcases hge2 with h2 | h2 <;> nlinarith
          have hb : b = -1 ∨ b = 0 ∨ b = 1 := by
            by_contra h; push Not at h
            have hge2 : 2 ≤ b ∨ b ≤ -2 := by omega
            rcases hge2 with h2 | h2 <;> nlinarith
          rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num at hab
        fin_cases k
        · dsimp at hk; exact hsum2 (z 1) (z 2) (by linarith)
        · dsimp at hk; exact hsum2 (z 0) (z 2) (by linarith)
        · dsimp at hk; exact hsum2 (z 0) (z 1) (by linarith)
      have hge1 : ∀ k : Fin 3, 1 ≤ z k ^ 2 := fun k => by
        have := hne0 k; have := sq_nonneg (z k); omega
      fin_cases i <;> dsimp <;> linarith [hge1 0, hge1 1, hge1 2]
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
    have h2 : (2 * (m' i : ℝ) + 1) = (z i : ℝ) := by exact_mod_cast hm'_eq i
    linarith [hz i]

private lemma small_shellWaveHalf_periodic_step (S : FCCStack) (m₀ : ℕ) (v₀ : EuclideanSpace ℝ (Fin 3))
    (hlayer : ∀ j : ℤ, S.layerSet (j + m₀) = (fun x => x + embedLayer v₀ (m₀ : ℝ)) '' S.layerSet j)
    (j : ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    shellWaveHalf S 3 (j + m₀) x = shellWaveHalf S 3 j (x - v₀) := by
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
    exact hi.symm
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
  have hmap : ∀ m ∈ shellHalf 3, ∃ m' ∈ shellHalf 3, S.O (j + m₀) (dualHalfVec m) = S.O j (dualHalfVec m') := by
    intro m hm
    rcases small_ortho_preserves_D3_preserves_shellHalf3 Q hQ_D3 hm with ⟨m', hm', hQm⟩
    refine ⟨m', hm', ?_⟩
    have h1 := congr_arg (S.O j) hQm
    simpa [Q] using h1
  choose σ hσ_mem hσ_eq using hmap
  have hσ_inj : ∀ m₁ (hm₁ : m₁ ∈ shellHalf 3), ∀ m₂ (hm₂ : m₂ ∈ shellHalf 3), σ m₁ hm₁ = σ m₂ hm₂ → m₁ = m₂ := by
    intro m₁ hm₁ m₂ hm₂ heq
    have h1 : S.O (j + m₀) (dualHalfVec m₁) = S.O (j + m₀) (dualHalfVec m₂) := by
      rw [hσ_eq m₁ hm₁, hσ_eq m₂ hm₂, heq]
    have h2 : dualHalfVec m₁ = dualHalfVec m₂ := (S.O (j + m₀)).injective h1
    ext i
    have hi := congr_arg (fun y : EuclideanSpace ℝ (Fin 3) => y i) h2
    simp only [dualHalfVec, WithLp.ofLp_toLp] at hi
    exact Int.cast_injective (by linarith : (m₁ i : ℝ) = (m₂ i : ℝ))
  have hσ_surj : ∀ m' ∈ shellHalf 3, ∃ m, ∃ (hm : m ∈ shellHalf 3), σ m hm = m' := by
    let f : { m // m ∈ shellHalf 3 } → { m // m ∈ shellHalf 3 } := fun x => ⟨σ x.1 x.2, hσ_mem x.1 x.2⟩
    have hfinj : Function.Injective f := fun x y h =>
      Subtype.ext (hσ_inj x.1 x.2 y.1 y.2 (congr_arg Subtype.val h))
    have hfsurj : Function.Surjective f := Finite.injective_iff_surjective.mp hfinj
    intro m' hm'
    rcases hfsurj ⟨m', hm'⟩ with ⟨⟨m, hm⟩, hfm⟩
    exact ⟨m, hm, congr_arg Subtype.val hfm⟩
  unfold shellWaveHalf; congr 1
  refine Finset.sum_bij (fun m hm => σ m hm) (fun m hm => hσ_mem m hm) hσ_inj hσ_surj fun m hm => ?_
  rw [hσ_eq m hm]
  have hinner_diff : @inner ℝ _ _ (S.O j (dualHalfVec (σ m hm))) (x - S.b (j + m₀)) =
      @inner ℝ _ _ (S.O j (dualHalfVec (σ m hm))) ((x - v₀) - S.b j) -
        @inner ℝ _ _ (dualHalfVec (σ m hm)) (toEuclid3 w₀) := by
    have h1 : x - S.b (j + m₀) = ((x - v₀) - S.b j) - S.O j (toEuclid3 w₀) := by rw [← hb_shift]; abel
    rw [h1, inner_sub_right, (S.O j).inner_map_map]
  rw [hinner_diff, mul_sub]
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

private lemma small_gramHalf_periodic_shift (S : FCCStack) (m₀ : ℕ) (v₀ : EuclideanSpace ℝ (Fin 3))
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
      rw [hcast, small_shellWaveHalf_periodic_step S m₀ v₀ hlayer, ih]
      congr 1; push_cast; rw [add_smul, one_smul]; abel
    | pred n ih =>
      intro i x
      have hcast : i + (-(n : ℤ) - 1) * (m₀ : ℤ) + (m₀ : ℤ) = i + (-(n : ℤ)) * (m₀ : ℤ) := by ring
      have hstep2 := small_shellWaveHalf_periodic_step S m₀ v₀ hlayer (i + (-(n : ℤ) - 1) * (m₀ : ℤ)) (x + v₀)
      rw [hcast, add_sub_cancel_right] at hstep2
      rw [← hstep2, ih]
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

private lemma z_periodic_mul (S : FCCStack) {m₀ : ℕ}
    (hz_per : ∀ j : ℤ, S.z (j + m₀) = S.z j + (m₀ : ℝ)) (j k : ℤ) :
    S.z (j + k * m₀) = S.z j + (k : ℝ) * (m₀ : ℝ) := by
  induction k using Int.induction_on generalizing j with
  | zero => simp
  | succ n ih =>
    have hcast : j + ((n : ℤ) + 1) * (m₀ : ℤ) = (j + (n : ℤ) * (m₀ : ℤ)) + (m₀ : ℤ) := by ring
    rw [hcast, hz_per, ih]; push_cast; ring
  | pred n ih =>
    have hcast : (j + (-(n : ℤ) - 1) * (m₀ : ℤ)) + (m₀ : ℤ) = j + (-(n : ℤ)) * (m₀ : ℤ) := by ring
    have hstep := hz_per (j + (-(n : ℤ) - 1) * (m₀ : ℤ))
    rw [hcast, ih] at hstep
    push_cast at hstep ⊢; linarith

private lemma block_congruent_count {m₀ : ℕ} (hm₀ : 0 < m₀) (K : ℕ) (j j₀ : ℤ)
    [DecidablePred (fun q : ℕ => ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ))] :
    K ≤ ((Finset.range (K * m₀)).filter (fun q : ℕ => ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ))).card := by
  classical
  have hm₀z : (0 : ℤ) < (m₀ : ℤ) := by exact_mod_cast hm₀
  let r₀ : ℕ := ((j₀ - j) % (m₀ : ℤ)).toNat
  have hr₀_eq : (r₀ : ℤ) = (j₀ - j) % (m₀ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm₀z.ne')
  have hr₀_lt : r₀ < m₀ := by
    have := Int.emod_lt_of_pos (j₀ - j) hm₀z
    omega
  let f : ℕ → ℕ := fun t => r₀ + t * m₀
  have hfinj : Function.Injective f := by
    intro t₁ t₂ h
    dsimp [f] at h
    exact Nat.eq_of_mul_eq_mul_right hm₀ (by omega)
  have hsub : (Finset.range K).image f ⊆
      (Finset.range (K * m₀)).filter (fun q : ℕ => ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, (t : ℤ) - (j₀ - j) / (m₀ : ℤ), ?_⟩
    · have h1 : (t + 1) * m₀ ≤ K * m₀ := Nat.mul_le_mul_right m₀ (by omega)
      dsimp [f]; linarith [show (t + 1) * m₀ = m₀ + t * m₀ by ring]
    · have hdiv := Int.emod_add_mul_ediv (j₀ - j) (m₀ : ℤ)
      dsimp [f]; push_cast
      rw [hr₀_eq, sub_mul, mul_comm ((j₀ - j) / (m₀ : ℤ)) (m₀ : ℤ)]
      linarith
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_image_of_injective _ hfinj, Finset.card_range] at hcard

/-- Shared periodic-rigidity finisher: converts any uniform per-period block excess `K * γ_ex`
(for `M = K * m₀ + 1`) into a strictly positive energy excess `η > 0` for all large `T`. -/
private lemma periodic_block_excess_implies_rigidity (S : FCCStack) {a : ℝ}
    (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    {m₀ : ℕ} (hm₀ : 0 < m₀)
    (hz_per : ∀ j : ℤ, S.z (j + m₀) = S.z j + (m₀ : ℝ))
    {C_per γ_ex : ℝ} (hC_per : 0 < C_per) (hγ_ex : 0 < γ_ex)
    (hblock : ∀ (K : ℕ), 1 ≤ K → ∀ (ε_blk : ℝ), 0 < ε_blk →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ < δ₀ →
        ∀ (j : ℤ) (c : EuclideanSpace ℝ (Fin 3)),
          let M := K * m₀ + 1
          normA a *
            (((M : ℝ) ^ 2 / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 +
              (M : ℝ) * D_star_sec6 a - C_per + (K : ℝ) * γ_ex) - ε_blk ≤
          blockSmoothedEnergy S a M δ c j) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop, d4GaussianEnergy a + η ≤ orderedGaussianEnergy S a T := by
  set Na := normA a
  have hNa : 0 < Na := normA_pos ha0
  set H0v := H0_sec6_hat a 0
  have hH0v : 0 ≤ H0v := H0_sec6_hat_nonneg ha0 ha13 0
  set η₀ : ℝ := Na * γ_ex / (2 * (m₀ : ℝ))
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hη₀ : 0 < η₀ := by positivity
  -- Choose `K ≥ 1` large enough that `H0` and `C_per` losses are `≤ η₀ / 8` each
  set K : ℕ := max 1 (max (⌈8 * Na * C_per / η₀⌉₊ + 1) (⌈(8 * Na * H0v / η₀) ^ 2⌉₊ + 1))
  have hK1 : 1 ≤ K := le_max_left _ _
  set M : ℕ := K * m₀ + 1
  have hM2 : 2 ≤ M := by
    have : 1 ≤ K * m₀ := Nat.mul_pos (by omega) hm₀
    omega
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
  have hKM : (K : ℝ) ≤ (M : ℝ) := by
    have : K ≤ K * m₀ := Nat.le_mul_of_pos_right K hm₀
    exact_mod_cast (by omega : K ≤ M)
  have hM_le : (M : ℝ) ≤ 2 * (K : ℝ) * (m₀ : ℝ) := by
    have h1 : 1 ≤ K * m₀ := Nat.mul_pos (by omega) hm₀
    have h2 : M ≤ 2 * (K * m₀) := by omega
    have h3 : (M : ℝ) ≤ ((2 * (K * m₀) : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have hex_per_layer : η₀ ≤ Na * ((K : ℝ) * γ_ex) / (M : ℝ) := by
    dsimp [η₀]
    rw [div_le_div_iff₀ (by positivity) hMpos]
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    nlinarith [mul_pos hNa hγ_ex]
  have hCper_small : Na * C_per / (M : ℝ) ≤ η₀ / 8 := by
    have h1 : 8 * Na * C_per / η₀ ≤ (M : ℝ) := by
      have hc := Nat.le_ceil (8 * Na * C_per / η₀)
      have hle : ⌈8 * Na * C_per / η₀⌉₊ + 1 ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
      have : (⌈8 * Na * C_per / η₀⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith
    rw [div_le_iff₀ hMpos]; have := (div_le_iff₀ hη₀).mp h1; linarith
  have hH0_small : Na * H0v / Real.sqrt (M : ℝ) ≤ η₀ / 8 := by
    have h1 : (8 * Na * H0v / η₀) ^ 2 ≤ (M : ℝ) := by
      have hc := Nat.le_ceil ((8 * Na * H0v / η₀) ^ 2)
      have hle : ⌈(8 * Na * H0v / η₀) ^ 2⌉₊ + 1 ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
      have : (⌈(8 * Na * H0v / η₀) ^ 2⌉₊ : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle
      linarith
    have h2 : 8 * Na * H0v / η₀ ≤ Real.sqrt (M : ℝ) := by
      rw [Real.le_sqrt (by positivity) hMpos.le]; exact h1
    rw [div_le_iff₀ hsqrt_pos]; have := (div_le_iff₀ hη₀).mp h2; linarith
  -- Choose `H = M + 1`, `ε_blk = η₀ / 8`, `δ`, `ρ`
  set H : ℝ := (M : ℝ) + 1
  have hH_pos : 0 < H := by positivity
  set ε_blk : ℝ := η₀ / 8
  have hε_blk : 0 < ε_blk := by positivity
  obtain ⟨δ₀, hδ₀, hblk⟩ := hblock K hK1 ε_blk hε_blk
  set δ : ℝ := δ₀ / 2
  have hδ : 0 < δ := by positivity
  have hδ_lt : δ < δ₀ := by dsimp [δ]; linarith
  obtain ⟨ρ₀, hρ₀⟩ := Metric.tendsto_atTop.mp (blockTailErr_tendsto_zero ha0 hδ)
    (η₀ / (8 * (M : ℝ))) (by positivity)
  set ρ : ℝ := max 1 ρ₀
  have hρ : 0 < ρ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have htail_small : (M : ℝ) * blockTailErr a δ ρ ≤ η₀ / 8 := by
    have hdist := hρ₀ ρ (le_max_right _ _)
    rw [Real.dist_eq, sub_zero] at hdist
    have hle : blockTailErr a δ ρ ≤ η₀ / (8 * (M : ℝ)) := (le_abs_self _).trans hdist.le
    have hmul := mul_le_mul_of_nonneg_left hle hMpos.le
    have hcalc : (M : ℝ) * (η₀ / (8 * (M : ℝ))) = η₀ / 8 := by field_simp [hMpos.ne']
    linarith
  -- Constant per-block lower bound `Φ₀`
  set Φ₀ : ℝ := Na * (((M : ℝ) ^ 2 / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0v +
      (M : ℝ) * D_star_sec6 a - C_per + (K : ℝ) * γ_ex) - ε_blk
  have hΦ₀_div : 1 + d4GaussianEnergy a + η₀ / 2 ≤
      (Φ₀ - (M : ℝ) ^ 2 * blockTailErr a δ ρ) / (M : ℝ) := by
    have hrew : (Φ₀ - (M : ℝ) ^ 2 * blockTailErr a δ ρ) / (M : ℝ) =
        Na * (((M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0v + D_star_sec6 a) -
        Na * C_per / (M : ℝ) + Na * ((K : ℝ) * γ_ex) / (M : ℝ) -
        ε_blk / (M : ℝ) - (M : ℝ) * blockTailErr a δ ρ := by
      dsimp [Φ₀]; field_simp [hMpos.ne']
    rw [hrew, one_add_d4GaussianEnergy_eq_sec6 ha0 ha13]
    have hM_ratio : 1 - 1 / Real.sqrt (M : ℝ) ≤ (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) := by
      have h1' : Real.sqrt (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) ≤ 1 / Real.sqrt (M : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hsqrt_pos, one_mul, Real.mul_self_sqrt hMpos.le]; linarith
      have h2' : (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) =
          1 - Real.sqrt (M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ)) := by
        field_simp [(by positivity : (M : ℝ) + Real.sqrt (M : ℝ) ≠ 0)]; ring
      linarith
    have hH0_term : Na * H0v - η₀ / 8 ≤ Na * (((M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0v) := by
      have h1 := mul_le_mul_of_nonneg_left hM_ratio (by positivity : 0 ≤ Na * H0v)
      have h2 : Na * H0v * (1 - 1 / Real.sqrt (M : ℝ)) = Na * H0v - Na * H0v / Real.sqrt (M : ℝ) := by ring
      have h3 : Na * H0v * ((M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ))) =
          Na * (((M : ℝ) / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0v) := by ring
      dsimp [ε_blk] at hH0_small
      linarith
    have hε_small : ε_blk / (M : ℝ) ≤ η₀ / 8 := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      exact (div_le_self hε_blk.le h1).trans (le_refl _)
    change Na * (H0v + D_star_sec6 a) + η₀ / 2 ≤ _
    dsimp [ε_blk] at hCper_small
    linarith [hH0_term, hCper_small, hex_per_layer, hε_small, htail_small]
  -- Every layer `j` has `S.z (j + M - 1) - S.z j = K * m₀ ≤ H`!
  have hall_good : ∀ j : ℤ, S.z (j + M - 1) - S.z j ≤ H := by
    intro j
    have hidx : j + (M : ℤ) - 1 = j + (K : ℤ) * (m₀ : ℤ) := by dsimp [M]; push_cast; ring
    rw [hidx, z_periodic_mul S hz_per j (K : ℤ)]
    have hKm : ((K : ℤ) : ℝ) * (m₀ : ℝ) = (M : ℝ) - 1 := by dsimp [M]; push_cast; ring
    dsimp [H]; linarith
  -- Asymptotic ratio `W_A(T) / r(T) → 1`!
  set c_shift : ℝ := 2 * ρ + H
  have hWA_lim := (sum_sliceVol_tendsto S).comp (tendsto_sub_const_atTop c_shift)
  have hr_lim := ballPoints_ratio_tendsto S c_shift
  have hratio_lim : Tendsto (fun T : ℝ =>
      ((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
        ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) /
      ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)))
      atTop (nhds 1) := by
    have h := hWA_lim.div hr_lim one_ne_zero
    rwa [div_one] at h
  set target_plus := 1 + d4GaussianEnergy a + η₀ / 2
  have htp_pos : 0 < target_plus := by dsimp [target_plus]; linarith [d4GaussianEnergy_nonneg a]
  have hprod_lim : Tendsto (fun T : ℝ =>
      (((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) /
        ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4))) * target_plus)
      atTop (nhds target_plus) := by
    simpa using hratio_lim.mul_const target_plus
  refine ⟨η₀ / 4, by positivity, ?_⟩
  have hev_T : ∀ᶠ T : ℝ in atTop, 2 * ρ + H + 1 < T := eventually_gt_atTop _
  have hev_r : ∀ᶠ T : ℝ in atTop,
      (1 / 2 : ℝ) < (2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4) :=
    hr_lim.eventually (Ioi_mem_nhds (by norm_num))
  have hev_prod : ∀ᶠ T : ℝ in atTop,
      1 + d4GaussianEnergy a + η₀ / 4 ≤
      (((∑ j ∈ (S.activeLayers_finite (T - c_shift)).toFinset, sliceVol (T - c_shift) (S.z j)) /
          ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4)) /
        ((2 * ((S.ballPoints T).ncard : ℝ)) / ((Real.pi ^ 2 / 2) * (T - c_shift) ^ 4))) * target_plus :=
    hprod_lim.eventually (Ici_mem_nhds (by dsimp [target_plus]; linarith))
  filter_upwards [hev_T, hev_r, hev_prod] with T hT hr_pos hprod_ge
  set T₀ : ℝ := T - 2 * ρ - H
  have hT₀_eq : T₀ = T - c_shift := by dsimp [T₀, c_shift]; ring
  have hT₀_pos : 0 < T₀ := by dsimp [T₀]; linarith
  set V_tot : ℝ := (Real.pi ^ 2 / 2) * T₀ ^ 4
  have hV_pos : 0 < V_tot := by dsimp [V_tot]; positivity
  rw [← hT₀_eq] at hr_pos hprod_ge
  have hcard_pos : 0 < (S.ballPoints T).ncard := by
    have h1 : 0 < 2 * ((S.ballPoints T).ncard : ℝ) := by
      have := (lt_div_iff₀ hV_pos).mp hr_pos; linarith
    exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < ((S.ballPoints T).ncard : ℝ))
  have hbridge := block_bridge_lower_bound S ha0 (by omega : 0 < M) hH_pos hδ hρ hT hcard_pos
    (fun _ => Φ₀) (fun j _ c _ => hblk δ hδ hδ_lt j c)
  dsimp only at hbridge
  set A := (S.activeLayers_finite T₀).toFinset
  have hG_eq : A.filter (fun j => S.z (j + M - 1) - S.z j ≤ H) = A :=
    Finset.filter_true_of_mem fun j _ => hall_good j
  rw [hG_eq, ← Finset.sum_mul] at hbridge
  have hrew : ((∑ j ∈ A, sliceVol T₀ (S.z j)) * (Φ₀ - (M : ℝ) ^ 2 * blockTailErr a δ ρ)) /
      (2 * (M : ℝ) * ((S.ballPoints T).ncard : ℝ)) =
      (((∑ j ∈ A, sliceVol T₀ (S.z j)) / V_tot) / ((2 * ((S.ballPoints T).ncard : ℝ)) / V_tot)) *
      ((Φ₀ - (M : ℝ) ^ 2 * blockTailErr a δ ρ) / (M : ℝ)) := by
    have hcard_ne : ((S.ballPoints T).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    field_simp [hMpos.ne', hV_pos.ne', hcard_ne]
  rw [hrew] at hbridge
  have hratio_nn : 0 ≤ ((∑ j ∈ A, sliceVol T₀ (S.z j)) / V_tot) /
      ((2 * ((S.ballPoints T).ncard : ℝ)) / V_tot) :=
    div_nonneg (div_nonneg (Finset.sum_nonneg fun j _ => sliceVol_nonneg T₀ (S.z j)) hV_pos.le)
      (by linarith)
  have hmono := mul_le_mul_of_nonneg_left hΦ₀_div hratio_nn
  linarith

/-- **Section 6.4 Periodic Rigidity (`0 < a ≤ 1.3`):**
If `S` is a full-rank periodic `FCCStack` that is NOT a rigid copy of `D₄`, then
there exists `η > 0` such that `orderedGaussianEnergy S a T ≥ d4GaussianEnergy a + η`
for all sufficiently large `T`. -/
theorem small_periodic_rigidity (S : FCCStack) {a : ℝ} (ha0 : 0 < a) (ha13 : a ≤ 13 / 10)
    (hper : IsFullRankPeriodic S.points) (hnot : ¬ IsRigidCopyOfD4 S.points) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ T : ℝ in atTop, d4GaussianEnergy a + η ≤ orderedGaussianEnergy S a T := by
  obtain ⟨m₀, v₀, hm₀_pos, hz_per, hlayer_per⟩ := fullRankPeriodic_vertical_period S hper
  obtain ⟨C_per, hC_per, hH0⟩ := H0_sec6_block_lower_bound ha0 ha13
  by_cases hz_unit : ∀ j : ℤ, S.z (j + 1) - S.z j = 1
  · -- **Case 2:** All vertical gaps equal `1`; cube-shell alignment fails at some `j₀`!
    have hnot_cube : ¬ (∀ j : ℤ, ∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
        S.O j (dualHalfVec m₁) = S.O (j + 1) (dualHalfVec m₂) ∧
        Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j (dualHalfVec m₁)) (S.b (j + 1) - S.b j)) = -1) :=
      fun hcube => hnot (isRigidCopyOfD4_of_alternating_cube S hz_unit hcube)
    push Not at hnot_cube
    rcases hnot_cube with ⟨j₀, hj₀_bad⟩
    have hj₀_not : ¬ (∀ m₁ ∈ shellHalf 3, ∃ m₂ ∈ shellHalf 3,
        S.O j₀ (dualHalfVec m₁) = S.O (j₀ + 1) (dualHalfVec m₂) ∧
        Real.cos (2 * Real.pi * @inner ℝ _ _ (S.O j₀ (dualHalfVec m₁)) (S.b (j₀ + 1) - S.b j₀)) = -1) := by
      intro h; rcases hj₀_bad with ⟨m₁, hm₁, hbad⟩
      rcases h m₁ hm₁ with ⟨m₂, hm₂, hOm, hcos⟩
      exact hbad m₂ hm₂ hOm hcos
    obtain ⟨η_cube, hη_cube, δ_cube, hδ_cube, hgram_pos⟩ :=
      small_one_add_gramHalf_pos_of_not_alternating_cube S j₀ hj₀_not
    obtain ⟨c₁, hc₁, hpt_one⟩ := pointwise_aux_10_strict_at_one ha0 ha13
    refine periodic_block_excess_implies_rigidity S ha0 ha13 hm₀_pos hz_per hC_per
      (mul_pos hc₁ hη_cube) fun K hK1 ε_blk hε_blk => ?_
    set M : ℕ := K * m₀ + 1
    have hM1 : 1 ≤ M := by omega
    obtain ⟨δ_blk, hδ_blk, hblk⟩ := small_block_pointwise ha0 ha13 C_per hH0 hM1 hc₁.le hε_blk
    refine ⟨min δ_blk δ_cube, lt_min hδ_blk hδ_cube, fun δ hδ0 hδlt j c => ?_⟩
    classical
    have hδ_b : δ < δ_blk := lt_of_lt_of_le hδlt (min_le_left _ _)
    have hδ_c : δ < δ_cube := lt_of_lt_of_le hδlt (min_le_right _ _)
    let exF : ℕ → ℕ → ℝ := fun p q =>
      if p = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ) then c₁ else 0
    have hex_bd : ∀ p < M, ∀ q < M, |exF p q| ≤ c₁ ∧ |exF p q| ≤ c₁ := fun p _ q _ => by
      have hle : |exF p q| ≤ c₁ := by dsimp [exF]; split_ifs <;> simp [abs_of_pos hc₁, hc₁.le]
      exact ⟨hle, hle⟩
    have hex_pt : ∀ p < M, ∀ q < M, p ≠ q → ∀ y : EuclideanSpace ℝ (Fin 3),
        H0_sec6 a (S.z (j + p) - S.z (j + q)) +
          (∑' r : ℕ, J_sec6 a r (S.z (j + p) - S.z (j + q)) * phiShellHalf r y) +
          exF p q + exF p q * phi_fcc y ≤
        Real.exp (-a * (S.z (j + p) - S.z (j + q)) ^ 2) * W_fcc a y := by
      intro p _ q _ _ y
      by_cases hcond : p = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ)
      · dsimp only [exF]; rw [if_pos hcond]
        have hgap : S.z (j + p) - S.z (j + q) = 1 := by
          rw [hcond.1]; push_cast; rw [← add_assoc]; exact hz_unit (j + q)
        rw [hgap]
        linarith [hpt_one y]
      · dsimp only [exF]; rw [if_neg hcond, zero_mul, add_zero, add_zero]
        exact pointwise_aux_10 ha0 ha13 (S.z (j + p) - S.z (j + q)) y
    have hmain := hblk δ hδ0 hδ_b S j c exF exF hex_bd hex_pt
    -- Bound the `H0` denominator: `S.z (j + M - 1) - S.z j = M - 1 ≤ M`
    have hspan_le : S.z (j + M - 1) - S.z j ≤ (M : ℝ) := by
      have hidx : j + (M : ℤ) - 1 = j + (K : ℤ) * (m₀ : ℤ) := by dsimp [M]; push_cast; ring
      rw [hidx, z_periodic_mul S hz_per j (K : ℤ)]
      have : ((K : ℤ) : ℝ) * (m₀ : ℝ) = (M : ℝ) - 1 := by dsimp [M]; push_cast; ring
      linarith
    have hH0_mono : ((M : ℝ) ^ 2 / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 ≤
        ((M : ℝ) ^ 2 / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 := by
      apply mul_le_mul_of_nonneg_right _ (H0_sec6_hat_nonneg ha0 ha13 0)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ) := by
        have h1 : 0 ≤ S.z (j + M - 1) - S.z j := sub_nonneg.mpr (S.z_strictMono.monotone (by omega))
        have h2 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
        linarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    -- Bound the extra double sum below by `K * (c₁ * η_cube)`!
    have hex_sum : (K : ℝ) * (c₁ * η_cube) ≤
        ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          (if p = q then 0 else exF p q + exF p q * gramHalf S 3 δ c (j + p) (j + q)) := by
      rw [Finset.sum_comm]
      let S_hit := (Finset.range (K * m₀)).filter (fun q : ℕ => ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ))
      have hterm_nn : ∀ q ∈ Finset.range M,
          (if q ∈ S_hit then c₁ * η_cube else 0) ≤
          ∑ p ∈ Finset.range M,
            (if p = q then 0 else exF p q + exF p q * gramHalf S 3 δ c (j + p) (j + q)) := by
        intro q hq
        have hall_nn : ∀ p ∈ Finset.range M,
            0 ≤ (if p = q then 0 else exF p q + exF p q * gramHalf S 3 δ c (j + p) (j + q)) := by
          intro p _
          by_cases hpq : p = q
          · simp [hpq]
          · rw [if_neg hpq]
            by_cases hcond : p = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ)
            · dsimp only [exF]; rw [if_pos hcond]
              rcases hcond with ⟨rfl, k, hk⟩
              have hsym := gramHalf_symm S 3 δ c (j + ((q + 1 : ℕ) : ℤ)) (j + (q : ℤ))
              have hidx : j + ((q + 1 : ℕ) : ℤ) = j + (q : ℤ) + 1 := by push_cast; ring
              rw [hsym, hidx, hk, small_gramHalf_periodic_shift S m₀ v₀ hlayer_per]
              have hg := hgram_pos δ hδ0 hδ_c (c - (k : ℝ) • v₀)
              nlinarith
            · dsimp only [exF]; rw [if_neg hcond]; norm_num
        by_cases hq_hit : q ∈ S_hit
        · rw [if_pos hq_hit]
          have hq_lt : q < K * m₀ := Finset.mem_range.mp (Finset.mem_filter.mp hq_hit).1
          have hq_ex : ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ) := (Finset.mem_filter.mp hq_hit).2
          have hp_mem : q + 1 ∈ Finset.range M := Finset.mem_range.mpr (by dsimp [M]; omega)
          have hsingle := Finset.single_le_sum (f := fun p =>
            if p = q then 0 else exF p q + exF p q * gramHalf S 3 δ c (j + p) (j + q))
            hall_nn hp_mem
          have hne : q + 1 ≠ q := by omega
          rw [if_neg hne] at hsingle
          have hcond : q + 1 = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₀ + k * (m₀ : ℤ) := ⟨rfl, hq_ex⟩
          have hval : exF (q + 1) q = c₁ := by dsimp only [exF]; rw [if_pos hcond]
          rw [hval] at hsingle
          rcases hq_ex with ⟨k, hk⟩
          have hterm_ge : c₁ * η_cube ≤ c₁ + c₁ * gramHalf S 3 δ c (j + ((q + 1 : ℕ) : ℤ)) (j + (q : ℤ)) := by
            have hsym := gramHalf_symm S 3 δ c (j + ((q + 1 : ℕ) : ℤ)) (j + (q : ℤ))
            have hidx : j + ((q + 1 : ℕ) : ℤ) = j + (q : ℤ) + 1 := by push_cast; ring
            rw [hsym, hidx, hk, small_gramHalf_periodic_shift S m₀ v₀ hlayer_per]
            have hg := hgram_pos δ hδ0 hδ_c (c - (k : ℝ) • v₀)
            nlinarith
          exact hterm_ge.trans hsingle
        · rw [if_neg hq_hit]; exact Finset.sum_nonneg hall_nn
      have hsub : S_hit ⊆ Finset.range M := fun q hq =>
        Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1; dsimp [M]; omega)
      calc (K : ℝ) * (c₁ * η_cube)
          ≤ (S_hit.card : ℝ) * (c₁ * η_cube) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast block_congruent_count hm₀_pos K j j₀) (by positivity)
        _ = ∑ _q ∈ S_hit, (c₁ * η_cube) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ q ∈ Finset.range M, (if q ∈ S_hit then c₁ * η_cube else 0) := by
            rw [← Finset.sum_subset hsub (fun q _ hq => by simp [hq])]
            exact Finset.sum_congr rfl fun q hq => by simp [hq]
        _ ≤ _ := Finset.sum_le_sum hterm_nn
    have hNa := normA_pos ha0
    nlinarith [hmain, hH0_mono, hex_sum]
  · -- **Case 1:** Some vertical gap `≠ 1` ⇒ some `j₁` has `0 < S.z (j₁ + 1) - S.z j₁ < 1`!
    have hex_lt1 : ∃ j₁ : ℤ, 0 < S.z (j₁ + 1) - S.z j₁ ∧ S.z (j₁ + 1) - S.z j₁ < 1 := by
      by_contra hall
      push Not at hall
      have hge1 : ∀ k ∈ Finset.range m₀, (1 : ℝ) ≤ S.z ((k : ℤ) + 1) - S.z (k : ℤ) := fun k _ =>
        hall (k : ℤ) (sub_pos.mpr (S.z_strictMono (by omega)))
      have hsum_eq : ∑ k ∈ Finset.range m₀, (S.z ((k : ℤ) + 1) - S.z (k : ℤ)) = (m₀ : ℝ) := by
        have ht := Finset.sum_range_sub (fun k : ℕ => S.z (k : ℤ)) m₀
        have hcongr : ∑ k ∈ Finset.range m₀, (S.z ((k : ℤ) + 1) - S.z (k : ℤ)) =
            ∑ k ∈ Finset.range m₀, (S.z ((k + 1 : ℕ) : ℤ) - S.z (k : ℤ)) :=
          Finset.sum_congr rfl fun k _ => by push_cast; rfl
        rw [hcongr, ht, Nat.cast_zero]
        have h0 := hz_per 0
        rw [zero_add] at h0; linarith
      have heq1_range : ∀ k ∈ Finset.range m₀, S.z ((k : ℤ) + 1) - S.z (k : ℤ) = 1 := by
        have hsum1 : ∑ _k ∈ Finset.range m₀, (1 : ℝ) = (m₀ : ℝ) := by simp
        have hdiff0 : ∑ k ∈ Finset.range m₀, ((S.z ((k : ℤ) + 1) - S.z (k : ℤ)) - 1) = 0 := by
          rw [Finset.sum_sub_distrib, hsum_eq, hsum1, sub_self]
        intro k hk
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.mpr (hge1 i hi)).mp hdiff0 k hk
        linarith
      apply hz_unit
      intro j
      have hm₀z : (0 : ℤ) < (m₀ : ℤ) := by exact_mod_cast hm₀_pos
      let r : ℕ := (j % (m₀ : ℤ)).toNat
      have hr_eq : (r : ℤ) = j % (m₀ : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hm₀z.ne')
      have hr_lt : r < m₀ := by have := Int.emod_lt_of_pos j hm₀z; omega
      let q : ℤ := j / (m₀ : ℤ)
      have hj_eq : j = (r : ℤ) + q * (m₀ : ℤ) := by
        have hdiv := Int.emod_add_mul_ediv j (m₀ : ℤ)
        dsimp [q]; rw [hr_eq, mul_comm (j / (m₀ : ℤ)) (m₀ : ℤ)]; linarith
      have hj1_eq : j + 1 = ((r : ℤ) + 1) + q * (m₀ : ℤ) := by linarith
      rw [hj1_eq, hj_eq, z_periodic_mul S hz_per ((r : ℤ) + 1) q, z_periodic_mul S hz_per (r : ℤ) q]
      linarith [heq1_range r (Finset.mem_range.mpr hr_lt)]
    rcases hex_lt1 with ⟨j₁, hx₁_pos, hx₁_lt1⟩
    set x₁ := S.z (j₁ + 1) - S.z j₁
    obtain ⟨η₁, hη₁, hpt_nonint⟩ := pointwise_aux_10_strict_nonint ha0 ha13 hx₁_pos hx₁_lt1
    refine periodic_block_excess_implies_rigidity S ha0 ha13 hm₀_pos hz_per hC_per hη₁
      fun K hK1 ε_blk hε_blk => ?_
    set M : ℕ := K * m₀ + 1
    have hM1 : 1 ≤ M := by omega
    obtain ⟨δ_blk, hδ_blk, hblk⟩ := small_block_pointwise ha0 ha13 C_per hH0 hM1 hη₁.le hε_blk
    refine ⟨δ_blk, hδ_blk, fun δ hδ0 hδlt j c => ?_⟩
    classical
    let exC : ℕ → ℕ → ℝ := fun p q =>
      if p = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₁ + k * (m₀ : ℤ) then η₁ else 0
    have hex_bd : ∀ p < M, ∀ q < M, |exC p q| ≤ η₁ ∧ |(0 : ℝ)| ≤ η₁ := fun p _ q _ => by
      refine ⟨?_, by simp [hη₁.le]⟩
      dsimp [exC]; split_ifs <;> simp [abs_of_pos hη₁, hη₁.le]
    have hex_pt : ∀ p < M, ∀ q < M, p ≠ q → ∀ y : EuclideanSpace ℝ (Fin 3),
        H0_sec6 a (S.z (j + p) - S.z (j + q)) +
          (∑' r : ℕ, J_sec6 a r (S.z (j + p) - S.z (j + q)) * phiShellHalf r y) +
          exC p q + (0 : ℝ) * phi_fcc y ≤
        Real.exp (-a * (S.z (j + p) - S.z (j + q)) ^ 2) * W_fcc a y := by
      intro p _ q _ _ y
      rw [zero_mul, add_zero]
      by_cases hcond : p = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₁ + k * (m₀ : ℤ)
      · dsimp only [exC]; rw [if_pos hcond]
        rcases hcond with ⟨rfl, k, hk⟩
        have hgap : S.z (j + ((q + 1 : ℕ) : ℤ)) - S.z (j + (q : ℤ)) = x₁ := by
          have h1 : j + ((q + 1 : ℕ) : ℤ) = (j₁ + 1) + k * (m₀ : ℤ) := by push_cast; linarith
          rw [h1, hk, z_periodic_mul S hz_per (j₁ + 1) k, z_periodic_mul S hz_per j₁ k]
          dsimp [x₁]; ring
        rw [hgap]
        exact hpt_nonint y
      · dsimp only [exC]; rw [if_neg hcond, add_zero]
        exact pointwise_aux_10 ha0 ha13 (S.z (j + p) - S.z (j + q)) y
    have hmain := hblk δ hδ0 hδlt S j c exC (fun _ _ => 0) hex_bd hex_pt
    have hspan_le : S.z (j + M - 1) - S.z j ≤ (M : ℝ) := by
      have hidx : j + (M : ℤ) - 1 = j + (K : ℤ) * (m₀ : ℤ) := by dsimp [M]; push_cast; ring
      rw [hidx, z_periodic_mul S hz_per j (K : ℤ)]
      have : ((K : ℤ) : ℝ) * (m₀ : ℝ) = (M : ℝ) - 1 := by dsimp [M]; push_cast; ring
      linarith
    have hH0_mono : ((M : ℝ) ^ 2 / ((M : ℝ) + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 ≤
        ((M : ℝ) ^ 2 / (S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ))) * H0_sec6_hat a 0 := by
      apply mul_le_mul_of_nonneg_right _ (H0_sec6_hat_nonneg ha0 ha13 0)
      have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hden_pos : 0 < S.z (j + M - 1) - S.z j + Real.sqrt (M : ℝ) := by
        have h1 : 0 ≤ S.z (j + M - 1) - S.z j := sub_nonneg.mpr (S.z_strictMono.monotone (by omega))
        have h2 : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hMpos
        linarith
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    have hex_sum : (K : ℝ) * η₁ ≤
        ∑ p ∈ Finset.range M, ∑ q ∈ Finset.range M,
          (if p = q then 0 else exC p q + (0 : ℝ) * gramHalf S 3 δ c (j + p) (j + q)) := by
      simp only [zero_mul, add_zero]
      rw [Finset.sum_comm]
      let S_hit := (Finset.range (K * m₀)).filter (fun q : ℕ => ∃ k : ℤ, j + (q : ℤ) = j₁ + k * (m₀ : ℤ))
      have hterm_nn : ∀ q ∈ Finset.range M,
          (if q ∈ S_hit then η₁ else 0) ≤
          ∑ p ∈ Finset.range M, (if p = q then 0 else exC p q) := by
        intro q _
        have hall_nn : ∀ p ∈ Finset.range M, 0 ≤ (if p = q then 0 else exC p q) := by
          intro p _; dsimp [exC]; split_ifs <;> linarith
        by_cases hq_hit : q ∈ S_hit
        · rw [if_pos hq_hit]
          have hq_lt : q < K * m₀ := Finset.mem_range.mp (Finset.mem_filter.mp hq_hit).1
          have hq_ex : ∃ k : ℤ, j + (q : ℤ) = j₁ + k * (m₀ : ℤ) := (Finset.mem_filter.mp hq_hit).2
          have hp_mem : q + 1 ∈ Finset.range M := Finset.mem_range.mpr (by dsimp [M]; omega)
          have hsingle := Finset.single_le_sum (f := fun p => if p = q then 0 else exC p q) hall_nn hp_mem
          have hne : q + 1 ≠ q := by omega
          rw [if_neg hne] at hsingle
          have hcond : q + 1 = q + 1 ∧ ∃ k : ℤ, j + (q : ℤ) = j₁ + k * (m₀ : ℤ) := ⟨rfl, hq_ex⟩
          dsimp only [exC] at hsingle; rw [if_pos hcond] at hsingle
          exact hsingle
        · rw [if_neg hq_hit]; exact Finset.sum_nonneg hall_nn
      have hsub : S_hit ⊆ Finset.range M := fun q hq =>
        Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1; dsimp [M]; omega)
      calc (K : ℝ) * η₁
          ≤ (S_hit.card : ℝ) * η₁ :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast block_congruent_count hm₀_pos K j j₁) hη₁.le
        _ = ∑ _q ∈ S_hit, η₁ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ q ∈ Finset.range M, (if q ∈ S_hit then η₁ else 0) := by
            rw [← Finset.sum_subset hsub (fun q _ hq => by simp [hq])]
            exact Finset.sum_congr rfl fun q hq => by simp [hq]
        _ ≤ _ := Finset.sum_le_sum hterm_nn
    have hNa := normA_pos ha0
    nlinarith [hmain, hH0_mono, hex_sum]

end D4LayerOptimality

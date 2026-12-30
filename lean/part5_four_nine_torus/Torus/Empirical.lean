-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Rigidity
public import Torus.Witness

/-! Uniform laws and list energy with repeated occurrences. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Weights
open scoped ENNReal Real

def empirical (x : Fin 9 → Point) : Measure Point :=
  ∑ i, (1/9 : ℝ≥0∞) • Measure.dirac (x i)

instance empirical_probability (x : Fin 9 → Point) : IsProbabilityMeasure (empirical x) where
  measure_univ := by
    simp [empirical, ENNReal.mul_inv_cancel]

theorem empirical_integral (x : Fin 9 → Point) (f : Point → ℝ) :
    (∫ a, f a ∂empirical x) = ∑ i, 1/9 * f (x i) := by
  unfold empirical
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by finiteness)

theorem empirical_collision (x : Fin 9 → Point) : 1/9 ≤ collision (empirical x) := by
  classical
  rw [collision_eq_integral, empirical_integral]
  have he (p : Point) : (empirical x).real {p} =
      ∑ j, 1/9 * (if p = x j then (1 : ℝ) else 0) := by
    rw [← integral_indicator_one (measurableSet_singleton p), empirical_integral]
    simp [Set.indicator, eq_comm]
  simp_rw [he, ← Finset.mul_sum]
  have h := Stability.nine_empirical_diagonal_lower x
  convert h using 1
  ring

theorem empirical_energy {q : ℝ} (hq : 0 < q) (h1 : q < 1) (x : Fin 9 → Point) :
    energy q (empirical x) = (∑ i, ∑ j, kernel q (x i,x j)) / 81 := by
  rw [energy, integral_prod _ (integrable_kernel _ hq h1), empirical_integral]
  simp_rw [empirical_integral, ← Finset.mul_sum]
  ring

theorem ordered_excess {b : ℝ} (hb : 0 < b) (x : Fin 9 → Point) :
    let q := Real.exp (-π ^ 2 / b)
    ordered 9 b x = Theta.gaussianFactor b ^ 4 *
      (81 * excess q (empirical x) + 72 * target q) := by
  intro q
  have he := Stability.nine_energy_gap (fun i j => kernel q (x i,x j))
    (d := selfValue q) (fun _ => kernel_self _ _) (target q)
  have hm : excess q (empirical x) =
      (Stability.nineOffDiagonalSum (fun i j => kernel q (x i,x j)) - 72 * target q) / 81 := by
    rw [excess, empirical_energy (Real.exp_pos _) (Theta.nome_lt_one hb)]
    exact he
  have hv (i j : Fin 9) :
      V b (x i) (x j) = Theta.gaussianFactor b ^ 4 * kernel q (x i, x j) :=
    V_normalization hb _ _
  rw [hm, ordered]
  simp_rw [hv, ← Finset.mul_sum]
  unfold Stability.nineOffDiagonalSum
  ring

theorem prob_ext {μ ν : Measure Point} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ f : Point → ℝ, (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν := by
  ext s hs
  have he := h (s.indicator 1)
  rw [integral_indicator_one hs, integral_indicator_one hs] at he
  exact (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).mp he

theorem sums_same_range {ι κ : Type} [Fintype ι] [Fintype κ]
    (x : ι → Point) (y : κ → Point) (hx : Function.Injective x)
    (hy : Function.Injective y) (he : Set.range x = Set.range y) (f : Point → ℝ) :
    (∑ i, f (x i)) = ∑ j, f (y j) := by
  classical
  have h : Finset.univ.image x = Finset.univ.image y := by
    ext p
    simpa [Set.mem_range] using Set.ext_iff.mp he p
  rw [← Finset.sum_image hx.injOn, ← Finset.sum_image hy.injOn, h]

theorem empirical_eq_code (x : Fin 9 → Point) (a : Point) (v : Variant) :
    empirical x = codeLaw a v ↔ Set.range x = Set.range (code a v) := by
  classical
  have hy : Function.Injective (code a v) := ternary_codeword_injective a v
  constructor
  · intro he
    ext p
    have h₁ : empirical x {p} ≠ 0 ↔ p ∈ Set.range x := by
      simp [empirical, Set.mem_range, Set.indicator, Finset.sum_eq_zero_iff]
    have h₂ : codeLaw a v {p} ≠ 0 ↔ p ∈ Set.range (code a v) := by
      simp [codeLaw, code, Set.mem_range, Set.indicator, Finset.sum_eq_zero_iff]
    rw [← h₁, ← h₂, he]
  · intro hr
    have hx : Function.Injective x := by
      have hn := Set.ncard_range_of_injective hy
      rw [← hr, Nat.card_eq_fintype_card] at hn
      have hc : (Finset.univ.image x).card = (Finset.univ : Finset (Fin 9)).card := by
        rw [← Set.ncard_coe_finset]
        simpa [Grid, ZMod.card] using hn
      exact fun _ _ he => (Finset.card_image_iff.mp hc) (Finset.mem_univ _) (Finset.mem_univ _) he
    apply prob_ext
    intro f
    rw [empirical_integral, Witness.integral_eq_sum]
    exact sums_same_range x (code a v) hx hy hr (fun z => 1 / 9 * f z)

end Torus

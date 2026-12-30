-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Clique
public import Torus.Empirical
public import Torus.FourPoint

/-! Reduction of both nine-point minimization problems to the common slope. -/
@[expose] public section
noncomputable section
namespace Torus

open MeasureTheory Weights
open scoped Real

theorem kernel_eq_of_test {x y : Point} (q : ℝ) (h : test y x = 0) :
    kernel q (x,y) = target q := by
  have hc := (Polynomial.eq_zero_iff (C_bound y x 0) (C_bound y x 1)
    (C_bound y x 2) (C_bound y x 3)).mp h
  rcases hc with h | h | h | h | h | h | h | h <;>
    rcases h with ⟨h₀,h₁,h₂,h₃⟩ <;>
    norm_num [kernel, W, target, Fin.prod_univ_four, h₀,h₁,h₂,h₃] <;> ring

theorem codeLaw_collision (a : Point) (v : Variant) : collision (codeLaw a v) = 1/9 := by
  rw [collision_eq_integral, Witness.integral_eq_sum]
  simp only [measureReal_def, codeLaw_singleton, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  norm_num

theorem codeLaw_energy {q : ℝ} (hq : 0 < q) (h1 : q < 1) (a : Point) (v : Variant) :
    energy q (codeLaw a v) = level q := by
  have hi (i : Grid) : (∫ y, kernel q (code a v i,y) ∂codeLaw a v) = level q := by
    rw [Witness.integral_eq_sum]
    change (∑ j : Grid, (1/9 : ℝ) * kernel q (code a v i, code a v j)) = _
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), kernel_self]
    have hp (j : Grid) (hj : j ∈ Finset.univ.erase i) :
        (1/9 : ℝ) * kernel q (code a v i, code a v j) = (1/9 : ℝ) * target q :=
      congrArg _ (kernel_eq_of_test q (Clique.test_codeword a v j i (Finset.mem_erase.mp hj).1))
    rw [Finset.sum_congr rfl hp, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, nsmul_eq_mul]
    norm_num [Grid, ZMod.card, level]
    ring
  rw [energy, integral_prod _ (integrable_kernel _ hq h1), Witness.integral_eq_sum]
  change (∑ i : Grid, (1/9 : ℝ) * (∫ y, kernel q (code a v i,y) ∂codeLaw a v)) = _
  simp_rw [hi]
  norm_num [Grid, ZMod.card]
  ring

theorem gaussianEnergy_eq {b : ℝ} (hb : 0 < b) (μ : Measure Point) :
    gaussianEnergy b μ = Theta.gaussianFactor b ^ 4 * energy (Real.exp (-π ^ 2 / b)) μ := by
  unfold gaussianEnergy energy
  simp_rw [V_normalization hb]
  rw [integral_const_mul]
  rfl

theorem nine_measure_of_plane {q B : ℝ} (hq : 0 < q) (h1 : q < 1)
    (h : SupportingPlane q B) (μ : Measure Point) [IsProbabilityMeasure μ]
    (hm : 1/9 ≤ collision μ) :
    0 ≤ excess q μ ∧ (excess q μ = 0 ↔ IsUniformNine μ) := by
  obtain ⟨hn,he⟩ := energy_bound μ hq h1 h hm
  refine ⟨hn, ?_, ?_⟩
  · intro hz
    obtain ⟨hc,hae⟩ := he hz
    have hp : μ.support.Pairwise (fun x y => test x y = 0) :=
      fun x hx y hy => support_pairs hae x hx y hy
    obtain ⟨p, hcov⟩ := Clique.exists_cover μ.support hp
    obtain ⟨x,hx,hr,hf⟩ := uniform_nine hc p hcov
    obtain ⟨a,v,hav⟩ := Clique.classify x hx (fun i j hij =>
      hp (hr ▸ Set.mem_range_self i) (hr ▸ Set.mem_range_self j) (hx.ne hij))
    have hμ : μ = empirical x := prob_ext fun f => (hf f).trans (empirical_integral x f).symm
    exact ⟨a,v,hμ.trans ((empirical_eq_code x a v).mpr hav)⟩
  · rintro ⟨a,v,rfl⟩
    exact sub_eq_zero.mpr (codeLaw_energy hq h1 a v)

/-- The two nine-point comparisons for one fixed rate, conditional only
on the pointwise bound with its exact contact set at the corresponding nome. -/
theorem nine_at_rate {b B : ℝ} (hb : 0 < b)
    (h : SupportingPlane (Real.exp (-π ^ 2 / b)) B) :
    (∀ x : Fin 9 → Point, 72 * ninePairValue b ≤ ordered 9 b x ∧
      (ordered 9 b x = 72 * ninePairValue b ↔ IsNineTranslate x)) ∧
    (∀ μ : Measure Point, IsProbabilityMeasure μ → 1/9 ≤ collision μ →
      ((∀ ν : Measure Point, IsProbabilityMeasure ν → 1/9 ≤ collision ν →
        gaussianEnergy b μ ≤ gaussianEnergy b ν) ↔ IsUniformNine μ)) := by
  have he := nine_measure_of_plane (Real.exp_pos _) (Theta.nome_lt_one hb) h
  have hf := pow_pos (Theta.gaussianFactor_pos hb) 4
  constructor
  · intro x
    obtain ⟨hn,heq⟩ := he (empirical x) (empirical_collision x)
    have hc : IsUniformNine (empirical x) ↔ IsNineTranslate x :=
      exists_congr fun a => exists_congr fun v => empirical_eq_code x a v
    rw [ordered_excess hb, ← hc, ← heq]
    unfold ninePairValue
    constructor
    · nlinarith only [mul_nonneg hf.le hn]
    · constructor
      · intro e
        exact (mul_eq_zero.mp (show Theta.gaussianFactor b ^ 4 *
          excess (Real.exp (-π ^ 2 / b)) (empirical x) = 0 by linarith only [e])).resolve_left hf.ne'
      · intro e
        rw [e]
        ring
  · intro μ hμ hm
    obtain ⟨hn,heq⟩ := he μ hm
    rw [← heq]
    constructor
    · intro hmin
      have ht := hmin (codeLaw origin (0,0,0)) inferInstance (codeLaw_collision _ _).ge
      rw [gaussianEnergy_eq hb, gaussianEnergy_eq hb, codeLaw_energy (Real.exp_pos _)
        (Theta.nome_lt_one hb)] at ht
      exact le_antisymm (sub_nonpos.mpr (le_of_mul_le_mul_left ht hf)) hn
    · intro he0 ν hν hνm
      rw [gaussianEnergy_eq hb, gaussianEnergy_eq hb]
      exact mul_le_mul_of_nonneg_left ((sub_eq_zero.mp he0).le.trans (sub_nonneg.mp (he ν hνm).1)) hf.le

end Torus

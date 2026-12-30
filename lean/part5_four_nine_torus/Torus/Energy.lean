-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Quadrature
public import Torus.Four
public import Torus.Fourier
public import Torus.Stability

/-! Energy identity with the diagonal retained for arbitrary probability measures. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Filter

def rootSum (z : Point × Point) := Fourier.E (fun x : Point => x.val) z
def residual (q B : ℝ) (z : Point × Point) :=
  kernel q z - target q - B * (rootSum z + 3/4)
def residualSelf (q B : ℝ) := selfValue q - target q - B * (6 + 3/4)
def rest (q B : ℝ) (z : Point × Point) :=
  residual q B z - (Set.diagonal Point).indicator (fun _ => residualSelf q B) z

/-- The supporting-plane inequality and its precise contact set. -/
structure SupportingPlane (q B : ℝ) : Prop where
  pos : 0 < B
  below (z : Point × Point) : 0 ≤ residual q B z
  contact (z : Point × Point) : residual q B z = 0 ↔ test z.2 z.1 = 0

variable {q B : ℝ}

theorem kernel_self (q : ℝ) (x : Point) : kernel q (x,x) = selfValue q := by
  simp [kernel, selfValue, C]

theorem rootSum_self (x : Point) : rootSum (x,x) = 6 := by
  change (∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, C x i x * C x j x) = 6
  simp only [C, rel_self, Complex.one_re, Finset.sum_const, nsmul_eq_mul, mul_one]
  norm_num [Fin.sum_univ_four, Fin.card_Ioi]

theorem residual_self (q B : ℝ) (x : Point) : residual q B (x,x) = residualSelf q B := by
  rw [residual, kernel_self, rootSum_self, residualSelf]

theorem SupportingPlane.strict (h : SupportingPlane q B) : 0 < residualSelf q B := by
  rw [← residual_self q B origin]
  refine lt_of_le_of_ne (h.below _) ?_
  intro he
  have hh : test origin origin = 0 := (h.contact (origin,origin)).mp he.symm
  rw [test_self] at hh
  norm_num at hh

theorem rest_self (q B : ℝ) (x : Point) : rest q B (x,x) = 0 := by
  simp [rest, residual_self, Set.indicator_of_mem, Set.diagonal]

theorem rest_distinct {x y : Point} (h : x ≠ y) :
    rest q B (x,y) = residual q B (x,y) := by
  simp [rest, Set.diagonal, h]

theorem SupportingPlane.rest_nonneg (h : SupportingPlane q B) : 0 ≤ rest q B := by
  rintro ⟨x,y⟩
  change 0 ≤ rest q B (x,y)
  by_cases he : x = y
  · subst y
    rw [rest_self]
  · rw [rest_distinct he]
    exact h.below _

theorem measurable_p (q : ℝ) : Measurable (p q) := by
  unfold p
  apply Measurable.tprod
  intro n
  fun_prop

theorem measurable_kernel (q : ℝ) : Measurable (kernel q) := by
  have hc (i : I4) : Measurable (fun z : Point × Point => C z.2 i z.1) := by
    unfold C rel
    exact Complex.continuous_re.measurable.comp
      ((((measurable_pi_apply i).comp measurable_subtypeVal).comp measurable_fst).mul
        (Fourier.measurable_phase_conj (((measurable_pi_apply i).comp
          measurable_subtypeVal).comp measurable_snd)))
  unfold kernel W
  apply Measurable.add
  · exact Finset.measurable_prod _ fun i _ => (measurable_p q).comp (hc i)
  · exact Finset.measurable_prod _ fun i _ => (measurable_p q).comp (hc i).neg

theorem W_bound (hq : 0 < q) (h1 : q < 1) (c : I4 → ℝ) (hc : ∀ i, |c i| ≤ 1) :
    |W q c| ≤ 2 * p q 1 ^ 4 := by
  have bound (f : I4 → ℝ) (hf : ∀ i, |f i| ≤ 1) :
      |∏ i, p q (f i)| ≤ p q 1 ^ 4 := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _i : I4, p q 1 := by
        apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
        intro i _
        obtain ⟨hl, hu⟩ := abs_le.mp (hf i)
        rw [abs_of_pos (show 0 < p q (f i) from Theta.product_pos hq h1 hl)]
        rcases hu.eq_or_lt with e | e
        · rw [e]
        exact (Theta.product_lt_product hq h1 hl e).le
      _ = _ := by simp [I4]
  exact (abs_add_le _ _).trans (by
    rw [two_mul]
    exact add_le_add (bound c hc) (bound (fun i => -c i) (by simpa)))

variable (μ : Measure Point) [IsProbabilityMeasure μ]

theorem integrable_kernel (hq : 0 < q) (h1 : q < 1) :
    Integrable (kernel q) (μ.prod μ) :=
  Integrable.of_bound (measurable_kernel q).aestronglyMeasurable (2 * p q 1 ^ 4)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      exact W_bound hq h1 _ (C_bound z.2 z.1))

theorem integrable_rootSum : Integrable rootSum (μ.prod μ) :=
  Fourier.integrable_E μ (fun x => x.val) measurable_subtypeVal (fun x => x.property.1)

theorem roots_nonneg : 0 ≤ ∫ z, rootSum z ∂μ.prod μ :=
  Fourier.integral_E_nonneg μ (fun x => x.val) measurable_subtypeVal (fun x => x.property.1)

theorem integrable_rest (hq : 0 < q) (h1 : q < 1) : Integrable (rest q B) (μ.prod μ) :=
  (((integrable_kernel μ hq h1).sub (integrable_const _)).sub
    (((integrable_rootSum μ).add (integrable_const _)).const_mul B)).sub
    ((integrable_const _).indicator measurableSet_diagonal)

theorem energy_identity (hq : 0 < q) (h1 : q < 1) (B : ℝ) :
    excess q μ = residualSelf q B * (collision μ - 1/9) +
      B * (∫ z, rootSum z ∂μ.prod μ) + ∫ z, rest q B z ∂μ.prod μ := by
  have hi : Integrable (fun z => kernel q z - target q) (μ.prod μ) :=
    (integrable_kernel μ hq h1).sub (integrable_const _)
  have hj : Integrable (fun z => B * (rootSum z + 3 / 4)) (μ.prod μ) :=
    ((integrable_rootSum μ).add (integrable_const _)).const_mul B
  have hr : Integrable (residual q B) (μ.prod μ) := hi.sub hj
  unfold rest
  rw [integral_sub hr ((integrable_const _).indicator measurableSet_diagonal),
    integral_indicator_const _ measurableSet_diagonal, smul_eq_mul]
  unfold residual excess energy level collision residualSelf
  rw [integral_sub hi hj, integral_sub (integrable_kernel μ hq h1) (integrable_const _),
    integral_const_mul, integral_add (integrable_rootSum μ) (integrable_const _)]
  simp only [integral_const, probReal_univ, one_smul]
  ring

theorem energy_bound (hq : 0 < q) (h1 : q < 1) (h : SupportingPlane q B)
    (hm : 1/9 ≤ collision μ) :
    0 ≤ excess q μ ∧ (excess q μ = 0 → collision μ = 1/9 ∧
      ∀ᵐ z ∂μ.prod μ, z.1 = z.2 ∨ test z.2 z.1 = 0) := by
  have hfirst := mul_nonneg h.strict.le (sub_nonneg.mpr hm)
  have hsecond := mul_nonneg h.pos.le (roots_nonneg μ)
  have hthird := integral_nonneg (μ := μ.prod μ) h.rest_nonneg
  rw [energy_identity μ hq h1 B]
  refine ⟨add_nonneg (add_nonneg hfirst hsecond) hthird, fun e => ⟨?_,?_⟩⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp (show residualSelf q B * (collision μ - 1/9) = 0
      by linarith only [e,hfirst,hsecond,hthird])).resolve_left h.strict.ne')
  · have he : (∫ z, rest q B z ∂μ.prod μ) = 0 := by linarith only [e,hfirst,hsecond,hthird]
    have hae := (integral_eq_zero_iff_of_nonneg h.rest_nonneg (integrable_rest μ hq h1)).mp he
    filter_upwards [hae] with z hz
    rcases z with ⟨x,y⟩
    change rest q B (x,y) = 0 at hz
    by_cases hxy : x = y
    · exact .inl hxy
    rw [rest_distinct hxy] at hz
    exact .inr ((h.contact _).mp hz)

end Torus

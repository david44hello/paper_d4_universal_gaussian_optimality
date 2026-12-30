-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Definitions
public import Torus.Polynomial

/-! Integrating the two-shell polynomial and identifying its equality support. -/
@[expose] public section
noncomputable section
namespace Torus

open MeasureTheory Filter

variable {μ : Measure Point} [IsProbabilityMeasure μ]

theorem bound_one {f : Point → ℝ} (hf : Continuous f) (h : ∀ x, |f x| ≤ 1) :
    Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using h x)

structure Avg (μ : Measure Point) (f : Point → ℝ) (u : ℝ) : Prop where
  integrable : Integrable f μ
  value : (∫ x, f x ∂μ) = u

omit [IsProbabilityMeasure μ] in
theorem Avg.add {f g : Point → ℝ} {u v : ℝ} (h : Avg μ f u) (k : Avg μ g v) :
    Avg μ (fun x => f x + g x) (u+v) :=
  ⟨h.integrable.add k.integrable, by rw [integral_add h.integrable k.integrable, h.value, k.value]⟩

omit [IsProbabilityMeasure μ] in
theorem Avg.scale {f : Point → ℝ} {u : ℝ} (h : Avg μ f u) (r : ℝ) :
    Avg μ (fun x => r * f x) (r*u) :=
  ⟨h.integrable.const_mul r, by rw [integral_const_mul, h.value]⟩

private theorem product_le_one {u v : ℝ} (hu : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) : u * v ≤ 1 :=
  (mul_le_mul_of_nonneg_right hu hv).trans (by simpa using hv')

theorem test_avg (hq : TwoShell μ) (a : Point) : Avg μ (test a) 9 := by
  have sq (i : I4) : Avg μ (fun x => C a i x ^ 2) (1/2) := by
    refine ⟨bound_one (by fun_prop) (fun x => ?_), hq.square a i⟩
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (C_bound a x i)
  have pair (i j : I4) (hne : i ≠ j) : Avg μ (fun x => C a i x * C a j x) 0 := by
    refine ⟨bound_one (by fun_prop) (fun x => ?_), hq.realPair a i j hne⟩
    rw [abs_mul]
    exact product_le_one (C_bound a x i) (abs_nonneg _) (C_bound a x j)
  have four : Avg μ (fun x => C a 0 x * C a 1 x * C a 2 x * C a 3 x) 0 := by
    constructor
    · refine bound_one (by fun_prop) (fun x => ?_)
      simp only [abs_mul]
      repeat' first | exact C_bound a x _ | exact abs_nonneg _ | apply product_le_one
    · simpa [Fin.prod_univ_four, mul_assoc] using hq.tensor a (fun _ => false)
  have one : Avg μ (fun _ => 1) 1 := ⟨integrable_const _, by simp⟩
  have diagonal := (((sq 0).add (sq 1)).add ((sq 2).add (sq 3))).scale 4
  have roots := ((((pair 0 1 (by decide)).add (pair 0 2 (by decide))).add
    ((pair 0 3 (by decide)).add (pair 1 2 (by decide)))).add
    ((pair 1 3 (by decide)).add (pair 2 3 (by decide)))).scale 8
  convert ((one.add diagonal).add roots).add (four.scale 16) using 1
  · funext x
    unfold test
    ring
  · norm_num

theorem test_nonneg (a x : Point) : 0 ≤ test a x :=
  Polynomial.nonneg (C_bound a x 0) (C_bound a x 1) (C_bound a x 2) (C_bound a x 3)

/-- The residual integral is nonnegative. It vanishes exactly at the extremal mass. -/
theorem atom_residual (hq : TwoShell μ) (a : Point) :
    let f := fun x => test a x - ({a} : Set Point).indicator (fun _ => (81 : ℝ)) x
    (∀ x, 0 ≤ f x) ∧ Avg μ f (9 - μ.real {a} * 81) := by
  have ht := test_avg hq a
  have hi := (integrable_const (μ := μ) (81 : ℝ)).indicator (measurableSet_singleton a)
  refine ⟨fun x => ?_, ht.integrable.sub hi, ?_⟩
  · by_cases hx : x = a
    · simp [hx]
    · simpa [hx] using test_nonneg a x
  · rw [integral_sub ht.integrable hi, ht.value, integral_indicator_const _
      (measurableSet_singleton a), smul_eq_mul]

theorem atom_le (hq : TwoShell μ) (a : Point) : μ.real {a} ≤ 1 / 9 := by
  obtain ⟨h, _, hv⟩ := atom_residual hq a
  have hpos := integral_nonneg (μ := μ)
    (f := fun x => test a x - ({a} : Set Point).indicator (fun _ => (81 : ℝ)) x) h
  rw [hv] at hpos
  linarith

theorem atom_bound : AtomBound := by
  intro μ hμ hq
  exact atom_le hq

theorem extremal_ae (hq : TwoShell μ) (a : Point) (ha : μ.real {a} = 1/9) :
    ∀ᵐ x ∂μ, x = a ∨ test a x = 0 := by
  obtain ⟨h, hi, hv⟩ := atom_residual hq a
  rw [ha, show (9 : ℝ) - 1 / 9 * 81 = 0 by norm_num] at hv
  have he := (integral_eq_zero_iff_of_nonneg h hi).mp hv
  filter_upwards [he] with x hx
  by_cases hxa : x = a
  · exact Or.inl hxa
  · right
    simpa [hxa] using hx

end Torus

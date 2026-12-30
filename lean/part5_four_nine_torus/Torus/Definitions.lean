-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Support

/-!
The reciprocal checkerboard quotient in unit phases. Adding a half to all four
coordinates negates all phases. We use the Borel section in which the first phase
has positive real part or is the positive imaginary unit.
-/
@[expose] public section

noncomputable section
namespace Torus
open MeasureTheory ComplexConjugate

def origin : Point :=
  ⟨fun _ => 1, fun _ => norm_one, Or.inl (by simp)⟩

instance : Inhabited Point := ⟨origin⟩

theorem project_cases (z : Phases) (h : ∀ i, ‖z i‖ = 1) :
    (project z h).val = z ∨ (project z h).val = -z := by
  unfold project
  split <;> simp

theorem no_opposite (a x : Point) : x.val ≠ -a.val := by
  intro h
  have hx := x.property.2
  have ha := a.property.2
  rw [h, Pi.neg_apply] at hx
  simp only [Upper, Complex.neg_re, Complex.neg_im] at hx ha
  have hz : a.val 0 = 0 := by
    apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im] <;>
      rcases hx with h1 | ⟨h1,h2⟩ <;> rcases ha with h3 | ⟨h3,h4⟩ <;> linarith
  simpa [hz] using a.property.1 0

def S (a : Point) (i : I4) (x : Point) : ℝ := (rel a x i).im

theorem rel_norm (a x : Point) (i : I4) : ‖rel a x i‖ = 1 := by
  simp [rel, x.property.1, a.property.1]

@[simp] theorem rel_self (a : Point) (i : I4) : rel a a i = 1 := by
  simp [rel, Complex.mul_conj, Complex.normSq_eq_norm_sq, a.property.1]

theorem unit_eq (a x : Point) (i : I4) : C a i x ^ 2 + S a i x ^ 2 = 1 := by
  simpa [C, S, Complex.normSq_apply, ← pow_two, rel_norm] using
    Complex.normSq_eq_norm_sq (rel a x i)

theorem C_bound (a x : Point) (i : I4) : |C a i x| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans_eq (rel_norm a x i)
theorem S_bound (a x : Point) (i : I4) : |S a i x| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans_eq (rel_norm a x i)

@[fun_prop] theorem continuous_C (a : Point) (i : I4) : Continuous (C a i) := by
  exact Complex.continuous_re.comp (((continuous_apply i).comp
    (continuous_subtypeVal : Continuous (fun x : Point => x.val))).mul continuous_const)
@[fun_prop] theorem continuous_S (a : Point) (i : I4) : Continuous (S a i) := by
  exact Complex.continuous_im.comp (((continuous_apply i).comp
    (continuous_subtypeVal : Continuous (fun x : Point => x.val))).mul continuous_const)

/-- Real tensor basis for frequencies ±2eᵢ, ±eᵢ±eⱼ, and (±1,±1,±1,±1).
The base point supplies an arbitrary translation. -/
structure TwoShell (μ : Measure Point) : Prop where
  square (a : Point) (i : I4) : (∫ x, C a i x ^ 2 ∂μ) = 1 / 2
  mixed (a : Point) (i j : I4) : (∫ x, C a i x * S a j x ∂μ) = 0
  realPair (a : Point) (i j : I4) (hne : i ≠ j) : (∫ x, C a i x * C a j x ∂μ) = 0
  imagPair (a : Point) (i j : I4) (hne : i ≠ j) : (∫ x, S a i x * S a j x ∂μ) = 0
  tensor (a : Point) (b : I4 → Bool) :
    (∫ x, ∏ i, (if b i then S a i x else C a i x) ∂μ) = 0

def test (a x : Point) : ℝ :=
  1 + 4 * (C a 0 x + C a 1 x + C a 2 x + C a 3 x)^2 +
    16 * C a 0 x * C a 1 x * C a 2 x * C a 3 x

@[simp] theorem test_self (a : Point) : test a a = 81 := by
  norm_num [test, C]

/-- The atom bound of Theorem 2 includes all Borel probability laws. -/
def AtomBound : Prop := ∀ μ : Measure Point, IsProbabilityMeasure μ → TwoShell μ →
  ∀ a : Point, μ.real {a} ≤ 1 / 9

end Torus

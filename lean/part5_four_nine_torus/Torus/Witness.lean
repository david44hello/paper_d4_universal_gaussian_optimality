-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Quadrature

/-! The signed ternary subgroups attain the atom bound of Theorem 2 at every translate. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Weights ComplexConjugate
open scoped ENNReal

instance codeLaw_probability (a : Point) (v : Variant) : IsProbabilityMeasure (codeLaw a v) where
  measure_univ := by
    simp only [codeLaw, sum_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
    norm_num [one_div, ENNReal.mul_inv_cancel]

namespace Witness

theorem integral_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : Point) (v : Variant) (f : Point → E) :
    (∫ x, f x ∂codeLaw a v) =
      ∑ p : ZMod 3 × ZMod 3, (1 / 9 : ℝ) • f (ternary a (codeword v p.1 p.2)) := by
  unfold codeLaw
  rw [integral_finsetSum_measure]
  · simp [integral_smul_measure, integral_dirac]
  · exact fun _ _ => (integrable_dirac (by simp)).smul_measure (by finiteness)

theorem root_add (u v : ZMod 3) : root (u + v) = root u * root v := by
  have tri : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = -1 := by decide
  have h₁ : (1 : ZMod 3) + 1 = -1 := by decide
  have h₂ : (-1 : ZMod 3) + -1 = 1 := by decide
  have hn : (-1 : ZMod 3) ≠ 1 := by decide
  rcases tri u with rfl | rfl | rfl <;> rcases tri v with rfl | rfl | rfl <;>
    simp [h₁, h₂] <;> apply Complex.ext <;> norm_num [root, hn] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

theorem ternary_sq (a : Point) (u : Word) (i : I4) :
    (ternary a u).val i ^ 2 = a.val i ^ 2 * root (u i + u i) := by
  unfold ternary
  generalize_proofs h
  rcases project_cases _ h with hp | hp <;> simp [hp, root_add, sq] <;> ring

end Witness

theorem codeLaw_integral (a : Point) (v : Variant) (f : Point → ℝ) :
    (∫ x, f x ∂codeLaw a v) = codeAvg a v f := by
  rw [Witness.integral_eq_sum, Fintype.sum_prod_type]
  rfl

/-- Squaring removes the common sign of the section and still distinguishes cube roots. -/
theorem ternary_injective (a : Point) : Function.Injective (ternary a) := by
  intro u w h
  funext i
  have hn : a.val i ≠ 0 := norm_ne_zero_iff.mp (by simp [a.property.1])
  have e := Witness.ternary_sq a u i
  rw [h, Witness.ternary_sq] at e
  have dbl : ∀ x y : ZMod 3, x + x = y + y → x = y := by decide
  exact dbl _ _ (root_injective (mul_left_cancel₀ (pow_ne_zero 2 hn) e.symm))

theorem ternary_codeword_injective (a : Point) (v : Variant) :
    Function.Injective (fun p : ZMod 3 × ZMod 3 => ternary a (codeword v p.1 p.2)) := by
  intro p q h
  have hp := ((eq_codeword_iff v (codeword v p.1 p.2) p.1 p.2).mp rfl).2
  have hq := ((eq_codeword_iff v (codeword v p.1 p.2) q.1 q.2).mp (ternary_injective a h)).2
  exact Prod.ext (hp.1.symm.trans hq.1) (hp.2.symm.trans hq.2)

theorem codeLaw_singleton (a : Point) (v : Variant) (s t : ZMod 3) :
    codeLaw a v {ternary a (codeword v s t)} = 1 / 9 := by
  simp only [codeLaw, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (s,t)]
  · simp
  · intro p _ hp
    have hn : ternary a (codeword v p.1 p.2) ≠ ternary a (codeword v s t) :=
      fun e => hp (ternary_codeword_injective a v e)
    simp [hn]
  · simp

theorem codeLaw_atom (a : Point) (v : Variant) : (codeLaw a v).real {a} = 1 / 9 := by
  have hzero : codeword v 0 0 = 0 := by
    funext i
    fin_cases i <;> simp [codeword]
  have h := codeLaw_singleton a v 0 0
  rw [hzero, ternary_zero] at h
  simp [measureReal_def, h]

namespace Witness

private abbrev Params := ZMod 3 × ZMod 3

/-- Restrict a coordinate frequency to the two parameters of the code. -/
private def col (v : Variant) (i : I4) : Params →+ ZMod 3 where
  toFun p := codeword v p.1 p.2 i
  map_zero' := by fin_cases i <;> simp [codeword]
  map_add' p q := by fin_cases i <;> simp [codeword] <;> ring

private def signedCol (v : Variant) (i : I4) (b : Bool) : Params →+ ZMod 3 :=
  if b then -col v i else col v i

private theorem conj_root (u : ZMod 3) : conj (root u) = root (-u) := by
  have hn : root u ≠ 0 := norm_ne_zero_iff.mp (by simp)
  apply mul_left_cancel₀ hn
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, root_norm, ← root_add]
  simp

private theorem phase_col (v : Variant) (p : Params) (i : I4) (b : Bool) (z : ℂ) :
    phase b (z * root (codeword v p.1 p.2 i)) = phase b z * root (signedCol v i b p) := by
  cases b <;> simp [phase, signedCol, col, conj_root]

private theorem phase_neg (b : Bool) (z : ℂ) : phase b (-z) = -phase b z := by
  cases b <;> simp [phase]

private theorem eval_ternary (F : Phases → ℂ) (heven : ∀ z, F (-z) = F z)
    (a : Point) (u : Word) :
    F (ternary a u).val = F (fun i => a.val i * root (u i)) := by
  unfold ternary
  generalize_proofs h
  rcases project_cases _ h with hp | hp <;> simp only [hp, heven]

/-- A nonzero value on either generator gives a nontrivial character.
Translation contributes only the constant factor `c`. -/
private theorem integral_zero (a : Point) (v : Variant) (f : Point → ℂ)
    (c : ℂ) (l : Params →+ ZMod 3) (hne : l (1,0) ≠ 0 ∨ l (0,1) ≠ 0)
    (hf : ∀ p : Params, f (ternary a (codeword v p.1 p.2)) = c * root (l p)) :
    (∫ x, f x ∂codeLaw a v) = 0 := by
  let χ : AddChar Params ℂ :=
    ⟨fun p => root (l p), by simp, fun p q => by rw [map_add, root_add]⟩
  have hχ : χ ≠ 0 := by
    intro h
    have hz (p : Params) : l p = 0 := by
      apply root_injective
      change χ p = 1
      rw [h, AddChar.zero_apply]
    simp [hz] at hne
  have hsum : (∑ p, root (l p)) = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ
  rw [integral_eq_sum]
  simp_rw [hf]
  rw [← Finset.smul_sum, ← Finset.mul_sum, hsum, mul_zero, smul_zero]

private theorem double_ne : ∀ (v : Variant) (i : I4),
    (col v i + col v i) (1,0) ≠ 0 ∨ (col v i + col v i) (0,1) ≠ 0 := by
  decide +kernel

private theorem pair_ne : ∀ (v : Variant) (i j : I4), i ≠ j → ∀ (b c : Bool),
    (signedCol v i b + signedCol v j c) (1,0) ≠ 0 ∨
    (signedCol v i b + signedCol v j c) (0,1) ≠ 0 := by
  decide +kernel

private def signForm (v : Variant) (b c d e : Bool) : Params →+ ZMod 3 :=
  signedCol v 0 b + signedCol v 1 c + signedCol v 2 d + signedCol v 3 e

private theorem signs_ne : ∀ (v : Variant) (b c d e : Bool),
    signForm v b c d e (1,0) ≠ 0 ∨ signForm v b c d e (0,1) ≠ 0 := by
  decide +kernel

end Witness

open Witness in
/-- All three families of characters on the two shells vanish on each translated law. -/
theorem codeLaw_quadrature (a : Point) (v : Variant) : Quadrature (codeLaw a v) := by
  constructor
  · intro i
    apply Witness.integral_zero a v _ (a.val i ^ 2) _ (double_ne v i)
    intro p
    exact ternary_sq a _ i
  · intro i j hij b c
    let F : Phases → ℂ := fun z => phase b (z i) * phase c (z j)
    have heven (z : Phases) : F (-z) = F z := by simp [F, phase_neg]
    apply Witness.integral_zero a v _ (F a.val) _ (pair_ne v i j hij b c)
    intro p
    change F (ternary a (codeword v p.1 p.2)).val = _
    rw [eval_ternary F heven]
    simp only [F, phase_col, AddMonoidHom.add_apply, root_add]
    ring
  · intro b
    let F : Phases → ℂ := fun z => ∏ i, phase (b i) (z i)
    have heven (z : Phases) : F (-z) = F z := by
      norm_num [F, phase_neg, Finset.prod_neg]
    apply Witness.integral_zero a v _ (F a.val) _ (signs_ne v (b 0) (b 1) (b 2) (b 3))
    intro p
    change F (ternary a (codeword v p.1 p.2)).val = _
    rw [eval_ternary F heven]
    simp only [F, phase_col, Finset.prod_mul_distrib]
    simp only [Fin.prod_univ_four, signForm, AddMonoidHom.add_apply, root_add, mul_assoc]

/-- A sharp witness for Theorem 2 at any prescribed point and in each signed variant. -/
theorem theorem2_sharp (a : Point) (v : Variant) :
    IsProbabilityMeasure (codeLaw a v) ∧ Quadrature (codeLaw a v) ∧
      (codeLaw a v).real {a} = 1 / 9 :=
  ⟨inferInstance, codeLaw_quadrature a v, codeLaw_atom a v⟩

end Torus

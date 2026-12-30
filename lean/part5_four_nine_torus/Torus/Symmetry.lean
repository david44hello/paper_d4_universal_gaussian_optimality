-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Four

/-! Symmetries of the normalized Gaussian and the first shell in Part III.
Angles are measured in turns. The Hadamard rows match the chamber reduction. -/
@[expose] public section
noncomputable section
namespace Torus.Symmetry
open scoped Real

abbrev Vec := I4 → ℝ

def C (t : ℝ) : ℝ := Real.cos (2 * π * t)

def phases (a b c d : ℝ) : Vec := ![C a, C b, C c, C d]

def hadamard (a b c d : ℝ) : Vec :=
  phases ((a + b + c + d) / 2) ((a + b - c - d) / 2)
    ((a - b + c - d) / 2) ((a - b - c + d) / 2)

def E (c : Vec) : ℝ := ∑ i : Fin 4, ∑ j ∈ Finset.Ioi i, c i * c j

theorem W_perm (q : ℝ) (u : Vec) (σ : Equiv.Perm I4) : W q (u ∘ σ) = W q u := by
  exact congrArg₂ (· + ·) (Equiv.prod_comp σ fun i => p q (u i))
    (Equiv.prod_comp σ fun i => p q (-u i))

theorem W_neg (q : ℝ) (u : Vec) : W q (-u) = W q u := by
  simp only [W, Pi.neg_apply, neg_neg, add_comm]

theorem E_neg (u : Vec) : E (-u) = E u := by simp [E]

theorem E_expand (u : Vec) :
    E u = u 0 * u 1 + u 0 * u 2 + u 0 * u 3 + u 1 * u 2 + u 1 * u 3 + u 2 * u 3 := by
  have h₀ : Finset.Ioi (0 : I4) = {1, 2, 3} := by decide
  have h₁ : Finset.Ioi (1 : I4) = {2, 3} := by decide
  have h₂ : Finset.Ioi (2 : I4) = {3} := by decide
  have h₃ : Finset.Ioi (3 : I4) = ∅ := by decide
  norm_num [E, Fin.sum_univ_four, h₀, h₁, h₂, h₃]
  ring

theorem E_perm (u : Vec) (σ : Equiv.Perm I4) : E (u ∘ σ) = E u := by
  have formula (v : Vec) : 2 * E v = (∑ i, v i) ^ 2 - ∑ i, v i ^ 2 := by
    rw [E_expand, Fin.sum_univ_four, Fin.sum_univ_four]
    ring
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [formula, formula]
  exact congrArg₂ (· - ·) (congrArg (· ^ 2) (Equiv.sum_comp σ u))
    (Equiv.sum_comp σ fun i => u i ^ 2)

private lemma C_mul_C (x y : ℝ) : C x * C y = (C (x - y) + C (x + y)) / 2 := by
  unfold C
  rw [mul_sub, mul_add, ← Real.two_mul_cos_mul_cos]
  ring

/-- The six products expand into the same twelve cosines of sums and differences. -/
theorem E_hadamard (a b c d : ℝ) : E (hadamard a b c d) = E (phases a b c d) := by
  rw [E_expand, E_expand]
  simp [hadamard, phases, C_mul_C]
  ring_nf

/-! The Hadamard map on shifts of the reciprocal checkerboard. -/

private def H (x : Vec) : Vec :=
  ![(x 0 + x 1 + x 2 + x 3) / 2, (x 0 + x 1 - x 2 - x 3) / 2,
    (x 0 - x 1 + x 2 - x 3) / 2, (x 0 - x 1 - x 2 + x 3) / 2]

private lemma H_add (x y : Vec) : H (x + y) = H x + H y := by
  funext i
  fin_cases i <;> simp [H] <;> ring

private lemma H_involutive (x : Vec) : H (H x) = x := by
  funext i
  fin_cases i <;> simp [H] <;> ring

private lemma H_sq (x : Vec) : (∑ i, H x i ^ 2) = ∑ i, x i ^ 2 := by
  simp [Fin.sum_univ_four, H]
  ring

private abbrev ZVec := I4 → ℤ
private abbrev Index := ZVec ⊕ ZVec

private def shift : Index → Vec
  | .inl j => fun i => (j i : ℝ)
  | .inr j => fun i => 1 / 2 + (j i : ℝ)

private lemma disjoint_shifts (x y : ZVec) : shift (.inl x) ≠ shift (.inr y) := by
  intro h
  have he : (x 0 : ℝ) = 1 / 2 + y 0 := congrFun h 0
  have hm : (2 : ℤ) * x 0 = 1 + 2 * y 0 := by
    exact_mod_cast (show 2 * (x 0 : ℝ) = 1 + 2 * (y 0 : ℝ) by linarith)
  omega

private lemma shift_injective : Function.Injective shift := by
  rintro (x|x) (y|y) h
  · exact congrArg Sum.inl (funext fun i => by simpa [shift] using congrFun h i)
  · exact (disjoint_shifts x y h).elim
  · exact (disjoint_shifts y x h.symm).elim
  · exact congrArg Sum.inr (funext fun i => by simpa [shift] using congrFun h i)

/-- A common half-integer offset picks one of the two cosets by parity. -/
private lemma shift_offset (s : ℤ) (j : ZVec) :
    ∃ k : Index, shift k = fun i => (s : ℝ) / 2 + j i := by
  rcases Int.even_or_odd' s with ⟨m, rfl | rfl⟩
  · refine ⟨.inl (fun i => m + j i), ?_⟩
    funext i
    simp [shift]
  · refine ⟨.inr (fun i => m + j i), ?_⟩
    funext i
    simp [shift]
    ring

private lemma H_offset (e : ℤ) (j : ZVec) :
    ∃ k : Index, shift k = H (fun i => (e : ℝ) / 2 + j i) := by
  obtain ⟨k, hk⟩ := shift_offset (j 0 + j 1 + j 2 + j 3)
    ![e, -j 2 - j 3, -j 1 - j 3, -j 1 - j 2]
  refine ⟨k, hk.trans ?_⟩
  funext i
  fin_cases i <;> simp [H] <;> ring

private lemma H_shift (k : Index) : ∃ l : Index, shift l = H (shift k) := by
  cases k with
  | inl j => simpa [shift] using H_offset 0 j
  | inr j => simpa [shift] using H_offset 1 j

private def gaussian (b : ℝ) (x : Vec) (k : Index) : ℝ :=
  Real.exp (-b * ∑ i, (x + shift k) i ^ 2)

/-- Combine the two product formulae into one absolutely convergent sum. -/
private lemma hasSum_gaussian {b : ℝ} (hb : 0 < b) (x : Vec) :
    HasSum (gaussian b x)
      (Theta.gaussianFactor b ^ 4 * W (Real.exp (-π ^ 2 / b)) (C ∘ x)) := by
  rw [W, mul_add]
  refine HasSum.sum ?_ ?_
  · have h := hasSum_gaussian_four hb x
    simp_rw [Theta.periodizedGaussian_eq_tprod hb, Finset.prod_mul_distrib] at h
    simpa only [Finset.prod_const, Finset.card_univ, I4, Fintype.card_fin, p, C,
      Function.comp_def, gaussian, Pi.add_apply, shift] using h
  · have h := hasSum_gaussian_four hb (fun i => x i + 1 / 2)
    simp_rw [Theta.periodizedGaussian_add_half_eq_tprod hb, Finset.prod_mul_distrib] at h
    simpa only [Finset.prod_const, Finset.card_univ, I4, Fintype.card_fin, p, C,
      Function.comp_def, gaussian, Pi.add_apply, shift, add_assoc] using h

private lemma W_H_gaussian {b : ℝ} (hb : 0 < b) (x : Vec) :
    W (Real.exp (-π ^ 2 / b)) (C ∘ H x) = W (Real.exp (-π ^ 2 / b)) (C ∘ x) := by
  choose f hf using H_shift
  have hinv : Function.Involutive f := by
    intro k
    apply shift_injective
    rw [hf, hf, H_involutive]
  have h := (hinv.toPerm f).hasSum_iff.mpr (hasSum_gaussian hb (H x))
  have he : gaussian b (H x) ∘ hinv.toPerm f = gaussian b x := by
    funext k
    simp only [Function.comp_apply, Function.Involutive.coe_toPerm, gaussian, hf, ← H_add, H_sq]
  rw [he] at h
  exact mul_left_cancel₀ (pow_ne_zero 4 (Theta.gaussianFactor_pos hb).ne')
    (h.unique (hasSum_gaussian hb x))

/-- Every nome in the open unit interval comes from a positive Gaussian parameter. -/
private lemma exists_parameter {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    ∃ b : ℝ, 0 < b ∧ Real.exp (-π ^ 2 / b) = q := by
  have hn : -π ^ 2 < 0 := neg_neg_of_pos (by positivity)
  refine ⟨-π ^ 2 / Real.log q, div_pos_of_neg_of_neg hn (Real.log_neg hq hq1), ?_⟩
  rw [div_div_cancel₀ hn.ne, Real.exp_log hq]

/-- Hadamard invariance of the Gaussian product for arbitrary angles in turns. -/
theorem W_hadamard {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (a b c d : ℝ) :
    W q (hadamard a b c d) = W q (phases a b c d) := by
  obtain ⟨t, ht, rfl⟩ := exists_parameter hq hq1
  have h₁ : hadamard a b c d = C ∘ H ![a,b,c,d] := by funext i; fin_cases i <;> rfl
  have h₂ : phases a b c d = C ∘ ![a,b,c,d] := by funext i; fin_cases i <;> rfl
  rw [h₁, h₂]
  exact W_H_gaussian ht _

end Torus.Symmetry

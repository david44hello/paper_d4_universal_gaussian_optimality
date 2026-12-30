-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Definitions

/-! The complex characters on the two shells give the real moment equations
after translation to any base point. Conjugation records a minus sign. -/
@[expose] public section
noncomputable section
namespace Torus

open MeasureTheory ComplexConjugate

private def part (b : Bool) (z : ℂ) : ℂ := if b then (z.im : ℂ) else (z.re : ℂ)

private structure NullMean (μ : Measure Point) (f : Point → ℂ) : Prop where
  int : Integrable f μ
  eq : (∫ x, f x ∂μ) = 0

variable {μ : Measure Point}

private theorem NullMean.scale {f : Point → ℂ} (h : NullMean μ f) (r : ℂ) :
    NullMean μ (fun x => r * f x) :=
  ⟨h.int.const_mul _, by rw [integral_const_mul, h.eq, mul_zero]⟩

private theorem NullMean.plus {f g : Point → ℂ} (h : NullMean μ f) (k : NullMean μ g) :
    NullMean μ (fun x => f x + g x) :=
  ⟨h.int.add k.int, by rw [integral_add h.int k.int, h.eq, k.eq, add_zero]⟩

private theorem NullMean.real {f : Point → ℝ} (h : NullMean μ (fun x => (f x : ℂ))) :
    (∫ x, f x ∂μ) = 0 := by
  have e := h.eq
  rw [integral_complex_ofReal] at e
  exact_mod_cast e

private theorem select_part (b : Bool) (u z v : Point → ℂ)
    (h : ∀ s, NullMean μ (fun x => u x * phase s (z x) * v x)) :
    NullMean μ (fun x => u x * part b (z x) * v x) := by
  cases b
  · convert ((h false).scale (1 / 2)).plus ((h true).scale (1 / 2)) using 1
    funext x
    simp only [part, phase, Bool.false_eq_true, ↓reduceIte]
    rw [Complex.re_eq_add_conj]
    ring
  · convert ((h false).scale (-(Complex.I / 2))).plus ((h true).scale (Complex.I / 2)) using 1
    funext x
    simp only [part, phase, Bool.false_eq_true, ↓reduceIte]
    rw [Complex.im_eq_sub_conj]
    simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
    ring

private theorem phase_mul (s : Bool) (z w : ℂ) : phase s (z*w) = phase s z * phase s w := by
  cases s <;> simp [phase]

private theorem phase_norm (s : Bool) (z : ℂ) : ‖phase s z‖ = ‖z‖ := by
  cases s <;> simp [phase]

@[fun_prop] private theorem phase_cont (s : Bool) : Continuous (phase s) := by
  unfold phase
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable [IsProbabilityMeasure μ]

private theorem null_character (f : Point → ℂ) (hf : Continuous f) (hn : ∀ x, ‖f x‖ = 1)
    (he : (∫ x, f x ∂μ) = 0) : NullMean μ f :=
  ⟨(integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => (hn x).le), he⟩

private theorem pair_parts (h : Quadrature μ) (a : Point) (i j : I4)
    (hne : i ≠ j) (b c : Bool) :
    NullMean μ (fun x => part b (rel a x i) * part c (rel a x j)) := by
  have step (s t : Bool) :
      NullMean μ (fun x => phase s (rel a x i) * phase t (rel a x j)) := by
    have hn := null_character _ (by
      exact ((phase_cont s).comp ((continuous_apply i).comp continuous_subtypeVal)).mul
        ((phase_cont t).comp ((continuous_apply j).comp continuous_subtypeVal)))
      (fun x => by simp [phase_norm, x.property.1]) (h.pair i j hne s t)
    convert hn.scale (phase s (conj (a.val i)) * phase t (conj (a.val j))) using 1
    funext x
    simp only [rel, phase_mul]
    ring
  have first (t : Bool) : NullMean μ (fun x => part b (rel a x i) * phase t (rel a x j)) := by
    simpa only [one_mul] using select_part (μ := μ) b (fun _ => 1) (fun x => rel a x i)
      (fun x => phase t (rel a x j)) (fun s => by simpa only [one_mul] using step s t)
  simpa only [mul_one] using select_part (μ := μ) c (fun x => part b (rel a x i))
    (fun x => rel a x j) (fun _ => 1) (fun t => by simpa only [mul_one] using first t)

private theorem tensor_parts (h : Quadrature μ) (a : Point) (b : I4 → Bool) :
    NullMean μ (fun x => ∏ i, part (b i) (rel a x i)) := by
  have raw (s : I4 → Bool) : NullMean μ (fun x => ∏ i, phase (s i) (rel a x i)) := by
    have hn := null_character (fun x => ∏ i, phase (s i) (x.val i)) (by
      apply continuous_finsetProd
      intro i _
      exact (phase_cont _).comp ((continuous_apply _).comp continuous_subtypeVal))
      (fun x => by simp [norm_prod, phase_norm, x.property.1]) (h.signs s)
    convert hn.scale (∏ i, phase (s i) (conj (a.val i))) using 1
    funext x
    simp only [rel, phase_mul, Finset.prod_mul_distrib]
    exact mul_comm _ _
  have row (s t u v : Bool) :
      NullMean μ (fun x => phase s (rel a x 0) * phase t (rel a x 1) *
        phase u (rel a x 2) * phase v (rel a x 3)) := by
    simpa [Fin.prod_univ_four, mul_assoc] using raw ![s,t,u,v]
  have r1 (s t u : Bool) : NullMean μ (fun x => phase s (rel a x 0) * phase t (rel a x 1) *
        phase u (rel a x 2) * part (b 3) (rel a x 3)) := by
    simpa only [mul_one] using select_part (μ := μ) (b 3)
      (fun x => phase s (rel a x 0) * phase t (rel a x 1) * phase u (rel a x 2))
      (fun x => rel a x 3) (fun _ => 1) (fun v => by simpa only [mul_one] using row s t u v)
  have r2 (s t : Bool) : NullMean μ (fun x => phase s (rel a x 0) * phase t (rel a x 1) *
        part (b 2) (rel a x 2) * part (b 3) (rel a x 3)) :=
    select_part (b 2) (fun x => phase s (rel a x 0) * phase t (rel a x 1))
      (fun x => rel a x 2) (fun x => part (b 3) (rel a x 3)) (r1 s t)
  have r3 (s : Bool) : NullMean μ (fun x => phase s (rel a x 0) * part (b 1) (rel a x 1) *
        (part (b 2) (rel a x 2) * part (b 3) (rel a x 3))) :=
    select_part (b 1) (fun x => phase s (rel a x 0)) (fun x => rel a x 1)
      (fun x => part (b 2) (rel a x 2) * part (b 3) (rel a x 3))
      (fun t => by simpa only [mul_assoc] using r2 s t)
  simpa only [Fin.prod_univ_four, one_mul, mul_assoc] using select_part (μ := μ)
    (b 0) (fun _ => 1) (fun x => rel a x 0)
    (fun x => part (b 1) (rel a x 1) * (part (b 2) (rel a x 2) * part (b 3) (rel a x 3)))
    (fun s => by simpa only [one_mul, mul_assoc] using r3 s)

private theorem double_null (h : Quadrature μ) (a : Point) (i : I4) :
    NullMean μ (fun x => rel a x i ^ 2) := by
  have hn := null_character (fun x => x.val i ^ 2)
    (((continuous_apply i).comp continuous_subtypeVal).pow 2)
    (fun x => by simp [norm_pow, x.property.1]) (h.double i)
  convert hn.scale (conj (a.val i) ^ 2) using 1
  funext x
  rw [rel, mul_pow, mul_comm]

private theorem conj_int (a : Point) (i : I4) :
    Integrable (fun x => conj (rel a x i ^ 2)) μ := by
  have hc : Continuous (fun x : Point => rel a x i) :=
    ((continuous_apply i).comp continuous_subtypeVal).mul continuous_const
  have hf : Continuous (fun x : Point => conj (rel a x i ^ 2)) :=
    continuous_star.comp (hc.pow 2)
  exact (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simp [rel_norm])

theorem Quadrature.twoShell (h : Quadrature μ) : TwoShell μ := by
  constructor
  · intro a i
    have hs := double_null h a i
    have hf (x : Point) : ((C a i x ^ 2 : ℝ) : ℂ) =
        1/2 + (1/4 : ℂ) * rel a x i ^ 2 + (1/4 : ℂ) * conj (rel a x i ^ 2) := by
      have hu := unit_eq a x i
      unfold C S at *
      apply Complex.ext <;> simp [sq] <;> nlinarith
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [hf]
    have hsum : Integrable (fun x => (1/2 : ℂ) + (1/4 : ℂ) * rel a x i ^ 2) μ :=
      (integrable_const (1/2 : ℂ)).add (hs.int.const_mul (1/4 : ℂ))
    rw [integral_add hsum ((conj_int a i).const_mul _),
        integral_add (integrable_const (1/2 : ℂ)) (hs.int.const_mul _),
        integral_const_mul, integral_const_mul, integral_conj, hs.eq]
    simp
  · intro a i j
    by_cases he : i = j
    · subst j
      have hs := double_null h a i
      have heq (x : Point) : ((C a i x * S a i x : ℝ) : ℂ) =
          -Complex.I / 4 * rel a x i ^ 2 + Complex.I / 4 * conj (rel a x i ^ 2) := by
        unfold C S
        apply Complex.ext <;> simp [sq] <;> ring
      apply Complex.ofReal_injective
      rw [← integral_complex_ofReal]
      simp_rw [heq]
      rw [integral_add (hs.int.const_mul _) ((conj_int a i).const_mul _),
          integral_const_mul, integral_const_mul, integral_conj, hs.eq]
      simp
    · apply NullMean.real
      simpa [C, S, part] using pair_parts h a i j he false true
  · intro a i j he
    apply NullMean.real
    simpa [C, part] using pair_parts h a i j he false false
  · intro a i j he
    apply NullMean.real
    simpa [S, part] using pair_parts h a i j he true true
  · intro a b
    apply NullMean.real
    simpa [C, S, part, apply_ite Complex.ofReal] using tensor_parts h a b
end Torus

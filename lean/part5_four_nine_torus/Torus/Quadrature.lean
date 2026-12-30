-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Characters
public import Torus.FiniteIntegral
public import Torus.FiniteMoments
public import Torus.Lift

/-! Extremal two-shell probability measures on the reciprocal checkerboard torus. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Weights

@[simp] theorem ternary_zero (a : Point) : ternary a 0 = a := by
  have hu := a.property.2
  apply Subtype.ext
  simp [ternary, project, hu]

def labelWord (l : Label) := point l.1 l.2.1 l.2.2.1 l.2.2.2

def weight (μ : Measure Point) (a : Point) (i : I4) (b c d : Fin 2) :=
  μ.real {node a (i,b,c,d)}

variable {μ : Measure Point} [IsProbabilityMeasure μ] {a : Point}

private theorem root_re (u : ZMod 3) : (root u).re = rc u := by
  unfold root rc
  split <;> simp

private theorem root_im (u : ZMod 3) : (root u).im = rs u := by
  unfold root rs
  split <;> simp

theorem ev_integral (hq : TwoShell μ) (ha : μ.real {a} = 1/9)
    (F : Phases → ℝ) (hsign : ∀ z, F (-z) = F z) :
    ev (weight μ a) (fun u => F (fun i => root (u i))) =
    ∫ x, F (rel a x) ∂μ := by
  have hnode (l : Label) : F (rel a (node a l)) = F (fun i => root (labelWord l i)) := by
    rcases node_rel a l with h | h
    · exact congrArg F h
    · exact (congrArg F h).trans (hsign _)
  have hself : rel a a = fun _ => 1 := funext (rel_self a)
  rw [extremal_integral a _ (node_injective a) (node_ne a) (test_zero a) hq ha]
  simp only [hnode, hself, ev, weight, Fintype.sum_prod_type, labelWord, Pi.zero_apply,
    root_zero]

theorem sign_constraints (hq : TwoShell μ) (ha : μ.real {a} = 1/9) :
    Constraints (weight μ a) := by
  apply constraints_of_moments
  · exact fun _ _ _ _ => measureReal_nonneg
  · simpa using ev_integral hq ha (fun _ => 1) (fun _ => rfl)
  · intro i
    have e := ev_integral hq ha (fun z => (z i).re ^ 2) (by simp)
    simpa only [root_re, C] using e.trans (hq.square a i)
  · intro i j
    have e := ev_integral hq ha (fun z => (z i).re * (z j).im) (by simp)
    simpa only [root_re, root_im] using e.trans (hq.mixed a i j)
  · intro i j hij
    have e := ev_integral hq ha (fun z => (z i).im * (z j).im) (by simp)
    simpa only [root_im] using e.trans (hq.imagPair a i j hij)
  · intro i
    let F : Phases → ℝ := fun z => ∏ j, if j = i then (z j).re else (z j).im
    have hs (z : Phases) : F (-z) = F z := by
      unfold F
      have negIf (j : I4) (x y : ℝ) : (if j = i then -x else -y) = -(if j = i then x else y) :=
        by split <;> rfl
      simp only [Pi.neg_apply, Complex.neg_re, Complex.neg_im, negIf]
      norm_num [Finset.prod_neg]
    have h := hq.tensor a (fun j => decide (j ≠ i))
    have ht : (∫ x, F (rel a x) ∂μ) = 0 := by
      simpa [F, C, S, ite_not] using h
    simpa only [F, root_re, root_im] using (ev_integral hq ha F hs).trans ht

private def whole : Option Label → Word
  | none => 0
  | some l => labelWord l

private theorem whole_injective : Function.Injective whole := by
  intro k l h
  have e : ternary origin (whole k) = ternary origin (whole l) := congrArg _ h
  cases k <;> cases l
  · rfl
  · rw [whole, ternary_zero] at e
    exact (node_ne origin _ e.symm).elim
  · rw [show whole none = 0 from rfl, ternary_zero] at e
    exact (node_ne origin _ e).elim
  · exact congrArg some (node_injective origin e)

private theorem cover_code : ∀ (v : Variant) (s t : ZMod 3),
    ∃ l : Option Label, whole l = codeword v s t := by
  set_option maxHeartbeats 2000000 in
    decide +kernel

private theorem sum_uniform (a : Point) (v : Variant) (f : Point → ℝ) :
    (∑ l : Option Label, uniformWeight v (whole l) * f (ternary a (whole l))) =
      codeAvg a v f := by
  classical
  simp_rw [uniformWeight_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  obtain ⟨k,hk⟩ := cover_code v s t
  rw [Finset.sum_eq_single k]
  · simp [hk]
  · intro l _ hl
    have hn : whole l ≠ codeword v s t := fun he => hl (whole_injective (he.trans hk.symm))
    simp [hn]
  · simp

theorem extremal_mixture (hq : TwoShell μ) (ha : μ.real {a} = 1/9) : Mixture μ a := by
  obtain ⟨p, hp, hp1, he⟩ := decompose _ (sign_constraints hq ha)
  refine ⟨p, hp, hp1, fun f => ?_⟩
  calc
    _ = ∑ l : Option Label, (∑ v, p v * uniformWeight v (whole l)) *
          f (ternary a (whole l)) := by
        rw [extremal_integral a _ (node_injective a) (node_ne a) (test_zero a) hq ha,
          Fintype.sum_option]
        simp only [whole, mixture_zero hp1, ternary_zero, labelWord, ← he, weight]
        rfl
    _ = ∑ v, p v * codeAvg a v f := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, sum_uniform]

/-- Theorem 2. The atom is arbitrary. The same mixture coefficients
work simultaneously for all test functions, including indicators. -/
theorem theorem2 (μ : Measure Point) [IsProbabilityMeasure μ] (h : Quadrature μ) (a : Point) :
    μ.real {a} ≤ 1 / 9 ∧ (μ.real {a} = 1 / 9 → Mixture μ a) :=
  ⟨atom_le h.twoShell a, extremal_mixture h.twoShell⟩

end Torus

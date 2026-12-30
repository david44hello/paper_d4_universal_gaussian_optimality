-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Atom

@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory Filter

variable {μ : Measure Point} [IsProbabilityMeasure μ]

/-- An almost sure finite support suffices for a quadrature formula for every
real function. In particular this does not require assuming atomicity beforehand. -/
theorem supported_integral {ι : Type} [Fintype ι] (p : ι → Point)
    (hinj : Function.Injective p) (h : ∀ᵐ x ∂μ, ∃ i, p i = x) (f : Point → ℝ) :
    (∫ x, f x ∂μ) = ∑ i, μ.real {p i} * f (p i) := by
  classical
  let g (i : ι) : Point → ℝ := ({p i} : Set Point).indicator (fun _ => f (p i))
  have hg (i : ι) : Integrable (g i) μ :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have he : f =ᵐ[μ] fun x => ∑ i, g i x := by
    filter_upwards [h] with x hx
    obtain ⟨j,rfl⟩ := hx
    rw [Finset.sum_eq_single j]
    · simp [g]
    · intro i _ hne
      have : p j ≠ p i := fun heq => hne (hinj heq.symm)
      simp [g, this]
    · simp
  rw [integral_congr_ae he, integral_finsetSum _ (fun i _ => hg i)]
  exact Finset.sum_congr rfl fun i _ => by
    unfold g
    rw [integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul]

theorem extremal_integral {ι : Type} [Fintype ι] (a : Point) (p : ι → Point)
    (hinj : Function.Injective p) (hne : ∀ i, p i ≠ a)
    (hz : ∀ x, test a x = 0 → ∃ i, p i = x)
    (hq : TwoShell μ) (ha : μ.real {a} = 1/9) (f : Point → ℝ) :
    (∫ x, f x ∂μ) = 1/9 * f a + ∑ i, μ.real {p i} * f (p i) := by
  let u : Option ι → Point := fun l => Option.elim l a p
  have hu : Function.Injective u := by
    rintro (_|i) (_|j) he
    · rfl
    · exact (hne j he.symm).elim
    · exact (hne i he).elim
    · exact congrArg some (hinj he)
  have hs : ∀ᵐ x ∂μ, ∃ i, u i = x := by
    filter_upwards [extremal_ae hq a ha] with x hx
    rcases hx with rfl | hzero
    · exact ⟨none, rfl⟩
    obtain ⟨i, hi⟩ := hz x hzero
    exact ⟨some i, hi⟩
  rw [supported_integral u hu hs f, Fintype.sum_option]
  simp [u, ha]

end Torus

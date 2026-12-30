-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Statements
public import Torus.Nine
public import Torus.ConcreteDefs

/-! The three scalar comparisons imply the exact supporting plane once
the symmetry, continuity and stationary-point tests hold. -/
@[expose] public section
noncomputable section
namespace Torus
open MeasureTheory
open scoped Real

def cosines (z : Point × Point) : Chamber.Vec := fun i => C z.2 i z.1

theorem cosines_mem (z : Point × Point) : cosines z ∈ Chamber.cube :=
  ⟨fun i => (abs_le.mp (C_bound z.2 z.1 i)).1, fun i => (abs_le.mp (C_bound z.2 z.1 i)).2⟩

theorem target_to_zero (z : Point × Point) (h : Chamber.Target (cosines z)) :
    test z.2 z.1 = 0 := by
  let g (u : Chamber.Vec) := 1 + 4 * (∑ i, u i)^2 + 16 * ∏ i, u i
  have hg : test z.2 z.1 = g (cosines z) := by
    simp only [test, g, Fin.sum_univ_four, Fin.prod_univ_four, cosines]
    ring
  obtain ⟨σ, he⟩ := h
  have hσ (u : Chamber.Vec) : g (u ∘ σ) = g u := by
    simp only [g, Function.comp_apply, Equiv.sum_comp, Equiv.prod_comp]
  rw [hg, ← hσ (cosines z)]
  rcases he with he | he <;> rw [he] <;>
    norm_num [g, Fin.sum_univ_four, Fin.prod_univ_four, Chamber.targetVec]

theorem E_tuple (u : Chamber.Vec) :
    Chamber.E u = u 0*u 1 + u 0*u 2 + u 0*u 3 + u 1*u 2 + u 1*u 3 + u 2*u 3 := by
  rw [Chamber.E, Fin.sum_univ_four,
    show Finset.Ioi (0 : I4) = {1,2,3} by decide,
    show Finset.Ioi (1 : I4) = {2,3} by decide,
    show Finset.Ioi (2 : I4) = {3} by decide, show Finset.Ioi (3 : I4) = ∅ by decide]
  norm_num
  ring

theorem E_zero (z : Point × Point) (h : test z.2 z.1 = 0) :
    rootSum z = -3/4 := by
  change Chamber.E (cosines z) = _
  rw [E_tuple]
  have hh := (Polynomial.eq_zero_iff (C_bound z.2 z.1 0) (C_bound z.2 z.1 1)
    (C_bound z.2 z.1 2) (C_bound z.2 z.1 3)).mp h
  rcases hh with h|h|h|h|h|h|h|h <;> rcases h with ⟨h₀,h₁,h₂,h₃⟩ <;>
    norm_num [cosines, h₀,h₁,h₂,h₃]

theorem residual_eq (q B : ℝ) (z : Point × Point) :
    residual q B z = Chamber.F q B (cosines z) - (target q + 3/4 * B) := by
  change kernel q z - target q - B * (rootSum z + 3/4) =
    kernel q z - B * rootSum z - (target q + 3/4 * B)
  ring

theorem plane_from_curves {q B : ℝ} (hb : 0 < B)
    (sym : Chamber.Symmetries (Chamber.F q B))
    (ex : Chamber.Exclusions (Chamber.F q B))
    (cont : ContinuousOn (Chamber.F q B) Chamber.cube)
    (hc : Chamber.CurveBounds (Chamber.F q B) (target q + 3/4 * B))
    (he : Chamber.CurveEquality (Chamber.F q B) (target q + 3/4 * B)) :
    SupportingPlane q B := by
  have hall := Chamber.reduction sym ex cont hc
  refine ⟨hb, fun z => ?_, fun z => ⟨fun hz => ?_, fun hz => ?_⟩⟩
  · rw [residual_eq]
    exact sub_nonneg.mpr (hall _ (cosines_mem z))
  · rw [residual_eq] at hz
    exact target_to_zero z (Chamber.reduction_eq sym ex hall he (cosines_mem z) (sub_eq_zero.mp hz))
  · rw [residual, E_zero z hz, show kernel q z = target q from kernel_eq_of_test q hz]
    ring

theorem nine_attained (a : Point) (v : Weights.Variant) : ∃ x : Fin 9 → Point,
    Set.range x = Set.range (code a v) := by
  let e := Fintype.equivFinOfCardEq (show Fintype.card Grid = 9 by norm_num [Grid, ZMod.card])
  refine ⟨code a v ∘ e.symm, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact ⟨e.symm i,rfl⟩
  · rintro _ ⟨j,rfl⟩
    exact ⟨e j, by simp⟩

theorem theorem1_of_planes
    (hs : ∀ q : ℝ, 0 < q → q < 1 → ∃ B : ℝ, SupportingPlane q B) : Theorem1 := by
  intro b hb
  obtain ⟨B,h⟩ := hs _ (Real.exp_pos _) (Theta.nome_lt_one hb)
  obtain ⟨hl,hm⟩ := nine_at_rate hb h
  refine ⟨fun x => ⟨(hl x).1, (hl x).2, ?_⟩,hm,four_point_minimum_iff hb⟩
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := nine_attained origin (0,0,0)
    have hv := (hl y).2.mpr ⟨origin,(0,0,0),hy⟩
    exact (hl x).2.mp (le_antisymm ((hx y).trans_eq hv) (hl x).1)
  · intro hx y
    exact ((hl x).2.mpr hx).trans_le (hl y).1

end Torus

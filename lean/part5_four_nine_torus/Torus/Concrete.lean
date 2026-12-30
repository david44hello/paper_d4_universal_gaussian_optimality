-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.Chamber
public import Torus.Four
public import Torus.ConcreteDefs
public import Torus.ConcreteThree
public import Torus.ConcreteTwo
public import Torus.ConcreteAxis

@[expose] public section
noncomputable section
namespace Torus.Chamber

/-!
# Part III for the concrete checkerboard product

`concrete_exclusions` uses the two symmetries, the Part II triple-angle
exclusion and the first curve's endpoint bound. `concrete_reduction` and
`concrete_reduction_eq` take the latter directly from the curve estimates.
-/

open Set

variable {q B : ℝ}

theorem continuousOn_p (hq : 0 < q) (hq1 : q < 1) :
    ContinuousOn (p q) (Icc (-1:ℝ) 1) :=
  fun _ hx => (hasDerivAt_p hq hq1 hx.1).continuousAt.continuousWithinAt

theorem continuousOn_W (hq : 0 < q) (hq1 : q < 1) : ContinuousOn (W q) cube := by
  intro u hu
  have hp (i : Fin 4) : ContinuousAt (fun x : Vec => p q (x i)) u :=
    (hasDerivAt_p hq hq1 (hu.1 i)).continuousAt.comp (f := fun w : Vec => w i)
      (continuous_apply i).continuousAt
  have hn (i : Fin 4) : ContinuousAt (fun x : Vec => p q (-x i)) u :=
    (hasDerivAt_p hq hq1 ((neg_mem_cube hu).1 i)).continuousAt.comp (f := fun w : Vec => -w i)
      (continuous_apply i).continuousAt.neg
  change ContinuousWithinAt (fun w => W q w) cube u
  simp only [W,I4,Fin.prod_univ_four]
  exact ((((hp 0).mul (hp 1)).mul (hp 2)).mul (hp 3) |>.add
    ((((hn 0).mul (hn 1)).mul (hn 2)).mul (hn 3))).continuousWithinAt

theorem continuous_E : Continuous E := by
  simp only [show E = fun u => u 0*u 1 + u 0*u 2 + u 0*u 3 +
    u 1*u 2 + u 1*u 3 + u 2*u 3 from funext E_eq]
  fun_prop

theorem continuousOn_F (hq : 0 < q) (hq1 : q < 1) (B : ℝ) : ContinuousOn (F q B) cube :=
  (continuousOn_W hq hq1).sub (continuousOn_const.mul continuous_E.continuousOn)

/-- The local exclusions for the actual objective W - B E. -/
theorem concrete_exclusions (hq : 0 < q) (hq1 : q < 1)
    (symW : Symmetries (W q)) (symF : Symmetries (F q B))
    (triple : ∀ x y : ℝ, 1/2 < x → x < 1 → -1 < y → y < x →
      ¬ IsMinOn (F q B) cube ![y,x,x,x])
    (hend : F q B targetVec ≤ F q B ![-1,1,1,1]) : Exclusions (F q B) where
  three _ hu hm := noThree_concrete hq hq1 symF hu hm
  pairs _ hu hm := noPairs_concrete hq hq1 hu hm
  triple := triple
  twoZero _ ht ht' := twoZero_concrete hq hq1 B symW ⟨ht,ht'⟩
  axis _ ht _ := axis_concrete hq hq1 symF hend ht
  positive _ hx hx' := positive_concrete hq hq1 B hx hx'

theorem concrete_reduction (hq : 0 < q) (hq1 : q < 1)
    (symW : Symmetries (W q)) (symF : Symmetries (F q B))
    (triple : ∀ x y : ℝ, 1/2 < x → x < 1 → -1 < y → y < x →
      ¬ IsMinOn (F q B) cube ![y,x,x,x])
    (bounds : CurveBounds (F q B) (F q B targetVec)) :
    ∀ u ∈ cube, F q B targetVec ≤ F q B u :=
  reduction symF (concrete_exclusions hq hq1 symW symF triple
    (bounds.first 1 ⟨by norm_num, le_rfl⟩)) (continuousOn_F hq hq1 B) bounds

theorem concrete_reduction_eq (hq : 0 < q) (hq1 : q < 1)
    (symW : Symmetries (W q)) (symF : Symmetries (F q B))
    (triple : ∀ x y : ℝ, 1/2 < x → x < 1 → -1 < y → y < x →
      ¬ IsMinOn (F q B) cube ![y,x,x,x])
    (bounds : CurveBounds (F q B) (F q B targetVec))
    (eq : CurveEquality (F q B) (F q B targetVec)) {u : Vec} (hu : u ∈ cube) :
    F q B u = F q B targetVec ↔ Target u := by
  constructor
  · exact reduction_eq symF (concrete_exclusions hq hq1 symW symF triple
      (bounds.first 1 ⟨by norm_num, le_rfl⟩))
      (concrete_reduction hq hq1 symW symF triple bounds) eq hu
  · rintro ⟨σ,he⟩
    rw [← symF.perm u σ]
    rcases he with he | he
    · rw [he]
    · rw [he, symF.neg]

end Torus.Chamber

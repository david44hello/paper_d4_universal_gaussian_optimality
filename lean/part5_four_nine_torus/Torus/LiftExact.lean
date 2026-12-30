-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.LiftPhases

/-! From an arbitrary ordering and arbitrary representatives of the torus
minimizers to a bijective labeling of the checkerboard lattice. -/
@[expose] public section
noncomputable section
namespace Torus.Transfer
open Weights

private theorem exact_mem {m : ℕ} (p : Fin m → V) (x : V) :
    x ∈ Set.range (exactList p).pt ↔ projectPoint m x ∈ Set.range (projectPoint m ∘ p) := by
  constructor
  · rintro ⟨⟨i,z⟩,rfl⟩
    exact ⟨i, ((projectPoint_eq_iff m _ _).mpr ⟨z,rfl⟩).symm⟩
  · rintro ⟨i,hi⟩
    obtain ⟨z,hz⟩ := (projectPoint_eq_iff m x (p i)).mp hi.symm
    exact ⟨(i,z), hz.symm⟩

private theorem exact_injective {m : ℕ} (p : Fin m → V)
    (h : Function.Injective (projectPoint m ∘ p)) : Function.Injective (exactList p).pt := by
  rintro ⟨i,z⟩ ⟨j,w⟩ he
  change p i + gamma m z = p j + gamma m w at he
  have hi : projectPoint m (p i + gamma m z) = projectPoint m (p i) :=
    (projectPoint_eq_iff m _ _).mpr ⟨z,rfl⟩
  have hj : projectPoint m (p j + gamma m w) = projectPoint m (p j) :=
    (projectPoint_eq_iff m _ _).mpr ⟨w,rfl⟩
  rw [he, hj] at hi
  have hij : i = j := h hi.symm
  subst j
  have hzw : z = w := Subtype.ext (smul_right_injective V (scale_pos m).ne' (add_left_cancel he))
  rw [hzw]

private theorem of_cover {m : ℕ} (p : Fin m → V)
    (h : Function.Injective (projectPoint m ∘ p)) (U : Rotation) (t : V)
    (hc : ∀ x, projectPoint m x ∈ Set.range (projectPoint m ∘ p) ↔
      ∃ w, t + U (checkerPoint w) = x) :
    Congruent (exactList p) := by
  let f := (exactList p).pt
  let g (w : Checker) := t + U (checkerPoint w)
  have hr : Set.range g = Set.range f := by
    ext x
    exact ((exact_mem p x).trans (hc x)).symm
  have hf : Function.Injective f := exact_injective p h
  have hg : Function.Injective g := by
    intro u v he
    have hv : checkerPoint u = checkerPoint v := U.injective (add_left_cancel he)
    exact Subtype.ext (funext fun i => Int.cast_injective (α := ℝ)
      (congrArg (fun x : V => x i) hv))
  let A := Equiv.ofInjective g hg
  let B := Equiv.ofInjective f hf
  let C : Set.range g ≃ Set.range f :=
    ⟨fun x => ⟨x.val, hr ▸ x.property⟩, fun y => ⟨y.val, hr.symm ▸ y.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  let e := A.trans (C.trans B.symm)
  refine ⟨U, t, e, fun w => ?_⟩
  have he : B (e w) = C (A w) := B.apply_symm_apply _
  exact congrArg Subtype.val he

private theorem nine_inj {x : Fin 9 → Point} {a : Point} {v : Variant}
    (hr : Set.range x = Set.range (code a v)) : Function.Injective x := by
  classical
  have hn := Set.ncard_range_of_injective (show Function.Injective (code a v)
    from ternary_codeword_injective a v)
  rw [← hr, Nat.card_eq_fintype_card] at hn
  have hc : (Finset.univ.image x).card = (Finset.univ : Finset (Fin 9)).card := by
    rw [← Set.ncard_coe_finset]
    simpa [Grid, ZMod.card] using hn
  exact fun _ _ he => (Finset.card_image_iff.mp hc) (Finset.mem_univ _) (Finset.mem_univ _) he

theorem lift_nine (p : Fin 9 → V) (h : IsNineTranslate (projectPoint 9 ∘ p)) :
    Congruent (exactList p) := by
  obtain ⟨a,v,hr⟩ := h
  refine of_cover p (nine_inj hr) (six.trans (signed v)) (center 9 a) ?_
  intro x
  rw [hr]
  constructor
  · rintro ⟨⟨s,t⟩,he⟩
    obtain ⟨s,rfl⟩ := ZMod.intCast_surjective s
    obtain ⟨t,rfl⟩ := ZMod.intCast_surjective t
    have hp := (projection_grid a v s t).trans he
    obtain ⟨z,hz⟩ := (projectPoint_eq_iff 9 x _).mp hp.symm
    obtain ⟨w,hw⟩ := grid_in_six s t ⟨signed v z.val, signed_period v z⟩
    refine ⟨w, ?_⟩
    change center 9 a + signed v (six (checkerPoint w)) = x
    rw [hw, map_smul, map_add, signed_twice, smul_add, hz, gamma, add_assoc]
  · rintro ⟨w,rfl⟩
    obtain ⟨s,t,z,hz⟩ := six_in_grid w
    refine ⟨(s,t), ?_⟩
    rw [← projection_grid]
    symm
    apply (projectPoint_eq_iff 9 _ _).mpr
    refine ⟨⟨signed v z.val, signed_period v z⟩, ?_⟩
    change center 9 a + signed v (six (checkerPoint w)) = _
    rw [hz, map_smul, map_add, smul_add, gamma, add_assoc]

theorem lift_four (p : Fin 4 → V) (h : IsFourTranslate (projectPoint 4 ∘ p)) :
    Congruent (exactList p) := by
  obtain ⟨a,σ,he⟩ := h
  have hinj : Function.Injective (projectPoint 4 ∘ p) := by
    rw [show projectPoint 4 ∘ p = fourTranslate a ∘ σ from funext he]
    exact (fourTranslate_injective a).comp σ.injective
  refine of_cover p hinj (LinearIsometryEquiv.refl ℝ V) (center 4 a) ?_
  intro x
  constructor
  · rintro ⟨i,hi⟩
    have hp := (projection_half a (σ i)).trans ((he i).symm.trans hi)
    obtain ⟨z,hz⟩ := (projectPoint_eq_iff 4 x _).mp hp.symm
    obtain ⟨w,hw⟩ := half_in_checker (σ i) z
    refine ⟨w, ?_⟩
    change center 4 a + checkerPoint w = x
    rw [hw, smul_add, hz, gamma, add_assoc]
  · rintro ⟨w,rfl⟩
    obtain ⟨k,z,hz⟩ := checker_in_half w
    refine ⟨σ.symm k, ?_⟩
    rw [he, σ.apply_symm_apply, ← projection_half]
    symm
    apply (projectPoint_eq_iff 4 _ _).mpr
    refine ⟨z, ?_⟩
    change center 4 a + checkerPoint w = _
    rw [hz, smul_add, gamma, add_assoc]

end Torus.Transfer

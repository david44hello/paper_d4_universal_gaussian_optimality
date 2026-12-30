-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Stationary
public import Torus.Hot

/-! Orientation and scaling of the three curves, and the upper parameter range. -/
@[expose] public section
noncomputable section
namespace Torus

open Chamber (F E)
open Set

variable {q B : ℝ}

theorem hot_stationary (hq : 0 < q) (h1 : q < 1) : Hot.Stationary q := by
  have ha : Hot.a q = fun n => Chamber.dFactor (Theta.r q n) (-1/2) := by
    funext n
    rw [Hot.a, Chamber.dFactor, show 1 + Theta.r q n * (-1/2) = 1 - Theta.r q n / 2 by ring]
  have hb : Hot.b q = fun n => Chamber.dFactor (Theta.r q n) (1/2) := by
    funext n
    rw [Hot.b, Chamber.dFactor, show 1 + Theta.r q n * (1/2) = 1 + Theta.r q n / 2 by ring]
  rw [Hot.Stationary, Hot.P, Hot.Q, Hot.T, ha, hb]
  exact stationary hq h1

def arcDiff (q B : ℝ) (c : Chamber.Vec) := W q c - target q - B * (E c + 3/4)

structure ArcTests (q B : ℝ) : Prop where
  first : ∀ z ∈ Icc (0 : ℝ) 2, 0 ≤ arcDiff q B (Hot.row1 z) ∧
    (arcDiff q B (Hot.row1 z) = 0 ↔ z = 1)
  second : ∀ z ∈ Icc (1 : ℝ) 2, 0 ≤ arcDiff q B (Hot.row2 z) ∧
    (arcDiff q B (Hot.row2 z) = 0 ↔ z = 1)
  third : ∀ z ∈ Icc (0 : ℝ) 2, 0 < arcDiff q B (Hot.row3 z)

theorem upper_arcs (h : 17/20 ≤ q) (h1 : q < 1) : ArcTests q (Hot.slope q) := by
  have s := hot_stationary (by linarith : 0 < q) h1
  exact ⟨fun _ hz => Hot.row1_sharp h h1 s hz,
    fun _ hz => Hot.row2_sharp h h1 s hz, fun _ hz => Hot.row3_strict h h1 s hz⟩

theorem ArcTests.pos (h : ArcTests q B) (hq : 0 < q) (h1 : q < 1) : 0 < B := by
  have h₂ := h.third 2 (by norm_num)
  rw [show Hot.row3 2 = ![1,-1,1,-1] by norm_num [Hot.row3]] at h₂
  exact third_forces_pos hq h1 h₂

private theorem curve_shift (q B : ℝ) (c : Chamber.Vec) :
    arcDiff q B c = F q B c - (target q + 3/4*B) := by
  unfold F arcDiff
  ring

theorem ArcTests.curves (h : ArcTests q B) (hq : 0 < q) (h1 : q < 1) :
    Chamber.CurveBounds (F q B) (target q + 3/4*B) ∧
      Chamber.CurveEquality (F q B) (target q + 3/4*B) := by
  have hfirst (x : ℝ) (hx : x ∈ Icc (1/2 : ℝ) 1) :
      target q + 3/4*B ≤ F q B ![-1,x,x,x] ∧
      (F q B ![-1,x,x,x] = target q + 3/4*B → x = 1/2) := by
    have hm := h.second (2*x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hs : Hot.row2 (2*x) = -(![-1,x,x,x] : Chamber.Vec) := by
      funext i
      fin_cases i <;> simp [Hot.row2] <;> ring
    rw [hs, curve_shift, (sym_F hq h1 B).neg, sub_nonneg, sub_eq_zero] at hm
    exact ⟨hm.1, fun he => by linarith only [hm.2.mp he]⟩
  have hsecond (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 0) :
      target q + 3/4*B ≤ F q B ![1,x,x,2*x^2-1] ∧
      (F q B ![1,x,x,2*x^2-1] = target q + 3/4*B → x = -1/2) := by
    have hm := h.first (-2*x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hs : Hot.row1 (-2*x) = ![1,x,x,2*x^2-1] := by
      funext i
      fin_cases i <;> simp [Hot.row1]
      ring
    rw [hs, curve_shift, sub_nonneg, sub_eq_zero] at hm
    exact ⟨hm.1, fun he => by linarith only [hm.2.mp he]⟩
  have hthird (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      target q + 3/4*B < F q B ![1,-1,x,-x] := by
    have hm := h.third (2*x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [show Hot.row3 (2*x) = ![1,-1,x,-x] by
      funext i
      fin_cases i <;> simp [Hot.row3]
      ring, curve_shift, sub_pos] at hm
    exact hm
  exact ⟨⟨fun x hx => (hfirst x hx).1, fun x hx => (hsecond x hx).1,
    fun x hx => (hthird x hx).le⟩, ⟨fun x hx => (hfirst x hx).2,
    fun x hx => (hsecond x hx).2, fun x hx => (hthird x hx).ne'⟩⟩

theorem ArcTests.plane (h : ArcTests q B) (hq : 0 < q) (h1 : q < 1)
    (ex : Chamber.Exclusions (F q B)) : SupportingPlane q B :=
  plane_from_curves (h.pos hq h1) (sym_F hq h1 B) ex (cont_F hq h1 B)
    (h.curves hq h1).1 (h.curves hq h1).2

end Torus

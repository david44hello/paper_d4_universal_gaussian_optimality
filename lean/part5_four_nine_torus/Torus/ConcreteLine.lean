-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteDeriv

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## Directional derivatives in the cosine cube -/

def A (q : ℝ) (u : Vec) := ∏ i, p q (u i)

def line (u v : Vec) (s : ℝ) : Vec := fun i => u i + v i * s

def crossE (u v : Vec) := v 0 * (u 1 + u 2 + u 3) + v 1 * (u 0 + u 2 + u 3) +
  v 2 * (u 0 + u 1 + u 3) + v 3 * (u 0 + u 1 + u 2)

def L (q : ℝ) (u v : Vec) := ∑ i, D q (u i) * v i
def L2 (q : ℝ) (u v : Vec) := ∑ i, D2 q (u i) * (v i)^2

def dF (q B : ℝ) (u v : Vec) :=
  A q u * L q u v + A q (-u) * L q (-u) (-v) - B * crossE u v

def ddF (q B : ℝ) (u v : Vec) :=
  A q u * ((L q u v)^2 - L2 q u v) +
    A q (-u) * ((L q (-u) (-v))^2 - L2 q (-u) (-v)) - B * (2 * E v)

variable {q B s : ℝ} {u v : Vec}

theorem cube_iff {u : Vec} : u ∈ cube ↔ ∀ i, u i ∈ Icc (-1:ℝ) 1 :=
  ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

theorem cube_four {x y z w : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1)
    (hz : z ∈ Icc (-1:ℝ) 1) (hw : w ∈ Icc (-1:ℝ) 1) : ![x,y,z,w] ∈ cube := by
  rw [cube_iff]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz
  · exact hw

theorem neg_mem_cube (hu : u ∈ cube) : -u ∈ cube := by
  rw [cube_iff] at *
  intro i
  rw [Pi.neg_apply]
  exact ⟨by linarith [(hu i).2], by linarith [(hu i).1]⟩

theorem A_pos (hq : 0 < q) (hq1 : q < 1) (hu : u ∈ cube) : 0 < A q u :=
  Finset.prod_pos fun i _ => p_pos hq hq1 (hu.1 i)

theorem W_eq (q : ℝ) (u : Vec) : W q u = A q u + A q (-u) := rfl

theorem E_eq (u : Vec) : E u =
    u 0*u 1 + u 0*u 2 + u 0*u 3 + u 1*u 2 + u 1*u 3 + u 2*u 3 := by
  unfold E
  rw [Fin.sum_univ_four]
  rw [show Finset.Ioi (0:Fin 4) = {1,2,3} by decide,
      show Finset.Ioi (1:Fin 4) = {2,3} by decide,
      show Finset.Ioi (2:Fin 4) = {3} by decide,
      show Finset.Ioi (3:Fin 4) = ∅ by decide]
  simp
  ring

@[simp] theorem line_zero (u v : Vec) : line u v 0 = u := by
  funext i
  simp [line]

theorem line_neg (u v : Vec) (s : ℝ) : line (-u) (-v) s = -line u v s := by
  funext i
  simp only [line, Pi.neg_apply]
  ring

theorem deriv_coord (u v : Vec) (s : ℝ) (i : Fin 4) :
    HasDerivAt (fun t => line u v t i) (v i) s := by
  simpa [line] using ((hasDerivAt_id' s).const_mul (v i)).const_add (u i)

theorem hasDerivAt_E_line (u v : Vec) (s : ℝ) :
    HasDerivAt (fun t => E (line u v t)) (crossE (line u v s) v) s := by
  have he : (fun t => E (line u v t)) = (fun t => E u + crossE u v * t + E v * t^2) := by
    funext t
    simp only [line, E_eq, crossE]
    ring
  rw [he]
  convert (((hasDerivAt_id' s).const_mul (crossE u v)).const_add (E u)).add
    (((hasDerivAt_id' s).pow 2).const_mul (E v)) using 1
  simp only [E_eq, line, crossE]
  ring

theorem hasDerivAt_crossE_line (u v : Vec) :
    HasDerivAt (fun t => crossE (line u v t) v) (2 * E v) 0 := by
  have he : (fun t => crossE (line u v t) v) = (fun t => crossE u v + 2 * E v * t) := by
    funext t
    simp only [line, E_eq, crossE]
    ring
  rw [he]
  simpa using ((hasDerivAt_id' (0:ℝ)).const_mul (2*E v)).const_add (crossE u v)

theorem hasDerivAt_A_line (hq : 0 < q) (hq1 : q < 1)
    (hs : ∀ i, line u v s i ∈ domain q) :
    HasDerivAt (fun t => A q (line u v t))
      (A q (line u v s) * L q (line u v s) v) s := by
  have hd (i : Fin 4) := (hasDerivAt_p_domain hq hq1 (hs i)).comp
    (h := fun t => line u v t i) s (deriv_coord u v s i)
  simp only [A, L, Fin.prod_univ_four, Fin.sum_univ_four]
  convert (((hd 0).mul (hd 1)).mul (hd 2)).mul (hd 3) using 1
  all_goals try rfl
  simp only [Function.comp_def, Pi.mul_apply]
  ring

theorem hasDerivAt_L_line (hq : 0 < q) (hq1 : q < 1) (hu : u ∈ cube) (v : Vec) :
    HasDerivAt (fun t => L q (line u v t) v) (-L2 q u v) 0 := by
  have hd (i : Fin 4) : HasDerivAt (fun t => D q (line u v t i) * v i)
      (-(D2 q (u i) * (v i)^2)) 0 := by
    have h₀ : -1 ≤ line u v 0 i := by rw [line_zero]; exact hu.1 i
    convert ((hasDerivAt_D hq hq1 h₀).comp (h := fun t => line u v t i)
      0 (deriv_coord u v 0 i)).mul_const (v i) using 1
    all_goals try rfl
    rw [line_zero]
    ring
  unfold L L2
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (fun i _ => hd i)

theorem hasDerivAt_F_line (hq : 0 < q) (hq1 : q < 1) (B : ℝ)
    (hs : ∀ i, line u v s i ∈ domain q) (hn : ∀ i, -line u v s i ∈ domain q) :
    HasDerivAt (fun t => F q B (line u v t)) (dF q B (line u v s) v) s := by
  have hn' : ∀ i, line (-u) (-v) s i ∈ domain q := by rw [line_neg]; exact hn
  have hd := ((hasDerivAt_A_line hq hq1 hs).add (hasDerivAt_A_line hq hq1 hn')).sub
    ((hasDerivAt_E_line u v s).const_mul B)
  simp only [line_neg] at hd
  exact hd

theorem hasDerivAt_F_line_zero (hq : 0 < q) (hq1 : q < 1) (B : ℝ)
    (hu : u ∈ cube) (v : Vec) :
    HasDerivAt (fun t => F q B (line u v t)) (dF q B u v) 0 := by
  have h : line u v 0 ∈ cube := by rwa [line_zero]
  simpa using hasDerivAt_F_line (u := u) (v := v) (s := 0) hq hq1 B
    (fun i => mem_domain hq hq1 (h.1 i)) (fun i => mem_domain hq hq1 ((neg_mem_cube h).1 i))

theorem hasDerivAt_dF_line (hq : 0 < q) (hq1 : q < 1) (B : ℝ)
    (hu : u ∈ cube) (v : Vec) :
    HasDerivAt (fun t => dF q B (line u v t) v) (ddF q B u v) 0 := by
  have hA (w b : Vec) (hw : w ∈ cube) : HasDerivAt (fun t => A q (line w b t))
      (A q w * L q w b) 0 := by
    have h : ∀ i, line w b 0 i ∈ domain q := by
      rw [line_zero]
      exact fun i => mem_domain hq hq1 (hw.1 i)
    simpa using hasDerivAt_A_line hq hq1 h
  have hd := (((hA u v hu).mul (hasDerivAt_L_line hq hq1 hu v)).add
      ((hA (-u) (-v) (neg_mem_cube hu)).mul
        (hasDerivAt_L_line hq hq1 (neg_mem_cube hu) (-v)))).sub
          ((hasDerivAt_crossE_line u v).const_mul B)
  simp only [line_neg, line_zero] at hd
  convert hd using 1
  all_goals try rfl
  unfold ddF
  ring

theorem line_second_nonneg (hq : 0 < q) (hq1 : q < 1) (hu : u ∈ cube)
    (hm : IsMinOn (F q B) cube u) (hv : ∀ᶠ t in 𝓝 (0:ℝ), line u v t ∈ cube) :
    0 ≤ ddF q B u v := by
  apply second_nonneg (f := fun t => F q B (line u v t)) _ _ (hasDerivAt_dF_line hq hq1 B hu v)
  · change ∀ᶠ t in 𝓝 (0:ℝ), F q B (line u v 0) ≤ F q B (line u v t)
    rw [line_zero]
    exact hv.mono fun _ ht => isMinOn_iff.mp hm _ ht
  · filter_upwards [hv] with s hs
    exact hasDerivAt_F_line hq hq1 B (fun i => mem_domain hq hq1 (hs.1 i))
      (fun i => mem_domain hq hq1 ((neg_mem_cube hs).1 i))

end Torus.Chamber

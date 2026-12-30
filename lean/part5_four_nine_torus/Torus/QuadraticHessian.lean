-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.QuadraticTaylor

/-! # Part V.5. Positivity in the three symmetry subspaces -/

@[expose] public section
noncomputable section
namespace Torus.Quadratic

open Chamber Filter Set Topology
variable {q B : ℝ}

def parallelCoeff (q B : ℝ) := form q B ![0,-1,-1,-1]
def planeCoeff (q B : ℝ) := form q B ![0,-1,-1,2]

/-- The last three coordinates split into the common direction and its
orthogonal complement. The first coordinate of v is a squared scale. -/
theorem split_form (q B : ℝ) (v : Vec) :
    form q B v = axis q B * v 0 +
      parallelCoeff q B / 9 * (v 1 + v 2 + v 3)^2 +
      planeCoeff q B / 18 * ((v 1 - v 2)^2 + (v 2 - v 3)^2 + (v 3 - v 1)^2) := by
  norm_num [parallelCoeff, planeCoeff, form, ddF, L, L2, E_eq, velocity, base,
    Fin.sum_univ_four]
  ring

private theorem small : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioo (0:ℝ) (1/4) :=
  Ioo_mem_nhdsGT (by norm_num)

private theorem path_limit (hq : 0 < q) (h1 : q < 1) (B : ℝ)
    (v : ℝ → Vec) (hv : Continuous v) (hm : ∀ t ∈ Ioo (0:ℝ) (1/4), path t (v t) ∈ cube) :
    Tendsto (fun t ↦ 2 * gap q B (path t (v t)) / t^2)
      (𝓝[>] (0:ℝ)) (𝓝 (form q B (v 0))) :=
  tendsto_expansion hq h1 tendsto_const_nhds tendsto_const_nhds
    nhdsWithin_le_nhds (hv.continuousWithinAt) (small.mono fun _ ht ↦ ht.1) (small.mono hm)

private theorem path_positive (hq : 0 < q) (h1 : q < 1)
    (v : ℝ → Vec) (hv : Continuous v) {k : ℝ} (hk : 0 < k)
    (hm : ∀ t ∈ Ioo (0:ℝ) (1/4),
      path t (v t) ∈ cube ∧ k * (1-(1+2*t))^2 ≤ gap q B (path t (v t))) :
    0 < form q B (v 0) := by
  have ht := path_limit hq h1 B v hv (fun t h ↦ (hm t h).1)
  apply lt_of_lt_of_le (show 0 < 8*k by positivity)
  apply ge_of_tendsto ht
  filter_upwards [small] with t h
  rw [le_div_iff₀ (sq_pos_of_pos h.1)]
  linarith only [(hm t h).2]

theorem plane_pos (hq : 0 < q) (h1 : q < 1) (hr : Rows q B) :
    0 < planeCoeff q B := by
  obtain ⟨k,hk,h⟩ := hr.first
  let v : ℝ → Vec := fun t ↦ ![0,-1,-1,2+2*t]
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [v] <;> fun_prop
  have he : v 0 = ![0,-1,-1,2] := by simp [v]
  rw [planeCoeff, ← he]
  apply path_positive hq h1 v hv hk
  intro t ht
  have hp : path t (v t) = Hot.row1 (1+2*t) := by
    rw [path_eq]
    funext i
    fin_cases i <;> simp [Hot.row1, v] <;> ring
  rw [hp]
  refine ⟨?_, h _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  apply cube_four <;> constructor <;> nlinarith [ht.1, ht.2]

theorem parallel_pos (hq : 0 < q) (h1 : q < 1) (hr : Rows q B) :
    0 < parallelCoeff q B := by
  obtain ⟨k,hk,h⟩ := hr.second
  apply path_positive hq h1 (fun _ ↦ ![0,-1,-1,-1]) continuous_const hk
  intro t ht
  have hp : path t ![0,-1,-1,-1] = Hot.row2 (1+2*t) := by
    rw [path_eq]
    funext i
    fin_cases i <;> simp [Hot.row2] <;> ring
  rw [hp]
  refine ⟨?_, h _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  apply cube_four <;> constructor <;> linarith [ht.1, ht.2]

/-- Hadamard mixes the exceptional angle with the common direction.
The two cosine paths here meet at x = -1/2. -/
private theorem hadamard_paths (hq : 0 < q) (h1 : q < 1) (B : ℝ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ![4*x^3-3*x,x,x,x] ∈ cube ∧ ![1,2*x^2-1,2*x^2-1,2*x^2-1] ∈ cube ∧
    gap q B ![4*x^3-3*x,x,x,x] = gap q B ![1,2*x^2-1,2*x^2-1,2*x^2-1] := by
  obtain ⟨t,_,ht⟩ := exists_phase hx
  have h3 : Chamber.C (3*t) = 4*x^3-3*x := by
    rw [← ht, Chamber.C, Chamber.C, show 2*Real.pi*(3*t) = 3*(2*Real.pi*t) by ring,
      Real.cos_three_mul]
  have hn : Chamber.C (-t) = x := by simp [Chamber.C, ← ht]
  have h2 : Chamber.C (2*t) = 2*x^2-1 := by rw [C_double, ht]
  have h := (sym_F hq h1 B).had 0 (2*t) (2*t) (2*t)
  rw [hadamard, show (0+2*t+2*t+2*t)/2 = 3*t by ring,
    show (0+2*t-2*t-2*t)/2 = -t by ring, show (0-2*t+2*t-2*t)/2 = -t by ring,
    show (0-2*t-2*t+2*t)/2 = -t by ring, phases, phases, h3, hn, C_zero, h2] at h
  have hmem := C_mem (2*t)
  rw [h2] at hmem
  exact ⟨cube_four (h3 ▸ C_mem (3*t)) hx hx hx, cube_four (by norm_num) hmem hmem hmem,
    congrArg (fun a ↦ a - F q B base) h⟩

theorem axis_eq (hq : 0 < q) (h1 : q < 1) (B : ℝ) :
    axis q B = parallelCoeff q B / 2 := by
  let v : ℝ → Vec := fun t ↦ ![6-4*t,1,1,1]
  let w : ℝ → Vec := fun t ↦ ![0,-2+2*t,-2+2*t,-2+2*t]
  have hv : Continuous v := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [v] <;> fun_prop
  have hw : Continuous w := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [w] <;> fun_prop
  have hm (t : ℝ) (ht : t ∈ Ioo (0:ℝ) (1/4)) :
      path t (v t) ∈ cube ∧ path t (w t) ∈ cube ∧
      gap q B (path t (v t)) = gap q B (path t (w t)) := by
    let x := -1/2+t
    have hx : x ∈ Icc (-1:ℝ) 1 := by unfold x; constructor <;> linarith [ht.1, ht.2]
    have hva : path t (v t) = ![4*x^3-3*x,x,x,x] := by
      rw [path_eq]
      funext i
      fin_cases i <;> simp [v, x]
      ring
    have hwa : path t (w t) = ![1,2*x^2-1,2*x^2-1,2*x^2-1] := by
      rw [path_eq]
      funext i
      fin_cases i <;> simp [w, x] <;> ring
    rw [hva, hwa]
    exact hadamard_paths hq h1 B hx
  have hv' := path_limit hq h1 B v hv (fun t ht ↦ (hm t ht).1)
  have hw' := path_limit hq h1 B w hw (fun t ht ↦ (hm t ht).2.1)
  have he : form q B (v 0) = form q B (w 0) := by
    apply tendsto_nhds_unique hv'
    apply hw'.congr'
    filter_upwards [small] with t ht
    rw [(hm t ht).2.2]
  rw [split_form, split_form] at he
  norm_num [v,w] at he
  linarith

def mass (v : Vec) := v 0 + v 1^2 + v 2^2 + v 3^2

theorem form_pos (hq : 0 < q) (h1 : q < 1) (hr : Rows q B) {v : Vec}
    (hv : 0 ≤ v 0) (hm : mass v = 1) : 0 < form q B v := by
  have hp := parallel_pos hq h1 hr
  have hd := plane_pos hq h1 hr
  rw [split_form, axis_eq hq h1]
  let m := min (parallelCoeff q B / 9) (planeCoeff q B / 18)
  have hmp : 0 < m := lt_min (by positivity) (by positivity)
  have hm1 : m ≤ parallelCoeff q B / 9 := min_le_left _ _
  have hm2 : m ≤ planeCoeff q B / 18 := min_le_right _ _
  have ha : 3*m ≤ parallelCoeff q B / 2 := by linarith
  have hs := mul_le_mul_of_nonneg_right hm1 (sq_nonneg (v 1 + v 2 + v 3))
  have ht := mul_le_mul_of_nonneg_right hm2
    (show 0 ≤ (v 1 - v 2)^2 + (v 2 - v 3)^2 + (v 3 - v 1)^2 by positivity)
  unfold mass at hm
  linarith only [mul_le_mul_of_nonneg_right ha hv, hs, ht, hmp, congrArg (fun a ↦ m*a) hm]

end Torus.Quadratic

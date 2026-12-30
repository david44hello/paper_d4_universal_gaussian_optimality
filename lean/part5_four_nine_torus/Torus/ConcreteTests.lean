-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteLine

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## Concrete first and second variation tests -/

def G (q : ℝ) (u : Vec) (x : ℝ) := A q u * D q x - A q (-u) * D q (-x)

def M (q : ℝ) (u : Vec) (x y : ℝ) :=
  ∑' n, kernelTerm (A q u) (A q (-u)) x y (r q n)

variable {q B x y z w : ℝ} {u v : Vec}

theorem neg_Icc (hx : x ∈ Icc (-1:ℝ) 1) : -x ∈ Icc (-1:ℝ) 1 :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

theorem hasSum_G (hq : 0 < q) (hq1 : q < 1) (u : Vec) (hx : x ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n => gradTerm (A q u) (A q (-u)) x (r q n)) (G q u x) :=
  (((summable_dFactor hq hq1 hx.1).hasSum).mul_left _).sub
    (((summable_dFactor hq hq1 (neg_Icc hx).1).hasSum).mul_left _)

theorem hasSum_M (hq : 0 < q) (hq1 : q < 1) (u : Vec) (hx : x ∈ Icc (-1:ℝ) 1)
    (hy : y ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n => kernelTerm (A q u) (A q (-u)) x y (r q n)) (M q u x y) := by
  have hp := (summable_dFactor_mul hq hq1 hx.1 hy.1).mul_left (A q u)
  have hn := (summable_dFactor_mul hq hq1 (neg_Icc hx).1 (neg_Icc hy).1).mul_left (A q (-u))
  exact (show Summable (fun n => kernelTerm (A q u) (A q (-u)) x y (r q n)) by
    simpa only [kernelTerm, mul_assoc] using hp.add hn).hasSum

theorem M_diag (hq : 0 < q) (hq1 : q < 1) (u : Vec) (hx : x ∈ Icc (-1:ℝ) 1) :
    M q u x x = A q u * D2 q x + A q (-u) * D2 q (-x) := by
  apply (hasSum_M hq hq1 u hx hx).unique
  simpa only [D2, kernelTerm, sq, mul_assoc] using
    (((summable_dFactor_sq hq hq1 hx.1).hasSum.mul_left (A q u)).add
      ((summable_dFactor_sq hq hq1 (neg_Icc hx).1).hasSum.mul_left (A q (-u))))

theorem G_sub (hq : 0 < q) (hq1 : q < 1) (u : Vec)
    (hx : x ∈ Icc (-1:ℝ) 1) (hy : y ∈ Icc (-1:ℝ) 1) :
    G q u x - G q u y = (y-x)*M q u x y :=
  gradient_sub hx hy (r_mem hq hq1) (hasSum_G hq hq1 u hx) (hasSum_G hq hq1 u hy)
    (hasSum_M hq hq1 u hx hy)

theorem line_eventually (hu : u ∈ cube) (hv : ∀ i, v i = 0 ∨ u i ∈ Ioo (-1:ℝ) 1) :
    ∀ᶠ t in 𝓝 (0:ℝ), line u v t ∈ cube := by
  simp only [cube_iff, eventually_all]
  intro i
  rcases hv i with h | h
  · exact Eventually.of_forall fun t => by simpa only [line,h,zero_mul,add_zero] using cube_iff.mp hu i
  · have h₀ : Icc (-1:ℝ) 1 ∈ 𝓝 (line u v 0 i) := by
      rw [line_zero]
      exact Icc_mem_nhds h.1 h.2
    exact (deriv_coord u v 0 i).continuousAt.eventually h₀

theorem dF_zero (hq : 0 < q) (hq1 : q < 1) (hu : u ∈ cube)
    (hm : IsMinOn (F q B) cube u) (hv : ∀ i, v i = 0 ∨ u i ∈ Ioo (-1:ℝ) 1) :
    dF q B u v = 0 := by
  have h : IsLocalMin (fun t => F q B (line u v t)) 0 := by
    change ∀ᶠ t in 𝓝 (0:ℝ), F q B (line u v 0) ≤ F q B (line u v t)
    rw [line_zero]
    exact (line_eventually hu hv).mono fun _ ht => isMinOn_iff.mp hm _ ht
  exact h.hasDerivAt_eq_zero (hasDerivAt_F_line_zero hq hq1 B hu v)

def sumC (u : Vec) := u 0 + u 1 + u 2 + u 3

theorem stationary (hq : 0 < q) (hq1 : q < 1) (hu : u ∈ cube)
    (hm : IsMinOn (F q B) cube u) (i : Fin 4) (hi : u i ∈ Ioo (-1:ℝ) 1) :
    G q u (u i) + B * u i - B * sumC u = 0 := by
  have hd := dF_zero (v := fun j => if i = j then 1 else 0) hq hq1 hu hm (by
    intro j
    by_cases h : i = j
    · exact Or.inr (h ▸ hi)
    · exact Or.inl (by simp [h]))
  unfold G sumC
  fin_cases i <;>
    norm_num [dF, L, Fin.sum_univ_four, crossE, Fin.reduceFinMk] at hd ⊢ <;>
    linear_combination hd

theorem M_of_distinct (hq : 0 < q) (hq1 : q < 1) (hu : u ∈ cube)
    (hm : IsMinOn (F q B) cube u) (i j : Fin 4)
    (hi : u i ∈ Ioo (-1:ℝ) 1) (hj : u j ∈ Ioo (-1:ℝ) 1) (hne : u i ≠ u j) :
    B = M q u (u i) (u j) :=
  kernel_of_stationary hne (G_sub hq hq1 u (cube_iff.mp hu i) (cube_iff.mp hu j))
    (stationary hq hq1 hu hm i hi) (stationary hq hq1 hu hm j hj)

theorem M_le_repeated (hq : 0 < q) (hq1 : q < 1)
    (hu : ![x,x,y,z] ∈ cube) (hm : IsMinOn (F q B) cube ![x,x,y,z])
    (hx : x ∈ Ioo (-1:ℝ) 1) : M q ![x,x,y,z] x x ≤ B := by
  have h := line_second_nonneg hq hq1 hu hm (line_eventually (v := ![1,-1,0,0]) hu (by
    intro i
    fin_cases i
    · exact Or.inr hx
    · exact Or.inr hx
    · exact Or.inl rfl
    · exact Or.inl rfl))
  rw [M_diag hq hq1 _ (Ioo_subset_Icc_self hx)]
  simp [ddF,L,L2,Fin.sum_univ_four,E_eq] at h ⊢
  linarith only [h]

theorem noPairs_concrete (hq : 0 < q) (hq1 : q < 1)
    (hu : u ∈ cube) (hm : IsMinOn (F q B) cube u) : NoPairs u := by
  rintro x y hx hxy hy rfl
  have hxi : x ∈ Ioo (-1:ℝ) 1 := ⟨hx,hxy.trans hy⟩
  have hyi : y ∈ Ioo (-1:ℝ) 1 := ⟨hx.trans hxy,hy⟩
  have he : B = M q ![x,x,y,y] x y := M_of_distinct hq hq1 hu hm 0 2 hxi hyi hxy.ne
  have hm₁ := M_le_repeated hq hq1 hu hm hxi
  have hm₂ : M q ![x,x,y,y] y y ≤ B := by
    have h := line_second_nonneg hq hq1 hu hm (line_eventually (v := ![0,0,1,-1]) hu (by
      intro i
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hyi
      · exact Or.inr hyi))
    rw [M_diag hq hq1 _ (Ioo_subset_Icc_self hyi)]
    simp [ddF,L,L2,Fin.sum_univ_four,E_eq] at h ⊢
    linarith only [h]
  have hxc := Ioo_subset_Icc_self hxi
  have hyc := Ioo_subset_Icc_self hyi
  exact pairs_impossible (A_pos hq hq1 hu) (A_pos hq hq1 (neg_mem_cube hu)).le
    (r_mem hq hq1) hx hxy (hasSum_M hq hq1 _ hxc hyc) (hasSum_M hq hq1 _ hxc hxc)
    (hasSum_M hq hq1 _ hyc hyc) (hm₁.trans_eq he) (hm₂.trans_eq he)

end Torus.Chamber

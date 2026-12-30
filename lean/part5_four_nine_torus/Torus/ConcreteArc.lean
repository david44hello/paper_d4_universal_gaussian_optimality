-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteTests

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## Part III §5. One-sided variations on the positive arc -/

variable {q B x y : ℝ}

theorem A_four (q x y z w : ℝ) :
    A q ![x,y,z,w] = p q x * p q y * p q z * p q w := by
  rw [A, Fin.prod_univ_four]
  rfl

theorem A_neg_four (q x y z w : ℝ) :
    A q (-![x,y,z,w]) = p q (-x) * p q (-y) * p q (-z) * p q (-w) := by
  rw [A, Fin.prod_univ_four]
  rfl

theorem hasProd_arc (hq : 0 < q) (hq1 : q < 1) (t x y : ℝ) :
    HasProd (fun n => arcFactor (r q n) t x y) (A q ![t,x,x,y]) := by
  rw [A_four, mul_right_comm (p q t * p q x) (p q x) (p q y)]
  exact (((hasProd_p hq hq1 t).mul (hasProd_p hq hq1 x)).mul (hasProd_p hq hq1 y)).mul
    (hasProd_p hq hq1 x)

theorem positive_arc_M (hq : 0 < q) (hq1 : q < 1)
    (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (-1:ℝ) 1) :
    M q ![1,x,x,y] 1 x < M q ![1,x,x,y] x y := by
  have h₁ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hx' : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1], hx.2.le⟩
  have hy' := Ioo_subset_Icc_self hy
  have hu := cube_four h₁ hx' hx' hy'
  apply positive_arc_lt (hasProd_arc hq hq1 1 x y) _
    (A_pos hq hq1 (neg_mem_cube hu)) (r_mem hq hq1) hx hy
    (hasSum_M hq hq1 _ h₁ hx') (hasSum_M hq hq1 _ hx' hy')
  simpa using hasProd_arc hq hq1 (-1) (-x) (-y)

theorem positive_concrete (hq : 0 < q) (hq1 : q < 1) (B : ℝ)
    (hx : 0 < x) (hx1 : x < 1) : ¬ IsMinOn (F q B) cube ![1,x,x,2*x^2-1] := by
  generalize hy : 2*x^2-1 = y
  have h₁ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hx' : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith, hx1.le⟩
  have hy' : y ∈ Ioo (-1:ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hu := cube_four h₁ hx' hx' (Ioo_subset_Icc_self hy')
  apply positive_arc_excluded (B := B) ⟨hx,hx1⟩ hy.symm
    (positive_arc_M hq hq1 ⟨hx,hx1⟩ hy')
  · have h := hasDerivAt_F_line_zero hq hq1 B hu ![-1,1,0,0]
    have e (s : ℝ) : line ![1,x,x,y] ![-1,1,0,0] s = ![1-s,x+s,x,y] := by
      funext i
      fin_cases i <;> simp [line,sub_eq_add_neg]
    simp only [e] at h
    have hg := G_sub hq hq1 ![1,x,x,y] h₁ hx'
    convert h using 1
    simp [G,L,dF,crossE,Fin.sum_univ_four] at hg ⊢
    linear_combination hg
  · have h := hasDerivAt_F_line_zero hq hq1 B hu ![0,1,0,-1]
    have e (s : ℝ) : line ![1,x,x,y] ![0,1,0,-1] s = ![1,x+s,x,y-s] := by
      funext i
      fin_cases i <;> simp [line,sub_eq_add_neg]
    simp only [e] at h
    have hg := G_sub hq hq1 ![1,x,x,y] hx' (Ioo_subset_Icc_self hy')
    convert h using 1
    simp [G,L,dF,crossE,Fin.sum_univ_four] at hg ⊢
    linear_combination -hg

end Torus.Chamber

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteTests

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## Part III §3. The fourth-order endpoint identity -/

variable {q : ℝ}

private theorem shift_deriv {f : ℝ → ℝ} {x a : ℝ}
    (h : HasDerivAt (fun s => f (x+s)) a 0) : HasDerivAt f a x := by
  have h₀ : HasDerivAt (fun s => f (x+s)) a (x-x) := by rwa [sub_self]
  have e : (fun s => f (x+s)) ∘ (fun t => t-x) = f := by
    funext t
    simp
  simpa only [e, mul_one] using h₀.comp (h := fun t => t-x) x ((hasDerivAt_id' x).sub_const x)

private def unit₀ : Vec := ![1,0,0,0]

private def ones : Vec := ![1,1,1,1]

private theorem line_unit (t s : ℝ) :
    line ![t,1,1,1] unit₀ s = ![t+s,1,1,1] := by
  funext i
  fin_cases i <;> simp [line,unit₀]

private theorem line_ones (t s : ℝ) :
    line ![t,t,t,t] ones s = ![t+s,t+s,t+s,t+s] := by
  funext i
  fin_cases i <;> simp [line,ones]

private theorem hessian_at_one (hq : 0 < q) (hq1 : q < 1) :
    ddF q 0 ones ones = 4 * ddF q 0 ones unit₀ +
      12 * (ddF q 0 ones unit₀ + M q ones 1 1) := by
  rw [M_diag hq hq1 _ (by norm_num)]
  simp [ddF, ones, unit₀, L, L2, Fin.sum_univ_four]
  ring

/-- The gradient and repeated-coordinate kernel at the all-ones tuple.
This uses only the symmetry of W and the differentiated product. -/
theorem G_ones (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q)) :
    G q ![1,1,1,1] 1 = 3 * M q ![1,1,1,1] 1 1 := by
  let d := fun t : ℝ => dF q 0 ![t,1,1,1] unit₀
  let e := fun t : ℝ => dF q 0 ![t,t,t,t] ones
  have h₁ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hw (v : Vec) : F q 0 v = W q v := by simp [F]
  have hd (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun s => W q ![s,1,1,1]) (d t) t := by
    apply shift_deriv
    simpa only [line_unit, hw, d] using
      hasDerivAt_F_line_zero hq hq1 0 (cube_four ht h₁ h₁ h₁) unit₀
  have he (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      HasDerivAt (fun s => W q ![s,s,s,s]) (e t) t := by
    apply shift_deriv
    simpa only [line_ones, hw, e] using
      hasDerivAt_F_line_zero hq hq1 0 (cube_four ht ht ht ht) ones
  have hβ : HasDerivAt d (ddF q 0 ones unit₀) 1 := by
    apply shift_deriv
    simpa only [line_unit, d] using!
      hasDerivAt_dF_line hq hq1 0 (cube_four h₁ h₁ h₁ h₁) unit₀
  have hγ : HasDerivAt e (ddF q 0 ones ones) 1 := by
    apply shift_deriv
    simpa only [line_ones, e] using!
      hasDerivAt_dF_line hq hq1 0 (cube_four h₁ h₁ h₁ h₁) ones
  rw [hessian_at_one hq hq1] at hγ
  have h := endpoint_identity sym hd he hβ hγ
  have heq : d 1 = G q ![1,1,1,1] 1 := by
    simp [d,dF,unit₀,L,Fin.sum_univ_four,G,sub_eq_add_neg]
  rw [heq, add_sub_cancel_left] at h
  exact h

end Torus.Chamber

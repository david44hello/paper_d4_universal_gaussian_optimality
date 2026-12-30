-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteArc

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## Part III §4. The scalar branch and the first endpoint -/

variable {q B : ℝ}

theorem r_cube_le (hq : 0 < q) (hq1 : q < 1) (n : ℕ) :
    (r q n)^3 ≤ 4*r q (n+1) := by
  have h := next_factor_bound (u := q^(2*n+1)) (by positivity)
    (show q^(2*n+1) ≤ q by
      rw [pow_succ]
      exact mul_le_of_le_one_left hq.le (pow_le_one₀ hq.le hq1.le)) hq1.le
  rw [← pow_add] at h
  have he (m : ℕ) : q^(4*m+2) = (q^(2*m+1))^2 := by
    rw [← pow_mul, show (2*m+1)*2 = 4*m+2 by omega]
  unfold r
  rw [he n, he (n+1), show 2*(n+1)+1 = 2*n+1+2 by omega]
  exact h

private theorem star_prod (hq : 0 < q) (hq1 : q < 1) (t x : ℝ) :
    HasProd (fun n => (1+r q n*t)*(1+r q n*x)^3) (A q ![t,x,x,x]) := by
  rw [A_four]
  simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using
    ((((hasProd_p hq hq1 t).mul (hasProd_p hq hq1 x)).mul (hasProd_p hq hq1 x)).mul
      (hasProd_p hq hq1 x))

theorem Wstar_lower (hq : 0 < q) (hq1 : q < 1) :
    2 - (4*(∑' n, r q n)^2 - ∑' n, (r q n)^2)/2 < W q targetVec := by
  rw [W_eq]
  apply star_lower (r_mem hq hq1) (r_cube_le hq hq1) (summable_r hq hq1).hasSum
    (summable_r_sq hq hq1).hasSum
  · apply (star_prod hq hq1 (-1) (1/2)).congr_fun
    intro n
    unfold starU
    ring
  · have he : -targetVec = ![1,-(1/2),-(1/2),-(1/2)] := by simp [targetVec]
    rw [he]
    apply (star_prod hq hq1 1 (-(1/2))).congr_fun
    intro n
    unfold starV
    ring

theorem W_axis (q t : ℝ) : W q ![t,t,t,t] = (p q t)^4 + (p q (-t))^4 := by
  rw [W_eq, A_four, A_neg_four]
  ring

theorem W_axis_lower (hq : 0 < q) (hq1 : q < 1) {t : ℝ} (ht : 0 ≤ t) :
    2 + (16*(∑' n, r q n)^2 - 4*(∑' n, (r q n)^2))*t^2 ≤ W q ![t,t,t,t] := by
  rw [W_axis]
  apply axis_lower (fun n => (r_pos hq n).le) ht (summable_r hq hq1).hasSum
    (summable_r_sq hq hq1).hasSum (hasProd_p hq hq1 t)
  simpa only [mul_neg, sub_eq_add_neg] using hasProd_p hq hq1 (-t)

theorem F_zero (q B : ℝ) : F q B ![0,0,0,0] = 2 := by
  norm_num [F, W_axis, E_eq, p]

theorem F_target (q B : ℝ) : F q B targetVec = W q targetVec + B*(3/4) := by
  have he : E targetVec = -(3/4) := by norm_num [targetVec,E_eq]
  rw [F, he]
  ring

theorem F_endpoint (sym : Symmetries (F q B)) : F q B ![-1,1,1,1] = 2 := by
  have h := sym.had (1/2) 0 0 0
  simp only [hadamard, phases, add_zero, sub_zero, C_zero, C_half,
    show (1/2:ℝ)/2 = 1/4 by norm_num, C_quarter] at h
  exact h.symm.trans (F_zero q B)

theorem axis_concrete (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (F q B))
    (hend : F q B targetVec ≤ F q B ![-1,1,1,1]) {t : ℝ} (ht : 0 < t) :
    ¬ IsMinOn (F q B) cube ![t,t,t,t] := by
  rw [F_target, F_endpoint sym] at hend
  apply axis_excluded ht (F_zero q B) hend (Wstar_lower hq hq1)
  have he : E ![t,t,t,t] = 6*t^2 := by simp [E_eq]; ring
  rw [F, he, sub_add_cancel]
  exact W_axis_lower hq hq1 ht.le

end Torus.Chamber

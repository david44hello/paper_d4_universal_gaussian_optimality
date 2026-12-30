-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteEndpoint

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-! ## The two-zero exclusion with the actual product -/

variable {q B t : ℝ}

private theorem jTerm_eq {r : ℝ} (h : 0 < 1+r*t) :
    jTerm t r = dFactor r t - (2+t)*(dFactor r t)^2 := by
  unfold jTerm dFactor
  field_simp
  ring

private def jp (q t : ℝ) := D q t - (2+t)*D2 q t
private def jn (q t : ℝ) := -D q (-t) - (2+t)*D2 q (-t)

private theorem hasSum_jp (hq : 0 < q) (hq1 : q < 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n => jTerm t (r q n)) (jp q t) := by
  apply ((summable_dFactor hq hq1 ht.1).hasSum.sub
    ((summable_dFactor_sq hq hq1 ht.1).hasSum.mul_left (2+t))).congr_fun
  intro n
  exact jTerm_eq (factor_pos (r_mem hq hq1 n) ht.1)

private theorem hasSum_jn (hq : 0 < q) (hq1 : q < 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    HasSum (fun n => jTerm t (-r q n)) (jn q t) := by
  have hn := (neg_Icc ht).1
  apply ((summable_dFactor hq hq1 hn).hasSum.neg.sub
    ((summable_dFactor_sq hq hq1 hn).hasSum.mul_left (2+t))).congr_fun
  intro n
  have h : 0 < 1 + (-r q n)*t := by
    simpa only [mul_neg, neg_mul] using factor_pos (r_mem hq hq1 n) hn
  have e : dFactor (-r q n) t = -dFactor (r q n) (-t) := by
    simp only [dFactor, neg_mul, mul_neg, neg_div]
  rw [jTerm_eq h, e, neg_sq]

private theorem J_value (hq : 0 < q) (hq1 : q < 1) (ht : t ∈ Icc (-1:ℝ) 1) :
    p q t ^ 2 * p q 1 ^ 2 * jp q t + p q (-t) ^ 2 * p q (-1) ^ 2 * jn q t =
      G q ![t,t,1,1] t - (2+t)*M q ![t,t,1,1] t t := by
  have h := j_identity ht (r_mem hq hq1) (hasSum_G hq hq1 ![t,t,1,1] ht)
    (hasSum_M hq hq1 _ ht ht) (hasSum_jp hq hq1 ht) (hasSum_jn hq hq1 ht)
  rw [← h]
  simp [A,Fin.prod_univ_four]
  ring

private theorem prod_p_sq (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    HasProd (fun n => (1+r q n*t)^2) (p q t ^ 2) := by
  simpa only [sq] using (hasProd_p hq hq1 t).mul (hasProd_p hq hq1 t)

theorem J_negative (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q))
    (ht : t ∈ Ioo (-1:ℝ) 1) :
    G q ![t,t,1,1] t - (2+t)*M q ![t,t,1,1] t t < 0 := by
  have ht' := Ioo_subset_Icc_self ht
  have h₁ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have he := J_value hq hq1 h₁
  rw [G_ones hq hq1 sym, show (2:ℝ)+1 = 3 by norm_num, sub_self] at he
  rw [← J_value hq hq1 ht']
  apply two_zero_J_neg ht (r_mem hq hq1) (r_strictAnti hq hq1)
    (prod_p_sq hq hq1 t) _ _ _
    (pow_pos (p_pos hq hq1 ht'.1) 2) (pow_pos (p_pos hq hq1 h₁.1) 2)
    (pow_pos (p_pos hq hq1 (neg_Icc ht').1) 2) (pow_pos (p_pos hq hq1 (neg_Icc h₁).1) 2)
    (hasSum_jp hq hq1 ht') (hasSum_jp hq hq1 h₁)
    (hasSum_jn hq hq1 ht') (hasSum_jn hq hq1 h₁) he
  · simpa only [mul_one] using prod_p_sq hq hq1 1
  · simpa only [mul_neg,neg_mul] using prod_p_sq hq hq1 (-t)
  · simpa only [mul_neg,mul_one] using prod_p_sq hq hq1 (-1)

theorem twoZero_concrete (hq : 0 < q) (hq1 : q < 1) (B : ℝ) (sym : Symmetries (W q))
    (ht : t ∈ Ioo (-1:ℝ) 1) : ¬ IsMinOn (F q B) cube ![t,t,1,1] := by
  intro hm
  have ht' := Ioo_subset_Icc_self ht
  have h₁ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := by norm_num
  have hu := cube_four ht' ht' h₁ h₁
  have htest := M_le_repeated hq hq1 hu hm ht
  have he : G q ![t,t,1,1] t + B*t - B*(t+t+1+1) = 0 :=
    stationary hq hq1 hu hm 0 ht
  linarith only [he,J_negative hq hq1 sym ht,
    mul_le_mul_of_nonneg_left htest (show 0 ≤ 2+t by linarith [ht.1])]

end Torus.Chamber

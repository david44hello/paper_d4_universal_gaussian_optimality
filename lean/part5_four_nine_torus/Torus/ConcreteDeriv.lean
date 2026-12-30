-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteDefs

@[expose] public section
noncomputable section
namespace Torus.Chamber

open Set Filter Topology
open Torus.Theta

/-!
For x ≥ -1, `hasDerivAt_p` gives p' = p D, `hasDerivAt_D` gives
D' = -D2 and `hasDerivAt_p_deriv` gives p'' = p (D² - D2).
The proofs work on the open interval `domain q` containing [-1,1].
-/

def D (q x : ℝ) : ℝ := ∑' n, dFactor (r q n) x

def D2 (q x : ℝ) : ℝ := ∑' n, (dFactor (r q n) x)^2

def margin (q : ℝ) := (1 - r q 0) / 2

def domain (q : ℝ) := Ioi (-1 - margin q)

variable {q x y : ℝ}

theorem r_mem (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : r q n ∈ Ioo (0:ℝ) 1 :=
  ⟨r_pos hq n, r_lt_one hq hq1 n⟩

theorem margin_pos (hq : 0 < q) (hq1 : q < 1) : 0 < margin q :=
  half_pos (sub_pos.mpr (r_lt_one hq hq1 0))

theorem mem_domain (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) : x ∈ domain q :=
  lt_of_lt_of_le (sub_lt_self _ (margin_pos hq hq1)) hx

theorem domain_mem_nhds (hx : x ∈ domain q) : domain q ∈ 𝓝 x := Ioi_mem_nhds hx

theorem factor_ge (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) (n : ℕ) :
    margin q ≤ 1 + r q n * x := by
  change -1 - margin q < x at hx
  have hr := (r_strictAnti hq hq1).antitone (Nat.zero_le n)
  have h := mul_lt_mul_of_pos_left hx (r_pos hq n)
  have hm := mul_le_of_le_one_left (margin_pos hq hq1).le (r_lt_one hq hq1 n).le
  unfold margin at *
  linarith

theorem factor_pos_domain (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) (n : ℕ) :
    0 < 1 + r q n * x := (margin_pos hq hq1).trans_le (factor_ge hq hq1 hx n)

theorem dFactor_pos (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) (n : ℕ) :
    0 < dFactor (r q n) x := div_pos (r_pos hq n) (factor_pos_domain hq hq1 hx n)

theorem dFactor_bound (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) (n : ℕ) :
    dFactor (r q n) x ≤ r q n / margin q :=
  div_le_div_of_nonneg_left (r_pos hq n).le (margin_pos hq hq1) (factor_ge hq hq1 hx n)

theorem summable_r_sq (hq : 0 < q) (hq1 : q < 1) : Summable (fun n => r q n ^ 2) :=
  (summable_r hq hq1).of_nonneg_of_le (fun _ => sq_nonneg _) fun n =>
    by rw [sq]; exact mul_le_of_le_one_right (r_pos hq n).le (r_lt_one hq hq1 n).le

theorem summable_dFactor_domain (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) :
    Summable (fun n => dFactor (r q n) x) :=
  ((summable_r hq hq1).div_const (margin q)).of_nonneg_of_le
    (fun n => (dFactor_pos hq hq1 hx n).le) (dFactor_bound hq hq1 hx)

theorem summable_dFactor (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) :
    Summable (fun n => dFactor (r q n) x) :=
  summable_dFactor_domain hq hq1 (mem_domain hq hq1 hx)

theorem summable_dFactor_mul (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    Summable (fun n => dFactor (r q n) x * dFactor (r q n) y) := by
  have h := mem_domain hq hq1 hx
  have k := mem_domain hq hq1 hy
  apply ((summable_r_sq hq hq1).div_const (margin q ^ 2)).of_nonneg_of_le
  · exact fun i => mul_nonneg (dFactor_pos hq hq1 h i).le (dFactor_pos hq hq1 k i).le
  intro n
  rw [← div_pow, sq]
  exact mul_le_mul (dFactor_bound hq hq1 h n) (dFactor_bound hq hq1 k n)
    (dFactor_pos hq hq1 k n).le (div_pos (r_pos hq n) (margin_pos hq hq1)).le

theorem summable_dFactor_sq (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) :
    Summable (fun n => dFactor (r q n) x ^ 2) := by
  simpa only [sq] using summable_dFactor_mul hq hq1 hx hx

theorem hasProd_p (hq : 0 < q) (hq1 : q < 1) (t : ℝ) :
    HasProd (fun n => 1 + r q n*t) (p q t) := (multipliable_factors hq hq1 t).hasProd

theorem p_pos (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) : 0 < p q x :=
  product_pos hq hq1 hx

private theorem factor_deriv (u x : ℝ) :
    HasDerivAt (fun t => 1+u*t) u x := by
  simpa using ((hasDerivAt_id' x).const_mul u).const_add 1

theorem hasDerivAt_dFactor {u : ℝ} (hx : 0 < 1+u*x) :
    HasDerivAt (dFactor u) (-(dFactor u x)^2) x := by
  unfold dFactor
  convert (hasDerivAt_const x u).div (factor_deriv u x) hx.ne' using 1
  field_simp
  ring

theorem hasDerivAt_D_domain (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) :
    HasDerivAt (D q) (-D2 q x) x := by
  unfold D D2
  rw [← tsum_neg]
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n => dFactor (r q n)) (g' := fun n y => -(dFactor (r q n) y)^2)
    ((summable_r_sq hq hq1).div_const (margin q ^ 2)) isOpen_Ioi isPreconnected_Ioi
    (fun n _ hy => hasDerivAt_dFactor (factor_pos_domain hq hq1 hy n)) ?_
    hx (summable_dFactor_domain hq hq1 hx) hx
  intro n y hy
  rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_pow]
  exact pow_le_pow_left₀ (dFactor_pos hq hq1 hy n).le (dFactor_bound hq hq1 hy n) _

theorem hasDerivAt_D (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) :
    HasDerivAt (D q) (-D2 q x) x := hasDerivAt_D_domain hq hq1 (mem_domain hq hq1 hx)

theorem hasDerivAt_p_domain (hq : 0 < q) (hq1 : q < 1) (hx : x ∈ domain q) :
    HasDerivAt (p q) (p q x * D q x) x := by
  let g := fun (n : ℕ) (y : ℝ) => Real.log (1 + r q n * y)
  have hs (y : ℝ) : Summable (fun n => g n y) :=
    Real.summable_log_one_add_of_summable ((summable_r hq hq1).mul_right y)
  have he (y : ℝ) (hy : y ∈ domain q) : p q y = Real.exp (∑' n, g n y) :=
    (Real.rexp_tsum_eq_tprod (factor_pos_domain hq hq1 hy) (hs y)).symm
  have hd : HasDerivAt (fun z => ∑' n, g n z) (D q x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (g := g) (g' := fun n => dFactor (r q n))
      ((summable_r hq hq1).div_const (margin q)) isOpen_Ioi isPreconnected_Ioi
      (fun n y hy => (factor_deriv (r q n) y).log (factor_pos_domain hq hq1 hy n).ne')
      ?_ hx (hs x) hx
    intro n y hy
    rw [Real.norm_eq_abs, abs_of_pos (dFactor_pos hq hq1 hy n)]
    exact dFactor_bound hq hq1 hy n
  rw [he x hx]
  apply hd.exp.congr_of_eventuallyEq
  filter_upwards [domain_mem_nhds hx] with y hy
  exact he y hy

theorem hasDerivAt_p (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) :
    HasDerivAt (p q) (p q x * D q x) x := hasDerivAt_p_domain hq hq1 (mem_domain hq hq1 hx)

theorem hasDerivAt_p_deriv (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) :
    HasDerivAt (deriv (p q)) (p q x * (D q x ^ 2 - D2 q x)) x := by
  have h := (hasDerivAt_p hq hq1 hx).mul (hasDerivAt_D hq hq1 hx)
  rw [show p q x * (D q x ^ 2 - D2 q x) =
    p q x * D q x * D q x + p q x * -D2 q x by ring]
  apply h.congr_of_eventuallyEq
  filter_upwards [domain_mem_nhds (mem_domain hq hq1 hx)] with y hy
  exact (hasDerivAt_p_domain hq hq1 hy).deriv

end Torus.Chamber

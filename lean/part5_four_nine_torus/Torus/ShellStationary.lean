-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.ColdDefs
public import Torus.Stationary

/-! Cancellation of the linear term at contact on the first two arcs. -/
@[expose] public section
noncomputable section
namespace Torus.Cold

open Torus.Chamber (D hasDerivAt_p)
open Torus.Bernstein.Paper (Row)
open scoped Real

variable {q : ℝ}

private theorem contact_deriv (hq : 0 < q) (h1 : q < 1) {t v w : ℝ} {f g : ℝ → ℝ}
    (hf : HasDerivAt f v t) (hg : HasDerivAt g w t)
    (ef : f t = -1/2) (eg : g t = -1/2) :
    HasDerivAt (fun u => W q ![1,f u,f u,g u]) 0 t := by
  have ha := (hasDerivAt_p hq h1 (show -1 ≤ f t by rw [ef]; norm_num)).comp t hf
  have hb := (hasDerivAt_p hq h1 (show -1 ≤ g t by rw [eg]; norm_num)).comp t hg
  have hc := (hasDerivAt_p hq h1 (show -1 ≤ -f t by rw [ef]; norm_num)).comp t hf.neg
  have hd := (hasDerivAt_p hq h1 (show -1 ≤ -g t by rw [eg]; norm_num)).comp t hg.neg
  have h := (((ha.pow 2).mul hb).const_mul (p q 1)).add
    (((hc.pow 2).mul hd).const_mul (p q (-1)))
  convert h using 1
  · funext x
    simp [W, Fin.prod_univ_four]
    ring
  · simp only [Pi.pow_apply, Function.comp_apply, Pi.neg_apply, ef, eg, show -(-1/2 : ℝ) = 1/2 by norm_num]
    linear_combination -(2*v+w) * (stationary hq h1)

theorem W_stationary (hq : 0 < q) (h1 : q < 1) (r : Row) (hr : r ≠ .third) :
    HasDerivAt (fun u : ℝ => Torus.W q (row r (-2 * Real.cos u))) 0 (2 * π / 3) := by
  have he : Real.cos (2 * π / 3) = -1 / 2 := by
    rw [show 2 * π / 3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    ring
  have hf := (((Real.hasDerivAt_cos (2*π/3)).const_mul (-2)).neg).div_const 2
  have hg := ((((Real.hasDerivAt_cos (2*π/3)).const_mul (-2)).pow 2).div_const 2).sub_const 1
  cases r with
  | first => exact contact_deriv hq h1 hf hg (by rw [he]; norm_num) (by rw [he]; norm_num)
  | second => exact contact_deriv hq h1 hf hf (by rw [he]; norm_num) (by rw [he]; norm_num)
  | third => exact (hr rfl).elim

end Torus.Cold

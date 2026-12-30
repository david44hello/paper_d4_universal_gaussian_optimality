-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Torus.ColdDefs

@[expose] public section
noncomputable section
namespace Torus.Cold

open Finset
open Torus.Bernstein.Paper (Row)
open Polynomial.Chebyshev (T T_eval_neg T_real_cos)
open scoped Real

/-- Positive factor taking the product normalization to the Fourier normalization. -/
def scale (q : ℝ) := (Theta.normalization q)^4 / 2

theorem scale_pos {q : ℝ} (hq : 0 < q) (h1 : q < 1) : 0 < scale q :=
  half_pos (pow_pos (Theta.normalization_pos hq h1) _)

theorem row_abs (r : Row) {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) (i : I4) :
    |row r z i| ≤ 1 := by
  have h : z^2 ≤ 4 := by nlinarith [hz.1, hz.2]
  cases r <;> fin_cases i <;> norm_num [row, row1, row2, row3, abs_le] <;>
    constructor <;> nlinarith [hz.1, hz.2]

theorem cos_term {x : ℝ} (hx : |x| ≤ 1) (j : ℤ) :
    (T ℝ j).eval x = Real.cos (Real.arccos x * j) := by
  rw [mul_comm, ← T_real_cos, Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2]

theorem term_abs {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) (v : V) : |term c v| ≤ 1 := by
  rw [term, abs_prod]
  exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => by
    rw [cos_term (hc i)]
    exact Real.abs_cos_le_one _

theorem sphere_card {n : ℕ} (hn : 1 ≤ n) :
    ((sphere n).card : ℝ) ≤ 256 * (n:ℝ)^2 := by
  have hs := Nat.sqrt_le' (2*n)
  change (radius n)^2 ≤ 2*n at hs
  have hr : 1 ≤ radius n := Nat.le_sqrt'.mpr (by simpa using (show 1 ≤ 2*n by omega))
  have hc : (box n).card = (2 * radius n + 1)^4 := by
    rw [box, Fintype.card_piFinset_const, Int.card_Icc]
    congr 1
    omega
  have hb : (sphere n).card ≤ 256 * n^2 := by
    apply (card_filter_le _ _).trans
    rw [hc, show 256*n^2 = (16*n)^2 by ring, show (4:ℕ) = 2*2 by decide, pow_mul]
    apply Nat.pow_le_pow_left
    nlinarith [Nat.mul_le_mul_left (radius n) hr]
  exact_mod_cast hb

theorem shell_abs {n : ℕ} (hn : 1 ≤ n) {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    |shell n c| ≤ 256 * (n:ℝ)^2 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun v _ => term_abs hc v)).trans ?_)
  simpa using sphere_card hn

private theorem one_hasSum {q x : ℝ} (hq : 0 < q) (h1 : q < 1) (hx : |x| ≤ 1) :
    HasSum (fun j : ℤ => q^(j.natAbs^2) * (T ℝ j).eval x) (Theta.normalization q * p q x) := by
  have h := (Theta.summable_fourier hq h1 (Real.arccos x)).hasSum
  rw [Theta.jacobi_product hq h1, Real.cos_arccos (abs_le.mp hx).1 (abs_le.mp hx).2] at h
  refine h.congr_fun fun j => ?_
  rw [cos_term hx, ← zpow_natCast, ← Int.natAbs_pow, Int.natCast_natAbs, abs_of_nonneg (sq_nonneg j)]

private theorem prod_hasSum {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    HasSum (fun v : V => q^(lengthSq v) * term c v)
      ((Theta.normalization q)^4 * ∏ i, p q (c i)) := by
  have h := hasSum_prod_four (fun i j => q^(j.natAbs^2) * (T ℝ j).eval (c i))
    _ (fun i => one_hasSum hq h1 (hc i))
  simpa only [prod_mul_distrib, prod_const, card_univ, I4, Fintype.card_fin, lengthSq,
    Finset.prod_pow_eq_pow_sum, term] using h

private theorem term_neg (c : I4 → ℝ) (v : V) :
    term (-c) v = (-1 : ℝ)^(lengthSq v) * term c v := by
  have hp (j : ℤ) : (j.negOnePow : ℝ) = (-1 : ℝ)^(j.natAbs^2) := by
    rw [← Int.negOnePow_mul_self j, Int.coe_negOnePow, Int.natAbs_mul, sq]
  simp only [term, Pi.neg_apply, T_eval_neg, hp, prod_mul_distrib, prod_pow_eq_pow_sum, lengthSq]

private theorem parity_hasSum {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    HasSum (fun v : V => if Even (lengthSq v) then q^(lengthSq v) * term c v else 0)
      (scale q * W q c) := by
  have h := ((prod_hasSum hq h1 hc).add
    (prod_hasSum hq h1 (c := -c) (fun i => by simpa using hc i))).div_const 2
  convert h using 1
  · funext v
    simp only [term_neg]
    rcases Nat.even_or_odd (lengthSq v) with hv | hv
    · rw [ite_eq_left hv, hv.neg_one_pow]
      ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hv), hv.neg_one_pow]
      ring
  · simp only [scale, W, Pi.neg_apply]
    ring


/-- Pairs with odd squared length cancel before the sum is grouped into shells. -/
theorem fourier {q : ℝ} (hq : 0 < q) (h1 : q < 1) {c : I4 → ℝ} (hc : ∀ i, |c i| ≤ 1) :
    HasSum (fun n : ℕ => shell n c * (q^2)^n) (scale q * W q c) := by
  have h := (parity_hasSum hq h1 hc).tsum_fiberwise (fun v => lengthSq v / 2)
  refine h.congr_fun fun n => ?_
  rw [_root_.tsum_subtype _ (fun v : V => if Even (lengthSq v) then
    q^(lengthSq v) * term c v else 0), tsum_eq_sum (s := sphere n)]
  · rw [shell, sum_mul]
    refine sum_congr rfl fun v hv => ?_
    have he := mem_sphere.mp hv
    have hf : lengthSq v / 2 = n := by omega
    rw [Set.indicator_of_mem (show v ∈ (fun u : V => lengthSq u / 2) ⁻¹' ({n} : Set ℕ) from hf),
      he, ite_eq_left (even_two_mul n), pow_mul, mul_comm]
  · intro v hv
    rw [mem_sphere] at hv
    rw [Set.indicator]
    split
    · next hlen =>
      change lengthSq v / 2 = n at hlen
      exact ite_eq_right (by rintro ⟨j,hj⟩; omega)
    · rfl

private def seg := Icc (-21 : ℤ) 21

private theorem sum_box (seg : Finset ℤ) (f : V → ℝ) :
    (∑ v ∈ Fintype.piFinset (fun _ : I4 => seg), f v) =
      ∑ i ∈ seg, ∑ j ∈ seg, ∑ k ∈ seg, ∑ l ∈ seg, f ![i,j,k,l] := by
  symm
  trans ∑ u ∈ (seg ×ˢ seg) ×ˢ (seg ×ˢ seg), f ![u.1.1,u.1.2,u.2.1,u.2.2]
  · simp only [sum_product]
  refine sum_bij (fun u _ => ![u.1.1,u.1.2,u.2.1,u.2.2]) ?_ ?_ ?_ ?_
  · rintro ⟨⟨i,j⟩,k,l⟩ hu
    simp only [mem_product] at hu
    apply Fintype.mem_piFinset.mpr
    intro a
    fin_cases a
    · exact hu.1.1
    · exact hu.1.2
    · exact hu.2.1
    · exact hu.2.2
  · rintro ⟨⟨i,j⟩,k,l⟩ _ ⟨⟨i',j'⟩,k',l'⟩ _ he
    have h (a : I4) := congrFun he a
    exact Prod.ext (Prod.ext (h 0) (h 1)) (Prod.ext (h 2) (h 3))
  · intro v hv
    have h := Fintype.mem_piFinset.mp hv
    exact ⟨((v 0,v 1),v 2,v 3), by simp [h], by funext i; fin_cases i <;> rfl⟩
  · intros; rfl

theorem shell_eq_paper (r : Row) (z : ℝ) (n : ℕ) (hn : n ≤ 240) :
    shell n (row r z) = Bernstein.Paper.shell r z (2*n) := by
  have hsub : sphere n ⊆ Fintype.piFinset (fun _ : I4 => seg) := by
    intro v hv
    rw [Fintype.mem_piFinset]
    intro i
    exact Bernstein.Paper.mem_box (i := v i) hn ((sq_le v i).trans_eq (mem_sphere.mp hv))
  have hset : sphere n = (Fintype.piFinset (fun _ : I4 => seg)).filter
      (fun v => lengthSq v = 2*n) := by
    ext v
    rw [mem_filter, ← mem_sphere, iff_comm, and_iff_right_iff_imp]
    exact fun h => hsub h
  rw [shell, hset, sum_filter, sum_box, Bernstein.Paper.shell_eq_signed]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  cases r <;> simp [lengthSq, term, Fin.sum_univ_four, Fin.prod_univ_four, row, row1, row2, row3,
    Bernstein.Paper.arguments, I4, add_assoc, mul_assoc]


/-- Shell remainder divided by `t²`. -/
def tail (q : ℝ) (r : Row) (z : ℝ) :=
  (scale q * W q (row r z) - Bernstein.Paper.K r (q^2) z) / (q^2)^2

theorem tail_hasSum {q : ℝ} (hq : 0 < q) (h1 : q < 1)
    (r : Row) {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) :
    HasSum (fun n : ℕ => shell (n+241) (row r z) * (q^2)^(n+239)) (tail q r z) := by
  have h := (hasSum_nat_add_iff' 241).mpr (fourier hq h1 (row_abs r hz))
  have he : (∑ n ∈ range 241, shell n (row r z) * (q^2)^n) =
      Bernstein.Paper.K r (q^2) z := by
    refine sum_congr rfl fun n hn => ?_
    rw [shell_eq_paper r z n (Nat.le_of_lt_succ (mem_range.mp hn))]
  rw [he] at h
  refine (h.div_const ((q^2)^2)).congr_fun fun n => ?_
  rw [show n+241 = n+239+2 by omega, pow_add _ (n+239) 2]
  field_simp

end Torus.Cold

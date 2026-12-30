-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ColdAngle
public import Torus.Tail

@[expose] public section
noncomputable section
namespace Torus.Cold

open Finset
open Torus.Bernstein.Paper (Row)
open Filter Topology
open Torus.Bernstein.Paper (K e denom certificate finite_identity)


/-- Positive series used in the last numerical estimate of §IV.2. -/
def major (n : ℕ) := ((n:ℝ)+241)^4 * (73/100 : ℝ)^(n+239)
def budget : ℝ := ∑' n, major n

theorem major_hasSum : HasSum major budget := by
  apply Summable.hasSum
  have h := (summable_nat_add_iff 241).mpr
    (summable_pow_mul_geometric_of_norm_lt_one 4 (r := (73/100:ℝ)) (by norm_num [Real.norm_eq_abs]))
  apply (h.div_const ((73/100 : ℝ)^2)).congr
  intro n
  change ((↑(n+241 : ℕ) : ℝ)^4 * (73/100)^(n+241)) / (73/100)^2 = _
  rw [show n+241 = n+239+2 by omega, pow_add _ (n+239) 2, major]
  push_cast
  ring

theorem budget_nonneg : 0 ≤ budget := tsum_nonneg fun n => by unfold major; positivity

theorem budget_lt : 100000 * budget < 1 / 10^14 := by
  have h := Torus.Tail.last_tail_sum_lt
  change 100000 * budget < (10:ℝ)^(-(↑(14:ℕ) : ℤ)) at h
  rw [zpow_neg, zpow_natCast, ← one_div] at h
  exact h

theorem t_bounds {q : ℝ} (hq : 0 < q) (h1 : q ≤ 17/20) :
    q^2 ∈ Set.Ioc (0:ℝ) (289/400) := ⟨by positivity, by nlinarith⟩

theorem q_lt_one {q : ℝ} (h1 : q ≤ 17/20) : q < 1 := by linarith

private theorem geom_le {q : ℝ} (hq : 0 < q) (h1 : q ≤ 17/20) (n : ℕ) :
    (q^2)^(n+239) ≤ (73/100:ℝ)^(n+239) :=
  pow_le_pow_left₀ (sq_nonneg _) (by linarith [(t_bounds hq h1).2]) _

private theorem dominated {f : ℕ → ℝ} {F A : ℝ} (hf : HasSum f F)
    (hb : ∀ n, |f n| ≤ A * major n) : |F| ≤ A * budget := by
  have ha := major_hasSum.mul_left A
  rw [abs_le]
  exact ⟨hasSum_le (fun n => by simpa using (abs_le.mp (hb n)).1) ha.neg hf,
    hasSum_le (fun n => (abs_le.mp (hb n)).2) hf ha⟩

variable {q : ℝ}

theorem tail_abs (hq : 0 < q) (h1 : q ≤ 17/20)
    (r : Row) {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) :
    |tail q r z| ≤ 256 * budget := by
  apply dominated (tail_hasSum hq (q_lt_one h1) r hz)
  intro n
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q^2)^(n+239)), major, ← mul_assoc]
  refine mul_le_mul ?_ (geom_le hq h1 n) (by positivity) (by positivity)
  refine (shell_abs (n := n+241) (by omega) (row_abs r hz)).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (α := ℝ) n)])
    (by decide : 2 ≤ 4)) (by norm_num)

theorem tail_defect (hq : 0 < q) (h1 : q ≤ 17/20)
    {u v : ℝ} (hu : u ≠ center) (hv : v ≠ center) (r : Row) (hr : r ≠ .third) :
    |defect u v (fun x => tail q r (param x))| ≤
      (10 * (|u-center|+|v-center|)) * budget := by
  have h (x : ℝ) := tail_hasSum hq (q_lt_one h1) r (param_mem x)
  refine dominated ((((h u).sub (h center)).div_const (u-center)).sub
    (((h v).sub (h center)).div_const (v-center))) ?_
  intro n
  let f (x : ℝ) := shell (n+241) (row r (param x))
  change |(f u * _ - f center * _) / (u-center) - (f v * _ - f center * _) / (v-center)| ≤ _
  rw [← sub_mul, ← sub_mul, mul_div_right_comm, mul_div_right_comm (f v - _), ← sub_mul,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q^2)^(n+239)), major, ← mul_assoc]
  refine mul_le_mul ?_ (geom_le hq h1 n) (by positivity) (by positivity)
  refine (shell_defect hu hv r hr (n := n+241) (by omega)).trans ?_
  push_cast
  rw [mul_right_comm 10, pow_succ _ 3]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hx : 2048 ≤ 10*((n:ℝ)+241) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  convert mul_le_mul_of_nonneg_right hx (show 0 ≤ ((n:ℝ)+241)^3 by positivity) using 1
  ring


/-! ### Removing the linear term by stationarity -/

private theorem finite_stationary {t : ℝ} (ht : t < 1) (r : Row) (hr : r ≠ .third) :
    HasDerivAt (fun u => K r t (param u)) 0 center := by
  let b (u : ℝ) := (t^2 * (certificate r t (param u) + 1) +
    10^14 * ((1-t)^2 * (4 * e r (param u) * (K .second t 1 - K .first t 0)) +
      2*t^2 * e r (param u) * K .second t 1)) / (10^14 * (1-t)^2 * 4)
  have he : (fun u => K r t (param u)) =
      fun u => (param u - 1)^2 * b u + K .second t 1 := by
    funext u
    have hd : denom r (param u) = (param u-1)^2 := by cases r <;> simp_all [denom]
    have h := finite_identity r t (param u)
    rw [hd] at h
    have hm := (sub_pos.mpr ht).ne'
    dsimp only [b]
    field_simp
    linear_combination -h
  have hb : DifferentiableAt ℝ b center := by
    have hE : DifferentiableAt ℝ (fun u => e r (param u)) center := by
      cases r <;> simp only [e, param] <;> fun_prop
    have hC : DifferentiableAt ℝ (fun u => certificate r t (param u)) center := by
      unfold certificate Bernstein.Paper.rowPoly param
      fun_prop
    unfold b
    fun_prop
  have hp : HasDerivAt param (-2 * -Real.sin center) center :=
    (Real.hasDerivAt_cos center).const_mul (-2)
  rw [he]
  convert ((((hp.sub_const 1).pow 2).mul hb.hasDerivAt).add_const (K .second t 1)) using 1
  simp [param_center]

theorem tail_stationary (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row) (hr : r ≠ .third)
    (hs : HasDerivAt (fun u => W q (row r (param u))) 0 center) :
    HasDerivAt (fun u => tail q r (param u)) 0 center := by
  have h := finite_stationary (show q^2 < 1 by linarith [(t_bounds hq h1).2]) r hr
  simpa only [tail, Pi.sub_apply, mul_zero, sub_zero, zero_div] using!
    (((hs.const_mul (scale q)).sub h).div_const ((q^2)^2))

theorem tail_quad (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row) (hr : r ≠ .third)
    (hs : HasDerivAt (fun u => W q (row r (param u))) 0 center) (u : ℝ) :
    |tail q r (param u) - tail q r 1| ≤ 10 * (u-center)^2 * budget := by
  let f (x : ℝ) := tail q r (param x)
  have hd := tail_stationary hq h1 r hr hs
  have hlim : Tendsto (fun v => sec v f) (𝓝[≠] center) (𝓝 0) := by
    simpa only [show (fun v => sec v f) = _root_.slope f center by
      funext v; exact (slope_def_field f center v).symm] using
      (show HasDerivAt f 0 center from hd).tendsto_slope
  rcases eq_or_ne u center with h | h
  · simp [h, param_center]
  have hdif : |sec u f| ≤ 10 * |u-center| * budget := by
    have hs' : Tendsto (fun v => |defect u v f|) (𝓝[≠] center) (𝓝 |sec u f - 0|) :=
      (tendsto_const_nhds.sub hlim).abs
    have hb : Tendsto (fun v => 10 * (|u-center|+|v-center|)*budget)
        (𝓝[≠] center) (𝓝 (10*(|u-center|+|center-center|)*budget)) :=
      ((tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds
        (tendsto_id.sub_const center)).abs).const_mul 10).mul_const budget
    have he := le_of_tendsto_of_tendsto hs' hb
      (eventually_mem_nhdsWithin.mono fun v hv => tail_defect hq h1 h hv r hr)
    simpa using he
  rw [sec, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))] at hdif
  dsimp only [f] at hdif
  rw [param_center] at hdif
  exact hdif.trans_eq (by rw [mul_right_comm, mul_assoc 10, ← sq, sq_abs])


theorem tail_contact (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row) (hr : r ≠ .third) :
    tail q r 1 = tail q .second 1 := by
  have h := tail_hasSum hq (q_lt_one h1) r (z := 1) (by constructor <;> norm_num)
  have g := tail_hasSum hq (q_lt_one h1) .second (z := 1) (by constructor <;> norm_num)
  rw [target_one r hr] at h
  rw [target_one .second (by simp)] at g
  exact h.unique g

theorem delta_bound (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row)
    (hs : r ≠ .third → HasDerivAt (fun u => W q (row r (param u))) 0 center)
    {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) :
    |tail q r z - tail q .second 1| ≤ (512 * denom r z) * budget := by
  by_cases hr : r = .third
  · subst r
    rw [denom, mul_one]
    have h := tail_abs hq h1 .second (z := 1) (by constructor <;> norm_num)
    exact (abs_sub _ _).trans (by linarith only [tail_abs hq h1 .third hz, h])
  have he : denom r z = (z-1)^2 := by cases r <;> simp_all [denom]
  obtain ⟨u,hu,hb⟩ := exists_angle hz
  have ht := tail_quad hq h1 r hr (hs hr) u
  rw [hu, tail_contact hq h1 r hr] at ht
  rw [he]
  refine ht.trans (mul_le_mul_of_nonneg_right ?_ budget_nonneg)
  have hh := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, sq_abs] at hh
  nlinarith [sq_nonneg (z-1)]

/-- Error in the numerator after dividing the shell remainder by `t²`.
The final multiplication by `denom` is kept, including at the contact point. -/
def err (q : ℝ) (r : Row) (z : ℝ) :=
  (1-q^2)^2 * (4 * (tail q r z - tail q .second 1) -
      4 * e r z * denom r z * (tail q .second 1 - tail q .first 0)) -
    2 * (q^2)^2 * e r z * denom r z * tail q .second 1

theorem denom_nonneg (r : Row) (z : ℝ) : 0 ≤ denom r z := by
  cases r <;> simp [denom, sq_nonneg]

theorem e_abs (r : Row) {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) : |e r z| ≤ 5 := by
  have h : z^2 ≤ 4 := by nlinarith [hz.1,hz.2]
  cases r <;> rw [e, abs_le] <;> constructor <;> nlinarith [hz.1,hz.2]

theorem err_bound (hq : 0 < q) (h1 : q ≤ 17/20) (r : Row)
    (hs : r ≠ .third → HasDerivAt (fun u => W q (row r (param u))) 0 center)
    {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) :
    |err q r z| ≤ (100000 * budget) * denom r z := by
  have hd := denom_nonneg r z
  have hm := budget_nonneg
  have he := e_abs r hz
  have h0 := tail_abs hq h1 .first (z := 0) (by constructor <;> norm_num)
  have ht := tail_abs hq h1 .second (z := 1) (by constructor <;> norm_num)
  have hsub := (abs_sub _ _).trans (add_le_add ht h0)
  have hx : |(1-q^2)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (by linarith [(t_bounds hq h1).2]) (by nlinarith)
  have hy : |(q^2)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (sq_nonneg q) (by linarith [(t_bounds hq h1).2])
  unfold err
  apply (abs_sub _ _).trans
  rw [abs_mul]
  apply le_trans (add_le_add_left
    (mul_le_mul hx (abs_sub _ _) (abs_nonneg _) zero_le_one) _)
  simp only [abs_mul, abs_of_nonneg hd, abs_of_pos (by norm_num : (0:ℝ) < 4),
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hδ := delta_bound hq h1 r hs hz
  calc
    _ ≤ 1 * (4 * ((512 * denom r z) * budget) +
        4 * 5 * denom r z * (256 * budget + 256 * budget)) +
        2 * 1 * 5 * denom r z * (256 * budget) := by gcongr
    _ ≤ _ := by nlinarith [mul_nonneg hm hd]

end Torus.Cold

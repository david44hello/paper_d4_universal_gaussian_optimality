-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Torus.ColdFourier

@[expose] public section
noncomputable section
namespace Torus.Cold

open Finset
open Torus.Bernstein.Paper (Row)
open Real (cos sin)
open scoped Real
open Polynomial.Chebyshev (T_real_cos T_eval_one)


/-! ## Angle secants

All angles are in radians. On the first two rows the Fourier factors have
frequencies v₁, v₂ and either v₃ or 2v₃. We control differences of secants
so that only stationarity of the entire series will be needed.
-/

def center : ℝ := 2 * π / 3
def param (u : ℝ) := -2 * cos u

theorem param_center : param center = 1 := by
  rw [param, center, show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem param_mem (u : ℝ) : param u ∈ Set.Icc (-2 : ℝ) 2 := by
  unfold param
  constructor <;> linarith [Real.neg_one_le_cos u, Real.cos_le_one u]

/-- A uniform distance comparison follows from the sine at the mean angle.
It also holds when one of the two angles is an endpoint. -/
theorem angle_control (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) π) :
    |u - center| ≤ 4 * |param u - 1| := by
  have hp := Real.pi_pos
  have hc : 0 ≤ center ∧ center ≤ π := by unfold center; constructor <;> linarith
  have hs := Real.mul_abs_le_abs_sin (x := (u-center)/2)
    (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hc.1, hc.2])
  have hh : 1/2 ≤ 2/π := by rw [le_div_iff₀ hp]; linarith [Real.pi_lt_four]
  have hdiff : |u-center| ≤ 4 * |sin ((u-center)/2)| := by
    have h := (mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans hs
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  let m := (u+center)/2
  have hlow : π/6 ≤ m := by dsimp [m, center]; linarith [hu.1]
  have hhigh : m ≤ 5*π/6 := by dsimp [m, center]; linarith [hu.2]
  have hsine : 1/2 ≤ sin m := by
    rw [← Real.sin_pi_div_six]
    rcases le_total m (π/2) with h | h
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hlow
    · rw [← Real.sin_pi_sub m]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  apply hdiff.trans
  rw [← param_center, param, param, ← mul_sub, Real.cos_sub_cos, abs_mul, abs_mul, abs_mul]
  have hm : 1/2 ≤ |sin ((u+center)/2)| := hsine.trans (le_abs_self _)
  norm_num
  nlinarith [abs_nonneg (sin ((u-center)/2)),
    mul_le_mul_of_nonneg_right hm (abs_nonneg (sin ((u-center)/2)))]

theorem exists_angle {z : ℝ} (hz : z ∈ Set.Icc (-2 : ℝ) 2) :
    ∃ u, param u = z ∧ |u-center| ≤ 4 * |z-1| := by
  let u := Real.arccos (-z/2)
  have hu : param u = z := by
    rw [param, Real.cos_arccos (by linarith [hz.2]) (by linarith [hz.1])]
    ring
  refine ⟨u, hu, ?_⟩
  simpa only [hu] using angle_control u ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

def sec (u : ℝ) (f : ℝ → ℝ) := (f u - f center) / (u-center)
def defect (u v : ℝ) (f : ℝ → ℝ) := sec u f - sec v f

private theorem cosine_sec (k u : ℝ) (hu : u ≠ center) :
    |sec u (fun x => cos (k*x)) - (-sin (k*center)*k)| ≤ k^2 * |u-center| := by
  let f (x : ℝ) := cos (k*x)
  let g (x : ℝ) := -sin (k*x)*k
  have hd (x : ℝ) : HasDerivAt f (g x) x := by
    simpa [f, g] using ((hasDerivAt_id' x).const_mul k).cos
  obtain ⟨x, hx, he⟩ : ∃ x, |x-center| ≤ |u-center| ∧ g x = sec u f := by
    rcases hu.lt_or_gt with h|h
    · obtain ⟨x, hxu, hxe⟩ := exists_hasDerivAt_eq_slope f g h
        (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
      refine ⟨x, ?_, ?_⟩
      · rw [abs_of_neg (sub_neg.mpr hxu.2), abs_of_neg (sub_neg.mpr h)]
        linarith [hxu.1]
      · rw [hxe, sec, ← neg_div_neg_eq, neg_sub, neg_sub]
    · obtain ⟨x, hxu, hxe⟩ := exists_hasDerivAt_eq_slope f g h
        (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => hd y)
      refine ⟨x, ?_, hxe⟩
      rw [abs_of_pos (sub_pos.mpr hxu.1), abs_of_pos (sub_pos.mpr h)]
      linarith [hxu.2]
  change |sec u f - g center| ≤ _
  rw [← he, show g x - g center = -(sin (k*x)-sin (k*center))*k by dsimp [g]; ring,
    abs_mul, abs_neg]
  have h := Real.abs_sin_sub_sin_le (k*x) (k*center)
  rw [← mul_sub, abs_mul] at h
  refine (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg k)))
    (abs_nonneg k)).trans_eq ?_
  rw [mul_right_comm, ← sq, sq_abs]

private theorem cosine_defect {u v : ℝ} (hu : u ≠ center) (hv : v ≠ center) (k : ℝ) :
    |defect u v (fun x => cos (k*x))| ≤ k^2 * (|u-center| + |v-center|) := by
  unfold defect
  refine (abs_sub_le _ (-sin (k*center)*k) _).trans ?_
  rw [abs_sub_comm (-sin (k*center)*k), mul_add]
  exact add_le_add (cosine_sec k u hu) (cosine_sec k v hv)

private theorem triple (a b c x : ℝ) :
    cos (a*x) * cos (b*x) * cos (c*x) =
      (cos ((a+b+c)*x) + cos ((a+b-c)*x) + cos ((a-b+c)*x) + cos ((a-b-c)*x))/4 := by
  simp only [add_mul, sub_mul, Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  ring

private theorem triple_defect {u v : ℝ} (hu : u ≠ center) (hv : v ≠ center) (a b c : ℝ) :
    |defect u v (fun x => cos (a*x) * cos (b*x) * cos (c*x))| ≤
      (a^2+b^2+c^2) * (|u-center| + |v-center|) := by
  let d (k : ℝ) := defect u v (fun x => cos (k*x))
  have he : defect u v (fun x => cos (a*x) * cos (b*x) * cos (c*x)) =
      (d (a+b+c) + d (a+b-c) + d (a-b+c) + d (a-b-c))/4 := by
    simp only [d, defect, sec, triple]
    ring
  rw [he, abs_le]
  have h (k : ℝ) := abs_le.mp (cosine_defect hu hv k)
  dsimp only [d]
  constructor <;> linarith only [(h (a+b+c)).1, (h (a+b+c)).2, (h (a+b-c)).1, (h (a+b-c)).2,
    (h (a-b+c)).1, (h (a-b+c)).2, (h (a-b-c)).1, (h (a-b-c)).2]


open scoped Classical

private theorem term_angle (r : Row) (hr : r ≠ .third) (w : V) (x : ℝ) :
    term (row r (param x)) w =
      cos (w 1 * x) * cos (w 2 * x) *
        cos ((if r = .first then 2 * (w 3 : ℝ) else (w 3 : ℝ)) * x) := by
  have h : -(param x)/2 = cos x := by rw [param]; ring
  have h' : (param x)^2/2-1 = cos (2*x) := by rw [param, Real.cos_two_mul]; ring
  cases r
  · simp [term, I4, Fin.prod_univ_four, row, row1, h, h', T_eval_one, T_real_cos]
    ring_nf; simp
  · simp [term, I4, Fin.prod_univ_four, row, row2, h, T_eval_one, T_real_cos]
  · contradiction

private theorem term_defect {u v : ℝ} (hu : u ≠ center) (hv : v ≠ center)
    (r : Row) (hr : r ≠ .third) {n : ℕ} {w : V} (hw : w ∈ sphere n) :
    |defect u v (fun x => term (row r (param x)) w)| ≤
      (8*n : ℝ) * (|u-center| + |v-center|) := by
  simp_rw [term_angle r hr w]
  refine (triple_defect hu hv _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have he := mem_sphere.mp hw
  rw [lengthSq, Fin.sum_univ_four] at he
  have hf := congrArg (fun m : ℕ => (m : ℝ)) he
  have hsq (m : ℤ) : (m.natAbs:ℝ)^2 = (m:ℝ)^2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat, hsq] at hf
  split <;> nlinarith [sq_nonneg (w 0 : ℝ), sq_nonneg (w 1 : ℝ), sq_nonneg (w 2 : ℝ),
    sq_nonneg (w 3 : ℝ)]

theorem shell_defect {u v : ℝ} (hu : u ≠ center) (hv : v ≠ center)
    (r : Row) (hr : r ≠ .third) {n : ℕ} (hn : 1 ≤ n) :
    |defect u v (fun x => shell n (row r (param x)))| ≤
      2048 * (n : ℝ)^3 * (|u-center| + |v-center|) := by
  have he : defect u v (fun x => shell n (row r (param x))) =
      ∑ w ∈ sphere n, defect u v (fun x => term (row r (param x)) w) := by
    simp only [defect, sec, shell, ← sum_sub_distrib, sum_div]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun w hw => term_defect hu hv r hr hw)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (sphere_card hn) (by positivity :
    (0:ℝ) ≤ 8*n * (|u-center| + |v-center|))).trans_eq ?_
  ring

end Torus.Cold

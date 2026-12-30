-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.ConcreteDefs
public import Torus.ConcreteDeriv
public import Torus.ConcreteLine

/-!
# Part II. Excluding three equal interior cosines

A comparison of products and sums shows that J crosses zero strictly upwards
in the fourth cosine. Reflection locates the crossing at the triple angle.
On a curve of fixed E through the crossing the fourth cosine lies below
the crossing to the right, so the energy strictly decreases there.
-/

@[expose] public section
noncomputable section
namespace Torus.Triple

open Set Filter Topology Chamber Theta

variable {q x y z : ℝ}

/-- The summand of G. Replacing both arguments by their negatives gives
the summand of H in Part II. -/
def term (x y r : ℝ) : ℝ :=
  dFactor r y - 3*x*(dFactor r x * dFactor r y)

def G (q x y : ℝ) : ℝ := ∑' n, term x y (r q n)

def J (q x y : ℝ) : ℝ :=
  p q x ^ 3 * (p q y * G q x y) - p q (-x) ^ 3 * (p q (-y) * G q (-x) (-y))

private theorem hasSum_G (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    HasSum (fun n => term x y (r q n)) (G q x y) :=
  ((summable_dFactor hq hq1 hy).sub
    ((summable_dFactor_mul hq hq1 hx hy).mul_left (3*x))).hasSum

private theorem term_eq {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    term x y s = s * (1 - 2*x*s) / ((1+s*x)*(1+s*y)) := by
  have h₁ := factor_pos hs hx
  have h₂ := factor_pos hs hy
  unfold term dFactor
  field_simp
  ring

private def ratio (y z s : ℝ) : ℝ := (1+s*y) / (1+s*z)

private theorem scale {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hx : -1 ≤ x)
    (hy : -1 ≤ y) (hz : -1 ≤ z) : ratio y z s * term x y s = term x z s := by
  have h₁ := factor_pos hs hy
  have h₂ := factor_pos hs hz
  have h₃ := factor_pos hs hx
  rw [term_eq hs hx hy, term_eq hs hx hz, ratio]
  field_simp

private theorem ratio_anti (hy : -1 ≤ y) (hyz : y < z) :
    StrictAntiOn (ratio y z) (Ioo (0 : ℝ) 1) := by
  intro s hs t ht hst
  unfold ratio
  have hz := hy.trans hyz.le
  rw [div_lt_div_iff₀ (factor_pos ht hz) (factor_pos hs hz)]
  linarith only [mul_pos (sub_pos.mpr hst) (sub_pos.mpr hyz)]

private theorem p_scale (hq : 0 < q) (hq1 : q < 1) (hy : -1 ≤ y) (hyz : y < z) :
    p q y ≤ p q z * ratio y z (r q 0) := by
  rw [ratio, ← mul_div_assoc, le_div_iff₀ (factor_pos (r_mem hq hq1 0) (hy.trans hyz.le))]
  exact prod_cancel_le (hasProd_p hq hq1 y) (hasProd_p hq hq1 z)
    (fun i => (factor_pos (r_mem hq hq1 i) hy).le)
    (fun i => add_le_add_right (mul_le_mul_of_nonneg_left hyz.le (r_pos hq i).le) _) 0

/-- Scale all terms at the smaller of the largest parameter and the sign
threshold. Terms on either side then satisfy the same comparison. -/
private theorem pos_compare (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x)
    (hy : -1 ≤ y) (hyz : y < z) (hg : 0 ≤ G q x y) :
    p q y * G q x y ≤ p q z * G q x z := by
  let m := min (r q 0) (1 / (2*x))
  have hm : m ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (r_pos hq 0) (by positivity), (min_le_left _ _).trans_lt (r_lt_one hq hq1 0)⟩
  have hp := p_pos hq hq1 (hy.trans hyz.le)
  have ha := ratio_anti hy hyz
  have hr := r_mem hq hq1
  have hx' : -1 ≤ x := by linarith
  have hs : ratio y z m * G q x y ≤ G q x z := by
    refine hasSum_le ?_ ((hasSum_G hq hq1 hx' hy).mul_left _)
      (hasSum_G hq hq1 hx' (hy.trans hyz.le))
    intro n
    rw [← scale (hr n) hx' hy (hy.trans hyz.le)]
    have hd := mul_pos (factor_pos (hr n) hx') (factor_pos (hr n) hy)
    rcases le_total (r q n) (1 / (2*x)) with h | h
    · have hnm : r q n ≤ m := le_min ((r_strictAnti hq hq1).antitone (Nat.zero_le n)) h
      refine mul_le_mul_of_nonneg_right (ha.antitoneOn (hr n) hm hnm) ?_
      rw [term_eq (hr n) hx' hy]
      exact div_nonneg (mul_nonneg (r_pos hq n).le (sub_nonneg.mpr
        (by rw [mul_comm]; exact (le_div_iff₀ (by positivity : 0 < 2*x)).mp h))) hd.le
    · have hmn : m ≤ r q n := (min_le_right _ _).trans h
      refine mul_le_mul_of_nonpos_right (ha.antitoneOn hm (hr n) hmn) ?_
      rw [term_eq (hr n) hx' hy]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (r_pos hq n).le
        (sub_nonpos.mpr (by rw [mul_comm]; exact (div_le_iff₀ (by positivity : 0 < 2*x)).mp h)))
        hd.le
  calc
    _ ≤ (p q z * ratio y z m) * G q x y :=
      mul_le_mul_of_nonneg_right ((p_scale hq hq1 hy hyz).trans
        (mul_le_mul_of_nonneg_left (ha.antitoneOn hm (hr 0) (min_le_left _ _)) hp.le)) hg
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hs hp.le

private theorem term_pos {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hx : -1 ≤ x) (hn : x ≤ 0) (hy : -1 ≤ y) : 0 < term x y s := by
  rw [term_eq hs hx hy]
  have h : 2*x*s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1.le
  exact div_pos (mul_pos hs.1 (by linarith)) (mul_pos (factor_pos hs hx) (factor_pos hs hy))

private theorem G_pos (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) (hn : x ≤ 0)
    (hy : -1 ≤ y) : 0 < G q x y :=
  hasSum_lt (fun i => (term_pos (r_mem hq hq1 i) hx hn hy).le)
    (term_pos (r_mem hq hq1 0) hx hn hy) hasSum_zero (hasSum_G hq hq1 hx hy)

/-- For the reflected product all summands are positive. Strictness already
comes from the second parameter, since it is smaller than the first. -/
private theorem neg_compare (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) (hn : x ≤ 0)
    (hy : -1 ≤ y) (hyz : y < z) : p q y * G q x y < p q z * G q x z := by
  have hz := hy.trans hyz.le
  have ha := ratio_anti hy hyz
  have hr := r_mem hq hq1
  have hs : ratio y z (r q 0) * G q x y < G q x z := by
    refine hasSum_lt (i := 1) ?_ ?_ ((hasSum_G hq hq1 hx hy).mul_left _)
      (hasSum_G hq hq1 hx hz)
    · intro i
      change ratio y z (r q 0) * term x y (r q i) ≤ term x z (r q i)
      rw [← scale (hr i) hx hy hz]
      exact mul_le_mul_of_nonneg_right
        (ha.antitoneOn (hr i) (hr 0) ((r_strictAnti hq hq1).antitone (Nat.zero_le i)))
        (term_pos (hr i) hx hn hy).le
    · rw [← scale (hr 1) hx hy hz]
      exact mul_lt_mul_of_pos_right (ha (hr 1) (hr 0) (r_strictAnti hq hq1 (by decide : 0 < 1)))
        (term_pos (hr 1) hx hn hy)
  calc
    _ ≤ (p q z * ratio y z (r q 0)) * G q x y :=
      mul_le_mul_of_nonneg_right (p_scale hq hq1 hy hyz) (G_pos hq hq1 hx hn hy).le
    _ < _ := by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hs (p_pos hq hq1 hz)

theorem J_crossing (hq : 0 < q) (hq1 : q < 1) (hx : 0 < x) (hx1 : x ≤ 1)
    (hy : -1 ≤ y) (hz : z ≤ 1) (hyz : y < z) (hj : 0 ≤ J q x y) :
    0 < J q x z := by
  have hnx : -1 ≤ -x := neg_le_neg hx1
  have hny : -1 ≤ -y := neg_le_neg (hyz.le.trans hz)
  have hp := pow_pos (p_pos hq hq1 (show -1 ≤ x by linarith)) 3
  have hn := pow_pos (p_pos hq hq1 hnx) 3
  have hpy := p_pos hq hq1 hy
  have ha := sub_nonneg.mp hj
  have hg : 0 ≤ G q x y := by
    have h := (mul_pos hn (mul_pos (p_pos hq hq1 hny)
      (G_pos hq hq1 hnx (neg_nonpos.mpr hx.le) hny))).trans_le ha
    exact (pos_of_mul_pos_right (pos_of_mul_pos_right h hp.le) hpy.le).le
  exact sub_pos.mpr ((mul_lt_mul_of_pos_left
    (neg_compare hq hq1 hnx (neg_nonpos.mpr hx.le) (neg_le_neg hz) (neg_lt_neg hyz)) hn).trans_le
    (ha.trans (mul_le_mul_of_nonneg_left (pos_compare hq hq1 hx hy hyz hg) hp.le)))

/-- The combination of logarithmic derivatives tangent to constant E.
This identity does not require division by the difference of the cosines. -/
private theorem D_identity (hq : 0 < q) (hq1 : q < 1) (hx : -1 ≤ x) (hy : -1 ≤ y) :
    3*x*D q x - (2*x+y)*D q y = (x-y)*G q x y := by
  have sx : HasSum (fun n => dFactor (r q n) x) (D q x) := (summable_dFactor hq hq1 hx).hasSum
  have sy : HasSum (fun n => dFactor (r q n) y) (D q y) := (summable_dFactor hq hq1 hy).hasSum
  apply ((sx.mul_left (3*x)).sub (sy.mul_left (2*x+y))).unique
  apply ((hasSum_G hq hq1 hx hy).mul_left (x-y)).congr_fun
  intro n
  have hx' := factor_pos (r_mem hq hq1 n) hx
  have hy' := factor_pos (r_mem hq hq1 n) hy
  rw [term_eq (r_mem hq hq1 n) hx hy, ← mul_div_assoc,
    eq_div_iff (mul_pos hx' hy').ne', sub_mul]
  have cancel (a b c : ℝ) (hb : b ≠ 0) : a * (r q n / b) * (b*c) = a * r q n * c := by
    rw [← mul_assoc, mul_assoc a _ b, div_mul_cancel₀ _ hb]
  unfold dFactor
  rw [cancel _ _ _ hx'.ne', mul_comm (1 + r q n*x) (1 + r q n*y), cancel _ _ _ hy'.ne']
  ring

private theorem deriv_product (hq : 0 < q) (hq1 : q < 1)
    {X Y : ℝ → ℝ} {s u v : ℝ} (hx : -1 ≤ X s) (hy : -1 ≤ Y s)
    (hne : X s ≠ 0) (hX : HasDerivAt X u s) (hY : HasDerivAt Y v s)
    (ht : X s * v + (2 * X s + Y s) * u = 0) :
    HasDerivAt (fun t => p q (X t) ^ 3 * p q (Y t))
      (u * ((X s - Y s) / X s) * (p q (X s) ^ 3 * (p q (Y s) * G q (X s) (Y s)))) s := by
  have h₁ := (hasDerivAt_p hq hq1 hx).comp s hX
  have h₂ := (hasDerivAt_p hq hq1 hy).comp s hY
  have he : u * ((X s - Y s) / X s) * G q (X s) (Y s) =
      3 * D q (X s) * u + D q (Y s) * v := by
    field_simp
    linear_combination -u * D_identity hq hq1 hx hy - D q (Y s) * ht
  convert (h₁.pow 3).mul h₂ using 1 <;> try rfl
  simp only [Pi.pow_apply, Function.comp_apply]
  linear_combination (p q (X s) ^ 3 * p q (Y s)) * he

private theorem W_triple (q x y : ℝ) :
    W q ![y,x,x,x] = p q x ^ 3 * p q y + p q (-x) ^ 3 * p q (-y) := by
  simp [W, I4, Fin.prod_univ_four]
  ring

/-- Differential formula for W along any path tangent to a level of E. -/
theorem deriv_tangent (hq : 0 < q) (hq1 : q < 1)
    {X Y : ℝ → ℝ} {s u v : ℝ} (hx : X s ∈ Icc (-1 : ℝ) 1)
    (hy : Y s ∈ Icc (-1 : ℝ) 1) (hne : X s ≠ 0)
    (hX : HasDerivAt X u s) (hY : HasDerivAt Y v s)
    (ht : X s * v + (2 * X s + Y s) * u = 0) :
    HasDerivAt (fun t => W q ![Y t,X t,X t,X t])
      (u * ((X s - Y s) / X s) * J q (X s) (Y s)) s := by
  have hp := deriv_product hq hq1 hx.1 hy.1 hne hX hY ht
  have hn := deriv_product hq hq1 (X := -X) (Y := -Y) (s := s)
    (neg_le_neg hx.2) (neg_le_neg hy.2) (neg_ne_zero.mpr hne)
    hX.neg hY.neg (by simp only [Pi.neg_apply]; linear_combination ht)
  simp only [Pi.neg_apply] at hn
  simp_rw [W_triple]
  convert hp.add hn using 1
  rw [show (-X s - -Y s) / -X s = (X s - Y s) / X s by
    rw [show -X s - -Y s = -(X s - Y s) by ring, neg_div_neg_eq]]
  unfold J
  ring

def cubic (x : ℝ) : ℝ := 4*x^3 - 3*x

private theorem cubic_lt (hx : 0 < x) (hx1 : x < 1) : cubic x < x := by
  unfold cubic
  linarith only [mul_pos hx (sub_pos.mpr (show x^2 < 1 by nlinarith))]

private theorem cubic_left (hx : 0 < x) : -1 ≤ cubic x := by
  unfold cubic
  linarith only [mul_nonneg (show 0 ≤ x + 1 by linarith) (sq_nonneg (2*x-1))]

/-- The Hadamard reflection interchanges the two sides of the path
whose angles in radians are (3b-t,b+t,b+t,b+t). -/
private theorem reflect (sym : Symmetries (W q)) (b t : ℝ) :
    W q ![Real.cos (3*b+t), Real.cos (b-t), Real.cos (b-t), Real.cos (b-t)] =
    W q ![Real.cos (3*b-t), Real.cos (b+t), Real.cos (b+t), Real.cos (b+t)] := by
  let a := (3*b-t)/(2*Real.pi)
  let c := (b+t)/(2*Real.pi)
  have h := sym.had a c c c
  have hc (u : ℝ) : Chamber.C (u / (2*Real.pi)) = Real.cos u := by
    rw [Chamber.C, mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0)]
  unfold hadamard at h
  rw [show (a+c+c+c)/2 = (3*b+t)/(2*Real.pi) by unfold a c; ring,
      show (a+c-c-c)/2 = (b-t)/(2*Real.pi) by unfold a c; ring,
      show (a-c+c-c)/2 = (b-t)/(2*Real.pi) by unfold a c; ring,
      show (a-c-c+c)/2 = (b-t)/(2*Real.pi) by unfold a c; ring] at h
  simpa only [phases, a, c, hc] using h

private theorem even_zero {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (he : ∀ t, f (-t) = f t) : d = 0 := by
  have h := hd.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have h' : HasDerivAt f (d * -1) 0 :=
    h.congr_of_eventuallyEq (Eventually.of_forall fun t => (he t).symm)
  linarith only [hd.unique h']

/-- The reflection fixes the triple angle. Its normal direction is tangent
to the level of E there, so the differential formula forces J to vanish. -/
theorem J_cubic (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q))
    (hx : 0 < x) (hx1 : x < 1) : J q x (cubic x) = 0 := by
  let b := Real.arccos x
  have hcos : Real.cos b = x := Real.cos_arccos (by linarith) hx1.le
  have hsin : 0 < Real.sin b := by
    rw [show b = Real.arccos x from rfl, Real.sin_arccos]
    exact Real.sqrt_pos.mpr (by nlinarith)
  have hcos3 : Real.cos (3*b) = cubic x := by rw [Real.cos_three_mul, hcos, cubic]
  have hsin3 : Real.sin (3*b) = (4*x^2-1)*Real.sin b := by
    rw [Real.sin_three_mul]
    have h := Real.sin_sq_add_cos_sq b
    rw [hcos] at h
    linear_combination -4 * Real.sin b * h
  let X := fun t => Real.cos (b+t)
  let Y := fun t => Real.cos (3*b-t)
  have hX : HasDerivAt X (-Real.sin b) 0 := by
    simpa [X] using ((hasDerivAt_id' (0:ℝ)).const_add b).cos
  have hY : HasDerivAt Y (Real.sin (3*b)) 0 := by
    simpa [Y] using ((hasDerivAt_const (0:ℝ) (3*b)).sub (hasDerivAt_id' (0:ℝ))).cos
  have hX0 : X 0 = x := by simpa [X] using hcos
  have hY0 : Y 0 = cubic x := by simpa [Y] using hcos3
  have hd := deriv_tangent hq hq1 (X := X) (Y := Y) (s := 0)
    (Real.cos_mem_Icc _) (Real.cos_mem_Icc _) (by rw [hX0]; exact hx.ne') hX hY
    (by rw [hX0, hY0, hsin3, cubic]; ring)
  have hzero := even_zero hd (fun t => by
    simpa only [X, Y, sub_neg_eq_add, ← sub_eq_add_neg] using reflect sym b t)
  rw [hX0, hY0] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr hsin.ne') (div_pos (sub_pos.mpr (cubic_lt hx hx1)) hx).ne')

/-- The sign rule on the entire fourth-coordinate interval. -/
theorem J_sign (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q))
    (hx : 0 < x) (hx1 : x < 1) (hy : -1 ≤ y) (hy1 : y ≤ 1) :
    (J q x y < 0 ↔ y < cubic x) ∧ (J q x y = 0 ↔ y = cubic x) ∧
    (0 < J q x y ↔ cubic x < y) := by
  have h := J_cubic hq hq1 sym hx hx1
  rcases lt_trichotomy y (cubic x) with hl | he | hr
  · have hj : J q x y < 0 := by
      by_contra! hn
      exact h.not_gt (J_crossing hq hq1 hx hx1.le hy ((cubic_lt hx hx1).trans hx1).le hl hn)
    exact ⟨iff_of_true hj hl, iff_of_false hj.ne hl.ne, iff_of_false hj.not_gt hl.not_gt⟩
  · subst y
    simp [h]
  · have hj := J_crossing hq hq1 hx hx1.le (cubic_left hx) hy1 hr h.ge
    exact ⟨iff_of_false hj.not_gt hr.not_gt, iff_of_false hj.ne' hr.ne', iff_of_true hj hr⟩

/-! ## The curve at fixed E -/

private def ordinate (k t : ℝ) : ℝ := k/t - t

private def energy (q k t : ℝ) : ℝ := W q ![ordinate k t,t,t,t]

private def speed (q k t : ℝ) : ℝ := (t - ordinate k t) / t * J q t (ordinate k t)

private def Good (k t : ℝ) : Prop :=
  1/2 < t ∧ t < 1 ∧ -1 < ordinate k t ∧ ordinate k t < 1

variable {k t : ℝ}

private theorem ordinate_deriv (k : ℝ) (ht : 0 < t) :
    HasDerivAt (ordinate k) (-k/t^2 - 1) t := by
  convert (((hasDerivAt_const t k).div (hasDerivAt_id' t) ht.ne').sub (hasDerivAt_id' t))
    using 1 <;> first | rfl | simp

private theorem Good.near (h : Good k x) : ∀ᶠ t in 𝓝 x, Good k t := by
  obtain ⟨hx, hx1, hy, hy1⟩ := h
  have hd := (ordinate_deriv k (show 0 < x by linarith)).continuousAt.tendsto
  filter_upwards [Ioo_mem_nhds hx hx1, hd (Ioo_mem_nhds hy hy1)] with t ht hu
  exact ⟨ht.1, ht.2, hu.1, hu.2⟩

private theorem deriv_energy (hq : 0 < q) (hq1 : q < 1) (h : Good k t) :
    HasDerivAt (energy q k) (speed q k t) t := by
  obtain ⟨ht, ht1, hy, hy1⟩ := h
  have hp : 0 < t := by linarith
  have hd := deriv_tangent hq hq1 (X := fun s => s) (Y := ordinate k) (s := t)
    ⟨by change -1 ≤ t; linarith, ht1.le⟩ ⟨hy.le, hy1.le⟩ hp.ne'
    (hasDerivAt_id' t) (ordinate_deriv k hp) (by
      dsimp [ordinate]
      field_simp
      ring)
  rw [one_mul] at hd
  exact hd

private theorem F_energy (q B k : ℝ) (ht : 0 < t) :
    F q B ![ordinate k t,t,t,t] = energy q k t - B * (3*k) := by
  unfold F energy
  rw [E_eq]
  congr 2
  simp [ordinate]
  field_simp
  ring

private theorem Good.mem_cube (h : Good k t) : ![ordinate k t,t,t,t] ∈ cube := by
  obtain ⟨ht, ht1, hy, hy1⟩ := h
  constructor
  · intro i
    fin_cases i <;> simp <;> linarith
  · intro i
    fin_cases i <;> simp <;> linarith

/-- With E fixed, moving the repeated coordinate to the right puts the
fourth coordinate strictly below the new triple angle. -/
private theorem below_cubic (hx : 1/2 < x) (he : ordinate k x = cubic x) (ht : x < t) :
    ordinate k t < cubic t := by
  have hx0 : 0 < x := by linarith
  have ht0 : 0 < t := by linarith
  have hsq : x^2 < t^2 := by nlinarith
  have hp : 0 < 4*(t^2+x^2) - 2 := by nlinarith
  unfold ordinate cubic at *
  rw [sub_eq_iff_eq_add, div_eq_iff hx0.ne'] at he
  rw [sub_lt_iff_lt_add, div_lt_iff₀ ht0, he]
  linarith only [mul_pos (sub_pos.mpr hsq) hp]

private theorem level_min {B : ℝ} (h : Good k x)
    (hm : IsLocalMinOn (F q B) cube ![ordinate k x,x,x,x]) :
    IsLocalMin (energy q k) x := by
  have hx : 0 < x := by linarith [h.1]
  have ht : Tendsto (fun t => (![ordinate k t,t,t,t] : Vec)) (𝓝 x)
      (𝓝[cube] ![ordinate k x,x,x,x]) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_pi_nhds.mpr ?_, h.near.mono fun _ hu => hu.mem_cube⟩
    intro i
    fin_cases i
    · exact (ordinate_deriv k hx).continuousAt.tendsto
    all_goals exact tendsto_id
  have hl : ∀ᶠ t in 𝓝 x, F q B ![ordinate k x,x,x,x] ≤ F q B ![ordinate k t,t,t,t] :=
    ht.eventually hm
  filter_upwards [h.near, hl] with t hu he
  rw [F_energy q B k hx, F_energy q B k (show 0 < t by linarith [hu.1])] at he
  exact (sub_le_sub_iff_right _).mp he

private theorem no_level_min (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q))
    (h : Good k x) (hne : x ≠ ordinate k x) : ¬ IsLocalMin (energy q k) x := by
  intro hm
  have hx : 0 < x := by linarith [h.1]
  have hs := hm.hasDerivAt_eq_zero (deriv_energy hq hq1 h)
  have hj : J q x (ordinate k x) = 0 :=
    (mul_eq_zero.mp hs).resolve_left (div_ne_zero (sub_ne_zero.mpr hne) hx.ne')
  have he := (J_sign hq hq1 sym hx h.2.1 h.2.2.1.le h.2.2.2.le).2.1.mp hj
  have hl : ∀ᶠ t in 𝓝 x, Good k t ∧ energy q k x ≤ energy q k t := h.near.and hm
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (nhdsWithin_le_nhds hl)
  have hd (t) (ht : t ∈ Icc x b) := deriv_energy hq hq1 (hsub ht).1
  have hc : ContinuousOn (energy q k) (Icc x b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨t, ht, ht'⟩ := exists_hasDerivAt_eq_slope (energy q k) (speed q k) hb hc
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  obtain ⟨ht0, ht1, hy, hy1⟩ := (hsub (Ioo_subset_Icc_self ht)).1
  have hlt := below_cubic h.1 he ht.1
  have htpos := hx.trans ht.1
  have hjt := (J_sign hq hq1 sym htpos ht1 hy.le hy1.le).1.mpr hlt
  have hneg : speed q k t < 0 := mul_neg_of_pos_of_neg
    (div_pos (sub_pos.mpr (hlt.trans (cubic_lt htpos ht1))) (by linarith)) hjt
  rw [ht'] at hneg
  exact hneg.not_ge (div_nonneg (sub_nonneg.mpr (hsub (right_mem_Icc.mpr hb.le)).2)
    (sub_nonneg.mpr hb.le))

/-- Part II of the paper. A local minimum is impossible on either side of
the diagonal, for every real coefficient of the root sum. -/
theorem no_local_min (q B : ℝ) (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q))
    (x y : ℝ) (hx : 1/2 < x) (hx1 : x < 1) (hy : -1 < y) (hy1 : y < 1)
    (hne : x ≠ y) : ¬ IsLocalMinOn (F q B) cube ![y,x,x,x] := by
  let k := (y+x)*x
  have hx0 : 0 < x := by linarith
  have he : ordinate k x = y := by
    rw [ordinate, show k = (y+x)*x from rfl, mul_div_cancel_right₀ _ hx0.ne', add_sub_cancel_right]
  have h : Good k x := ⟨hx, hx1, he.symm ▸ hy, he.symm ▸ hy1⟩
  intro hm
  rw [← he] at hm hne
  exact no_level_min hq hq1 sym h hne (level_min h hm)

/-- The triple-coordinate exclusion in `Chamber.Exclusions`. -/
theorem excluded (q B : ℝ) (hq : 0 < q) (hq1 : q < 1) (sym : Symmetries (W q))
    (x y : ℝ) (hx : 1/2 < x) (hx1 : x < 1) (hy : -1 < y) (hyx : y < x) :
    ¬ IsMinOn (F q B) cube ![y,x,x,x] :=
  fun hm => no_local_min q B hq hq1 sym x y hx hx1 hy (hyx.trans hx1) hyx.ne' hm.isLocalMinOn

end Torus.Triple

-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Torus.Four

/-!
# Part IV.1. A common slope for the three curves when 17/20 ≤ q < 1

The only stationarity input is the balance of the two logarithmic derivatives
at the target. We bound the series T from below by a finite rational sum.
-/

@[expose] public section
noncomputable section
namespace Torus.Hot

open Filter Finset
open Theta (r)

def P (q : ℝ) := p q 1 * p q (-1/2) ^ 3
def Q (q : ℝ) := p q (-1) * p q (1/2) ^ 3
def a (q : ℝ) (n : ℕ) := r q n / (1 - r q n / 2)
def b (q : ℝ) (n : ℕ) := r q n / (1 + r q n / 2)
def T (q : ℝ) := ∑' n, b q n

/-- The derivative condition at the target. -/
def Stationary (q : ℝ) : Prop := P q * (∑' n, a q n) = Q q * T q

def slope (q : ℝ) := 14 / 3 * (Q q * T q)

variable {q : ℝ}

theorem P_pos (hq : 0 < q) (hq1 : q < 1) : 0 < P q :=
  mul_pos (Theta.product_pos hq hq1 (by norm_num : (-1 : ℝ) ≤ 1))
    (pow_pos (Theta.product_pos hq hq1 (by norm_num : (-1 : ℝ) ≤ -1/2)) _)

theorem Q_pos (hq : 0 < q) (hq1 : q < 1) : 0 < Q q :=
  mul_pos (Theta.product_pos hq hq1 le_rfl)
    (pow_pos (Theta.product_pos hq hq1 (by norm_num : (-1 : ℝ) ≤ 1/2)) _)

private lemma den_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < 1 - r q n / 2 := by
  linarith [Theta.r_lt_one hq hq1 n]

theorem a_pos (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 < a q n :=
  div_pos (Theta.r_pos hq n) (den_pos hq hq1 n)

theorem b_pos (hq : 0 < q) (n : ℕ) : 0 < b q n :=
  div_pos (Theta.r_pos hq n) (by have := Theta.r_pos hq n; positivity)

theorem a_lt (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : a q n < 2 := by
  rw [a, div_lt_iff₀ (den_pos hq hq1 n)]
  linarith [Theta.r_lt_one hq hq1 n]

theorem b_lt (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : b q n < 2/3 := by
  have := Theta.r_pos hq n
  rw [b, div_lt_iff₀ (by positivity)]
  linarith [Theta.r_lt_one hq hq1 n]

theorem a_le_zero_term (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : a q n ≤ a q 0 := by
  rw [a, a, div_le_div_iff₀ (den_pos hq hq1 n) (den_pos hq hq1 0)]
  linarith only [(Theta.r_strictAnti hq hq1).antitone (Nat.zero_le n)]

theorem b_le_a (hq : 0 < q) (hq1 : q < 1) (n : ℕ) : b q n ≤ a q n := by
  have hr := Theta.r_pos hq n
  exact div_le_div_of_nonneg_left hr.le (den_pos hq hq1 n) (by linarith)

theorem summable_a (hq : 0 < q) (hq1 : q < 1) : Summable (a q) := by
  refine ((Theta.summable_r hq hq1).mul_left 2).of_nonneg_of_le
    (fun n ↦ (a_pos hq hq1 n).le) fun n ↦ ?_
  rw [a, div_le_iff₀ (den_pos hq hq1 n)]
  linarith only [mul_pos (Theta.r_pos hq n) (sub_pos.mpr (Theta.r_lt_one hq hq1 n))]

theorem summable_b (hq : 0 < q) (hq1 : q < 1) : Summable (b q) :=
  (summable_a hq hq1).of_nonneg_of_le (fun n ↦ (b_pos hq n).le) (b_le_a hq hq1)

private lemma b_eq (hq : 0 < q) (n : ℕ) :
    b q n = 2 * q ^ (2*n+1) / (1 + q ^ (2*n+1) + (q ^ (2*n+1)) ^ 2) := by
  have he : q ^ (4*n+2) = (q ^ (2*n+1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
  rw [b, Theta.r, he]
  field_simp
  ring

theorem b_mono {u : ℝ} (hu : 0 < u) (huq : u ≤ q) (hq1 : q < 1) (n : ℕ) :
    b u n ≤ b q n := by
  have hq := hu.trans_le huq
  have hpow := pow_le_pow_left₀ hu.le huq (2*n+1)
  have hmul : u ^ (2*n+1) * q ^ (2*n+1) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu.le (huq.trans hq1.le))).trans
      (pow_le_one₀ hq.le hq1.le)
  rw [b_eq hu, b_eq hq, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hmul)]

set_option maxHeartbeats 1000000 in
private lemma partial_T : (10 : ℝ)/3 < ∑ n ∈ range 12, b (17/20) n := by
  simp_rw [b_eq (by norm_num : (0 : ℝ) < 17/20)]
  norm_num [sum_range_succ]

theorem T_gt (hq : 17/20 ≤ q) (hq1 : q < 1) : 10/3 < T q := by
  have hp : 0 < q := by linarith
  refine partial_T.trans_le ((sum_le_sum (s := range 12)
    (fun i _ ↦ b_mono (by norm_num) hq hq1 i)).trans ?_)
  exact (summable_b hp hq1).sum_le_tsum _ (fun i _ ↦ (b_pos hp i).le)

theorem slope_pos (hq : 17/20 ≤ q) (hq1 : q < 1) : 0 < slope q := by
  have := Q_pos (by linarith : 0 < q) hq1
  have : 0 < T q := by linarith [T_gt hq hq1]
  unfold slope
  positivity

/-! ## Bounds for normalized infinite products -/

private lemma finite_loss (f c : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (hc : ∀ i, 0 ≤ c i)
    (hl : ∀ i, 1 - c i ≤ f i) (s : Finset ℕ) :
    1 - ∑ i ∈ s, c i ≤ ∏ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hsum := sum_nonneg (s := s) (fun j _ ↦ hc j)
    by_cases h : 0 ≤ 1 - ∑ j ∈ s, c j
    · calc
        _ ≤ (1 - c i) * (1 - ∑ j ∈ s, c j) := by
          linarith only [mul_nonneg (hc i) hsum]
        _ ≤ f i * (1 - ∑ j ∈ s, c j) := mul_le_mul_of_nonneg_right (hl i) h
        _ ≤ _ := mul_le_mul_of_nonneg_left ih (hf i)
    · exact le_trans (by linarith only [h, hc i])
        (mul_nonneg (hf i) (prod_nonneg (fun j _ ↦ hf j)))

private lemma product_loss {f c : ℕ → ℝ} {F C : ℝ}
    (hf : HasProd f F) (hc : HasSum c C)
    (hfp : ∀ i, 0 ≤ f i) (hcp : ∀ i, 0 ≤ c i) (hl : ∀ i, 1 - c i ≤ f i) :
    1 - C ≤ F :=
  le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hc) hf
    (Eventually.of_forall (finite_loss f c hfp hcp hl))

/-- Quadratic truncation with the diagonal squares bounded using b ≤ 2/3. -/
private def gain (t x : ℝ) := 1 + 3*t*x + t^2 * (9/2*x^2 - x)

private lemma gain_step {t x y v : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hy' : y ≤ 2/3) (hv : 1 + 3*t*x ≤ v) (hg : gain t x ≤ v) :
    1 + 3*t*(y+x) ≤ (1+t*y)^3 * v ∧ gain t (y+x) ≤ (1+t*y)^3 * v := by
  have hv1 : 1 ≤ v := le_trans (by exact le_add_of_nonneg_right (by positivity)) hv
  have hv0 : 0 ≤ v := zero_le_one.trans hv1
  have hlin : 1 + 3*t*(y+x) ≤ v + 3*t*y*v := by
    linarith only [hv, mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 3*t*y by positivity)]
  have hquad : gain t (y+x) ≤ v + 3*t*y*v + 3*(t*y)^2*v := by
    unfold gain at *
    linarith only [hg, mul_le_mul_of_nonneg_left hv (show 0 ≤ 3*t*y by positivity),
      mul_le_mul_of_nonneg_left hv1 (show 0 ≤ 3*(t*y)^2 by positivity),
      mul_nonneg (show 0 ≤ t^2*y by positivity) (sub_nonneg.mpr hy')]
  have htop : v + 3*t*y*v + 3*(t*y)^2*v ≤ (1+t*y)^3 * v := by
    linarith only [show 0 ≤ (t*y)^3*v by positivity]
  exact ⟨hlin.trans ((le_add_of_nonneg_right (by positivity)).trans htop), hquad.trans htop⟩

private lemma finite_gain (hq : 0 < q) (hq1 : q < 1) {t : ℝ} (ht : 0 ≤ t)
    (s : Finset ℕ) :
    1 + 3*t*(∑ i ∈ s, b q i) ≤ ∏ i ∈ s, (1 + t*b q i)^3 ∧
    gain t (∑ i ∈ s, b q i) ≤ ∏ i ∈ s, (1 + t*b q i)^3 := by
  induction s using Finset.induction_on with
  | empty => simp [gain]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    exact gain_step ht (sum_nonneg fun j _ ↦ (b_pos hq j).le)
      (b_pos hq i).le (b_lt hq hq1 i).le ih.1 ih.2

private lemma product_gain (hq : 0 < q) (hq1 : q < 1) {t F : ℝ}
    (ht : 0 ≤ t) (hf : HasProd (fun i ↦ (1 + t*b q i)^3) F) : gain t (T q) ≤ F := by
  have hs : HasSum (b q) (T q) := (summable_b hq hq1).hasSum
  have hcont : Continuous (gain t) := by unfold gain; fun_prop
  exact le_of_tendsto_of_tendsto (hcont.continuousAt.tendsto.comp hs) hf
    (Eventually.of_forall fun s ↦ (finite_gain hq hq1 ht s).2)

/-! ## The actual curves and their normalizations -/

/-- The sum of the six pairwise products of cosines. -/
def E (c : I4 → ℝ) := ∑ i, ∑ j ∈ Ioi i, c i * c j

def row1 (z : ℝ) : I4 → ℝ := ![1, -z/2, -z/2, z^2/2-1]
def row2 (z : ℝ) : I4 → ℝ := ![1, -z/2, -z/2, -z/2]
def row3 (z : ℝ) : I4 → ℝ := ![1, -1, z/2, -z/2]

/-- Left side minus right side of (S). -/
def gap (q : ℝ) (c : I4 → ℝ) :=
  W q c - W q ![1, -1/2, -1/2, -1/2] - slope q * (E c + 3/4)

theorem E_four (w x y z : ℝ) :
    E ![w,x,y,z] = w*x + w*y + w*z + x*y + x*z + y*z := by
  rw [E, Fin.sum_univ_four,
    show Ioi (0 : I4) = {1,2,3} by decide, show Ioi (1 : I4) = {2,3} by decide,
    show Ioi (2 : I4) = {3} by decide, show Ioi (3 : I4) = ∅ by decide]
  norm_num
  ring

theorem E_row1 (z : ℝ) : E (row1 z) + 3/4 = -((1-z)/2)^2 * (3 - 4*((1-z)/2)) := by
  rw [row1, E_four]
  ring

theorem E_row2 (z : ℝ) : E (row2 z) + 3/4 = 3*((z-1)/2)^2 := by
  rw [row2, E_four]
  ring

theorem E_row3 (z : ℝ) : E (row3 z) + 3/4 = -(1+z^2)/4 := by
  rw [row3, E_four]
  ring

private lemma W_repeated (q x y : ℝ) :
    W q ![1,x,x,y] = p q 1 * p q x ^ 2 * p q y + p q (-1) * p q (-x) ^ 2 * p q (-y) := by
  simp [W, Fin.prod_univ_four]
  ring

theorem W_target (q : ℝ) : W q ![1,-1/2,-1/2,-1/2] = P q + Q q := by
  rw [W_repeated, show -(-1/2 : ℝ) = 1/2 by norm_num, P, Q]
  ring

private def A (q x : ℝ) := p q x / p q (-1/2)
private def D (q x : ℝ) := p q (-x) / p q (1/2)

private lemma W_normalized (hq : 0 < q) (hq1 : q < 1) (x y : ℝ) :
    W q ![1,x,x,y] = P q * (A q x ^ 2 * A q y) + Q q * (D q x ^ 2 * D q y) := by
  have hm : 0 < p q (-1/2) := Theta.product_pos hq hq1 (by norm_num)
  have hp : 0 < p q (1/2) := Theta.product_pos hq hq1 (by norm_num)
  rw [W_repeated]
  unfold A D P Q
  rw [neg_div] at hm
  field_simp

private lemma hasProd_A (hq : 0 < q) (hq1 : q < 1) {x t : ℝ} (hx : x = -1/2 + t) :
    HasProd (fun n ↦ 1 + t*a q n) (A q x) := by
  have hp : 0 < p q (-1/2) := Theta.product_pos hq hq1 (by norm_num)
  convert (Theta.multipliable_factors hq hq1 x).hasProd.div₀
    (Theta.multipliable_factors hq hq1 (-1/2)).hasProd hp.ne' using 1
  funext n
  have hn := den_pos hq hq1 n
  rw [a, hx, show 1 + r q n * (-1/2) = 1 - r q n / 2 by ring,
    eq_div_iff hn.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hn.ne']
  ring
  rfl

private lemma hasProd_D (hq : 0 < q) (hq1 : q < 1) {x t : ℝ} (hx : x = -1/2 + t) :
    HasProd (fun n ↦ 1 + t*(-b q n)) (D q x) := by
  have hp : 0 < p q (1/2) := Theta.product_pos hq hq1 (by norm_num)
  convert (Theta.multipliable_factors hq hq1 (-x)).hasProd.div₀
    (Theta.multipliable_factors hq hq1 (1/2)).hasProd hp.ne' using 1
  funext n
  have hn := Theta.r_pos hq n
  rw [b, hx, show 1 + r q n * (1/2) = 1 + r q n / 2 by ring]
  field_simp
  ring
  rfl

/-! ## First curve -/

private def J (h x : ℝ) := (1 + h*x)^2 * (1 - 2*h*(1-h)*x)
private def cost (h : ℝ) := h^2 * (3 - 4*h)

private lemma cost_nonneg {h : ℝ} (hu : h ≤ 1/2) : 0 ≤ cost h :=
  mul_nonneg (sq_nonneg _) (by linarith)

private lemma J_pos_side {h x m : ℝ} (hu : h ≤ 1/2)
    (hx : 0 < x) (hxm : x ≤ m) (hm : m < 2) :
    0 ≤ J h x ∧ 1 - (cost h * m) * x ≤ J h x := by
  have hh : h*(1-h) ≤ 1/4 := by nlinarith [sq_nonneg (h-1/2)]
  have h2 : 0 ≤ 1 - h*(1-h)*x^2 := by
    have hxx : x^2 ≤ 4 := by nlinarith
    linarith only [hxx, mul_le_mul_of_nonneg_right hh (sq_nonneg x)]
  constructor
  · exact mul_nonneg (sq_nonneg _) (by
      linarith only [hxm, hm, mul_le_mul_of_nonneg_right hh hx.le])
  · have h3 := mul_nonneg (cost_nonneg hu) (mul_nonneg (sub_nonneg.mpr hxm) hx.le)
    unfold cost at *
    unfold J
    linarith only [h3, mul_nonneg (show 0 ≤ 2*h^2*x by positivity) h2]

private lemma J_neg_side {h y : ℝ} (hl : -1/2 ≤ h) (hu : h ≤ 1/2)
    (hy : 0 < y) (hy' : y < 2/3) :
    0 ≤ J h (-y) ∧ 1 - (cost h * (8/3)) * y ≤ J h (-y) := by
  have hsq : h^2 ≤ 1/4 := by nlinarith
  have hh : -3/4 ≤ h*(1-h) := by linarith
  have h2 : 1 - h*(1-h)*y^2 ≤ 3 - 4*h := by
    have hlo : -(1/2-h) ≤ h*(1-h) := by linarith
    have hyy : y^2 ≤ 1 := by nlinarith
    linarith only [hu, mul_le_mul_of_nonneg_right hlo (sq_nonneg y),
      mul_le_mul_of_nonneg_left hyy (sub_nonneg.mpr hu)]
  constructor
  · exact mul_nonneg (sq_nonneg _) (by
      linarith only [hy', mul_le_mul_of_nonneg_right hh hy.le])
  · have h3 := mul_nonneg (cost_nonneg hu) (mul_nonneg (sub_nonneg.mpr hy'.le) hy.le)
    unfold cost at *
    unfold J
    linarith only [h3, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2*h^2*y by positivity)]

private lemma J_product_A (hq : 0 < q) (hq1 : q < 1) {h x y : ℝ}
    (hx : x = -1/2 + h) (hy : y = -1/2 + -(2*h*(1-h))) :
    HasProd (fun i ↦ J h (a q i)) (A q x ^ 2 * A q y) := by
  convert ((hasProd_A hq hq1 hx).pow 2).mul (hasProd_A hq hq1 hy) using 1
  funext i
  unfold J
  ring

private lemma J_product_D (hq : 0 < q) (hq1 : q < 1) {h x y : ℝ}
    (hx : x = -1/2 + h) (hy : y = -1/2 + -(2*h*(1-h))) :
    HasProd (fun i ↦ J h (-b q i)) (D q x ^ 2 * D q y) := by
  convert ((hasProd_D hq hq1 hx).pow 2).mul (hasProd_D hq hq1 hy) using 1
  funext i
  unfold J
  ring

private lemma row1_product_bound (hq : 0 < q) (hq1 : q < 1) {h x y : ℝ}
    (hl : -1/2 ≤ h) (hu : h ≤ 1/2)
    (hx : x = -1/2 + h) (hy : y = -1/2 + -(2*h*(1-h))) :
    P q * (1 - cost h * a q 0 * (∑' i, a q i)) +
    Q q * (1 - cost h * (8/3) * T q) ≤ W q ![1,x,x,y] := by
  rw [W_normalized hq hq1]
  have hc := cost_nonneg hu
  have ha i := J_pos_side hu (a_pos hq hq1 i) (a_le_zero_term hq hq1 i) (a_lt hq hq1 0)
  have hb i := J_neg_side hl hu (b_pos hq i) (b_lt hq hq1 i)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (P_pos hq hq1).le
    exact product_loss (J_product_A hq hq1 hx hy)
      ((summable_a hq hq1).hasSum.mul_left (cost h * a q 0))
      (fun i ↦ (ha i).1) (fun i ↦ mul_nonneg
        (mul_nonneg hc (a_pos hq hq1 0).le) (a_pos hq hq1 i).le) (fun i ↦ (ha i).2)
  · apply mul_le_mul_of_nonneg_left _ (Q_pos hq hq1).le
    exact product_loss (J_product_D hq hq1 hx hy)
      ((summable_b hq hq1).hasSum.mul_left (cost h * (8/3)))
      (fun i ↦ (hb i).1) (fun i ↦ mul_nonneg
        (mul_nonneg hc (by norm_num)) (b_pos hq i).le) (fun i ↦ (hb i).2)

/-- Uniform positive coefficient of (1-z)² on the first curve. -/
def firstCoeff (q : ℝ) := (2 - a q 0) * (Q q * T q) / 4

theorem firstCoeff_pos (hq : 17/20 ≤ q) (hq1 : q < 1) : 0 < firstCoeff q := by
  have hp : 0 < q := by linarith
  have ha := sub_pos.mpr (a_lt hp hq1 0)
  have hQ := Q_pos hp hq1
  have ht : 0 < T q := by linarith [T_gt hq hq1]
  unfold firstCoeff
  positivity

theorem row1_bound (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    firstCoeff q * (1-z)^2 ≤ gap q (row1 z) := by
  have hp : 0 < q := by linarith
  have hlo : -1/2 ≤ (1-z)/2 := by linarith [hz.2]
  have hup : (1-z)/2 ≤ 1/2 := by linarith [hz.1]
  have hprod := row1_product_bound hp hq1 hlo hup
    (x := -z/2) (y := z^2/2-1) (by ring) (by ring)
  have hmore : firstCoeff q * (1-z)^2 ≤ firstCoeff q * (1-z)^2 * (1+2*z) :=
    le_mul_of_one_le_right (mul_nonneg (firstCoeff_pos hq hq1).le (sq_nonneg _))
      (by linarith [hz.1])
  apply hmore.trans
  rw [gap, W_target, E_row1, row1, slope, firstCoeff]
  unfold Stationary at hs
  have he := congrArg (fun u ↦ cost ((1-z)/2) * a q 0 * u) hs
  dsimp only [cost] at hprod he
  linarith only [hprod, he]

/-! ## Second curve -/

private lemma cube_loss {t x : ℝ} (ht' : t ≤ 1/2)
    (hx : 0 < x) (hx' : x < 2) :
    0 ≤ (1 + -t*x)^3 ∧ 1 - (3*t)*x ≤ (1 + -t*x)^3 := by
  have htx : t*x ≤ 1 := by linarith only [hx', mul_le_mul_of_nonneg_right ht' hx.le]
  exact ⟨pow_nonneg (by linarith) _,
    by linarith only [mul_nonneg (sq_nonneg (t*x)) (show 0 ≤ 3-t*x by linarith)]⟩

private lemma row2_product_bound (hq : 0 < q) (hq1 : q < 1) {t x : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/2) (hx : x = -1/2 + -t) :
    P q * (1 - 3*t*(∑' i, a q i)) + Q q * gain t (T q) ≤ W q ![1,x,x,x] := by
  rw [W_normalized hq hq1, ← pow_succ, ← pow_succ]
  have ha i := cube_loss ht' (a_pos hq hq1 i) (a_lt hq hq1 i)
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (P_pos hq hq1).le
    exact product_loss ((hasProd_A hq hq1 hx).pow 3)
      ((summable_a hq hq1).hasSum.mul_left (3*t)) (fun i ↦ (ha i).1)
      (fun i ↦ mul_nonneg (by positivity) (a_pos hq hq1 i).le) (fun i ↦ (ha i).2)
  · apply mul_le_mul_of_nonneg_left _ (Q_pos hq hq1).le
    apply product_gain hq hq1 ht
    simpa only [neg_mul_neg] using (hasProd_D hq hq1 hx).pow 3

/-- Uniform positive coefficient of (1-z)² on the second curve. -/
def secondCoeff (q : ℝ) := Q q * T q * (9/2*T q - 15) / 4

theorem secondCoeff_pos (hq : 17/20 ≤ q) (hq1 : q < 1) : 0 < secondCoeff q := by
  have hQ := Q_pos (by linarith : 0 < q) hq1
  have ht : 0 < T q := by linarith [T_gt hq hq1]
  have hδ : 0 < 9/2*T q - 15 := by linarith [T_gt hq hq1]
  unfold secondCoeff
  positivity

theorem row2_bound (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 2) :
    secondCoeff q * (1-z)^2 ≤ gap q (row2 z) := by
  have hp : 0 < q := by linarith
  have ht : 0 ≤ (z-1)/2 := by linarith [hz.1]
  have ht' : (z-1)/2 ≤ 1/2 := by linarith [hz.2]
  have hprod := row2_product_bound hp hq1 ht ht' (x := -z/2) (by ring)
  rw [gap, W_target, E_row2, row2, slope, secondCoeff]
  unfold Stationary at hs
  have he := congrArg (fun u ↦ 3*((z-1)/2)*u) hs
  dsimp only [gain] at hprod
  linarith only [hprod, he]

/-! ## Third curve -/

theorem target_lt_quarter (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q) :
    W q ![1,-1/2,-1/2,-1/2] < slope q / 4 := by
  have hp : 0 < q := by linarith
  have ht := T_gt hq hq1
  have hQ := Q_pos hp hq1
  have hsum : T q ≤ ∑' n, a q n :=
    (summable_b hp hq1).tsum_le_tsum (b_le_a hp hq1) (summable_a hp hq1)
  have hPQ : P q ≤ Q q := by
    apply le_of_mul_le_mul_right _ (show 0 < T q by linarith)
    exact (mul_le_mul_of_nonneg_left hsum (P_pos hp hq1).le).trans_eq hs
  rw [W_target, slope]
  linarith only [hPQ, hQ, mul_lt_mul_of_pos_left ht hQ]

private lemma W_row3_pos (hq : 0 < q) (hq1 : q < 1) {z : ℝ}
    (hz : z ∈ Set.Icc (0 : ℝ) 2) : 0 < W q (row3 z) := by
  unfold W p
  apply add_pos <;> apply prod_pos <;> intro i _ <;> apply Theta.product_pos hq hq1 <;>
    fin_cases i <;> norm_num [row3] <;> linarith [hz.1, hz.2]

theorem row3_strict (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) : 0 < gap q (row3 z) := by
  rw [gap, E_row3]
  have hW := W_row3_pos (by linarith : 0 < q) hq1 hz
  linarith only [hW, target_lt_quarter hq hq1 hs, mul_nonneg (slope_pos hq hq1).le (sq_nonneg z)]

/-! ## Uniform divided bounds and the equality cases in (S) -/

theorem row1_divided (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) (hne : z ≠ 1) :
    0 < firstCoeff q ∧ firstCoeff q ≤ gap q (row1 z) / (1-z)^2 :=
  ⟨firstCoeff_pos hq hq1,
    (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))).mpr
      (row1_bound hq hq1 hs hz)⟩

theorem row2_divided (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 2) (hne : z ≠ 1) :
    0 < secondCoeff q ∧ secondCoeff q ≤ gap q (row2 z) / (1-z)^2 :=
  ⟨secondCoeff_pos hq hq1,
    (le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm))).mpr
      (row2_bound hq hq1 hs hz)⟩

private lemma sharp_of_bound {k z g : ℝ} (hk : 0 < k) (h : k * (1-z)^2 ≤ g)
    (he : z = 1 → g = 0) : 0 ≤ g ∧ (g = 0 ↔ z = 1) := by
  refine ⟨(mul_nonneg hk.le (sq_nonneg _)).trans h, ⟨fun hg ↦ ?_, he⟩⟩
  by_contra hn
  exact ((mul_pos hk (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))).trans_le h).ne' hg

theorem row1_sharp (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    0 ≤ gap q (row1 z) ∧ (gap q (row1 z) = 0 ↔ z = 1) := by
  apply sharp_of_bound (firstCoeff_pos hq hq1) (row1_bound hq hq1 hs hz)
  rintro rfl
  rw [gap, E_row1, row1, show (1:ℝ)^2/2-1 = -1/2 by norm_num]
  ring

theorem row2_sharp (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q)
    {z : ℝ} (hz : z ∈ Set.Icc (1 : ℝ) 2) :
    0 ≤ gap q (row2 z) ∧ (gap q (row2 z) = 0 ↔ z = 1) := by
  apply sharp_of_bound (secondCoeff_pos hq hq1) (row2_bound hq hq1 hs hz)
  rintro rfl
  rw [gap, E_row2, row2]
  ring

/-- The inequality (S) together with its exact contact condition. -/
def Comparison (q : ℝ) (c : I4 → ℝ) (contact : Prop) : Prop :=
  slope q * (E c + 3/4) ≤ W q c - W q ![1,-1/2,-1/2,-1/2] ∧
  (W q c - W q ![1,-1/2,-1/2,-1/2] = slope q * (E c + 3/4) ↔ contact)

theorem comparison_iff {c : I4 → ℝ} {contact : Prop} :
    Comparison q c contact ↔ 0 ≤ gap q c ∧ (gap q c = 0 ↔ contact) := by
  simp only [Comparison, gap, sub_nonneg, sub_eq_zero]

/-- Part IV.1. The same positive slope works on all three closed curves.
For the quantitative bounds at contact see `row1_bound` and `row2_bound`. -/
theorem high_slope (hq : 17/20 ≤ q) (hq1 : q < 1) (hs : Stationary q) :
    0 < slope q ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 2, Comparison q (row1 z) (z = 1)) ∧
    (∀ z ∈ Set.Icc (1 : ℝ) 2, Comparison q (row2 z) (z = 1)) ∧
    (∀ z ∈ Set.Icc (0 : ℝ) 2, Comparison q (row3 z) False) := by
  refine ⟨slope_pos hq hq1, fun _ hz ↦ comparison_iff.mpr (row1_sharp hq hq1 hs hz),
    fun _ hz ↦ comparison_iff.mpr (row2_sharp hq hq1 hs hz), fun _ hz ↦ ?_⟩
  have h := row3_strict hq hq1 hs hz
  exact comparison_iff.mpr ⟨h.le, iff_false_intro h.ne'⟩

end Torus.Hot

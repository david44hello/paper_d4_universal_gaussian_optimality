-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Torus.Stationary
public import Torus.ConcreteLine
public import Torus.Hot

/-!
# Part V.5. Quadratic vanishing in cosine coordinates

At the distinguished zero the first cosine is at the endpoint. Its displacement
is of order two in the first angle. The other three cosines are regular local
coordinates. We use an exact one-dimensional Taylor formula on the segment
from the zero to a perturbed point, including the first-order endpoint term.
-/

@[expose] public section
noncomputable section
namespace Torus.Quadratic

open Chamber Filter Set Topology
open Theta (r)

def base : Vec := ![1,-1/2,-1/2,-1/2]

theorem base_mem : base ∈ cube := cube_four (by norm_num) (by norm_num)
  (by norm_num) (by norm_num)

def gap (q B : ℝ) (u : Vec) := F q B u - F q B base

theorem gap_eq (q B : ℝ) (u : Vec) :
    gap q B u = W q u - target q - B * (E u + 3/4) := by
  have h : E base = -3/4 := by norm_num [base, E_eq]
  rw [gap, F, F, h]
  change W q u - B * E u - (target q - B * (-3/4)) = _
  ring

theorem gap_residual (q B : ℝ) (x y : Point) :
    gap q B (cosines (x,y)) = residual q B (x,y) := by rw [gap_eq]; rfl

/-- The two strict quadratic bounds needed from the slope proof. -/
structure Rows (q B : ℝ) : Prop where
  first : ∃ k : ℝ, 0 < k ∧ ∀ z ∈ Icc (0 : ℝ) 2,
    k * (1-z)^2 ≤ gap q B (Hot.row1 z)
  second : ∃ k : ℝ, 0 < k ∧ ∀ z ∈ Icc (1 : ℝ) 2,
    k * (1-z)^2 ≤ gap q B (Hot.row2 z)

variable {q B : ℝ}

theorem hot_rows (hq : 17/20 ≤ q) (h1 : q < 1) : Rows q (Hot.slope q) := by
  have hs : Hot.Stationary q := by
    have hd := stationary (by linarith : 0 < q) h1
    unfold Hot.Stationary Hot.P Hot.Q Hot.T Hot.a Hot.b
    unfold D dFactor at hd
    simpa only [mul_div_assoc', mul_neg, mul_one, neg_div, sub_eq_add_neg] using hd
  constructor
  · refine ⟨_, Hot.firstCoeff_pos hq h1, fun z hz ↦ ?_⟩
    rw [gap_eq]
    exact Hot.row1_bound hq h1 hs hz
  · refine ⟨_, Hot.secondCoeff_pos hq h1, fun z hz ↦ ?_⟩
    rw [gap_eq]
    exact Hot.row2_bound hq h1 hs hz

/-! Joint continuity up to the faces of the cosine cube. -/

private lemma r_mono {u : ℝ} (hu : 0 < u) (huq : u ≤ q) (h1 : q < 1) (n : ℕ) :
    r u n ≤ r q n := by
  have hq := hu.trans_le huq
  have he (a : ℝ) : a ^ (4*n+2) = (a ^ (2*n+1)) ^ 2 := by
    rw [← pow_mul]; congr 1; omega
  have hm : u ^ (2*n+1) * q ^ (2*n+1) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ hu.le (huq.trans h1.le))).trans
      (pow_le_one₀ hq.le h1.le)
  rw [Theta.r, Theta.r, he, he, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu.le huq (2*n+1)))
    (sub_nonneg.mpr hm)]

private lemma uniform_bounds {u x : ℝ} (hu : 0 < u) (huq : u ≤ q) (h1 : q < 1)
    (hx : x ∈ Icc (-1 : ℝ) 1) (n : ℕ) :
    ‖Real.log (1 + r u n*x)‖ ≤ r q n / margin q ∧
    ‖dFactor (r u n) x‖ ≤ r q n / margin q ∧
    ‖dFactor (r u n) x ^ 2‖ ≤ r q n ^ 2 / margin q ^ 2 := by
  have hq := hu.trans_le huq
  have hu1 := huq.trans_lt h1
  have hr := Theta.r_pos hu n
  have hm := margin_pos hq h1
  have hd := factor_pos_domain hu hu1 (mem_domain hu hu1 hx.1) n
  have he : dFactor (r u n) x ≤ r q n / margin q := by
    refine (dFactor_bound hu hu1 (mem_domain hu hu1 hx.1) n).trans ?_
    exact (div_le_div_of_nonneg_right (r_mono hu huq h1 n) (margin_pos hu hu1).le).trans
      (div_le_div_of_nonneg_left (Theta.r_pos hq n).le hm
        (by unfold margin; linarith only [r_mono hu huq h1 0]))
  have hp : 0 ≤ dFactor (r u n) x := (div_pos hr hd).le
  rw [Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_of_nonneg hp,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← div_pow]
  refine ⟨⟨?_, ?_⟩, he, pow_le_pow_left₀ hp he 2⟩
  · apply le_trans _ (Real.one_sub_inv_le_log_of_pos hd)
    apply le_trans (neg_le_neg he)
    rw [dFactor, ← neg_div, div_le_iff₀ hd, sub_mul, inv_mul_cancel₀ hd.ne']
    linarith only [mul_le_mul_of_nonneg_left hx.1 hr.le]
  · apply (Real.log_le_sub_one_of_pos hd).trans
    apply le_trans (b := r q n)
    · linarith only [mul_le_mul_of_nonneg_left hx.2 hr.le, r_mono hu huq h1 n]
    rw [le_div_iff₀ hm]
    exact mul_le_of_le_one_right (Theta.r_pos hq n).le (by
      unfold margin; linarith [Theta.r_pos hq 0])

section Limits
variable {ι : Type*} {l : Filter ι} {Q X : ι → ℝ} {x : ℝ}

private lemma log_p (hq : 0 < q) (h1 : q < 1) (hx : -1 ≤ x) :
    p q x = Real.exp (∑' n, Real.log (1 + r q n * x)) :=
  (Real.rexp_tsum_eq_tprod (factor_pos_domain hq h1 (mem_domain hq h1 hx))
    (Real.summable_log_one_add_of_summable ((Theta.summable_r hq h1).mul_right x))).symm

theorem tendsto_factors (hq : 0 < q) (h1 : q < 1) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hQ : Tendsto Q l (𝓝 q)) (hX : Tendsto X l (𝓝 x))
    (hmem : ∀ᶠ i in l, X i ∈ Icc (-1 : ℝ) 1) :
    Tendsto (fun i ↦ p (Q i) (X i)) l (𝓝 (p q x)) ∧
    Tendsto (fun i ↦ D (Q i) (X i)) l (𝓝 (D q x)) ∧
    Tendsto (fun i ↦ D2 (Q i) (X i)) l (𝓝 (D2 q x)) := by
  obtain ⟨b, hb, hb1⟩ := exists_between h1
  have hp := hq.trans hb
  have hI := hQ.eventually (Ioo_mem_nhds hq hb)
  have hs := ((Theta.summable_r hp hb1).div_const (margin b))
  have hs2 := ((summable_r_sq hp hb1).div_const (margin b ^ 2))
  have hr (n : ℕ) : Tendsto (fun i ↦ r (Q i) n) l (𝓝 (r q n)) := by
    unfold Theta.r
    exact (tendsto_const_nhds.mul (hQ.pow _)).div
      (tendsto_const_nhds.add (hQ.pow _)) (by positivity)
  have hn := factor_pos_domain hq h1 (mem_domain hq h1 hx.1)
  have ht (n : ℕ) : Tendsto (fun i ↦ dFactor (r (Q i) n) (X i)) l (𝓝 (dFactor (r q n) x)) :=
    (hr n).div (tendsto_const_nhds.add ((hr n).mul hX)) (hn n).ne'
  constructor
  · rw [log_p hq h1 hx.1]
    have hlog := tendsto_tsum_of_dominated_convergence
      (f := fun i n ↦ Real.log (1 + r (Q i) n * X i)) hs
      (fun n ↦ (tendsto_const_nhds.add ((hr n).mul hX)).log (hn n).ne')
      ((hI.and hmem).mono fun i hi n ↦ (uniform_bounds hi.1.1 hi.1.2.le hb1 hi.2 n).1)
    exact hlog.rexp.congr' ((hI.and hmem).mono fun i hi ↦
      (log_p hi.1.1 (hi.1.2.trans hb1) hi.2.1).symm)
  · exact ⟨tendsto_tsum_of_dominated_convergence
      (f := fun i n ↦ dFactor (r (Q i) n) (X i)) hs ht
      ((hI.and hmem).mono fun i hi n ↦ (uniform_bounds hi.1.1 hi.1.2.le hb1 hi.2 n).2.1),
      tendsto_tsum_of_dominated_convergence
      (f := fun i n ↦ dFactor (r (Q i) n) (X i)^2) hs2 (fun n ↦ (ht n).pow 2)
      ((hI.and hmem).mono fun i hi n ↦ (uniform_bounds hi.1.1 hi.1.2.le hb1 hi.2 n).2.2)⟩

variable {U V : ι → Vec} {u v : Vec} {B' : ι → ℝ}

private lemma tendsto_AL (hq : 0 < q) (h1 : q < 1) (hu : u ∈ cube)
    (hQ : Tendsto Q l (𝓝 q)) (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v))
    (hm : ∀ᶠ i in l, U i ∈ cube) :
    Tendsto (fun i ↦ A (Q i) (U i)) l (𝓝 (A q u)) ∧
    Tendsto (fun i ↦ L (Q i) (U i) (V i)) l (𝓝 (L q u v)) ∧
    Tendsto (fun i ↦ L2 (Q i) (U i) (V i)) l (𝓝 (L2 q u v)) := by
  have h j := tendsto_factors hq h1 (cube_iff.mp hu j) hQ (tendsto_pi_nhds.mp hU j)
    (hm.mono fun _ hi ↦ cube_iff.mp hi j)
  have hv := tendsto_pi_nhds.mp hV
  exact ⟨tendsto_finsetProd _ (fun j _ ↦ (h j).1),
    tendsto_finsetSum _ (fun j _ ↦ (h j).2.1.mul (hv j)),
    tendsto_finsetSum _ (fun j _ ↦ (h j).2.2.mul ((hv j).pow 2))⟩

private lemma tendsto_E (hU : Tendsto U l (𝓝 u)) : Tendsto (fun i ↦ E (U i)) l (𝓝 (E u)) := by
  have h : Continuous E := by unfold E; fun_prop
  exact (h.tendsto _).comp hU

theorem tendsto_F (hq : 0 < q) (h1 : q < 1) (hu : u ∈ cube)
    (hQ : Tendsto Q l (𝓝 q)) (hB : Tendsto B' l (𝓝 B)) (hU : Tendsto U l (𝓝 u))
    (hm : ∀ᶠ i in l, U i ∈ cube) :
    Tendsto (fun i ↦ F (Q i) (B' i) (U i)) l (𝓝 (F q B u)) := by
  have ha := tendsto_AL hq h1 hu hQ hU hU hm
  have hb := tendsto_AL hq h1 (neg_mem_cube hu) hQ hU.neg hU.neg
    (hm.mono fun _ hi ↦ neg_mem_cube hi)
  exact (ha.1.add hb.1).sub (hB.mul (tendsto_E hU))

theorem tendsto_ddF (hq : 0 < q) (h1 : q < 1) (hu : u ∈ cube)
    (hQ : Tendsto Q l (𝓝 q)) (hB : Tendsto B' l (𝓝 B))
    (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v)) (hm : ∀ᶠ i in l, U i ∈ cube) :
    Tendsto (fun i ↦ ddF (Q i) (B' i) (U i) (V i)) l (𝓝 (ddF q B u v)) := by
  have ha := tendsto_AL hq h1 hu hQ hU hV hm
  have hb := tendsto_AL hq h1 (neg_mem_cube hu) hQ hU.neg hV.neg
    (hm.mono fun _ hi ↦ neg_mem_cube hi)
  exact ((ha.1.mul ((ha.2.1.pow 2).sub ha.2.2)).add
    (hb.1.mul ((hb.2.1.pow 2).sub hb.2.2))).sub
      (hB.mul (tendsto_const_nhds.mul (tendsto_E hV)))

/-- The first angle contributes through this inward normal derivative. -/
def axis (q B : ℝ) := -2 * dF q B base ![1,0,0,0]

theorem tendsto_axis (hq : 0 < q) (h1 : q < 1)
    (hQ : Tendsto Q l (𝓝 q)) (hB : Tendsto B' l (𝓝 B)) :
    Tendsto (fun i ↦ axis (Q i) (B' i)) l (𝓝 (axis q B)) := by
  have hV : Tendsto (fun _ : ι ↦ (![1,0,0,0] : Vec)) l (𝓝 ![1,0,0,0]) := tendsto_const_nhds
  have ha := tendsto_AL hq h1 base_mem hQ tendsto_const_nhds hV
    (Eventually.of_forall fun _ ↦ base_mem)
  have hb := tendsto_AL hq h1 (neg_mem_cube base_mem) hQ tendsto_const_nhds hV.neg
    (Eventually.of_forall fun _ ↦ neg_mem_cube base_mem)
  exact tendsto_const_nhds.mul (((ha.1.mul ha.2.1).add (hb.1.mul hb.2.1)).sub
    (hB.mul tendsto_const_nhds))

end Limits

/-! ## Exact second-order expansion -/

private theorem taylor {f g h : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc 0 t, HasDerivAt g (h x) x) :
    ∃ s ∈ Ioo 0 t, 2 * (f t - f 0 - g 0 * t) = t^2 * h s := by
  have hd (x) (hx : x ∈ Icc 0 t) :
      HasDerivAt (fun y ↦ f y - g 0*y) (g x - g 0) x := by
    simpa using! (hf x hx).sub ((hasDerivAt_id' x).const_mul (g 0))
  obtain ⟨r, hr, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ ht
    (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x (Ioo_subset_Icc_self hx)) (fun x ↦ x^2) (fun x ↦ 2*x)
    (by fun_prop) (fun x _ ↦ by simpa using! (hasDerivAt_id' x).pow 2)
  have hsub (x) (hx : x ∈ Icc 0 r) := hg x (show x ∈ Icc 0 t from ⟨hx.1, hx.2.trans hr.2.le⟩)
  obtain ⟨s, hs, he'⟩ := exists_hasDerivAt_eq_slope g h hr.1
    (fun x hx ↦ (hsub x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ hsub x (Ioo_subset_Icc_self hx))
  refine ⟨s, ⟨hs.1, hs.2.trans hr.2⟩, ?_⟩
  rw [sub_zero, eq_div_iff hr.1.ne'] at he'
  apply mul_right_cancel₀ hr.1.ne'
  linarith only [he, congrArg (fun z ↦ t^2 * z) he']

def velocity (t : ℝ) (v : Vec) : Vec := ![-t*v 0, v 1, v 2, v 3]
def path (t : ℝ) (v : Vec) : Vec := line base (velocity t v) t

theorem path_eq (t : ℝ) (v : Vec) :
    path t v = ![1 - t^2*v 0, -1/2 + t*v 1, -1/2 + t*v 2, -1/2 + t*v 3] := by
  funext i
  fin_cases i <;> simp [path, velocity, line, base] <;> ring

/-- The limiting coefficient is twice the gap divided by the squared scale. -/
def form (q B : ℝ) (v : Vec) := axis q B * v 0 + ddF q B base (velocity 0 v)

private theorem first_order (hq : 0 < q) (h1 : q < 1) (B t : ℝ) (v : Vec) :
    2 * dF q B base (velocity t v) = t * axis q B * v 0 := by
  have hs := stationary hq h1
  norm_num [axis, dF, velocity, A, L, crossE, base, Fin.prod_univ_four,
    Fin.sum_univ_four] at hs ⊢
  linarith only [congrArg (fun z ↦ (v 1 + v 2 + v 3) * z) hs]

private theorem line_mem {s t : ℝ} {v : Vec} (hu : line base v t ∈ cube)
    (hs : s ∈ Icc 0 t) : line base v s ∈ cube := by
  rw [cube_iff] at *
  intro i
  have h := hu i
  have h0 := cube_iff.mp base_mem i
  unfold line at *
  rcases le_total 0 (v i) with hi|hi
  · exact ⟨h0.1.trans (le_add_of_nonneg_right (mul_nonneg hi hs.1)),
      (add_le_add_right (mul_le_mul_of_nonneg_left hs.2 hi) _).trans h.2⟩
  · exact ⟨h.1.trans (add_le_add_right (mul_le_mul_of_nonpos_left hs.2 hi) _),
      (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hi hs.1)).trans h0.2⟩

private theorem deriv_dF (hq : 0 < q) (h1 : q < 1) (B : ℝ)
    {s : ℝ} {v : Vec} (hu : line base v s ∈ cube) :
    HasDerivAt (fun x ↦ dF q B (line base v x) v) (ddF q B (line base v s) v) s := by
  have hd := hasDerivAt_dF_line hq h1 B hu v
  have he (x : ℝ) : line (line base v s) v (x-s) = line base v x := by
    funext i
    unfold line
    ring
  have ht := (hasDerivAt_id' s).sub_const s
  have hd' : HasDerivAt (fun x ↦ dF q B (line (line base v s) v x) v)
      (ddF q B (line base v s) v) (s-s) := by rwa [sub_self]
  have hh := hd'.comp (h := fun x ↦ x-s) s ht
  simpa only [Function.comp_def, he, mul_one] using! hh

theorem expansion (hq : 0 < q) (h1 : q < 1) (B : ℝ) {t : ℝ} {v : Vec}
    (ht : 0 < t) (hu : path t v ∈ cube) :
    ∃ s ∈ Ioo 0 t, line base (velocity t v) s ∈ cube ∧
      2 * gap q B (path t v) = t^2 * (axis q B * v 0 +
        ddF q B (line base (velocity t v) s) (velocity t v)) := by
  have hm := fun s (hs : s ∈ Icc 0 t) ↦ line_mem (v := velocity t v) hu hs
  obtain ⟨s, hs, he⟩ := taylor (f := fun x ↦ F q B (line base (velocity t v) x))
    (g := fun x ↦ dF q B (line base (velocity t v) x) (velocity t v))
    (h := fun x ↦ ddF q B (line base (velocity t v) x) (velocity t v)) ht
    (fun x hx ↦ hasDerivAt_F_line hq h1 B
      (fun i ↦ mem_domain hq h1 ((hm x hx).1 i))
      (fun i ↦ mem_domain hq h1 ((neg_mem_cube (hm x hx)).1 i)))
    (fun x hx ↦ deriv_dF hq h1 B (hm x hx))
  refine ⟨s, hs, hm s (Ioo_subset_Icc_self hs), ?_⟩
  rw [line_zero] at he
  unfold gap path
  linarith only [he, congrArg (fun z ↦ t*z) (first_order hq h1 B t v)]

/-- Joint Taylor limit for varying parameter, scale and direction. -/
theorem tendsto_expansion {ι : Type*} {l : Filter ι} {Q B' t : ι → ℝ}
    {V : ι → Vec} {v : Vec} (hq : 0 < q) (h1 : q < 1)
    (hQ : Tendsto Q l (𝓝 q)) (hB : Tendsto B' l (𝓝 B))
    (ht : Tendsto t l (𝓝 0)) (hv : Tendsto V l (𝓝 v))
    (hp : ∀ᶠ i in l, 0 < t i) (hm : ∀ᶠ i in l, path (t i) (V i) ∈ cube) :
    Tendsto (fun i ↦ 2 * gap (Q i) (B' i) (path (t i) (V i)) / (t i)^2)
      l (𝓝 (form q B v)) := by
  have hd := (hQ.eventually (Ioo_mem_nhds hq h1)).and (hp.and hm)
  choose! s hs hu he using fun i (hi : Q i ∈ Ioo (0:ℝ) 1 ∧ 0 < t i ∧ path (t i) (V i) ∈ cube) ↦
    expansion hi.1.1 hi.1.2 (B' i) hi.2.1 hi.2.2
  have hs0 : Tendsto s l (𝓝 0) :=
    tendsto_const_nhds.squeeze' ht (hd.mono fun i hi ↦ (hs i hi).1.le)
      (hd.mono fun i hi ↦ (hs i hi).2.le)
  have hv' : Tendsto (fun i ↦ velocity (t i) (V i)) l (𝓝 (velocity 0 v)) := by
    have h := tendsto_pi_nhds.mp hv
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases j
    · exact ht.neg.mul (h 0)
    · exact h 1
    · exact h 2
    · exact h 3
  have hmid : Tendsto (fun i ↦ line base (velocity (t i) (V i)) (s i)) l (𝓝 base) := by
    apply tendsto_pi_nhds.mpr
    intro j
    simpa only [line, mul_zero, add_zero] using
      (tendsto_const_nhds (x := base j)).add ((tendsto_pi_nhds.mp hv' j).mul hs0)
  have hdd := tendsto_ddF hq h1 base_mem hQ hB hmid hv' (hd.mono hu)
  apply (((tendsto_axis hq h1 hQ hB).mul (tendsto_pi_nhds.mp hv 0)).add hdd).congr'
  filter_upwards [hd] with i hi
  exact (eq_div_iff (pow_ne_zero 2 hi.2.1.ne')).mpr ((mul_comm _ _).trans (he i hi).symm)

end Torus.Quadratic

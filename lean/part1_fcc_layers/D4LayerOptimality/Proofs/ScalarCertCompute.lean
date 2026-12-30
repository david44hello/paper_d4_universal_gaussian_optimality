-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import D4LayerOptimality.Proofs.ScalarCert

@[expose] public section

open scoped Real

namespace D4LayerOptimality

/-! ### Fixed-point `Int` outward-rounding arithmetic at scale `S = 10¹²` -/

/-- Fixed-point scale `S = 10¹² = 4096 * 244140625`, exact for all dyadic grid points
`i / 512`, `(2i+1)/1024`, `(m-1)/2`, `(m/2-1)/2` and all decimal hundredths. -/
def FP_S : ℤ := 1000000000000

/-- Interpretation of a fixed-point integer `n` as the real number `n / 10¹²`. -/
noncomputable def fpR (n : ℤ) : ℝ := (n : ℝ) / (FP_S : ℝ)

lemma fpS_pos : (0 : ℝ) < (FP_S : ℝ) := by norm_num [FP_S]

lemma fpR_mono {a b : ℤ} (h : a ≤ b) : fpR a ≤ fpR b := by
  unfold fpR
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr h) fpS_pos.le

lemma fpR_add (a b : ℤ) : fpR (a + b) = fpR a + fpR b := by
  unfold fpR; push_cast; ring

lemma fpR_sub (a b : ℤ) : fpR (a - b) = fpR a - fpR b := by
  unfold fpR; push_cast; ring

lemma fpR_neg (a : ℤ) : fpR (-a) = -fpR a := by
  unfold fpR; push_cast; ring

lemma fpR_zero : fpR 0 = 0 := by simp [fpR]

lemma fpR_scale : fpR FP_S = 1 := by
  unfold fpR; exact div_self fpS_pos.ne'

/-- Outward-rounded nonnegative fixed-point multiplication (lower). -/
def mulLo (a b : ℤ) : ℤ := (a * b) / FP_S

/-- Outward-rounded nonnegative fixed-point multiplication (upper). -/
def mulHi (a b : ℤ) : ℤ := (a * b + FP_S - 1) / FP_S

/-- Outward-rounded nonnegative fixed-point division (lower). -/
def divLo (a b : ℤ) : ℤ := (a * FP_S) / b

/-- Outward-rounded nonnegative fixed-point division (upper). -/
def divHi (a b : ℤ) : ℤ := (a * FP_S + b - 1) / b

/-- Outward-rounded division by a positive integer `d` (lower). -/
def divIntLo (a d : ℤ) : ℤ := a / d

/-- Outward-rounded division by a positive integer `d` (upper). -/
def divIntHi (a d : ℤ) : ℤ := (a + d - 1) / d

lemma fpR_nonneg {a : ℤ} (ha : 0 ≤ a) : 0 ≤ fpR a :=
  div_nonneg (by exact_mod_cast ha) fpS_pos.le

private lemma le_ceil_ediv_mul {x d : ℤ} (hd : 0 < d) : x ≤ ((x + d - 1) / d) * d := by
  have hmod := Int.mul_ediv_add_emod (x + d - 1) d
  have hrem : (x + d - 1) % d < d := Int.emod_lt_of_pos _ hd
  rw [mul_comm] at hmod
  linarith

lemma mulLo_le {a b : ℤ} : fpR (mulLo a b) ≤ fpR a * fpR b := by
  unfold fpR mulLo
  have hS : (0 : ℤ) < FP_S := by decide
  have h1 : ((a * b) / FP_S) * FP_S ≤ a * b := Int.ediv_mul_le (a * b) hS.ne'
  have h1r : (((a * b) / FP_S : ℤ) : ℝ) * (FP_S : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    exact_mod_cast h1
  have hSp : (0 : ℝ) < (FP_S : ℝ) := fpS_pos
  rw [div_mul_div_comm, div_le_div_iff₀ hSp (mul_pos hSp hSp)]
  nlinarith

lemma mulHi_ge {a b : ℤ} : fpR a * fpR b ≤ fpR (mulHi a b) := by
  unfold fpR mulHi
  have hS : (0 : ℤ) < FP_S := by decide
  have h1 : a * b ≤ ((a * b + FP_S - 1) / FP_S) * FP_S := le_ceil_ediv_mul hS
  have h1r : (a : ℝ) * (b : ℝ) ≤ (((a * b + FP_S - 1) / FP_S : ℤ) : ℝ) * (FP_S : ℝ) := by
    exact_mod_cast h1
  have hSp : (0 : ℝ) < (FP_S : ℝ) := fpS_pos
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hSp hSp) hSp]
  nlinarith

lemma divLo_le {a b : ℤ} (hb : 0 < b) : fpR (divLo a b) ≤ fpR a / fpR b := by
  unfold fpR divLo
  have h1 : ((a * FP_S) / b) * b ≤ a * FP_S := Int.ediv_mul_le (a * FP_S) hb.ne'
  have h1r : (((a * FP_S) / b : ℤ) : ℝ) * (b : ℝ) ≤ (a : ℝ) * (FP_S : ℝ) := by
    exact_mod_cast h1
  have hSp : (0 : ℝ) < (FP_S : ℝ) := fpS_pos
  have hbp : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_div_div_cancel_right₀ hSp.ne', div_le_div_iff₀ hSp hbp]
  exact h1r

lemma divHi_ge {a b : ℤ} (hb : 0 < b) : fpR a / fpR b ≤ fpR (divHi a b) := by
  unfold fpR divHi
  have h1 : a * FP_S ≤ ((a * FP_S + b - 1) / b) * b := le_ceil_ediv_mul hb
  have h1r : (a : ℝ) * (FP_S : ℝ) ≤ (((a * FP_S + b - 1) / b : ℤ) : ℝ) * (b : ℝ) := by
    exact_mod_cast h1
  have hSp : (0 : ℝ) < (FP_S : ℝ) := fpS_pos
  have hbp : (0 : ℝ) < (b : ℝ) := Int.cast_pos.mpr hb
  rw [div_div_div_cancel_right₀ hSp.ne', div_le_div_iff₀ hbp hSp]
  exact h1r

lemma divIntLo_le {a d : ℤ} (hd : 0 < d) : fpR (divIntLo a d) ≤ fpR a / (d : ℝ) := by
  unfold fpR divIntLo
  have h1 : (a / d) * d ≤ a := Int.ediv_mul_le a hd.ne'
  have h1r : ((a / d : ℤ) : ℝ) * (d : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  have hSp : (0 : ℝ) < (FP_S : ℝ) := fpS_pos
  have hdp : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [div_div, div_le_div_iff₀ hSp (mul_pos hSp hdp)]
  nlinarith

lemma divIntHi_ge {a d : ℤ} (hd : 0 < d) : fpR a / (d : ℝ) ≤ fpR (divIntHi a d) := by
  unfold fpR divIntHi
  have h1 : a ≤ ((a + d - 1) / d) * d := le_ceil_ediv_mul hd
  have h1r : (a : ℝ) ≤ (((a + d - 1) / d : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast h1
  have hSp : (0 : ℝ) < (FP_S : ℝ) := fpS_pos
  have hdp : (0 : ℝ) < (d : ℝ) := Int.cast_pos.mpr hd
  rw [div_div, div_le_div_iff₀ (mul_pos hSp hdp) hSp]
  nlinarith

lemma mulLo_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulLo a b :=
  Int.ediv_nonneg (mul_nonneg ha hb) (by decide)

lemma mulHi_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mulHi a b := by
  unfold mulHi
  have h1 : 0 ≤ a * b + FP_S - 1 := by
    have := mul_nonneg ha hb
    have : (1 : ℤ) ≤ FP_S := by decide
    linarith
  exact Int.ediv_nonneg h1 (by decide)

/-- 10-step repeated squaring (lower bound). -/
def sq10Lo (x : ℤ) : ℤ :=
  let x := mulLo x x; let x := mulLo x x; let x := mulLo x x; let x := mulLo x x; let x := mulLo x x
  let x := mulLo x x; let x := mulLo x x; let x := mulLo x x; let x := mulLo x x; mulLo x x

/-- 10-step repeated squaring (upper bound). -/
def sq10Hi (x : ℤ) : ℤ :=
  let x := mulHi x x; let x := mulHi x x; let x := mulHi x x; let x := mulHi x x; let x := mulHi x x
  let x := mulHi x x; let x := mulHi x x; let x := mulHi x x; let x := mulHi x x; mulHi x x

/-- Outward lower bound for `exp(-v)` when `0 ≤ v < 1024`. -/
def expNegLo (v : ℤ) : ℤ :=
  sq10Lo (max 0 (FP_S - divIntHi v 1024))

/-- Outward upper bound for `exp(-v)` when `0 ≤ v`. -/
def expNegHi (v : ℤ) : ℤ :=
  sq10Hi (divHi FP_S (FP_S + divIntLo v 1024))

lemma sq10Lo_le {x : ℤ} {r : ℝ} (hx : 0 ≤ x) (hxr : fpR x ≤ r) :
    fpR (sq10Lo x) ≤ r ^ 1024 := by
  have hstep : ∀ {a : ℤ} {y : ℝ}, 0 ≤ a → fpR a ≤ y →
      0 ≤ mulLo a a ∧ fpR (mulLo a a) ≤ y ^ 2 := by
    intro a y ha hay
    refine ⟨mulLo_nonneg ha ha, ?_⟩
    have ha0 : 0 ≤ fpR a := fpR_nonneg ha
    exact mulLo_le.trans (by nlinarith)
  unfold sq10Lo
  have h1 := hstep hx hxr
  have h2 := hstep h1.1 h1.2
  have h3 := hstep h2.1 h2.2
  have h4 := hstep h3.1 h3.2
  have h5 := hstep h4.1 h4.2
  have h6 := hstep h5.1 h5.2
  have h7 := hstep h6.1 h6.2
  have h8 := hstep h7.1 h7.2
  have h9 := hstep h8.1 h8.2
  have h10 := hstep h9.1 h9.2
  refine h10.2.trans_eq ?_
  ring

lemma sq10Hi_ge {x : ℤ} {r : ℝ} (hr : 0 ≤ r) (hrx : r ≤ fpR x) :
    r ^ 1024 ≤ fpR (sq10Hi x) := by
  have hstep : ∀ {a : ℤ} {y : ℝ}, 0 ≤ y → y ≤ fpR a →
      0 ≤ y ^ 2 ∧ y ^ 2 ≤ fpR (mulHi a a) := by
    intro a y hy hya
    refine ⟨sq_nonneg y, ?_⟩
    have hmul : y ^ 2 ≤ fpR a * fpR a := by nlinarith
    exact hmul.trans mulHi_ge
  unfold sq10Hi
  have h1 := hstep hr hrx
  have h2 := hstep h1.1 h1.2
  have h3 := hstep h2.1 h2.2
  have h4 := hstep h3.1 h3.2
  have h5 := hstep h4.1 h4.2
  have h6 := hstep h5.1 h5.2
  have h7 := hstep h6.1 h6.2
  have h8 := hstep h7.1 h7.2
  have h9 := hstep h8.1 h8.2
  have h10 := hstep h9.1 h9.2
  refine Eq.trans_le ?_ h10.2
  ring

lemma expNegLo_le {v : ℤ} {w : ℝ} (hw : w ≤ fpR v) :
    fpR (expNegLo v) ≤ Real.exp (-w) := by
  unfold expNegLo
  have hbase : fpR (max 0 (FP_S - divIntHi v 1024)) ≤ Real.exp (-w / 1024) := by
    rcases le_total 0 (FP_S - divIntHi v 1024) with hge | hle
    · rw [max_eq_right hge, fpR_sub, fpR_scale]
      have h1 : fpR v / 1024 ≤ fpR (divIntHi v 1024) := by
        simpa using divIntHi_ge (a := v) (d := 1024) (by decide)
      have h2 : 1 - fpR (divIntHi v 1024) ≤ 1 + (-w / 1024) := by linarith
      exact h2.trans (by linarith [Real.add_one_le_exp (-w / 1024)])
    · rw [max_eq_left hle, fpR_zero]
      exact (Real.exp_pos _).le
  have h10 := sq10Lo_le (le_max_left 0 _) hbase
  rw [← Real.exp_nat_mul] at h10
  have heq : (1024 : ℕ) * (-w / 1024) = -w := by push_cast; ring
  rwa [heq] at h10

lemma expNegHi_ge {v : ℤ} {w : ℝ} (hv : 0 ≤ v) (hw : fpR v ≤ w) :
    Real.exp (-w) ≤ fpR (expNegHi v) := by
  unfold expNegHi
  have hden_pos : 0 < FP_S + divIntLo v 1024 := by
    have : 0 ≤ divIntLo v 1024 := Int.ediv_nonneg hv (by decide)
    have : (0 : ℤ) < FP_S := by decide
    linarith
  have hbase : Real.exp (-w / 1024) ≤ fpR (divHi FP_S (FP_S + divIntLo v 1024)) := by
    have h1 : fpR (divIntLo v 1024) ≤ fpR v / 1024 := by
      simpa using divIntLo_le (a := v) (d := 1024) (by decide)
    have h2 : 1 + fpR (divIntLo v 1024) ≤ Real.exp (w / 1024) := by
      have := Real.add_one_le_exp (w / 1024)
      linarith
    have hden_r : 0 < 1 + fpR (divIntLo v 1024) := by
      have : 0 ≤ fpR (divIntLo v 1024) := fpR_nonneg (Int.ediv_nonneg hv (by decide))
      linarith
    have hinv : Real.exp (-w / 1024) ≤ 1 / (1 + fpR (divIntLo v 1024)) := by
      rw [neg_div, Real.exp_neg, one_div]
      exact inv_anti₀ hden_r h2
    have hdiv : 1 / (1 + fpR (divIntLo v 1024)) ≤ fpR (divHi FP_S (FP_S + divIntLo v 1024)) := by
      have := divHi_ge (a := FP_S) (b := FP_S + divIntLo v 1024) hden_pos
      rwa [fpR_scale, fpR_add, fpR_scale] at this
    exact hinv.trans hdiv
  have h10 := sq10Hi_ge (Real.exp_pos _).le hbase
  rw [← Real.exp_nat_mul] at h10
  have heq : (1024 : ℕ) * (-w / 1024) = -w := by push_cast; ring
  rwa [heq] at h10

/-! ### Fixed-point polynomial evaluators for `cos`, `sin`, `sinc` on `[0, ∞)` -/

/-- Exact outward lower bound for `cos(fpR t)` when `t ≥ 0` via degree-10 Taylor polynomial. -/
def cosPolyLo (t : ℤ) : ℤ :=
  let t2L := mulLo t t; let t2H := mulHi t t
  let t4L := mulLo t2L t2L; let t4H := mulHi t2H t2H
  let t6L := mulLo t4L t2L; let t6H := mulHi t4H t2H
  let t8L := mulLo t4L t4L; let t8H := mulHi t4H t4H
  let t10H := mulHi t8H t2H
  FP_S - divIntHi t2H 2 + divIntLo t4L 24 - divIntHi t6H 720 +
    divIntLo t8L 40320 - divIntHi t10H 3628800

/-- Exact outward upper bound for `cos(fpR t)` when `t ≥ 0` via degree-12 Taylor polynomial. -/
def cosPolyHi (t : ℤ) : ℤ :=
  let t2L := mulLo t t; let t2H := mulHi t t
  let t4L := mulLo t2L t2L; let t4H := mulHi t2H t2H
  let t6L := mulLo t4L t2L; let t6H := mulHi t4H t2H
  let t8L := mulLo t4L t4L; let t8H := mulHi t4H t4H
  let t10L := mulLo t8L t2L
  let t12H := mulHi t8H t4H
  FP_S - divIntLo t2L 2 + divIntHi t4H 24 - divIntLo t6L 720 +
    divIntHi t8H 40320 - divIntLo t10L 3628800 + divIntHi t12H 479001600

/-- Exact outward lower bound for `sin(fpR t)` when `t ≥ 0` via degree-11 Taylor polynomial. -/
def sinPolyLo (t : ℤ) : ℤ :=
  let t2L := mulLo t t; let t2H := mulHi t t
  let t3H := mulHi t2H t
  let t4L := mulLo t2L t2L; let t4H := mulHi t2H t2H
  let t5L := mulLo t4L t
  let t6H := mulHi t4H t2H
  let t7H := mulHi t6H t
  let t8L := mulLo t4L t4L; let t8H := mulHi t4H t4H
  let t9L := mulLo t8L t
  let t10H := mulHi t8H t2H
  let t11H := mulHi t10H t
  t - divIntHi t3H 6 + divIntLo t5L 120 - divIntHi t7H 5040 +
    divIntLo t9L 362880 - divIntHi t11H 39916800

/-- Exact outward upper bound for `sin(fpR t)` when `t ≥ 0` via degree-13 Taylor polynomial. -/
def sinPolyHi (t : ℤ) : ℤ :=
  let t2L := mulLo t t; let t2H := mulHi t t
  let t3L := mulLo t2L t
  let t4L := mulLo t2L t2L; let t4H := mulHi t2H t2H
  let t5H := mulHi t4H t
  let t6L := mulLo t4L t2L
  let t7L := mulLo t6L t
  let t8L := mulLo t4L t4L; let t8H := mulHi t4H t4H
  let t9H := mulHi t8H t
  let t10L := mulLo t8L t2L
  let t11L := mulLo t10L t
  let t12H := mulHi t8H t4H
  let t13H := mulHi t12H t
  t - divIntLo t3L 6 + divIntHi t5H 120 - divIntLo t7L 5040 +
    divIntHi t9H 362880 - divIntLo t11L 39916800 + divIntHi t13H 6227020800

/-- Exact outward lower bound for `sin(fpR t) / fpR t` when `t ≥ 0` via degree-10 Taylor polynomial. -/
def sincPolyLo (t : ℤ) : ℤ :=
  let t2L := mulLo t t; let t2H := mulHi t t
  let t4L := mulLo t2L t2L; let t4H := mulHi t2H t2H
  let t6H := mulHi t4H t2H
  let t8L := mulLo t4L t4L; let t8H := mulHi t4H t4H
  let t10H := mulHi t8H t2H
  FP_S - divIntHi t2H 6 + divIntLo t4L 120 - divIntHi t6H 5040 +
    divIntLo t8L 362880 - divIntHi t10H 39916800

/-- Exact outward upper bound for `sin(fpR t) / fpR t` when `t ≥ 0` via degree-12 Taylor polynomial. -/
def sincPolyHi (t : ℤ) : ℤ :=
  let t2L := mulLo t t; let t2H := mulHi t t
  let t4L := mulLo t2L t2L; let t4H := mulHi t2H t2H
  let t6L := mulLo t4L t2L
  let t8L := mulLo t4L t4L; let t8H := mulHi t4H t4H
  let t10L := mulLo t8L t2L
  let t12H := mulHi t8H t4H
  FP_S - divIntLo t2L 6 + divIntHi t4H 120 - divIntLo t6L 5040 +
    divIntHi t8H 362880 - divIntLo t10L 39916800 + divIntHi t12H 6227020800

private lemma mulLo_pow_bounds {a b : ℤ} {x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : fpR a ≤ x) (hby : fpR b ≤ y) :
    0 ≤ mulLo a b ∧ fpR (mulLo a b) ≤ x * y := by
  refine ⟨mulLo_nonneg ha hb, mulLo_le.trans ?_⟩
  have ha0 : 0 ≤ fpR a := fpR_nonneg ha
  have hb0 : 0 ≤ fpR b := fpR_nonneg hb
  nlinarith

private lemma mulHi_pow_bounds {a b : ℤ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxa : x ≤ fpR a) (hyb : y ≤ fpR b) :
    0 ≤ x * y ∧ x * y ≤ fpR (mulHi a b) := by
  refine ⟨mul_nonneg hx hy, (by nlinarith : x * y ≤ fpR a * fpR b).trans mulHi_ge⟩

lemma cosPolyLo_le {t : ℤ} (ht : 0 ≤ t) : fpR (cosPolyLo t) ≤ Real.cos (fpR t) := by
  have hx : 0 ≤ fpR t := fpR_nonneg ht
  have h2L := mulLo_pow_bounds ht ht le_rfl le_rfl
  have h2H := mulHi_pow_bounds hx hx le_rfl le_rfl
  have h4L := mulLo_pow_bounds h2L.1 h2L.1 h2L.2 h2L.2
  have h4H := mulHi_pow_bounds h2H.1 h2H.1 h2H.2 h2H.2
  have h6H := mulHi_pow_bounds h4H.1 h2H.1 h4H.2 h2H.2
  have h8L := mulLo_pow_bounds h4L.1 h4L.1 h4L.2 h4L.2
  have h8H := mulHi_pow_bounds h4H.1 h4H.1 h4H.2 h4H.2
  have h10H := mulHi_pow_bounds h8H.1 h2H.1 h8H.2 h2H.2
  unfold cosPolyLo
  simp only [fpR_add, fpR_sub, fpR_scale]
  have d2 := divIntHi_ge (a := mulHi t t) (d := 2) (by decide)
  have d4 := divIntLo_le (a := mulLo (mulLo t t) (mulLo t t)) (d := 24) (by decide)
  have d6 := divIntHi_ge (a := mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi t t)) (d := 720) (by decide)
  have d8 := divIntLo_le (a := mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo (mulLo t t) (mulLo t t))) (d := 40320) (by decide)
  have d10 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (mulHi t t)) (d := 3628800) (by decide)
  have hcos := cos_ge_t10 hx
  have p2 : fpR t ^ 2 = fpR t * fpR t := by ring
  have p4 : fpR t ^ 4 = (fpR t * fpR t) * (fpR t * fpR t) := by ring
  have p6 : fpR t ^ 6 = ((fpR t * fpR t) * (fpR t * fpR t)) * (fpR t * fpR t) := by ring
  have p8 : fpR t ^ 8 = ((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t)) := by ring
  have p10 : fpR t ^ 10 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * (fpR t * fpR t) := by ring
  push_cast at d2 d4 d6 d8 d10
  linarith [h2H.2, h4L.2, h6H.2, h8L.2, h10H.2]

lemma cosPolyHi_ge {t : ℤ} (ht : 0 ≤ t) : Real.cos (fpR t) ≤ fpR (cosPolyHi t) := by
  have hx : 0 ≤ fpR t := fpR_nonneg ht
  have h2L := mulLo_pow_bounds ht ht le_rfl le_rfl
  have h2H := mulHi_pow_bounds hx hx le_rfl le_rfl
  have h4L := mulLo_pow_bounds h2L.1 h2L.1 h2L.2 h2L.2
  have h4H := mulHi_pow_bounds h2H.1 h2H.1 h2H.2 h2H.2
  have h6L := mulLo_pow_bounds h4L.1 h2L.1 h4L.2 h2L.2
  have h8L := mulLo_pow_bounds h4L.1 h4L.1 h4L.2 h4L.2
  have h8H := mulHi_pow_bounds h4H.1 h4H.1 h4H.2 h4H.2
  have h10L := mulLo_pow_bounds h8L.1 h2L.1 h8L.2 h2L.2
  have h12H := mulHi_pow_bounds h8H.1 h4H.1 h8H.2 h4H.2
  unfold cosPolyHi
  simp only [fpR_add, fpR_sub, fpR_scale]
  have d2 := divIntLo_le (a := mulLo t t) (d := 2) (by decide)
  have d4 := divIntHi_ge (a := mulHi (mulHi t t) (mulHi t t)) (d := 24) (by decide)
  have d6 := divIntLo_le (a := mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo t t)) (d := 720) (by decide)
  have d8 := divIntHi_ge (a := mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (d := 40320) (by decide)
  have d10 := divIntLo_le (a := mulLo (mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo (mulLo t t) (mulLo t t))) (mulLo t t)) (d := 3628800) (by decide)
  have d12 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (mulHi (mulHi t t) (mulHi t t))) (d := 479001600) (by decide)
  have hcos := cos_le_t12 hx
  have p2 : fpR t ^ 2 = fpR t * fpR t := by ring
  have p4 : fpR t ^ 4 = (fpR t * fpR t) * (fpR t * fpR t) := by ring
  have p6 : fpR t ^ 6 = ((fpR t * fpR t) * (fpR t * fpR t)) * (fpR t * fpR t) := by ring
  have p8 : fpR t ^ 8 = ((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t)) := by ring
  have p10 : fpR t ^ 10 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * (fpR t * fpR t) := by ring
  have p12 : fpR t ^ 12 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * ((fpR t * fpR t) * (fpR t * fpR t)) := by ring
  push_cast at d2 d4 d6 d8 d10 d12
  linarith [h2L.2, h4H.2, h6L.2, h8H.2, h10L.2, h12H.2]

lemma sinPolyLo_le {t : ℤ} (ht : 0 ≤ t) : fpR (sinPolyLo t) ≤ Real.sin (fpR t) := by
  have hx : 0 ≤ fpR t := fpR_nonneg ht
  have h2L := mulLo_pow_bounds ht ht le_rfl le_rfl
  have h2H := mulHi_pow_bounds hx hx le_rfl le_rfl
  have h3H := mulHi_pow_bounds h2H.1 hx h2H.2 le_rfl
  have h4L := mulLo_pow_bounds h2L.1 h2L.1 h2L.2 h2L.2
  have h4H := mulHi_pow_bounds h2H.1 h2H.1 h2H.2 h2H.2
  have h5L := mulLo_pow_bounds h4L.1 ht h4L.2 le_rfl
  have h6H := mulHi_pow_bounds h4H.1 h2H.1 h4H.2 h2H.2
  have h7H := mulHi_pow_bounds h6H.1 hx h6H.2 le_rfl
  have h8L := mulLo_pow_bounds h4L.1 h4L.1 h4L.2 h4L.2
  have h8H := mulHi_pow_bounds h4H.1 h4H.1 h4H.2 h4H.2
  have h9L := mulLo_pow_bounds h8L.1 ht h8L.2 le_rfl
  have h10H := mulHi_pow_bounds h8H.1 h2H.1 h8H.2 h2H.2
  have h11H := mulHi_pow_bounds h10H.1 hx h10H.2 le_rfl
  unfold sinPolyLo
  simp only [fpR_add, fpR_sub]
  have d3 := divIntHi_ge (a := mulHi (mulHi t t) t) (d := 6) (by decide)
  have d5 := divIntLo_le (a := mulLo (mulLo (mulLo t t) (mulLo t t)) t) (d := 120) (by decide)
  have d7 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi t t)) t) (d := 5040) (by decide)
  have d9 := divIntLo_le (a := mulLo (mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo (mulLo t t) (mulLo t t))) t) (d := 362880) (by decide)
  have d11 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (mulHi t t)) t) (d := 39916800) (by decide)
  have hsin := sin_ge_t11 hx
  have p3 : fpR t ^ 3 = (fpR t * fpR t) * fpR t := by ring
  have p5 : fpR t ^ 5 = ((fpR t * fpR t) * (fpR t * fpR t)) * fpR t := by ring
  have p7 : fpR t ^ 7 = (((fpR t * fpR t) * (fpR t * fpR t)) * (fpR t * fpR t)) * fpR t := by ring
  have p9 : fpR t ^ 9 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * fpR t := by ring
  have p11 : fpR t ^ 11 = ((((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * (fpR t * fpR t)) * fpR t := by ring
  push_cast at d3 d5 d7 d9 d11
  linarith [h3H.2, h5L.2, h7H.2, h9L.2, h11H.2]

lemma sinPolyHi_ge {t : ℤ} (ht : 0 ≤ t) : Real.sin (fpR t) ≤ fpR (sinPolyHi t) := by
  have hx : 0 ≤ fpR t := fpR_nonneg ht
  have h2L := mulLo_pow_bounds ht ht le_rfl le_rfl
  have h2H := mulHi_pow_bounds hx hx le_rfl le_rfl
  have h3L := mulLo_pow_bounds h2L.1 ht h2L.2 le_rfl
  have h4L := mulLo_pow_bounds h2L.1 h2L.1 h2L.2 h2L.2
  have h4H := mulHi_pow_bounds h2H.1 h2H.1 h2H.2 h2H.2
  have h5H := mulHi_pow_bounds h4H.1 hx h4H.2 le_rfl
  have h6L := mulLo_pow_bounds h4L.1 h2L.1 h4L.2 h2L.2
  have h7L := mulLo_pow_bounds h6L.1 ht h6L.2 le_rfl
  have h8L := mulLo_pow_bounds h4L.1 h4L.1 h4L.2 h4L.2
  have h8H := mulHi_pow_bounds h4H.1 h4H.1 h4H.2 h4H.2
  have h9H := mulHi_pow_bounds h8H.1 hx h8H.2 le_rfl
  have h10L := mulLo_pow_bounds h8L.1 h2L.1 h8L.2 h2L.2
  have h11L := mulLo_pow_bounds h10L.1 ht h10L.2 le_rfl
  have h12H := mulHi_pow_bounds h8H.1 h4H.1 h8H.2 h4H.2
  have h13H := mulHi_pow_bounds h12H.1 hx h12H.2 le_rfl
  unfold sinPolyHi
  simp only [fpR_add, fpR_sub]
  have d3 := divIntLo_le (a := mulLo (mulLo t t) t) (d := 6) (by decide)
  have d5 := divIntHi_ge (a := mulHi (mulHi (mulHi t t) (mulHi t t)) t) (d := 120) (by decide)
  have d7 := divIntLo_le (a := mulLo (mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo t t)) t) (d := 5040) (by decide)
  have d9 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) t) (d := 362880) (by decide)
  have d11 := divIntLo_le (a := mulLo (mulLo (mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo (mulLo t t) (mulLo t t))) (mulLo t t)) t) (d := 39916800) (by decide)
  have d13 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (mulHi (mulHi t t) (mulHi t t))) t) (d := 6227020800) (by decide)
  have hsin := sin_le_t13 hx
  have p3 : fpR t ^ 3 = (fpR t * fpR t) * fpR t := by ring
  have p5 : fpR t ^ 5 = ((fpR t * fpR t) * (fpR t * fpR t)) * fpR t := by ring
  have p7 : fpR t ^ 7 = (((fpR t * fpR t) * (fpR t * fpR t)) * (fpR t * fpR t)) * fpR t := by ring
  have p9 : fpR t ^ 9 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * fpR t := by ring
  have p11 : fpR t ^ 11 = ((((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * (fpR t * fpR t)) * fpR t := by ring
  have p13 : fpR t ^ 13 = ((((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * ((fpR t * fpR t) * (fpR t * fpR t))) * fpR t := by ring
  push_cast at d3 d5 d7 d9 d11 d13
  linarith [h3L.2, h5H.2, h7L.2, h9H.2, h11L.2, h13H.2]

lemma sincPolyLo_le {t : ℤ} (ht : 0 ≤ t) :
    fpR (sincPolyLo t) ≤ if fpR t = 0 then 1 else Real.sin (fpR t) / fpR t := by
  have hx : 0 ≤ fpR t := fpR_nonneg ht
  have h2L := mulLo_pow_bounds ht ht le_rfl le_rfl
  have h2H := mulHi_pow_bounds hx hx le_rfl le_rfl
  have h4L := mulLo_pow_bounds h2L.1 h2L.1 h2L.2 h2L.2
  have h4H := mulHi_pow_bounds h2H.1 h2H.1 h2H.2 h2H.2
  have h6H := mulHi_pow_bounds h4H.1 h2H.1 h4H.2 h2H.2
  have h8L := mulLo_pow_bounds h4L.1 h4L.1 h4L.2 h4L.2
  have h8H := mulHi_pow_bounds h4H.1 h4H.1 h4H.2 h4H.2
  have h10H := mulHi_pow_bounds h8H.1 h2H.1 h8H.2 h2H.2
  unfold sincPolyLo
  simp only [fpR_add, fpR_sub, fpR_scale]
  have d2 := divIntHi_ge (a := mulHi t t) (d := 6) (by decide)
  have d4 := divIntLo_le (a := mulLo (mulLo t t) (mulLo t t)) (d := 120) (by decide)
  have d6 := divIntHi_ge (a := mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi t t)) (d := 5040) (by decide)
  have d8 := divIntLo_le (a := mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo (mulLo t t) (mulLo t t))) (d := 362880) (by decide)
  have d10 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (mulHi t t)) (d := 39916800) (by decide)
  push_cast at d2 d4 d6 d8 d10
  have hsinc : 1 - fpR t ^ 2 / 6 + fpR t ^ 4 / 120 - fpR t ^ 6 / 5040 +
      fpR t ^ 8 / 362880 - fpR t ^ 10 / 39916800 ≤
      if fpR t = 0 then 1 else Real.sin (fpR t) / fpR t := by
    by_cases ht0 : fpR t = 0
    · simp [ht0]
    · rw [if_neg ht0]
      have hpos : 0 < fpR t := lt_of_le_of_ne hx (Ne.symm ht0)
      rw [le_div_iff₀ hpos]
      have hsin := sin_ge_t11 hx
      linarith
  have p2 : fpR t ^ 2 = fpR t * fpR t := by ring
  have p4 : fpR t ^ 4 = (fpR t * fpR t) * (fpR t * fpR t) := by ring
  have p6 : fpR t ^ 6 = ((fpR t * fpR t) * (fpR t * fpR t)) * (fpR t * fpR t) := by ring
  have p8 : fpR t ^ 8 = ((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t)) := by ring
  have p10 : fpR t ^ 10 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * (fpR t * fpR t) := by ring
  linarith [h2H.2, h4L.2, h6H.2, h8L.2, h10H.2]

lemma sincPolyHi_ge {t : ℤ} (ht : 0 ≤ t) :
    (if fpR t = 0 then 1 else Real.sin (fpR t) / fpR t) ≤ fpR (sincPolyHi t) := by
  have hx : 0 ≤ fpR t := fpR_nonneg ht
  have h2L := mulLo_pow_bounds ht ht le_rfl le_rfl
  have h2H := mulHi_pow_bounds hx hx le_rfl le_rfl
  have h4L := mulLo_pow_bounds h2L.1 h2L.1 h2L.2 h2L.2
  have h4H := mulHi_pow_bounds h2H.1 h2H.1 h2H.2 h2H.2
  have h6L := mulLo_pow_bounds h4L.1 h2L.1 h4L.2 h2L.2
  have h8L := mulLo_pow_bounds h4L.1 h4L.1 h4L.2 h4L.2
  have h8H := mulHi_pow_bounds h4H.1 h4H.1 h4H.2 h4H.2
  have h10L := mulLo_pow_bounds h8L.1 h2L.1 h8L.2 h2L.2
  have h12H := mulHi_pow_bounds h8H.1 h4H.1 h8H.2 h4H.2
  unfold sincPolyHi
  simp only [fpR_add, fpR_sub, fpR_scale]
  have d2 := divIntLo_le (a := mulLo t t) (d := 6) (by decide)
  have d4 := divIntHi_ge (a := mulHi (mulHi t t) (mulHi t t)) (d := 120) (by decide)
  have d6 := divIntLo_le (a := mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo t t)) (d := 5040) (by decide)
  have d8 := divIntHi_ge (a := mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (d := 362880) (by decide)
  have d10 := divIntLo_le (a := mulLo (mulLo (mulLo (mulLo t t) (mulLo t t)) (mulLo (mulLo t t) (mulLo t t))) (mulLo t t)) (d := 39916800) (by decide)
  have d12 := divIntHi_ge (a := mulHi (mulHi (mulHi (mulHi t t) (mulHi t t)) (mulHi (mulHi t t) (mulHi t t))) (mulHi (mulHi t t) (mulHi t t))) (d := 6227020800) (by decide)
  push_cast at d2 d4 d6 d8 d10 d12
  have hsinc : (if fpR t = 0 then 1 else Real.sin (fpR t) / fpR t) ≤
      1 - fpR t ^ 2 / 6 + fpR t ^ 4 / 120 - fpR t ^ 6 / 5040 +
      fpR t ^ 8 / 362880 - fpR t ^ 10 / 39916800 + fpR t ^ 12 / 6227020800 := by
    by_cases ht0 : fpR t = 0
    · simp [ht0]
    · rw [if_neg ht0]
      have hpos : 0 < fpR t := lt_of_le_of_ne hx (Ne.symm ht0)
      rw [div_le_iff₀ hpos]
      have hsin := sin_le_t13 hx
      linarith
  have p2 : fpR t ^ 2 = fpR t * fpR t := by ring
  have p4 : fpR t ^ 4 = (fpR t * fpR t) * (fpR t * fpR t) := by ring
  have p6 : fpR t ^ 6 = ((fpR t * fpR t) * (fpR t * fpR t)) * (fpR t * fpR t) := by ring
  have p8 : fpR t ^ 8 = ((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t)) := by ring
  have p10 : fpR t ^ 10 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * (fpR t * fpR t) := by ring
  have p12 : fpR t ^ 12 = (((fpR t * fpR t) * (fpR t * fpR t)) * ((fpR t * fpR t) * (fpR t * fpR t))) * ((fpR t * fpR t) * (fpR t * fpR t)) := by ring
  linarith [h2L.2, h4H.2, h6L.2, h8H.2, h10L.2, h12H.2]

/-! ### Period-reduced enclosures for `cos(π m)` and `|sincPi(v)|` and the 6-row checker -/

def piLo : ℤ := 3141592000000
def piHi : ℤ := 3141593000000

lemma piLo_lt_pi : fpR piLo < Real.pi := by
  unfold fpR piLo FP_S
  have := Real.pi_gt_d6
  linarith

lemma pi_lt_piHi : Real.pi < fpR piHi := by
  unfold fpR piHi FP_S
  have := Real.pi_lt_d6
  linarith

/-- Enclosure `(lo, hi)` of `cos(π * fpR mS)`. -/
def cosPiEnc (mS : ℤ) : ℤ × ℤ :=
  let k := (mS + FP_S / 2) / FP_S
  let rS := |(mS - k * FP_S)|
  let tLo := mulLo piLo rS
  let tHi := mulHi piHi rS
  let err := tHi - tLo
  let cLo := cosPolyLo tLo - err
  let cHi := cosPolyHi tLo + err
  if k % 2 = 0 then (cLo, cHi) else (-cHi, -cLo)

/-- Nonnegative enclosure `(lo, hi)` of `|sincPi(fpR vS)|`. -/
def sincPiAbsEnc (vS : ℤ) : ℤ × ℤ :=
  let avS := |vS|
  if avS ≤ FP_S / 2 then
    let tLo := mulLo piLo avS
    let tHi := mulHi piHi avS
    let err := tHi - tLo
    (max 0 (sincPolyLo tLo - err), sincPolyHi tLo + err)
  else
    let k := (avS + FP_S / 2) / FP_S
    let rS := |(avS - k * FP_S)|
    let tLo := mulLo piLo rS
    let tHi := mulHi piHi rS
    let err := tHi - tLo
    let sLo := max 0 (sinPolyLo tLo - err)
    let sHi := sinPolyHi tLo + err
    (divLo sLo (mulHi piHi avS), divHi sHi (mulLo piLo avS))

/-- Row parameters `(α_100, β_100, γ_100, sqrtBetaHi)` for the 6 rows of Section 6.2–6.3:
`α = α_100 / 100`, `β = β_100 / 100`, `γ = γ_100 / 100`, `√β ≤ sqrtBetaHi / 10¹²`. -/
def rowParams : Fin 6 → ℤ × ℤ × ℤ × ℤ
  | 0 => (65, 65, 100, 806225774830)
  | 1 => (65, 80,  80, 894427191000)
  | 2 => (80, 95,  48, 974679434481)
  | 3 => (95, 110, 24, 1048808848171)
  | 4 => (110, 120, 14, 1095445115011)
  | 5 => (120, 130, 9, 1140175425100)

/-- Exact grid check on interval `i` for row `row`:
- row 0 (`a ≤ 0.65`): `N = 512` intervals on `[0, 4]` (`step = 1/128`), checking `2 G < U` and `E < G`
- rows 1..5 (`0.65 ≤ a ≤ 1.3`): `N = 256` intervals on `[0, 4]` (`step = 1/64`), checking (12). -/
def checkRowInterval (row : Fin 6) (i : ℕ) : Bool :=
  let (α100, β100, γ100, sqB) := rowParams row
  let αS : ℤ := α100 * 10000000000
  let βS : ℤ := β100 * 10000000000
  let γS : ℤ := γ100 * 10000000000
  let step : ℤ := if row = 0 then 7812500000 else 15625000000
  let half : ℤ := if row = 0 then 3906250000 else 7812500000
  let radP1 : ℤ := if row = 0 then 3067965000 else 6135925000
  let radP2 : ℤ := if row = 0 then 1533985000 else 3067965000
  let lS : ℤ := (i : ℤ) * step
  let rS : ℤ := ((i : ℤ) + 1) * step
  let mS : ℤ := lS + half
  -- Enclose P(u) via π |sincPi((u-1)/2)| / (2 (1 + u))
  let (p1M_lo, p1M_hi) := sincPiAbsEnc ((mS - FP_S) / 2)
  let p1Lo := max 0 (p1M_lo - radP1)
  let p1Hi := p1M_hi + radP1
  let q1Lo := divLo (mulLo piLo p1Lo) (2 * (FP_S + rS))
  let q1Hi := divHi (mulHi piHi p1Hi) (2 * (FP_S + lS))
  let P1Lo := mulLo q1Lo q1Lo
  let P1Hi := mulHi q1Hi q1Hi
  -- Enclose P(u/2) via π |sincPi((u/2 - 1)/2)| / (2 (1 + u/2))
  let (p2M_lo, p2M_hi) := sincPiAbsEnc ((mS / 2 - FP_S) / 2)
  let p2Lo := max 0 (p2M_lo - radP2)
  let p2Hi := p2M_hi + radP2
  let q2Lo := divLo (mulLo piLo p2Lo) (2 * (FP_S + rS / 2))
  let q2Hi := divHi (mulHi piHi p2Hi) (2 * (FP_S + lS / 2))
  let P2Lo := mulLo q2Lo q2Lo
  let P2Hi := mulHi q2Hi q2Hi
  -- Enclose G(u) = γ (P(u) + P(u/2)/50)
  let mixLo := P1Lo + divIntLo P2Lo 50
  let mixHi := P1Hi + divIntHi P2Hi 50
  let gLo := mulLo γS mixLo
  let gHi := mulHi γS mixHi
  -- Lower bound U = U_β(r) and upper bound E = exp(-α l²)
  let β32Hi := mulHi βS sqB
  let r2H := mulHi rS rS
  let l2L := mulLo lS lS
  let β2H := mulHi βS βS
  let denomU_inner : ℤ := 2465000000000 - (3 * βS) / 2
  let uArg1Hi := divHi (mulHi β2H r2H) denomU_inner
  let branch1Lo := divLo FP_S (FP_S + uArg1Hi)
  let uArg2Hi := divHi (4 * mulHi β2H r2H) 9860000000000
  let branch2Lo := expNegLo uArg2Hi
  let uMaxLo := max branch1Lo branch2Lo
  let uDenHi := mulHi β32Hi r2H
  let ULo := divLo (mulLo 2340000000000 uMaxLo) uDenHi
  let EHi := expNegHi (mulLo αS l2L)
  let cond1 : Bool := decide (2 * gHi < ULo)
  if row = 0 then
    cond1 && decide (EHi < gLo)
  else
    let (cM_lo, cM_hi) := cosPiEnc mS
    let radCos : ℤ := 24543700000 -- > π / 128
    let cLo := cM_lo - radCos
    let cHi := cM_hi + radCos
    let (sM_lo, _) := sincPiAbsEnc mS
    let radSinc : ℤ := 12271850000 -- > π / 256
    let sLo := max 0 (sM_lo - radSinc)
    let denomV_inner : ℤ := 9860000000000 - (3 * βS) / 2
    let vArgHi := divHi (mulHi β2H r2H) denomV_inner
    let vDenHi := mulHi β32Hi (FP_S + vArgHi)
    let VLo := divLo 5500000000000 vDenHi
    let sin2Lo := divIntLo (max 0 (FP_S - cHi)) 2
    let cosTermLo :=
      if 0 ≤ cLo then mulLo cLo gLo
      else -mulHi (-cLo) gHi
    let lhsLo := mulLo VLo (mulLo sLo sLo) + mulLo ULo sin2Lo + cosTermLo
    cond1 && decide (EHi < lhsLo)

/-- Check a dyadic block `[start, start + 2^k)` of intervals via balanced binary tree (depth `k`). -/
def checkRowPow2 (row : Fin 6) (start : ℕ) : ℕ → Bool
  | 0 => checkRowInterval row start
  | k + 1 => checkRowPow2 row start k && checkRowPow2 row (start + 2 ^ k) k

lemma checkRowPow2_sound {row : Fin 6} {start k : ℕ}
    (h : checkRowPow2 row start k = true) {i : ℕ} (hi1 : start ≤ i) (hi2 : i < start + 2 ^ k) :
    checkRowInterval row i = true := by
  induction k generalizing start with
  | zero =>
    have : i = start := by omega
    subst this; exact h
  | succ k ih =>
    simp only [checkRowPow2, Bool.and_eq_true] at h
    by_cases hlt : i < start + 2 ^ k
    · exact ih h.1 hi1 hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi2; omega)

-- 28 sharded `decide` theorems of size 64 (`2^6`) each:
-- Row 0 (`N = 512`): 8 shards × 64
theorem cert_row0_0 : checkRowPow2 0 0 6 = true := by decide
theorem cert_row0_1 : checkRowPow2 0 64 6 = true := by decide
theorem cert_row0_2 : checkRowPow2 0 128 6 = true := by decide
theorem cert_row0_3 : checkRowPow2 0 192 6 = true := by decide
theorem cert_row0_4 : checkRowPow2 0 256 6 = true := by decide
theorem cert_row0_5 : checkRowPow2 0 320 6 = true := by decide
theorem cert_row0_6 : checkRowPow2 0 384 6 = true := by decide
theorem cert_row0_7 : checkRowPow2 0 448 6 = true := by decide

-- Rows 1..5 (`N = 256`): 4 shards × 64 each
theorem cert_row1_0 : checkRowPow2 1 0 6 = true := by decide
theorem cert_row1_1 : checkRowPow2 1 64 6 = true := by decide
theorem cert_row1_2 : checkRowPow2 1 128 6 = true := by decide
theorem cert_row1_3 : checkRowPow2 1 192 6 = true := by decide

theorem cert_row2_0 : checkRowPow2 2 0 6 = true := by decide
theorem cert_row2_1 : checkRowPow2 2 64 6 = true := by decide
theorem cert_row2_2 : checkRowPow2 2 128 6 = true := by decide
theorem cert_row2_3 : checkRowPow2 2 192 6 = true := by decide

theorem cert_row3_0 : checkRowPow2 3 0 6 = true := by decide
theorem cert_row3_1 : checkRowPow2 3 64 6 = true := by decide
theorem cert_row3_2 : checkRowPow2 3 128 6 = true := by decide
theorem cert_row3_3 : checkRowPow2 3 192 6 = true := by decide

theorem cert_row4_0 : checkRowPow2 4 0 6 = true := by decide
theorem cert_row4_1 : checkRowPow2 4 64 6 = true := by decide
theorem cert_row4_2 : checkRowPow2 4 128 6 = true := by decide
theorem cert_row4_3 : checkRowPow2 4 192 6 = true := by decide

theorem cert_row5_0 : checkRowPow2 5 0 6 = true := by decide
theorem cert_row5_1 : checkRowPow2 5 64 6 = true := by decide
theorem cert_row5_2 : checkRowPow2 5 128 6 = true := by decide
theorem cert_row5_3 : checkRowPow2 5 192 6 = true := by decide

theorem cert_row0_true {i : ℕ} (hi : i < 512) : checkRowInterval 0 i = true := by
  by_cases h0 : i < 64
  · exact checkRowPow2_sound cert_row0_0 (by omega) h0
  · by_cases h1 : i < 128
    · exact checkRowPow2_sound cert_row0_1 (by omega) h1
    · by_cases h2 : i < 192
      · exact checkRowPow2_sound cert_row0_2 (by omega) h2
      · by_cases h3 : i < 256
        · exact checkRowPow2_sound cert_row0_3 (by omega) h3
        · by_cases h4 : i < 320
          · exact checkRowPow2_sound cert_row0_4 (by omega) h4
          · by_cases h5 : i < 384
            · exact checkRowPow2_sound cert_row0_5 (by omega) h5
            · by_cases h6 : i < 448
              · exact checkRowPow2_sound cert_row0_6 (by omega) h6
              · exact checkRowPow2_sound cert_row0_7 (by omega) hi

theorem cert_other_rows_true (row : Fin 6) (hrow : row ≠ 0) {i : ℕ} (hi : i < 256) :
    checkRowInterval row i = true := by
  fin_cases row
  · exact absurd rfl hrow
  · by_cases h0 : i < 64
    · exact checkRowPow2_sound cert_row1_0 (by omega) h0
    · by_cases h1 : i < 128
      · exact checkRowPow2_sound cert_row1_1 (by omega) h1
      · by_cases h2 : i < 192
        · exact checkRowPow2_sound cert_row1_2 (by omega) h2
        · exact checkRowPow2_sound cert_row1_3 (by omega) hi
  · by_cases h0 : i < 64
    · exact checkRowPow2_sound cert_row2_0 (by omega) h0
    · by_cases h1 : i < 128
      · exact checkRowPow2_sound cert_row2_1 (by omega) h1
      · by_cases h2 : i < 192
        · exact checkRowPow2_sound cert_row2_2 (by omega) h2
        · exact checkRowPow2_sound cert_row2_3 (by omega) hi
  · by_cases h0 : i < 64
    · exact checkRowPow2_sound cert_row3_0 (by omega) h0
    · by_cases h1 : i < 128
      · exact checkRowPow2_sound cert_row3_1 (by omega) h1
      · by_cases h2 : i < 192
        · exact checkRowPow2_sound cert_row3_2 (by omega) h2
        · exact checkRowPow2_sound cert_row3_3 (by omega) hi
  · by_cases h0 : i < 64
    · exact checkRowPow2_sound cert_row4_0 (by omega) h0
    · by_cases h1 : i < 128
      · exact checkRowPow2_sound cert_row4_1 (by omega) h1
      · by_cases h2 : i < 192
        · exact checkRowPow2_sound cert_row4_2 (by omega) h2
        · exact checkRowPow2_sound cert_row4_3 (by omega) hi
  · by_cases h0 : i < 64
    · exact checkRowPow2_sound cert_row5_0 (by omega) h0
    · by_cases h1 : i < 128
      · exact checkRowPow2_sound cert_row5_1 (by omega) h1
      · by_cases h2 : i < 192
        · exact checkRowPow2_sound cert_row5_2 (by omega) h2
        · exact checkRowPow2_sound cert_row5_3 (by omega) hi

end D4LayerOptimality

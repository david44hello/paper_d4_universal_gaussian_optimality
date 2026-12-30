-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.RingTheory.Polynomial.Chebyshev

@[expose] public section

/-!
# Integer Bernstein certificates for §IV.2

Indices start at zero. Input coefficients are in ascending order of degree.

* `positive` and `positive₂` implement the scaled transform criterion.
* `Paper.shell_eq_signed` identifies the Chebyshev sum on the signed box.
* `Paper.entries_pos` is the kernel-checked sign test for each row.
* `Paper.R240_gt` gives the strict margin for formula (R).
  `Paper.certificate_pos` also covers the removable singularities.
-/

namespace Torus.Bernstein

open Finset Polynomial
open scoped unitInterval

/-- The entry in row `i`, column `k` of the paper's scaled transform.
The two binomial factors vanish outside the effective summation limits. -/
def entry (d : ℕ) (a b c : ℤ) (i k : ℕ) : ℤ :=
  (k.factorial : ℤ) * (d-k).factorial * c^(d-k) *
    ∑ j ∈ range (k+1), (i.choose j : ℤ) * (d-i).choose (k-j) * b^j * a^(k-j)

/-- Coefficients multiplied by `d! c^d` on the interval `[a/c,b/c]`. -/
def transform (d : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℤ) (i : Fin (d+1)) : ℤ :=
  ∑ k, p k * entry d a b c i k

private theorem coeff_binom (x : ℝ) (n k : ℕ) :
    ((C x * X + 1)^n).coeff k = (n.choose k : ℝ) * x^k := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, one_pow, mul_one, mul_pow, ← C_eq_natCast, ← C_pow,
    coeff_mul_C, coeff_C_mul]
  rw [sum_eq_single k, coeff_X_pow_self]
  · ring
  · intro j _ hj
    simp [coeff_X_pow, hj.symm]
  · simp only [mem_range, not_lt, Nat.succ_le_iff]
    intro h
    simp [Nat.choose_eq_zero_of_lt h]

private theorem moment (d k : ℕ) (a b : ℝ) (u : I) :
    (∑ i : Fin (d+1), bernstein d i u *
      (∑ j ∈ range (k+1), ((i : ℕ).choose j : ℝ) *
        (d-i.val).choose (k-j) * b^j * a^(k-j))) =
      (d.choose k : ℝ) * (b * u.val + a * (1-u.val))^k := by
  have h : C (b * u.val + a * (1-u.val)) * X + 1 =
      C u.val * (C b * X + 1) + C (1-u.val) * (C a * X + 1) := by
    simp only [map_add, map_sub, map_mul, map_one]
    ring
  rw [← coeff_binom, h, add_pow, ← lcoeff_apply, map_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  simp only [lcoeff_apply, mul_pow, ← C_pow, ← C_eq_natCast, coeff_mul_C, bernstein_apply]
  rw [mul_mul_mul_comm, ← C_mul, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_binom]
  conv_rhs => rw [mul_comm, ← mul_assoc]
  congr 1
  · ring
  · refine sum_congr rfl fun j _ => ?_
    ring

/-- The exact moment identity, including endpoint evaluations and degree zero. -/
theorem entry_identity (d : ℕ) (a b c : ℤ) (k : Fin (d+1)) (x : ℝ) (u : I)
    (hx : (c : ℝ) * x = b * u.val + a * (1-u.val)) :
    (∑ i : Fin (d+1), bernstein d i u * (entry d a b c i k : ℝ)) =
      (d.factorial : ℝ) * (c : ℝ)^d * x^k.val := by
  unfold entry
  push_cast
  simp_rw [mul_left_comm (bernstein d _ u)]
  rw [← mul_sum, moment, ← hx, mul_pow]
  have hf : (d.choose k.val : ℝ) * k.val.factorial * (d-k.val).factorial = d.factorial :=
    by exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ k.isLt)
  rw [← hf]
  conv_rhs => arg 1; arg 2; rw [← Nat.sub_add_cancel (Nat.le_of_lt_succ k.isLt), pow_add]
  ring

/-- A form with real coefficients, so that one variable can be evaluated first. -/
theorem identity_real (d : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℝ) (x : ℝ) (u : I)
    (hx : (c : ℝ) * x = b * u.val + a * (1-u.val)) :
    (∑ i : Fin (d+1), bernstein d i u * (∑ k, p k * (entry d a b c i k : ℝ))) =
      (d.factorial : ℝ) * (c : ℝ)^d * (∑ k, p k * x^k.val) := by
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp_rw [mul_left_comm (bernstein d _ u) (p k)]
  rw [← mul_sum, entry_identity d a b c k x u hx]
  ring

theorem identity (d : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℤ) (x : ℝ) (u : I)
    (hx : (c : ℝ) * x = b * u.val + a * (1-u.val)) :
    (∑ i : Fin (d+1), bernstein d i u * (transform d a b c p i : ℝ)) =
      (d.factorial : ℝ) * (c : ℝ)^d * (∑ k, (p k : ℝ) * x^k.val) := by
  unfold transform
  push_cast
  exact identity_real d a b c (fun k => p k) x u hx

theorem positive_real {d : ℕ} {a b c : ℤ} {p : Fin (d+1) → ℝ} {x : ℝ}
    (hc : 0 < c) (hab : a < b)
    (hx : x ∈ Set.Icc ((a : ℝ) / c) ((b : ℝ) / c))
    (hp : ∀ i : Fin (d+1), 0 < ∑ k, p k * (entry d a b c i k : ℝ)) :
    0 < ∑ k, p k * x^k.val := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hba : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hab)
  let u : I := ⟨(c*x-a)/(b-a), by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (by
        rw [mul_comm]; exact (div_le_iff₀ hc').mp hx.1)) hba.le
    · rw [div_le_one hba, sub_le_sub_iff_right, mul_comm]
      exact (le_div_iff₀ hc').mp hx.2⟩
  have hu : (c : ℝ) * x = b * u.val + a * (1-u.val) := by
    dsimp [u]
    field_simp
    ring
  apply pos_of_mul_pos_right _ (show 0 ≤ (d.factorial : ℝ) * (c : ℝ)^d by positivity)
  rw [← identity_real d a b c p x u hu]
  obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero ((bernstein.probability d u).trans_ne one_ne_zero)
  exact sum_pos' (fun j _ => mul_nonneg bernstein_nonneg (hp j).le)
    ⟨i, hi, mul_pos (lt_of_le_of_ne bernstein_nonneg (Ne.symm hn)) (hp i)⟩

/-- Positivity on the entire closed rational interval. -/
theorem positive {d : ℕ} {a b c : ℤ} {p : Fin (d+1) → ℤ} {x : ℝ}
    (hc : 0 < c) (hab : a < b)
    (hx : x ∈ Set.Icc ((a : ℝ) / c) ((b : ℝ) / c))
    (hp : ∀ i, 0 < transform d a b c p i) :
    0 < ∑ k, (p k : ℝ) * x^k.val := by
  apply positive_real (p := fun k => p k) hc hab hx
  intro i
  exact_mod_cast hp i

/-- First transform in `z`, then in `t`. -/
def transform₂ (dt dz : ℕ) (at₀ bt ct az bz cz : ℤ)
    (p : Fin (dt+1) → Fin (dz+1) → ℤ) (i : Fin (dt+1)) (j : Fin (dz+1)) : ℤ :=
  transform dt at₀ bt ct (fun k => transform dz az bz cz (p k) j) i

/-- Tensor product certificate. No open-interval condition on either coordinate. -/
theorem positive₂ {dt dz : ℕ} {at₀ bt ct az bz cz : ℤ}
    {p : Fin (dt+1) → Fin (dz+1) → ℤ} {t z : ℝ}
    (hct : 0 < ct) (htb : at₀ < bt) (hcz : 0 < cz) (hzb : az < bz)
    (ht : t ∈ Set.Icc ((at₀ : ℝ) / ct) ((bt : ℝ) / ct))
    (hz : z ∈ Set.Icc ((az : ℝ) / cz) ((bz : ℝ) / cz))
    (hp : ∀ i j, 0 < transform₂ dt dz at₀ bt ct az bz cz p i j) :
    0 < ∑ k, (∑ l, (p k l : ℝ) * z^l.val) * t^k.val := by
  rw [show (∑ k, (∑ l, (p k l : ℝ) * z^l.val) * t^k.val) =
      ∑ l, (∑ k, (p k l : ℝ) * t^k.val) * z^l.val by
    simp_rw [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => mul_right_comm ..]
  apply positive_real (p := fun l => ∑ k, (p k l : ℝ) * t^k.val) hcz hzb hz
  intro j
  have h := positive (p := fun k => transform dz az bz cz (p k) j)
    hct htb ht (fun i => hp i j)
  unfold transform at h
  push_cast at h
  simp_rw [sum_mul] at h ⊢
  rw [sum_comm]
  exact h.trans_eq (sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_right_comm ..)

/-! ## Clearing the binomial weights

The coefficient of `X^i` in the following polynomial is the paper's scaled
entry times `choose d i / d!`. This representation uses smaller integers
and allows a whole row of coefficients to be checked at one argument.
-/

/-- Homogeneous substitution with the second variable set to one. -/
noncomputable def imagePoly (d : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℤ) : ℤ[X] :=
  ∑ k, C (p k) * (C b * X + C a)^k.val * (C c * X + C c)^(d-k.val)

private theorem binom_shuffle {d i k j : ℕ} (hi : i ≤ d) (hk : k ≤ d)
    (hji : j ≤ i) (hjk : j ≤ k) :
    d.choose k * k.choose j * (d-k).choose (i-j) =
      d.choose i * i.choose j * (d-i).choose (k-j) := by
  rw [Nat.choose_mul hjk, Nat.choose_mul hji, mul_assoc, mul_assoc]
  congr 1
  have ht : i-j ≤ d-j := by omega
  have hs : k-j ≤ d-j := by omega
  rw [← Nat.choose_symm hs, ← Nat.choose_symm ht,
    show d-j-(k-j) = d-k by omega, show d-j-(i-j) = d-i by omega]
  by_cases h : i-j ≤ d-k
  · rw [Nat.choose_mul h, show d-j-(i-j) = d-i by omega,
      show d-k-(i-j) = d-i-(k-j) by omega, Nat.choose_symm (show k-j ≤ d-i by omega),
      ← show d-j-(i-j) = d-i by omega, Nat.choose_symm ht]
  · rw [Nat.choose_eq_zero_of_lt (show d-k < i-j by omega),
      Nat.choose_eq_zero_of_lt (show d-i < k-j by omega), mul_zero, mul_zero]

private theorem coeff_affine (a b : ℤ) (n k : ℕ) :
    ((C b * X + C a)^n).coeff k = (n.choose k : ℤ) * b^k * a^(n-k) := by
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, mul_pow, ← C_eq_natCast, ← C_pow, coeff_mul_C, coeff_C_mul]
  rw [sum_eq_single k, coeff_X_pow_self]
  · ring
  · intro j _ hj
    simp [coeff_X_pow, hj.symm]
  · simp only [mem_range, not_lt, Nat.succ_le_iff]
    intro h
    simp [Nat.choose_eq_zero_of_lt h]

/-- Exact conversion between the two integer normalizations. -/
theorem coeff_identity (d : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℤ) (i : Fin (d+1)) :
    (d.factorial : ℤ) * (imagePoly d a b c p).coeff i =
      (d.choose i : ℤ) * transform d a b c p i := by
  unfold imagePoly transform
  rw [← lcoeff_apply, map_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [lcoeff_apply, mul_assoc, coeff_C_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, entry]
  simp only [coeff_affine, mul_sum]
  have hi := Nat.le_of_lt_succ i.isLt
  have hk := Nat.le_of_lt_succ k.isLt
  apply sum_congr_of_eq_on_inter
  · intro j _ h
    simp [Nat.choose_eq_zero_of_lt (show k.val < j by simp at h; omega)]
  · intro j _ h
    simp [Nat.choose_eq_zero_of_lt (show i.val < j by simp at h; omega)]
  · intro j hji hjk
    have hu := Nat.le_of_lt_succ (mem_range.mp hji)
    have hv := Nat.le_of_lt_succ (mem_range.mp hjk)
    by_cases h : i.val-j ≤ d-k.val
    · have hs : (d.choose k.val : ℤ) * k.val.choose j * (d-k.val).choose (i.val-j) =
          (d.choose i.val : ℤ) * i.val.choose j * (d-i.val).choose (k.val-j) :=
        by exact_mod_cast binom_shuffle hi hk hu hv
      rw [← Nat.choose_mul_factorial_mul_factorial hk, Nat.cast_mul, Nat.cast_mul]
      have hc : c ^ (i.val-j) * c ^ (d-k.val-(i.val-j)) = c ^ (d-k.val) :=
        by rw [← pow_add, Nat.add_sub_of_le h]
      conv_rhs => rw [← hc]
      linear_combination (p k * (k.val.factorial : ℤ) * (d-k.val).factorial *
        b^j * a^(k.val-j) * c^(i.val-j) * c^(d-k.val-(i.val-j))) * hs
    · rw [Nat.choose_eq_zero_of_lt (show d-k.val < i.val-j by omega),
        Nat.choose_eq_zero_of_lt (show d-i.val < k.val-j by omega)]
      simp

private theorem degree_affine (a b : ℤ) (n : ℕ) :
    ((C b * X + C a)^n).natDegree ≤ n := by
  refine natDegree_pow_le.trans ?_
  have h : (C b * X + C a).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simpa using natDegree_C_mul_le b X
    · simp
  simpa using Nat.mul_le_mul_left n h

theorem degree_imagePoly (d : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℤ) :
    (imagePoly d a b c p).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun k _ => natDegree_mul_le.trans ?_
  exact (add_le_add ((natDegree_C_mul_le _ _).trans (degree_affine a b _))
    (degree_affine c c _)).trans (Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)).le

private theorem bound_mul_pow {P : ℤ[X]} {M a b A : ℤ}
    (h : ∀ i, |P.coeff i| ≤ M) (hab : |a| + |b| ≤ A) (n i : ℕ) :
    |(P * (C b * X + C a)^n).coeff i| ≤ M * A^n := by
  have hM := (abs_nonneg _).trans (h 0)
  have hA := (add_nonneg (abs_nonneg a) (abs_nonneg b)).trans hab
  induction n generalizing i with
  | zero => simpa using h i
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, mul_add, ← mul_assoc, coeff_add]
    refine (abs_add_le _ _).trans ?_
    rw [pow_succ, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ M*A^n))
    rw [mul_add, add_comm, coeff_mul_C, abs_mul]
    refine add_le_add (mul_le_mul_of_nonneg_right (ih i) (abs_nonneg a)) ?_
    cases i with
    | zero => rw [coeff_mul_X_zero, abs_zero]; positivity
    | succ i =>
      rw [coeff_mul_X, coeff_mul_C, abs_mul]
      exact mul_le_mul_of_nonneg_right (ih i) (abs_nonneg b)

/-- An a priori digit bound. No assumption on cancellation. -/
theorem coeff_bound {d : ℕ} {a b c A M : ℤ} {p : Fin (d+1) → ℤ}
    (hp : ∀ k, |p k| ≤ M) (hab : |a| + |b| ≤ A) (hc : |c| + |c| ≤ A) (i : ℕ) :
    |(imagePoly d a b c p).coeff i| ≤ (d+1 : ℤ) * (M * A^d) := by
  unfold imagePoly
  rw [← lcoeff_apply, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => M * A^d) ?_).trans ?_
  · intro k _
    have hC : ∀ j, |(C (p k)).coeff j| ≤ M := by
      intro j
      rw [coeff_C]
      split
      · exact hp k
      · rw [abs_zero]
        exact (abs_nonneg _).trans (hp k)
    rw [lcoeff_apply]
    refine (bound_mul_pow (bound_mul_pow hC hab k.val) hc (d-k.val) i).trans ?_
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)]
  · simp

/-- Pack digits in ascending order. -/
def pack (B : ℤ) (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, f i * B^i

private theorem pack_succ (B : ℤ) (f : ℕ → ℤ) (n : ℕ) :
    pack B f (n+1) = f 0 + B * pack B (fun j => f (j+1)) n := by
  rw [pack, sum_range_succ', pow_zero, mul_one, add_comm, pack, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

/-- Digit extraction for an unsigned vector with an explicit range proof. -/
theorem pack_digit {B : ℤ} (hB : 0 < B) {n i : ℕ} (hi : i < n)
    {f : ℕ → ℤ} (h : ∀ j < n, 0 ≤ f j ∧ f j < B) :
    (pack B f n / B^i) % B = f i := by
  induction i generalizing f n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_zero, Int.ediv_one, pack_succ, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (h 0 hi).1 (h 0 hi).2
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [pow_succ', ← Int.ediv_ediv_of_nonneg hB.le, pack_succ, Int.add_mul_ediv_left _ _ hB.ne',
        Int.ediv_eq_zero_of_lt (h 0 (by omega)).1 (h 0 (by omega)).2, zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi) (fun j hj => h (j+1) (by omega))

/-- Width `w+1` leaves room for a sign bit. -/
def base (w : ℕ) : ℤ := (2 : ℤ)^(w+1)

/-- A vector of `n` ones in radix `base w`. -/
def ones (w n : ℕ) : ℤ := (base w ^ n - 1) / (base w - 1)

/-- Extract a digit of a nonnegative packed value. -/
def digit (w : ℕ) (v : ℤ) (i : ℕ) : ℕ :=
  (v.toNat >>> ((w+1)*i)) &&& (2^(w+1)-1)

/-- Extract the signed digit after biasing *every* slot by half a radix. -/
def readSigned (w n : ℕ) (v : ℤ) (i : ℕ) : ℤ :=
  (digit w (v + 2^w * ones w n) i : ℤ) - 2^w

theorem readSigned_bound (w n : ℕ) (v : ℤ) (i : ℕ) : |readSigned w n v i| ≤ 2^w := by
  have h : (digit w (v + 2^w * ones w n) i : ℤ) < 2^(w+1) := by
    rw [digit, Nat.and_two_pow_sub_one_eq_mod]
    exact_mod_cast Nat.mod_lt _ (show (0:ℕ) < 2^(w+1) by positivity)
  rw [pow_succ] at h
  unfold readSigned
  rw [abs_le]
  omega

theorem base_gt (w : ℕ) : 1 < base w := by
  exact one_lt_pow₀ (by decide : (1 : ℤ) < 2) (by omega : w+1 ≠ 0)

theorem ones_eq (w n : ℕ) : ones w n = ∑ i ∈ range n, base w ^ i := by
  rw [ones, ← geom_sum_mul, Int.mul_ediv_cancel _ (sub_ne_zero.mpr (base_gt w).ne')]

theorem digit_pack {w n i : ℕ} {f : ℕ → ℤ} (hi : i < n)
    (h : ∀ j < n, 0 ≤ f j ∧ f j < base w) :
    (digit w (pack (base w) f n) i : ℤ) = f i := by
  have hB : 0 < base w := lt_trans zero_lt_one (base_gt w)
  have hv : 0 ≤ pack (base w) f n :=
    sum_nonneg fun j hj => mul_nonneg (h j (mem_range.mp hj)).1 (pow_nonneg hB.le _)
  rw [digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv,
    Int.toNat_of_nonneg hv, Int.natCast_pow, Int.natCast_pow, pow_mul]
  exact pack_digit hB hi h

private theorem image_pack (d w : ℕ) (a b c : ℤ) (p : Fin (d+1) → ℤ) (s : ℤ) :
    (imagePoly d a b c p).eval (base w) + s * ones w (d+1) =
      pack (base w) (fun i => (imagePoly d a b c p).coeff i + s) (d+1) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (degree_imagePoly d a b c p)), ones_eq,
    mul_sum, ← sum_add_distrib, pack]
  exact sum_congr rfl fun _ _ => (add_mul ..).symm

theorem readSigned_image {d w : ℕ} {a b c : ℤ} {p : Fin (d+1) → ℤ}
    (h : ∀ i, |(imagePoly d a b c p).coeff i| < 2^w) (i : Fin (d+1)) :
    readSigned w (d+1) ((imagePoly d a b c p).eval (base w)) i =
      (imagePoly d a b c p).coeff i := by
  rw [readSigned, image_pack, digit_pack i.isLt, add_sub_cancel_right]
  intro j _
  have hj := abs_lt.mp (h j)
  rw [base, pow_succ]
  omega

/-- Bias by one *less* than half a radix, then require every high bit.
Zero fails the test. -/
def checkSigns (w n : ℕ) (v : ℤ) : Bool :=
  let mask := (2^w * ones w n).toNat
  ((v + (2^w - 1) * ones w n).toNat &&& mask) == mask

private theorem highBit (v : ℤ) (w i : ℕ) :
    (digit w v i).testBit w = v.toNat.testBit ((w+1)*i + w) := by
  simp [digit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem checkSigns_sound {d w : ℕ} {a b c : ℤ} {p : Fin (d+1) → ℤ}
    (h : ∀ i, |(imagePoly d a b c p).coeff i| < 2^w)
    (hs : checkSigns w (d+1) ((imagePoly d a b c p).eval (base w)) = true)
    (i : Fin (d+1)) : 0 < (imagePoly d a b c p).coeff i := by
  have hmask : (2^w * ones w (d+1)).toNat.testBit ((w+1)*i.val + w) = true := by
    rw [← highBit]
    have hm : digit w (2^w * ones w (d+1)) i = 2^w := by
      rw [ones_eq, mul_sum]
      have hh : ∀ j < d+1, 0 ≤ (2 : ℤ)^w ∧ (2 : ℤ)^w < base w := by
        intro j _
        rw [base, pow_succ]
        have ht : (0 : ℤ) < 2^w := by positivity
        omega
      exact_mod_cast digit_pack (f := fun _ => (2 : ℤ)^w) i.isLt hh
    simp [hm]
  simp only [checkSigns, beq_iff_eq] at hs
  have hv := congrArg (fun x : ℕ => x.testBit ((w+1)*i.val + w)) hs
  simp only [Nat.testBit_and, hmask, Bool.and_true] at hv
  rw [← highBit, image_pack] at hv
  have hr : ∀ j < d+1, 0 ≤ (imagePoly d a b c p).coeff j + (2^w - 1) ∧
      (imagePoly d a b c p).coeff j + (2^w - 1) < base w := by
    intro j _
    have hj := abs_lt.mp (h j)
    rw [base, pow_succ]
    omega
  have he := digit_pack i.isLt hr
  by_contra! hn
  have hlt : digit w (pack (base w)
      (fun j => (imagePoly d a b c p).coeff j + (2^w - 1)) (d+1)) i < 2^w := by
    zify
    omega
  rw [Nat.testBit_eq_false_of_lt hlt] at hv
  contradiction

/-! ## Kernel computation

Horner evaluation uses integer operations only. Each `packedEval` computes
a complete transformed vector. In the second pass the constant parameters
and powers are shared by all the columns.
-/

def horner (x y : ℤ) (p : ℕ → ℤ) : ℕ → ℤ
  | 0 => p 0
  | n+1 => horner x y p n * y + p (n+1) * x^(n+1)

theorem horner_eq (x y : ℤ) (p : ℕ → ℤ) (n : ℕ) :
    horner x y p n = ∑ i ∈ range (n+1), p i * x^i * y^(n-i) := by
  induction n with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih, sum_mul, sum_range_succ _ (n+1), Nat.sub_self, pow_zero, mul_one]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Nat.succ_sub (Nat.le_of_lt_succ (mem_range.mp hi)), pow_succ, mul_assoc]

/-- Split the homogeneous polynomial into two consecutive blocks before
multiplying by powers of the packed bases. Intermediate values within a
block then need only the digits for that block. At depth zero finish by
ordinary Horner evaluation. -/
def blocks (x y : ℤ) (p : ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, start, n => horner x y (fun i => p (start+i)) n
  | depth+1, start, n =>
    if n = 0 then p start else
    let left := n / 2 + 1
    let right := n - left
    blocks x y p depth start (left-1) * y^(right+1) +
      blocks x y p depth (start+left) right * x^left

theorem blocks_eq (x y : ℤ) (p : ℕ → ℤ) (depth start n : ℕ) :
    blocks x y p depth start n =
      ∑ i ∈ range (n+1), p (start+i) * x^i * y^(n-i) := by
  induction depth generalizing start n with
  | zero => rw [blocks, horner_eq]
  | succ depth ih =>
    by_cases hn : n = 0
    · simp [blocks, hn]
    rw [blocks, ite_eq_right hn]
    let left := n / 2 + 1
    let right := n - left
    have hl : left ≤ n := by unfold left; omega
    have hp : 0 < left := by unfold left; omega
    change blocks x y p depth start (left-1) * y^(right+1) +
      blocks x y p depth (start+left) right * x^left = _
    rw [ih, ih, sum_mul, sum_mul, Nat.sub_add_cancel hp,
      show n+1 = left+(right+1) by unfold right; omega, sum_range_add _ left (right+1)]
    apply congrArg₂ (· + ·)
    · refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      rw [mul_assoc, ← pow_add, show left-1-i+(right+1) = n-i by unfold right; omega]
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.add_assoc, pow_add, show right-i = n-(left+i) by unfold right; omega]
      ring

def packedEval (d w : ℕ) (a b c : ℤ) (p : ℕ → ℤ) : ℤ :=
  if d < 128 then horner (b * base w + a) (c * base w + c) p d
  else blocks (b * base w + a) (c * base w + c) p 5 0 d

theorem packedEval_eq (d w : ℕ) (a b c : ℤ) (p : ℕ → ℤ) :
    packedEval d w a b c p = (imagePoly d a b c (fun k => p k)).eval (base w) := by
  have he : packedEval d w a b c p = horner (b * base w + a) (c * base w + c) p d := by
    unfold packedEval
    split
    · rfl
    · simp only [blocks_eq, horner_eq, Nat.zero_add]
  rw [he, horner_eq, ← Fin.sum_univ_eq_sum_range, imagePoly, eval_finsetSum]
  simp only [eval_mul, eval_pow, eval_add, eval_C, eval_X]

/-- A two-variable certificate, with `z` transformed first. -/
def column (dz wz : ℕ) (az bz cz : ℤ) (p : ℕ → ℕ → ℤ) (j k : ℕ) : ℤ :=
  readSigned wz (dz+1) (packedEval dz wz az bz cz (p k)) j

def checkColumn (dt dz wt wz : ℕ) (a b c az bz cz : ℤ) (p : ℕ → ℕ → ℤ) (j : ℕ) : Bool :=
  checkSigns wt (dt+1)
    (packedEval dt wt a b c (column dz wz az bz cz p j))

/-- Sufficient widths for the intermediate and final digits. -/
structure Fits (d w : ℕ) (a b c M : ℤ) : Prop where
  small : (d+1 : ℤ) * (M * max (|a| + |b|) (|c| + |c|) ^ d) < 2^w

theorem Fits.bound {d w : ℕ} {a b c M : ℤ} {p : Fin (d+1) → ℤ}
    (h : Fits d w a b c M) (hp : ∀ k, |p k| ≤ M) (i : ℕ) :
    |(imagePoly d a b c p).coeff i| < 2^w :=
  (coeff_bound hp (le_max_left ..) (le_max_right ..) i).trans_lt h.small

theorem checkColumn_sound {dt dz wt wz : ℕ} {a b c az bz cz M : ℤ} {p : ℕ → ℕ → ℤ}
    (hz : Fits dz wz az bz cz M) (ht : Fits dt wt a b c (2^wz))
    (hp : ∀ k : Fin (dt+1), ∀ l : Fin (dz+1), |p k l| ≤ M)
    (j : Fin (dz+1)) (hs : checkColumn dt dz wt wz a b c az bz cz p j = true)
    (i : Fin (dt+1)) :
    0 < transform₂ dt dz a b c az bz cz (fun k l => p k l) i j := by
  let v : Fin (dt+1) → ℤ := fun k => column dz wz az bz cz p j k
  have hv : ∀ k : Fin (dt+1), (dz.factorial : ℤ) * v k =
      (dz.choose j.val : ℤ) * transform dz az bz cz (fun l => p k l) j := by
    intro k
    dsimp only [v, column]
    rw [packedEval_eq, readSigned_image (hz.bound (hp k)), coeff_identity]
  have hm : ∀ k, |v k| ≤ 2^wz := fun k => readSigned_bound ..
  rw [checkColumn, packedEval_eq] at hs
  have hc := checkSigns_sound (ht.bound hm) hs i
  have hf : (0 : ℤ) < dt.factorial := by exact_mod_cast Nat.factorial_pos dt
  have hg : (0 : ℤ) < dz.factorial := by exact_mod_cast Nat.factorial_pos dz
  have htpos := mul_pos hf hc
  rw [coeff_identity] at htpos
  have hpos := pos_of_mul_pos_right htpos (by positivity)
  have hpos' := mul_pos hg hpos
  have he : (dz.factorial : ℤ) * transform dt a b c v i =
      (dz.choose j.val : ℤ) * transform₂ dt dz a b c az bz cz (fun k l => p k l) i j := by
    unfold transform₂ transform
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => by rw [← mul_assoc, hv, mul_assoc]; rfl
  rw [he] at hpos'
  exact pos_of_mul_pos_right hpos' (by positivity)

/-! ## The finite arrays in §IV.2

The input is generated by the Chebyshev recurrence. The reconstruction
proof below checks exact polynomial identities after clearing denominators.
-/

namespace Paper

inductive Row where
  | first | second | third

def degree : Row → ℕ
  | .first => 51
  | .second => 35
  | .third => 30

def left : Row → ℤ
  | .second => 1
  | _ => 0

/-- Twice the Chebyshev polynomial at `x/2`, with its two initial values. -/
def cheb {R : Type} [CommRing R] (x : R) : ℕ → R
  | 0 => 2
  | 1 => x
  | n+2 => x * cheb x (n+1) - cheb x n

def series (w x : ℤ) : ℕ → ℤ
  | 0 => 1
  | j+1 => series w x j + cheb x (j+1) * w^((j+1)*(j+1))

/-- Evaluate the four auxiliary factors at `w`, with each argument doubled. -/
def product (r : Row) (w z : ℤ) : ℤ :=
  let s := series w
  match r with
  | .first => s 2 21 * s (-z) 21 * s (-z) 21 * s (z*z-2) 21
  | .second => s 2 21 * s (-z) 21 * s (-z) 21 * s (-z) 21
  | .third => s 2 21 * s (-2) 21 * s z 21 * s (-z) 21

/-- The substitution `z = 2^144`. The auxiliary radix reserves 54 such
digits for each power through `w^480`. Higher powers are discarded. -/
def point : ℤ := base 143

/-- Keep only the low n digits by a bit mask. The subtraction handles
negative inputs using the nonnegative remainder convention. -/
def low (w n : ℕ) (v : ℤ) : ℤ :=
  let m : ℤ := ↑(v.natAbs &&& (((2 : ℕ)^(w+1))^n - 1))
  if v < 0 then (if m = 0 then 0 else base w ^ n - m) else m

theorem low_eq (w n : ℕ) (v : ℤ) : low w n v = v % (base w)^n := by
  have hb : 0 < (base w)^n := pow_pos (zero_lt_one.trans (base_gt w)) _
  have hm : (↑(v.natAbs &&& (((2 : ℕ)^(w+1))^n - 1)) : ℤ) =
      |v| % (base w)^n := by
    rw [← pow_mul, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_emod,
      Int.natCast_pow, Int.natCast_natAbs, Nat.cast_ofNat, pow_mul, base]
  unfold low
  simp only [hm]
  split
  · next hv =>
    conv_rhs => rw [← neg_neg v, Int.neg_emod]
    simp only [abs_of_neg hv, Int.dvd_iff_emod_eq_zero, Int.natCast_natAbs, abs_of_pos hb]
  · next hv => rw [abs_of_nonneg (not_lt.mp hv)]

def getShell (r : Row) (z : ℤ) (w : ℕ) (n : ℕ) : ℤ :=
  readSigned w 481 (low w 481 (product r (base w) z)) (2*n)

def target (n : ℕ) := getShell .second 1 95 n
def other (n : ℕ) := getShell .first 0 95 n

def e {R : Type} [CommRing R] : Row → R → R
  | .first, z => -1 - 2*z
  | .second, _ => 3
  | .third, z => -1 - z^2

def denom {R : Type} [CommRing R] : Row → R → R
  | .third, _ => 1
  | _, z => (z-1)^2

/-- Coefficient of the square bracket in (R), at the packed point. -/
def bracket (r : Row) (n : ℕ) : ℤ :=
  if n ≤ 240 then
    4 * ((getShell r point 7775 n - target n) / denom r point) -
      4 * e r point * (target n - other n)
  else 0

def encoded (r : Row) (n : ℕ) : ℤ :=
  10^14 * (bracket r (n+2) - 2 * bracket r (n+1) + bracket r n -
    2 * e r point * target n) - (if n = 0 then 1 else 0)

/-- Input matrix. First index is the power of `t`, second the power of `z`. -/
def matrix (r : Row) (n k : ℕ) : ℤ :=
  (readSigned 143 (degree r + 1) (encoded r n) k + 2^130) % (2^131) - 2^130

def test (r : Row) (j : ℕ) : Bool :=
  checkColumn 240 (degree r) 2599 223 0 289 400 (left r) 2 1 (matrix r) j

def checks (r : Row) : ℕ → Bool
  | 0 => true
  | n+1 => checks r n && test r n

theorem of_checks {r : Row} {n : ℕ} (h : checks r n = true) :
    ∀ j < n, test r j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [checks, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.1 j hj
    · exact h.2

theorem matrix_bound (r : Row) (n k : ℕ) : |matrix r n k| ≤ 2^130 := by
  unfold matrix
  rw [abs_le]
  have h := Int.emod_nonneg (readSigned 143 (degree r + 1) (encoded r n) k + 2^130)
    (by decide : (2:ℤ)^131 ≠ 0)
  have g := Int.emod_lt_of_pos (readSigned 143 (degree r + 1) (encoded r n) k + 2^130)
    (by decide : (0:ℤ) < 2^131)
  omega

/-- Check reconstruction independently of division and digit extraction. -/
def source (r : Row) (n : ℕ) : ℤ :=
  if n ≤ 240 then
    4 * (getShell r point 7775 n - target n) -
      4 * e r point * denom r point * (target n - other n)
  else 0

def verify (r : Row) (n : ℕ) : Bool :=
  denom r point * (horner point 1 (matrix r n) (degree r) + (if n = 0 then 1 else 0)) ==
    10^14 * (source r (n+2) - 2 * source r (n+1) + source r n -
      2 * e r point * denom r point * target n)

def allVerified (r : Row) : ℕ → Bool
  | 0 => true
  | n+1 => allVerified r n && verify r n

/-! ## Relating the input digits to ordinary polynomials

For a polynomial `p`, `Size L p m` controls both its evaluations on the
integer interval `[-L,L]` and the growth of any coefficient vector under
multiplication by `p`.
-/

private structure Size (L : ℤ) (p : ℤ[X]) (m : ℤ) : Prop where
  nonneg : 0 ≤ m
  value : ∀ x : ℤ, |x| ≤ L → |p.eval x| ≤ m
  op : ∀ (q : ℤ[X]) (b : ℤ), 0 ≤ b → (∀ i, |q.coeff i| ≤ b) →
    ∀ i, |(q * p).coeff i| ≤ b*m

namespace Size

variable {L a b : ℤ} {p q : ℤ[X]}

private theorem mono (h : Size L p a) (hab : a ≤ b) : Size L p b where
  nonneg := h.nonneg.trans hab
  value x hx := (h.value x hx).trans hab
  op f m hm hf i := (h.op f m hm hf i).trans (mul_le_mul_of_nonneg_left hab hm)

private theorem const (x : ℤ) : Size L (C x) |x| where
  nonneg := abs_nonneg _
  value y _ := by simp
  op f m _ hf i := by
    rw [coeff_mul_C, abs_mul]
    exact mul_le_mul_of_nonneg_right (hf i) (abs_nonneg _)

private theorem var (hL : 1 ≤ L) : Size L X L where
  nonneg := by omega
  value x hx := by simpa using hx
  op f m hm hf i := by
    apply le_trans _ (le_mul_of_one_le_right hm hL)
    cases i with
    | zero => simpa using hm
    | succ i => simpa using hf i

private theorem neg (h : Size L p a) : Size L (-p) a where
  nonneg := h.nonneg
  value x hx := by simpa using h.value x hx
  op f m hm hf i := by simpa using h.op f m hm hf i

private theorem add (h : Size L p a) (k : Size L q b) : Size L (p+q) (a+b) where
  nonneg := add_nonneg h.nonneg k.nonneg
  value x hx := by
    rw [eval_add]
    exact (abs_add_le _ _).trans (add_le_add (h.value x hx) (k.value x hx))
  op f m hm hf i := by
    rw [mul_add, coeff_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (h.op f m hm hf i) (k.op f m hm hf i))

private theorem sub (h : Size L p a) (k : Size L q b) : Size L (p-q) (a+b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

private theorem mul (h : Size L p a) (k : Size L q b) : Size L (p*q) (a*b) where
  nonneg := mul_nonneg h.nonneg k.nonneg
  value x hx := by
    rw [eval_mul, abs_mul]
    exact mul_le_mul (h.value x hx) (k.value x hx) (abs_nonneg _) h.nonneg
  op f m hm hf i := by
    rw [← mul_assoc, ← mul_assoc]
    exact k.op _ _ (mul_nonneg hm h.nonneg) (h.op _ _ hm hf) i

private theorem one : Size L (1 : ℤ[X]) 1 := by simpa using (const (L := L) 1)
private theorem zero : Size L (0 : ℤ[X]) 0 := by simpa using (const (L := L) 0)
private theorem two : Size L (2 : ℤ[X]) 2 := by simpa using (const (L := L) 2)
private theorem num (n : ℕ) : Size L (n : ℤ[X]) n := by simpa using (const (L := L) n)

private theorem pow (h : Size L p a) (n : ℕ) : Size L (p^n) (a^n) := by
  induction n with
  | zero => simpa using (one (L := L))
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul h

private theorem sum {α : Type} (s : Finset α) (f : α → ℤ[X])
    (h : ∀ x ∈ s, Size L (f x) a) : Size L (∑ x ∈ s, f x) (s.card * a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (L := L))
  | @insert x s hx ih =>
    rw [sum_insert hx, card_insert_of_notMem hx, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul, add_comm (_ * a)]
    exact (h x (mem_insert_self ..)).add (ih fun y hy => h y (mem_insert_of_mem hy))

private theorem bound (h : Size L p a) (i : ℕ) : |p.coeff i| ≤ a := by
  have hh : ∀ j, |(1 : ℤ[X]).coeff j| ≤ 1 := by
    intro j
    simp [coeff_one]
    split <;> simp
  simpa using h.op 1 1 zero_le_one hh i

end Size

/-- A coordinate contributes 1 at zero and the two signs at every other index. -/
def factor {R : Type} [CommRing R] (x : R) (j : ℕ) : R := if j = 0 then 1 else cheb x j

abbrev Box := Fin 22 × Fin 22 × Fin 22 × Fin 22

def sqLen : Box → ℕ
  | (i,j,k,l) => i.val*i.val + j.val*j.val + k.val*k.val + l.val*l.val

def weight {R : Type} [CommRing R] (r : Row) (z : R) : Box → R
  | (i,j,k,l) =>
    match r with
    | .first => factor 2 i * factor (-z) j * factor (-z) k * factor (z*z-2) l
    | .second => factor 2 i * factor (-z) j * factor (-z) k * factor (-z) l
    | .third => factor 2 i * factor (-2) j * factor z k * factor (-z) l

/-- Ordinary finite sum over the four nonnegative indices. The squared length
argument here is `2*n`, not the shell number `n`. -/
def shell {R : Type} [CommRing R] (r : Row) (z : R) (m : ℕ) : R :=
  ∑ q : Box, if sqLen q = m then weight r z q else 0

private theorem factor_var {L A : ℤ} {x : ℤ[X]} (h : Size L x A) (n : ℕ) :
    Size L (factor x n) (2 * (A+1)^n) := by
  have ha := h.nonneg
  have hc : ∀ j, Size L (cheb x j) (2 * (A+1)^j) := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simpa [cheb] using (Size.two (L := L))
    | one => rw [cheb, pow_one]; exact h.mono (by omega)
    | more j hj hk =>
      rw [cheb]
      refine ((h.mul hk).sub hj).mono ?_
      rw [pow_succ (A+1) (j+1)]
      have hn : (A+1)^j ≤ (A+1)^(j+1) :=
        pow_le_pow_right₀ (by omega) (by omega)
      linarith
  unfold factor
  split
  · subst n
    exact Size.one.mono (by norm_num)
  · exact hc n

private theorem factor_const {L : ℤ} (n : ℕ) :
    Size L (factor (2 : ℤ[X]) n) 2 ∧ Size L (factor (-2 : ℤ[X]) n) 2 := by
  have hh : ∀ j, cheb (2 : ℤ[X]) j = 2 ∧ cheb (-2 : ℤ[X]) j = (-1)^j * 2 := by
    intro j
    induction j using Nat.twoStepInduction with
    | zero => simp [cheb]
    | one => simp [cheb]
    | more j hj hk =>
      simp only [cheb, hj.1, hk.1, hj.2, hk.2, pow_succ]
      constructor <;> ring
  unfold factor
  split
  · exact ⟨Size.one.mono (by decide), Size.one.mono (by decide)⟩
  · rw [(hh n).1, (hh n).2]
    exact ⟨Size.two, by simpa using ((Size.one (L := L)).neg.pow n).mul Size.two⟩

private theorem weighted_deg {i j k l : ℕ}
    (h : i*i + j*j + k*k + l*l ≤ 480) : j+k+2*l ≤ 53 := by
  by_contra! hn
  zify at h hn
  nlinarith [sq_nonneg (j - 9 : ℤ), sq_nonneg (k - 9 : ℤ), sq_nonneg (l - 18 : ℤ)]

private theorem weight_bound {L : ℤ} (hL : 1 ≤ L) (r : Row) (q : Box)
    (hq : sqLen q ≤ 480) : Size L (weight r X q) (16 * (2*L)^53) := by
  obtain ⟨i,j,k,l⟩ := q
  have hu := weighted_deg hq
  have hv : ∀ n, Size L (factor (X : ℤ[X]) n) (2 * (2*L)^n) := by
    intro n
    exact (factor_var (Size.var hL) n).mono (by gcongr; omega)
  have hn : ∀ n, Size L (factor (-X : ℤ[X]) n) (2 * (2*L)^n) := by
    intro n
    exact (factor_var (Size.var hL).neg n).mono (by gcongr; omega)
  have hd : Size L (factor (X*X-2 : ℤ[X]) l) (2 * (2*L)^(2*l.val)) := by
    apply (factor_var (((Size.var hL).mul (Size.var hL)).sub Size.two) l).mono
    rw [pow_mul]
    gcongr
    nlinarith
  have h2 : 1 ≤ 2*L := by omega
  cases r with
  | first =>
    apply (((((factor_const i).1).mul (hn j)).mul (hn k)).mul hd).mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h2 hu)
      (by decide : (0:ℤ) ≤ 16))
    rw [pow_add, pow_add]
    exact le_of_eq (by ring)
  | second =>
    apply (((((factor_const i).1).mul (hn j)).mul (hn k)).mul (hn l)).mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h2 (show j.val+k.val+l.val ≤ 53 by omega)) (by decide : (0:ℤ) ≤ 16))
    rw [pow_add, pow_add]
    exact le_of_eq (by ring)
  | third =>
    apply (((((factor_const i).1).mul (factor_const j).2).mul (hv k)).mul (hn l)).mono
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h2 (show k.val+l.val ≤ 53 by omega)) (by decide : (0:ℤ) ≤ 16))
    rw [pow_add]
    exact le_of_eq (by ring)

private theorem shell_bound {L : ℤ} (hL : 1 ≤ L) (r : Row) (m : ℕ) (hm : m ≤ 480) :
    Size L (shell r X m) (22^4 * (16 * (2*L)^53)) := by
  have hc : (22 : ℤ)^4 = (univ : Finset Box).card := by simp [Box]
  rw [hc]
  apply Size.sum
  intro q _
  split
  · next h => exact weight_bound hL r q (h.le.trans hm)
  · exact Size.zero.mono (by positivity)

theorem map_factor {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    f (factor x n) = factor (f x) n := by
  have : f (cheb x n) = cheb (f x) n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [cheb, map_ofNat]
    | one => simp [cheb]
    | more j hj hk => simp [cheb, hj, hk]
  simp [factor, this, apply_ite f]

theorem map_shell {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (r : Row) (z : R) (m : ℕ) : f (shell r z m) = shell r (f z) m := by
  rw [shell, map_sum, shell]
  refine sum_congr rfl fun ⟨i,j,k,l⟩ _ => ?_
  cases r <;> simp [weight, apply_ite f, map_factor, map_ofNat]

private theorem series_eq (w x : ℤ) (n : ℕ) :
    series w x n = ∑ j ∈ range (n+1), factor x j * w^(j*j) := by
  induction n with
  | zero => simp [series, factor]
  | succ n ih => rw [series, ih, sum_range_succ _ (n+1)]; simp [factor]

private theorem product_eq (r : Row) (w z : ℤ) :
    product r w z = ∑ q : Box, weight r z q * w ^ sqLen q := by
  cases r <;>
    simp only [product, series_eq, ← Fin.sum_univ_eq_sum_range, Box, Fintype.sum_prod_type,
      weight, sqLen, pow_add, mul_assoc] <;>
    rw [sum_mul] <;> refine sum_congr rfl fun i _ => ?_ <;>
    rw [sum_mul, mul_sum] <;> refine sum_congr rfl fun j _ => ?_ <;>
    rw [sum_mul, mul_sum, mul_sum] <;> refine sum_congr rfl fun k _ => ?_ <;>
    rw [mul_sum, mul_sum, mul_sum] <;> refine sum_congr rfl fun l _ => ?_ <;> ring

private theorem product_mod (r : Row) (w z : ℤ) (n : ℕ) :
    product r w z ≡ pack w (shell r z) n [ZMOD w^n] := by
  rw [product_eq, pack]
  simp only [shell, sum_mul]
  conv_rhs => rw [sum_comm]
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  refine dvd_sum fun q _ => ?_
  by_cases h : sqLen q < n
  · simp [ite_mul, h]
  · have hn : n ≤ sqLen q := by omega
    have hu : ∀ m ∈ range n, sqLen q ≠ m := fun m hm => (lt_of_lt_of_le (mem_range.mp hm) hn).ne'
    rw [sum_eq_zero (fun m hm => by rw [ite_eq_right (hu m hm), zero_mul]), zero_sub]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow w hn) _)

private theorem signed_mod {w n i : ℕ} {f : ℕ → ℤ} {v : ℤ} (hi : i < n)
    (h : ∀ j < n, |f j| < 2^w) (he : v ≡ pack (base w) f n [ZMOD (base w)^n]) :
    readSigned w n (v % (base w)^n) i = f i := by
  have hb : 0 < base w := zero_lt_one.trans (base_gt w)
  have hnn : 0 ≤ v % base w ^ n + 2^w * ones w n := by
    rw [ones_eq]
    have h₀ := Int.emod_nonneg v (pow_ne_zero n hb.ne')
    exact add_nonneg h₀ (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => by positivity))
  have hh : v % (base w)^n + 2^w * ones w n ≡
      pack (base w) (fun j => f j + 2^w) n [ZMOD (base w)^n] := by
    have he' : v % (base w)^n ≡ pack (base w) f n [ZMOD (base w)^n] := by
      rw [Int.ModEq, Int.emod_emod]
      exact he
    convert he'.add_right (2^w * ones w n) using 1
    simp only [pack, add_mul, sum_add_distrib, ones_eq, mul_sum]
  obtain ⟨t, ht⟩ := Int.modEq_iff_add_fac.mp hh.symm
  have hh' : ∀ j < n, 0 ≤ f j + 2^w ∧ f j + 2^w < base w := by
    intro j hj
    have hi' := abs_lt.mp (h j hj)
    rw [base, pow_succ]
    omega
  have hp := pack_digit hb hi (f := fun j => f j + 2^w) hh'
  have ht' : base w ^ n * t = base w ^ i * (base w * (base w ^ (n-(i+1)) * t)) := by
    rw [← mul_assoc, ← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_of_le hi]
  rw [readSigned, digit, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Int.natCast_emod, Int.natCast_ediv,
    Int.toNat_of_nonneg hnn, Int.natCast_pow, Int.natCast_pow, pow_mul, Nat.cast_ofNat,
    ← base, ht, ht', Int.add_mul_ediv_left _ _ (pow_ne_zero i hb.ne'),
    Int.add_mul_emod_self_left, hp, add_sub_cancel_right]

private theorem getShell_eq (r : Row) (z L : ℤ) (w n : ℕ) (hn : n ≤ 240)
    (hL : 1 ≤ L) (hz : |z| ≤ L) (hw : 22^4 * (16 * (2*L)^53) < 2^w) :
    getShell r z w n = shell r z (2*n) := by
  rw [getShell, low_eq]
  apply signed_mod (by omega : 2*n < 481) _ (product_mod r (base w) z 481)
  intro j hj
  have h := (shell_bound hL r j (by omega)).value z hz
  rw [← coe_evalRingHom, map_shell, coe_evalRingHom, eval_X] at h
  exact h.trans_lt hw

theorem actual_eq (r : Row) {n : ℕ} (hn : n ≤ 240) :
    getShell r point 7775 n = shell r point (2*n) :=
  getShell_eq r point point 7775 n hn (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem target_eq {n : ℕ} (hn : n ≤ 240) :
    target n = shell .second (1 : ℤ) (2*n) :=
  getShell_eq .second 1 1 95 n hn (by decide) (by decide) (by decide +kernel)

theorem other_eq {n : ℕ} (hn : n ≤ 240) :
    other n = shell .first (0 : ℤ) (2*n) :=
  getShell_eq .first 0 1 95 n hn (by decide) (by decide) (by decide +kernel)

/-- Uniqueness from one substitution when each signed coefficient is small. -/
private theorem small_zero {p : ℤ[X]} {m : ℤ} (h : Size 1 p m) (hm : m < (2:ℤ)^143)
    (hv : p.eval point = 0) : p = 0 := by
  let n := p.natDegree + 1
  have hp : pack (base 143) p.coeff n = 0 := by
    rw [← hv]
    exact (eval_eq_sum_range point).symm
  ext i
  rw [coeff_zero]
  by_cases hi : i < n
  · have he : (0 : ℤ) ≡ pack (base 143) p.coeff n [ZMOD base 143 ^ n] := by rw [hp]
    have hz : (0 : ℤ) ≡ pack (base 143) (fun _ => 0) n [ZMOD base 143 ^ n] := by simp [pack]
    exact (signed_mod hi (fun j _ => (h.bound j).trans_lt hm) he).symm.trans
      (signed_mod hi (fun _ _ => by norm_num) hz)
  · exact coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by dsimp [n] at hi; omega)

/-- Bracket in (R) multiplied by the denominator and truncated at 240. -/
def numerator {R : Type} [CommRing R] (r : Row) (z : R) (n : ℕ) : R :=
  if n ≤ 240 then
    4 * (shell r z (2*n) - shell .second 1 (2*n)) -
      4 * e r z * denom r z * (shell .second 1 (2*n) - shell .first 0 (2*n))
  else 0

def rowPoly {R : Type} [CommRing R] (r : Row) (z : R) (n : ℕ) : R :=
  ∑ k ∈ range (degree r + 1), (matrix r n k : R) * z^k

private def residual {R : Type} [CommRing R] (r : Row) (z : R) (n : ℕ) : R :=
  denom r z * (rowPoly r z n + (if n = 0 then 1 else 0)) -
    10^14 * (numerator r z (n+2) - 2 * numerator r z (n+1) + numerator r z n -
      2 * e r z * denom r z * shell .second 1 (2*n))

private theorem map_residual {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r : Row) (z : R) (n : ℕ) : f (residual r z n) = residual r (f z) n := by
  have he : f (e r z) = e r (f z) := by cases r <;> simp [e, map_ofNat]
  have hd : f (denom r z) = denom r (f z) := by cases r <;> simp [denom]
  simp [residual, numerator, rowPoly, apply_ite f, map_shell, map_ofNat, he, hd]

private theorem sizeDen (r : Row) : Size 1 (denom r X) 4 := by
  have hh := ((Size.var (le_refl (1:ℤ))).sub Size.one).pow 2
  cases r
  · exact hh.mono (by decide)
  · exact hh.mono (by decide)
  · exact Size.one.mono (by decide)

private theorem sizeE (r : Row) : Size 1 (e r X) 3 := by
  have h := Size.var (le_refl (1:ℤ))
  cases r
  · exact (Size.one.neg.sub (Size.two.mul h)).mono (by decide)
  · simpa [e] using (Size.num (L := 1) 3)
  · exact (Size.one.neg.sub (h.pow 2)).mono (by decide)

private theorem sizeConst {n : ℕ} (hn : n ≤ 240) :
    Size 1 (shell .second 1 (2*n)) (2^75) ∧ Size 1 (shell .first 0 (2*n)) (2^75) := by
  have hh (r : Row) (x : ℤ) (hx : |x| ≤ 1) : Size 1 (shell r (C x) (2*n)) (2^75) := by
    have hl := (shell_bound (le_refl (1:ℤ)) r (2*n) (by omega)).value x hx
    rw [← coe_evalRingHom, map_shell, coe_evalRingHom, eval_X] at hl
    rw [← map_shell]
    exact (Size.const _).mono (hl.trans (by decide +kernel))
  simpa using And.intro (hh .second 1 (by decide)) (hh .first 0 (by decide))

private theorem sizeNum (r : Row) (n : ℕ) : Size 1 (numerator r X n) (2^82) := by
  unfold numerator
  split
  · next hn =>
    have hc := shell_bound (le_refl (1:ℤ)) r (2*n) (by omega)
    have h4 : Size 1 (4 : ℤ[X]) 4 := by simpa using (Size.num (L := 1) 4)
    have ⟨hs,ho⟩ := sizeConst hn
    exact ((h4.mul (hc.sub hs)).sub (((h4.mul (sizeE r)).mul (sizeDen r)).mul (hs.sub ho))).mono
      (by decide +kernel)
  · exact Size.zero.mono (by decide)

private theorem sizeRow (r : Row) (n : ℕ) : Size 1 (rowPoly r X n) (52 * 2^130) := by
  unfold rowPoly
  refine (Size.sum (a := 2^130) _ _ ?_).mono ?_
  · intro k _
    rw [← C_eq_intCast]
    simpa using ((Size.const _).mono (matrix_bound r n k)).mul
      ((Size.var (le_refl (1:ℤ))).pow k)
  · rw [card_range]
    cases r <;> decide +kernel

private theorem sizeResidual (r : Row) (n : ℕ) (hn : n ≤ 240) :
    Size 1 (residual r X n) (2^142) := by
  have hδ : Size 1 (if n = 0 then 1 else 0) 1 := by
    split
    · exact Size.one
    · exact Size.zero.mono zero_le_one
  have ht : Size 1 (10 : ℤ[X]) 10 := by simpa using (Size.num (L := 1) 10)
  exact (((sizeDen r).mul ((sizeRow r n).add hδ)).sub ((ht.pow 14).mul
    ((((sizeNum r (n+2)).sub (Size.two.mul (sizeNum r (n+1)))).add (sizeNum r n)).sub
      (((Size.two.mul (sizeE r)).mul (sizeDen r)).mul (sizeConst hn).1)))).mono
    (by decide +kernel)

private theorem source_eq (r : Row) (n : ℕ) : source r n = numerator r point n := by
  unfold source numerator
  split
  · next h => rw [actual_eq r h, target_eq h, other_eq h]
  · rfl

private theorem residual_zero (r : Row) (n : ℕ) (hn : n ≤ 240) (hv : verify r n = true) :
    residual r (X : ℤ[X]) n = 0 := by
  apply small_zero (sizeResidual r n hn) (by decide +kernel)
  rw [← coe_evalRingHom, map_residual, coe_evalRingHom, eval_X, residual, sub_eq_zero]
  simp only [verify, beq_iff_eq, horner_eq, one_pow, mul_one, source_eq, target_eq hn] at hv
  simpa only [rowPoly, Int.cast_id] using hv

private theorem of_verified {r : Row} {n : ℕ} (h : allVerified r n = true) :
    ∀ j < n, verify r j = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [allVerified, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact ih h.1 j hj
    · exact h.2

private theorem map_num {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (r : Row) (z : R) (n : ℕ) :
    f (numerator r z n) = numerator r (f z) n := by
  have he : f (e r z) = e r (f z) := by cases r <;> simp [e, map_ofNat]
  have hd : f (denom r z) = denom r (f z) := by cases r <;> simp [denom]
  simp [numerator, apply_ite f, map_shell, map_ofNat, he, hd]

private theorem low_zero (r : Row) (z : ℝ) (n : ℕ) (hv : source r n = 0) :
    numerator r z n = 0 := by
  have hz : numerator r (X : ℤ[X]) n = 0 := by
    apply small_zero (sizeNum r n) (by decide +kernel)
    rw [← coe_evalRingHom, map_num, coe_evalRingHom, eval_X, ← source_eq, hv]
  simpa only [map_num, aeval_X, map_zero, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℝ).toRingHom hz

/-- The three truncated series from (R), for a real argument. -/
def K (r : Row) (t z : ℝ) : ℝ :=
  ∑ n ∈ range 241, shell r z (2*n) * t^n

/-- The polynomial form of `10^14 R_240 - 1`, even at removable singularities. -/
def certificate (r : Row) (t z : ℝ) : ℝ :=
  ∑ n ∈ range 241, rowPoly r z n * t^n

private theorem shift (f : ℕ → ℝ) (t : ℝ) (h : f 0 = 0) (h' : f 241 = 0) :
    t * ∑ n ∈ range 241, f (n+1) * t^n = ∑ n ∈ range 241, f n * t^n := by
  have hs := sum_range_succ' (fun n => f n * t^n) 241
  rw [sum_range_succ, h, h', zero_mul, zero_mul, add_zero, add_zero] at hs
  rw [hs, mul_sum]
  exact sum_congr rfl fun i _ => by rw [pow_succ]; ring

private theorem numerator_sum (r : Row) (t z : ℝ) :
    (∑ n ∈ range 241, numerator r z n * t^n) =
      4 * (K r t z - K .second t 1) -
      4 * e r z * denom r z * (K .second t 1 - K .first t 0) := by
  simp only [K, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [numerator, ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]
  ring

private theorem sum_identity (r : Row) (t z : ℝ) (hv : allVerified r 241 = true)
    (h₀ : source r 0 = 0) (h₁ : source r 1 = 0) :
    t^2 * denom r z * (certificate r t z + 1) =
    10^14 * ((1-t)^2 * (4 * (K r t z - K .second t 1) -
      4 * e r z * denom r z * (K .second t 1 - K .first t 0)) -
        2 * t^2 * e r z * denom r z * K .second t 1) := by
  have h (n : ℕ) (hn : n ∈ range 241) :
      denom r z * (rowPoly r z n + (if n = 0 then 1 else 0)) =
        10^14 * (numerator r z (n+2) - 2 * numerator r z (n+1) + numerator r z n -
          2 * e r z * denom r z * shell .second 1 (2*n)) := by
    have hz := residual_zero r n (Nat.le_of_lt_succ (mem_range.mp hn))
      (of_verified hv n (mem_range.mp hn))
    have hem := congrArg (aeval z : ℤ[X] →ₐ[ℤ] ℝ).toRingHom hz
    rw [map_residual, map_zero, residual, sub_eq_zero] at hem
    simpa using hem
  have hh := sum_congr (s₁ := range 241) rfl
    (fun n hn => congrArg (fun y : ℝ => y * t^n) (h n hn))
  simp only [mul_assoc, add_mul, sub_mul, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ite_mul, zero_mul, one_mul, sum_ite_eq', mem_range, Nat.zero_lt_succ,
    ↓reduceIte, pow_zero] at hh
  have ha := shift (numerator r z) t (low_zero r z 0 h₀) (by simp [numerator])
  have hb := shift (fun i => numerator r z (i+1)) t (low_zero r z 1 h₁) (by simp [numerator])
  rw [← numerator_sum]
  unfold certificate K
  linear_combination t^2 * hh +
    (10^14 * (1-2*t)) * ha + (10^14 * t) * hb

/-! ## Conversion to signed Chebyshev shell sums -/

open Polynomial.Chebyshev (T)

theorem cheb_eq (x : ℝ) (n : ℕ) : cheb (2*x) n = 2 * (T ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb]
  | more j hj hk =>
    rw [cheb, hj, hk, show ((j+2:ℕ):ℤ) = j+2 by omega, Polynomial.Chebyshev.T_add_two]
    simp only [Nat.cast_add, Nat.cast_one, eval_sub, eval_mul, eval_ofNat, eval_X]
    ring

/-- Each positive absolute index represents both signs. -/
theorem sum_factor (x : ℝ) (f : ℕ → ℝ) :
    (∑ i : Fin 22, factor (2*x) i * f i) =
      ∑ i ∈ Icc (-21 : ℤ) 21, (T ℝ i).eval x * f i.natAbs := by
  let p (i : ℕ) : ℤ := (i:ℤ)+1
  let q (i : ℕ) : ℤ := -((i:ℤ)+1)
  have he : Icc (-21 : ℤ) 21 =
      insert 0 ((range 21).image p ∪ (range 21).image q) := by
    ext i
    simp only [mem_Icc, mem_insert, mem_union, mem_image, mem_range, p, q]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases lt_trichotomy i 0 with h | h | h
      · exact .inr (.inr ⟨(-i-1).toNat, by omega, by omega⟩)
      · exact .inl h
      · exact .inr (.inl ⟨(i-1).toNat, by omega, by omega⟩)
    · rintro (rfl | (⟨j,hj,rfl⟩ | ⟨j,hj,rfl⟩)) <;> omega
  have hn : (0 : ℤ) ∉ (range 21).image p ∪ (range 21).image q := by
    simp only [mem_union, mem_image, p, q]
    rintro (⟨_,_,h⟩ | ⟨_,_,h⟩) <;> omega
  have hd : Disjoint ((range 21).image p) ((range 21).image q) := by
    rw [disjoint_left]
    simp only [mem_image, p, q]
    rintro i ⟨_,_,h⟩ ⟨_,_,h'⟩
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => factor (2*x) i * f i), sum_range_succ' _ 21,
    he, sum_insert hn, sum_union hd, sum_image (by unfold Set.InjOn p; intros; omega),
    sum_image (by unfold Set.InjOn q; intros; omega), ← sum_add_distrib, add_comm]
  congr 1
  · simp [factor]
  · refine sum_congr rfl fun i _ => ?_
    have ha : (p i).natAbs = i+1 := by unfold p; omega
    have hb : (q i).natAbs = i+1 := by unfold q; omega
    rw [ha, hb, factor, ite_eq_right (Nat.succ_ne_zero _), cheb_eq]
    simp only [q, p, Polynomial.Chebyshev.T_neg, Nat.cast_add, Nat.cast_one]
    ring

/-- Actual (undoubled) cosine arguments in the order of the three curves. -/
noncomputable def arguments (r : Row) (z : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  match r with
  | .first => (1, -z/2, -z/2, z^2/2-1)
  | .second => (1, -z/2, -z/2, -z/2)
  | .third => (1, -1, z/2, -z/2)

/-- Conversion to the paper's signed sum, on the box sufficient through
squared length 480. The condition uses natural absolute values. -/
theorem shell_eq_signed (r : Row) (z : ℝ) (m : ℕ) :
    let a := arguments r z
    shell r z m =
      ∑ i ∈ Icc (-21 : ℤ) 21, ∑ j ∈ Icc (-21 : ℤ) 21,
      ∑ k ∈ Icc (-21 : ℤ) 21, ∑ l ∈ Icc (-21 : ℤ) 21,
        if i.natAbs^2 + j.natAbs^2 + k.natAbs^2 + l.natAbs^2 = m then
          (T ℝ i).eval a.1 * (T ℝ j).eval a.2.1 *
          (T ℝ k).eval a.2.2.1 * (T ℝ l).eval a.2.2.2
        else 0 := by
  intro a
  let f (i j k l : ℕ) : ℝ := if i^2 + j^2 + k^2 + l^2 = m then 1 else 0
  trans ∑ i : Fin 22, factor (2*a.1) i *
    ∑ j : Fin 22, factor (2*a.2.1) j *
    ∑ k : Fin 22, factor (2*a.2.2.1) k *
    ∑ l : Fin 22, factor (2*a.2.2.2) l * f i j k l
  · simp only [shell, Box, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    simp only [f, sqLen, sq, mul_ite, mul_one, mul_zero]
    cases r <;> simp only [weight, a, arguments] <;> ring_nf
  · rw [sum_factor _ (fun i => ∑ j : Fin 22, factor (2*a.2.1) j *
      ∑ k : Fin 22, factor (2*a.2.2.1) k *
      ∑ l : Fin 22, factor (2*a.2.2.2) l * f i j k l)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_factor _ (fun j => ∑ k : Fin 22, factor (2*a.2.2.1) k *
      ∑ l : Fin 22, factor (2*a.2.2.2) l * f i.natAbs j k l), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_factor _ (fun k => ∑ l : Fin 22, factor (2*a.2.2.2) l *
      f i.natAbs j.natAbs k l), mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_factor _ (f i.natAbs j.natAbs k.natAbs), mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    simp only [f, a, mul_ite, mul_one, mul_zero, mul_assoc]

/-- No integer coordinate outside the signed box can occur through shell 240. -/
theorem mem_box {i : ℤ} {n : ℕ} (hn : n ≤ 240) (hi : i.natAbs^2 ≤ 2*n) :
    i ∈ Icc (-21 : ℤ) 21 := by
  have h : i.natAbs < 22 := by
    by_contra! h
    have hh := Nat.pow_le_pow_left h 2
    omega
  rw [mem_Icc]
  omega

/-! ## The three kernel checks and their consequences -/

/-- The Boolean checks include both low-degree cancellations, reconstruction
of every input polynomial and positivity of every transformed column. -/
def allChecks (r : Row) : Bool :=
  checks r (degree r+1) && allVerified r 241 && (source r 0 == 0) && (source r 1 == 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem first_checks : allChecks .first = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem second_checks : allChecks .second = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem third_checks : allChecks .third = true := by decide +kernel

theorem checked (r : Row) : ((checks r (degree r+1) = true ∧ allVerified r 241 = true) ∧
    source r 0 = 0) ∧ source r 1 = 0 := by
  have h : allChecks r = true := by
    cases r
    · exact first_checks
    · exact second_checks
    · exact third_checks
  simpa only [allChecks, Bool.and_eq_true, beq_iff_eq] using h

theorem tests (r : Row) (j : Fin (degree r + 1)) : test r j = true :=
  of_checks (checked r).1.1.1 j j.isLt

theorem z_fits (r : Row) : Fits (degree r) 223 (left r) 2 1 (2^130) := by
  cases r <;> constructor <;> decide +kernel

theorem t_fits : Fits 240 2599 0 289 400 (2^223) := by
  constructor
  decide +kernel

/-- All scaled entries of the three encoded input matrices are strictly positive. -/
theorem entries_pos (r : Row) (i : Fin 241) (j : Fin (degree r+1)) :
    0 < transform₂ 240 (degree r) 0 289 400 (left r) 2 1
      (fun n k => matrix r n k) i j :=
  checkColumn_sound (p := matrix r) (z_fits r) t_fits
    (fun _ _ => matrix_bound ..) j (tests r j) i

/-- The actual rectangle test for the integer arrays. -/
theorem matrix_pos (r : Row) {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (289/400))
    (hz : z ∈ Set.Icc (left r : ℝ) 2) :
    0 < ∑ n : Fin 241, (∑ k : Fin (degree r+1), (matrix r n k : ℝ) * z^k.val) * t^n.val := by
  apply positive₂ (p := fun n k => matrix r n k) _ _ _ _ _ _ (entries_pos r)
  · decide
  · decide
  · decide
  · cases r <;> decide
  · simpa using ht
  · simpa using hz

theorem certificate_pos (r : Row) {t z : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (289/400))
    (hz : z ∈ Set.Icc (left r : ℝ) 2) : 0 < certificate r t z := by
  unfold certificate rowPoly
  simp only [← Fin.sum_univ_eq_sum_range]
  exact matrix_pos r ht hz

/-- Polynomial identity including both singular loci. -/
theorem finite_identity (r : Row) (t z : ℝ) :
    t^2 * denom r z * (certificate r t z + 1) =
    10^14 * ((1-t)^2 * (4 * (K r t z - K .second t 1) -
      4 * e r z * denom r z * (K .second t 1 - K .first t 0)) -
        2 * t^2 * e r z * denom r z * K .second t 1) :=
  sum_identity r t z (checked r).1.1.2 (checked r).1.2 (checked r).2

/-- Formula (R) with all three series truncated after shell 240. -/
noncomputable def R240 (r : Row) (t z : ℝ) : ℝ :=
  ((1-t)^2 * (4 * (K r t z - K .second t 1) / denom r z -
    4 * e r z * (K .second t 1 - K .first t 0)) -
    2 * t^2 * e r z * K .second t 1) / t^2

theorem certificate_eq (r : Row) {t z : ℝ} (ht : t ≠ 0) (hd : denom r z ≠ 0) :
    certificate r t z = 10^14 * R240 r t z - 1 := by
  rw [eq_sub_iff_add_eq]
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ht) hd)
  rw [finite_identity, R240]
  field_simp

/-- Strict finite margin in §IV.2. For the polynomial extension to the
whole closed rectangle use `certificate_pos` and `finite_identity`. -/
theorem R240_gt (r : Row) {t z : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) (289/400))
    (hz : z ∈ Set.Icc (left r : ℝ) 2) (hd : denom r z ≠ 0) :
    1 / 10^14 < R240 r t z := by
  have hp := certificate_pos r ⟨ht.1.le, ht.2⟩ hz
  rw [certificate_eq r ht.1.ne' hd] at hp
  linarith

end Paper
end Torus.Bernstein
